//! Incremental build driver: per file, decides whether to restore a cached
//! fragment instead of parse + pass1, and maintains the on-disk store.
//!
//! A file misses (needs full parse + pass1, maybe pass2/emit) if its hash
//! changed, it produced diagnostics, its output is stale (`output_is_stale`, only
//! when the caller emits), or anything it depends on missed (transitive, from
//! the previous build's dependency map). The miss set is a superset of the
//! files needing pass2/emit, so a restored file is never asked for its AST.

use log::debug;
use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::SystemTime;
use veryl_analyzer::conv::unit_cache;
use veryl_analyzer::fragment_cache::{self, Fragment, FragmentWatermark};
use veryl_analyzer::symbol::{TestProperty, TestType};
use veryl_analyzer::{Analyzer, CachedDiagnostic, scope, symbol_table, type_dag};
use veryl_cache::Store;
use veryl_metadata::{ComponentManifest, Metadata, SourceMapTarget};
use veryl_parser::resource_table;
use veryl_parser::resource_table::StrId;
use veryl_path::PathSet;

thread_local!(static LAST_RESTORED: Cell<usize> = const { Cell::new(0) });

/// Number of fragments restored by the most recent build on this thread.
/// Introspection for tests and diagnostics.
pub fn last_restored_count() -> usize {
    LAST_RESTORED.with(|x| x.get())
}

pub struct Incremental {
    store: Store,
    /// Files that must go through the full pipeline.
    miss: HashSet<PathBuf>,
    /// Source contents read during miss computation, reused for parsing.
    inputs: HashMap<PathBuf, String>,
    hashes: HashMap<PathBuf, String>,
    root_project: String,
    pub restored: usize,
    /// Cached diagnostics of restored files, to re-report on a warm run.
    restored_diagnostics: Vec<CachedDiagnostic>,
    /// Whether output staleness was ignored because the store said no test
    /// needs an external simulator. The caller must re-check that against the
    /// symbol table: a file re-analyzed this run may have introduced one.
    pub predicted_no_emit: bool,
    /// When this run started, which precedes everything it emits.
    started_at: SystemTime,
    /// Files restored from a fragment this build.
    restored_paths: HashSet<PathBuf>,
    /// Per-file generic instances hash, computed after post_pass1.
    generic_instance_hashes: Option<HashMap<PathBuf, String>>,
}

/// What a run will do with the emitted SystemVerilog, which decides whether a
/// stale or missing output has to force a cache miss.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum OutputIntent {
    /// The run emits (`build`), so a stale output must be regenerated.
    Emit,
    /// The run emits only to compare against the existing output
    /// (`build --check`), so a stale output must be compared again. No
    /// sourcemap is written or needed.
    Compare,
    /// The run never emits (`check`, `doc`, `dump`, `synth`, `publish`).
    Never,
    /// The run emits only if a test needs an external simulator (`test`).
    SkipIfNativeOnly,
}

impl Drop for Incremental {
    fn drop(&mut self) {
        LAST_RESTORED.with(|x| x.set(self.restored));
    }
}

impl Incremental {
    /// Opens the store and computes the miss set. Returns `None` when
    /// incremental builds are disabled.
    ///
    /// `selected_tests`: `None` for a plain build, `Some(filter)` when the
    /// caller simulates the matching tests (`None` filter = all). Files with
    /// a selected test are forced to miss so their pass2 IR is available.
    ///
    /// `forced_miss`: files that must miss regardless of the store, e.g. the
    /// ones whose generic instances changed in a previous attempt.
    pub fn open(
        metadata: &Metadata,
        paths: &[PathSet],
        defines: &[String],
        selected_tests: Option<Option<&str>>,
        intent: OutputIntent,
        forced_miss: &HashSet<PathBuf>,
    ) -> Option<Incremental> {
        if !metadata.build.incremental {
            return None;
        }

        // The global key includes `binary_fingerprint()`, so a compiler/binary
        // change discards every entry — no separate version check needed.
        let key = global_key(metadata, defines)?;
        let store = Store::open(&metadata.project_dot_build_path().join("cache"), &key);

        // A file the store has never seen is assumed native-only: on a cold
        // store nothing restores anyway, so the guess is free there. It can
        // only be wrong for a file being re-analyzed right now.
        let predicted_no_emit = intent == OutputIntent::SkipIfNativeOnly
            && !paths.iter().any(|path| {
                store
                    .entry(&path.src.to_string_lossy())
                    .is_some_and(|x| x.has_non_native_test)
            });
        let consider_output = match intent {
            OutputIntent::Emit | OutputIntent::Compare => true,
            OutputIntent::Never => false,
            OutputIntent::SkipIfNativeOnly => !predicted_no_emit,
        };
        let consider_map = consider_output
            && intent != OutputIntent::Compare
            && metadata.build.sourcemap_target != SourceMapTarget::None;

        let started_at = SystemTime::now();
        let mut miss = HashSet::new();
        let mut inputs = HashMap::new();
        let mut hashes = HashMap::new();

        for path in paths {
            let Ok(input) = fs::read_to_string(&path.src) else {
                // Leave unreadable files to the regular pipeline's error
                // reporting.
                miss.insert(path.src.clone());
                continue;
            };
            let hash = veryl_cache::content_hash(input.as_bytes());

            let entry = store.entry(&path.src.to_string_lossy());
            let has_selected_test = match selected_tests {
                None => false,
                Some(filter) => entry
                    .is_some_and(|x| x.tests.iter().any(|t| filter.is_none_or(|f| t.contains(f)))),
            };

            // examples/ files are never emitted, so output staleness does not
            // apply to them.
            let hit = entry.is_some_and(|x| x.file_hash == hash && x.fragment.is_some())
                && (!consider_output
                    || path.example
                    || !Self::output_is_stale(
                        metadata,
                        path,
                        entry.and_then(|x| x.updated_time),
                        consider_map,
                    ))
                && !has_selected_test
                && !forced_miss.contains(&path.src);
            if !hit {
                miss.insert(path.src.clone());
            }

            inputs.insert(path.src.clone(), input);
            hashes.insert(path.src.clone(), hash);
        }

        add_dependent_misses(&store, &hashes, &mut miss);

        debug!(
            "Incremental build: {} files, {} cache hits",
            paths.len(),
            paths.len() - miss.iter().filter(|x| hashes.contains_key(*x)).count(),
        );

        Some(Incremental {
            store,
            miss,
            inputs,
            hashes,
            root_project: metadata.project.name.clone(),
            restored: 0,
            restored_diagnostics: Vec::new(),
            predicted_no_emit,
            started_at,
            restored_paths: HashSet::new(),
            generic_instance_hashes: None,
        })
    }

    /// Checked only when emitting or comparing, and on a key-matched store, so
    /// `generated_files` is always from the same build environment.
    /// `updated_time` is when something the output depends on but the source
    /// does not (its generic instances) last changed.
    fn output_is_stale(
        metadata: &Metadata,
        path: &PathSet,
        updated_time: Option<SystemTime>,
        consider_map: bool,
    ) -> bool {
        let info = &metadata.build_info;
        let mut outputs = vec![&path.dst];
        if consider_map {
            outputs.push(&path.map);
        }
        let Some(outputs) = outputs
            .into_iter()
            .map(|x| {
                Some((
                    x,
                    *info.generated_files.get(x)?,
                    *info.generated_mtimes.get(x)?,
                ))
            })
            .collect::<Option<Vec<_>>>()
        else {
            return true;
        };
        let modified = fs::metadata(&path.src)
            .and_then(|x| x.modified())
            .unwrap_or(SystemTime::now());
        let modified = modified.max(updated_time.unwrap_or(modified));
        outputs
            .into_iter()
            .any(|(output, generated, recorded_mtime)| {
                // An output rewritten since it was recorded (edited, or reverted by
                // a checkout) may no longer match, and `build --check` must compare it.
                let Ok(output_modified) = fs::metadata(output).and_then(|x| x.modified()) else {
                    return true;
                };
                output_modified != recorded_mtime || modified > generated
            })
    }

    /// Takes the already-read source contents for a file.
    pub fn take_input(&mut self, src: &Path) -> Option<String> {
        self.inputs.remove(src)
    }

    /// Tries to replace parse + pass1 by restoring the cached fragment.
    /// Returns `true` on success; the file then needs no pass2/emit either
    /// (guaranteed by the miss-set construction). On failure the file's
    /// partial state is dropped and the caller proceeds normally.
    pub fn try_restore(&mut self, path: &PathSet) -> bool {
        if self.miss.contains(&path.src) {
            return false;
        }
        let src = path.src.to_string_lossy().to_string();
        let Some(entry) = self.store.entry(&src) else {
            return false;
        };
        let Some(bytes) = self.store.load(entry) else {
            debug!("Failed to load fragment ({src})");
            self.miss.insert(path.src.clone());
            return false;
        };
        // Diagnostics need no ID codec, so validate before restoring analyzer state.
        let diagnostics = if entry.diagnostics.is_some() {
            let Some(bytes) = self.store.load_diagnostics(entry) else {
                debug!("Failed to load diagnostics ({src})");
                self.miss.insert(path.src.clone());
                return false;
            };
            match fragment_cache::restore_diagnostics(&bytes) {
                Ok(diagnostics) => diagnostics,
                Err(x) => {
                    debug!("Failed to decode diagnostics ({src}): {x}");
                    self.miss.insert(path.src.clone());
                    return false;
                }
            }
        } else {
            Vec::new()
        };
        let Ok(fragment) = Fragment::from_bytes(&bytes) else {
            debug!("Failed to decode fragment ({src})");
            self.miss.insert(path.src.clone());
            return false;
        };

        // What analyze_pass1 would otherwise register for the project.
        let prj: StrId = path.prj.as_str().into();
        let is_root = path.prj == self.root_project;
        scope::set_project(prj, is_root);

        match fragment_cache::restore(&fragment, prj) {
            Ok(window) => {
                let path_id = resource_table::insert_path(&path.src);
                unit_cache::set_file_window(path_id, window);
                if let Some(bytes) = self.store.load_units(entry) {
                    unit_cache::decode_file(path_id, &bytes);
                }
                self.store.keep(&src);
                self.restored += 1;
                self.restored_paths.insert(path.src.clone());
                self.inputs.remove(&path.src);
                self.restored_diagnostics.extend(diagnostics);
                true
            }
            Err(x) => {
                debug!("Failed to restore fragment ({src}): {x}");
                Analyzer::drop_file(resource_table::insert_path(&path.src), Some(prj));
                self.miss.insert(path.src.clone());
                false
            }
        }
    }

    /// Captures the file's pass1 output into the store. `cacheable` must
    /// be false when pass1 produced an error. Its warnings are kept with the
    /// file's other diagnostics by `save`.
    pub fn capture(
        &mut self,
        path: &PathSet,
        input: &str,
        watermark: &FragmentWatermark,
        cacheable: bool,
    ) {
        let src = path.src.to_string_lossy().to_string();
        let Some(hash) = self.hashes.get(&path.src).cloned() else {
            return;
        };
        unit_cache::set_file_window(
            resource_table::insert_path(&path.src),
            fragment_cache::window_since(watermark),
        );

        let blob = if cacheable {
            match fragment_cache::capture(&path.src, input, watermark) {
                Ok(fragment) => fragment.to_bytes().ok(),
                Err(x) => {
                    debug!("Non-cacheable file ({src}): {x}");
                    None
                }
            }
        } else {
            None
        };

        self.store.put(src, hash, blob.as_deref());
    }

    /// The files restored this build, whose components may be replayed.
    pub fn restored_files(&self) -> impl Iterator<Item = &PathBuf> {
        self.restored_paths.iter()
    }

    /// Drains the diagnostics of files restored this build, for the caller to
    /// re-report. Call once, after the restore pass.
    pub fn take_restored_diagnostics(&mut self) -> Vec<CachedDiagnostic> {
        std::mem::take(&mut self.restored_diagnostics)
    }

    /// Returns the restored files whose generic instances differ from the last
    /// analysis. Call after post_pass1, which registers the instances.
    ///
    /// The instances of a declaration are registered by the referencing
    /// files, so a restored file may need analyzing (and emitting) for them
    /// even though neither it nor anything it depends on changed. A run that
    /// doesn't emit records the change in `updated_time` for `output_is_stale`,
    /// so the next run doesn't analyze it again but the next build emits it.
    pub fn generic_instance_changes(&mut self) -> HashSet<PathBuf> {
        let current = self
            .generic_instance_hashes
            .get_or_insert_with(generic_instance_hashes);
        let empty = veryl_cache::content_hash(&[]);
        self.restored_paths
            .iter()
            .filter(|path| {
                let previous = self
                    .store
                    .entry(&path.to_string_lossy())
                    .map(|x| x.generic_instance_hash.as_str());
                let current = current.get(*path).unwrap_or(&empty);
                previous != Some(current.as_str())
            })
            .cloned()
            .collect()
    }

    /// Persists the manifest (dependents + per-file tests); call only after a
    /// successful build. `diagnosed` maps each warning file (errors abort
    /// earlier) to its diagnostics, cached so a warm run re-reports them.
    pub fn save(&mut self, diagnosed: &HashMap<PathBuf, Vec<CachedDiagnostic>>) {
        let dependent_files = type_dag::dependent_files();
        for (path, dependents) in dependent_files {
            let Some(src) = resource_table::get_path_value(path) else {
                continue;
            };
            let dependents = dependents
                .iter()
                .filter_map(|x| resource_table::get_path_value(*x))
                .map(|x| x.to_string_lossy().to_string())
                .collect();
            self.store
                .set_dependents(&src.to_string_lossy(), dependents);
        }

        let generic_instances = self
            .generic_instance_hashes
            .take()
            .unwrap_or_else(generic_instance_hashes);
        let empty = veryl_cache::content_hash(&[]);
        for path in self.hashes.keys() {
            let src = path.to_string_lossy();
            let hash = generic_instances.get(path).unwrap_or(&empty).clone();
            let updated_time = match self.store.entry(&src) {
                Some(x) if x.generic_instance_hash == hash => x.updated_time,
                _ => Some(self.started_at),
            };
            self.store.set_generic_instance_hash(&src, hash);
            self.store.set_updated_time(&src, updated_time);
        }

        // Only the root project's tests are ever simulated.
        let mut tests: HashMap<PathBuf, (Vec<String>, bool)> = HashMap::new();
        for (name, property) in symbol_table::get_tests(&self.root_project) {
            if let Some(src) = resource_table::get_path_value(property.path) {
                let entry = tests.entry(src).or_default();
                entry.0.push(name.to_string());
                entry.1 |= !matches!(property.r#type, TestType::Native);
            }
        }
        for test in symbol_table::get_doc_tests(&self.root_project) {
            if let Some(src) = resource_table::get_path_value(test.path) {
                let entry = tests.entry(src).or_default();
                entry.0.push(test.module_name.to_string());
            }
        }
        for (src, (names, has_non_native_test)) in tests {
            self.store
                .set_tests(&src.to_string_lossy(), names, has_non_native_test);
        }

        for path in self.hashes.keys() {
            if let Some(blob) = unit_cache::encode_file(resource_table::insert_path(path)) {
                self.store.set_units(&path.to_string_lossy(), &blob);
            }
        }

        for (src, diagnostics) in diagnosed {
            match fragment_cache::capture_diagnostics(diagnostics) {
                Ok(blob) => self.store.set_diagnostics(&src.to_string_lossy(), &blob),
                Err(x) => debug!("Failed to capture diagnostics ({}): {x}", src.display()),
            }
        }

        self.store.save();
    }
}

/// Extends `miss` to the files the ones in it make a miss: their dependents,
/// and a file with a warning that an instance in one of them may have caused,
/// which only analyzing every user of the file again can tell.
fn add_dependent_misses(
    store: &Store,
    hashes: &HashMap<PathBuf, String>,
    miss: &mut HashSet<PathBuf>,
) {
    // The dependency map from the previous build is already transitively
    // closed.
    let dependents = |path: &Path| {
        let entry = store.entry(&path.to_string_lossy());
        entry.into_iter().flat_map(|x| x.dependents.iter())
    };
    let has_instance_warning = |path: &Path| {
        store
            .entry(&path.to_string_lossy())
            .and_then(|x| store.load_diagnostics(x))
            .and_then(|x| fragment_cache::restore_diagnostics(&x).ok())
            .is_some_and(|x| x.iter().any(CachedDiagnostic::is_from_instance))
    };

    let mut added: Vec<PathBuf> = miss.iter().cloned().collect();
    let mut unchecked: Vec<&PathBuf> = hashes.keys().collect();
    loop {
        for path in std::mem::take(&mut added) {
            miss.extend(dependents(&path).map(PathBuf::from));
        }
        unchecked.retain(|path| {
            // A deleted file is still listed.
            let user_changed = dependents(path).any(|x| {
                let x = Path::new(x);
                miss.contains(x) || !hashes.contains_key(x)
            });
            if user_changed && !miss.contains(*path) && has_instance_warning(path) {
                added.push(PathBuf::clone(path));
            }
            !user_changed
        });
        if added.is_empty() {
            break;
        }
        miss.extend(added.iter().cloned());
    }
}

/// Hashes, per file, the mangled names of the generic instances of the
/// declarations in it.
fn generic_instance_hashes() -> HashMap<PathBuf, String> {
    let mut names: HashMap<PathBuf, Vec<String>> = HashMap::new();
    for symbol in symbol_table::get_generic_instance_owners() {
        let Some(path) = symbol
            .token
            .source
            .get_path()
            .and_then(resource_table::get_path_value)
        else {
            continue;
        };
        let entry = names.entry(path).or_default();
        for map in symbol.generic_maps() {
            entry.push(map.name(true, true));
        }
    }

    names
        .into_iter()
        .map(|(path, mut names)| {
            names.sort();
            let hash = veryl_cache::content_hash(names.join("\n").as_bytes());
            (path, hash)
        })
        .collect()
}

/// What tells apart the designs `paths` may hold, for keeping what is built
/// from all of them. `None` when incremental builds are disabled.
pub fn sources_key(metadata: &Metadata, paths: &[PathSet], defines: &[String]) -> Option<String> {
    if !metadata.build.incremental {
        return None;
    }
    let mut parts = vec![global_key(metadata, defines)?];
    for path in paths {
        parts.push(path.prj.clone());
        parts.push(path.src.to_string_lossy().into_owned());
        parts.push(veryl_cache::content_hash(&fs::read(&path.src).ok()?));
    }
    let parts: Vec<&str> = parts.iter().map(String::as_str).collect();
    Some(veryl_cache::global_key(&parts))
}

/// The key of a design with the sources behind `sources` that was analyzed
/// with `manifests`, the interfaces of the components it may use.
pub fn design_key(sources: &str, manifests: Vec<(String, ComponentManifest)>) -> String {
    let texts = manifests.iter().map(|(k, x)| format!("{k} {x:?}"));
    let mut parts: Vec<String> = texts.collect();
    parts.sort_unstable();
    parts.push(sources.to_string());
    let parts: Vec<&str> = parts.iter().map(String::as_str).collect();
    veryl_cache::global_key(&parts)
}

/// The interfaces the last analysis used.
pub fn analyzed_manifests() -> Vec<(String, ComponentManifest)> {
    let all = veryl_analyzer::component_manifest_table::all().into_iter();
    all.map(|(k, x)| (k.to_string(), (*x).clone())).collect()
}

/// The tests a run of `veryl test` found, for a run with the same `key`.
#[derive(serde::Serialize, serde::Deserialize)]
pub struct KnownTests {
    key: String,
    /// The name, the file and the top of each, and whether it is ignored.
    tests: Vec<(String, PathBuf, Option<String>, bool)>,
}

impl KnownTests {
    /// The key of the sources behind `sources`, analyzed for `filter`.
    fn key(sources: &str, filter: Option<&str>) -> String {
        let filter = filter.map(|x| format!("only {x}")).unwrap_or_default();
        veryl_cache::global_key(&[sources, &filter])
    }

    fn path(metadata: &Metadata) -> PathBuf {
        metadata.project_dot_build_path().join("known_tests")
    }

    pub fn load(metadata: &Metadata, sources: &str, filter: Option<&str>) -> Option<Self> {
        let file = fs::read(Self::path(metadata)).ok()?;
        let known: Self = serde_json::from_slice(&file).ok()?;
        (known.key == Self::key(sources, filter)).then_some(known)
    }

    /// Leaves the tests to the next run, if they are all there is to a run:
    /// tests of other kinds need what the analysis makes.
    pub fn save(
        metadata: &Metadata,
        sources: &str,
        filter: Option<&str>,
        tests: &[(StrId, TestProperty)],
    ) {
        let native = |x: &(StrId, TestProperty)| matches!(x.1.r#type, TestType::Native);
        if !tests.iter().all(native) {
            return;
        }
        let tests = tests.iter().map(|(name, x)| {
            let path = resource_table::get_path_value(x.path)?;
            Some((
                name.to_string(),
                path,
                x.top.map(|x| x.to_string()),
                x.ignored,
            ))
        });
        let Some(tests) = tests.collect() else {
            return;
        };
        let known = Self {
            key: Self::key(sources, filter),
            tests,
        };
        if let Ok(file) = serde_json::to_vec(&known) {
            let _ = veryl_path::atomic_write(Self::path(metadata), &file);
        }
    }

    pub fn into_properties(self) -> Vec<(StrId, TestProperty)> {
        let tests = self.tests.into_iter().map(|(name, path, top, ignored)| {
            let property = TestProperty {
                r#type: TestType::Native,
                path: resource_table::insert_path(&path),
                top: top.map(|x| resource_table::insert_str(&x)),
                ignored,
            };
            (resource_table::insert_str(&name), property)
        });
        tests.collect()
    }
}

/// Builds the global invalidation key from everything that influences
/// pass1 output but is not per-file.
fn global_key(metadata: &Metadata, defines: &[String]) -> Option<String> {
    let build = toml::to_string(&metadata.build).ok()?;
    let lint = toml::to_string(&metadata.lint).ok()?;
    // Whether `#[export]` has somewhere to be written is checked in pass1.
    let exports = (!metadata.exports.is_empty()).to_string();
    let lockfile = fs::read_to_string(&metadata.lockfile_path).unwrap_or_default();
    let defines = defines.join("\x1f");
    // Keyed on the binary itself, not just the version (see binary_fingerprint).
    let binary = veryl_cache::binary_fingerprint()?;
    Some(veryl_cache::global_key(&[
        veryl_metadata::VERYL_VERSION,
        &binary,
        &metadata.project.name,
        &build,
        &lint,
        &exports,
        &lockfile,
        &defines,
    ]))
}

#[cfg(test)]
mod tests;
