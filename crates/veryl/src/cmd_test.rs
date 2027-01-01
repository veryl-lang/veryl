use crate::cmd_build::{CmdBuild, EmitPolicy};
use crate::incremental::{self, KnownTests};
use crate::runner::{Cocotb, CocotbSource, Dsim, Vcs, Verilator, Vivado};
use crate::{Format, OptBuild, OptTest, check_format_version};
use log::{debug, error, info, warn};
use miette::Result;
use std::cell::RefCell;
use std::path::PathBuf;
use std::rc::Rc;
use veryl_analyzer::symbol::{TestProperty, TestType};
use veryl_analyzer::symbol_table;
use veryl_metadata::WaveFormFormat;
use veryl_metadata::{ComponentBackendKind, FilelistType, Metadata, SimType, WaveFormTarget};
use veryl_parser::resource_table::{self, PathId, StrId};
use veryl_parser::text_table;
use veryl_path::PathSet;
use veryl_simulator::component::loader::native_loading_supported;
use veryl_simulator::ir::{
    BuildSession, ComponentLibrary, Config, Ir, KeptPlans, ModuleCache, build_ir_cached,
};
use veryl_simulator::output_buffer;
use veryl_simulator::runtime_arg::{self, RuntimeArg};
use veryl_simulator::simulator::Simulator;
use veryl_simulator::simulator_error::SimulatorError;
use veryl_simulator::testbench::{TestResult, run_native_testbench_timed};
use veryl_simulator::wave_dumper::WaveDumper;
use veryl_simulator::wavedrom::{self, SignalKind, classify_signals, parse_wavedrom};

/// A fresh random base seed for a test run, used when neither `--seed` nor
/// `[test].seed` pins one. A new `RandomState` draws OS entropy at process
/// start, so this avoids pulling in an RNG dependency.
fn parse_runtime_args(args: &[String]) -> Result<Vec<RuntimeArg>> {
    args.iter()
        .map(|x| {
            let arg = RuntimeArg::parse(x);
            if arg.name.is_empty() {
                miette::bail!("--runtime-arg `{x}`: the name is empty");
            }
            Ok(arg)
        })
        .collect()
}

/// Appends the winning runtime arguments to every SystemVerilog simulator's
/// simulate args: `+NAME` / `+NAME=VALUE` (`-testplusarg` for xsim).
fn add_runtime_plusargs(metadata: &mut Metadata, args: &[RuntimeArg]) {
    for arg in runtime_arg::winners(args) {
        let plusarg = match &arg.value {
            Some(value) => format!("{}={}", arg.name, value),
            None => arg.name.clone(),
        };
        let test = &mut metadata.test;
        test.vcs.simulate_args.push(format!("+{plusarg}"));
        test.verilator.simulate_args.push(format!("+{plusarg}"));
        test.dsim.simulate_args.push(format!("+{plusarg}"));
        test.vivado.simulate_args.push("-testplusarg".to_string());
        test.vivado.simulate_args.push(plusarg);
    }
}

fn random_seed() -> u64 {
    use std::collections::hash_map::RandomState;
    use std::hash::BuildHasher;
    RandomState::new().hash_one(std::process::id())
}

/// Emitted by `veryl test --format json`.
#[derive(serde::Serialize)]
struct TestSuiteReport {
    /// Bump on any breaking change to the report shape.
    format_version: u32,
    /// The backend that was asked for.
    backend: String,
    /// `kind:module` for every module that runs a slower way than it could:
    /// `dataflow_declined` settles all of its comb every time.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    degraded_modules: Vec<String>,
    /// Modules with statements no backend compiled, which the interpreter
    /// runs and which slow the simulation.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    interpreted: Vec<InterpretedReport>,
    passed: i32,
    failed: i32,
    ignored: usize,
    tests: Vec<TestReport>,
}

/// See `TestSuiteReport::interpreted`.
#[derive(serde::Serialize)]
struct InterpretedReport {
    module: String,
    statements: usize,
}

#[derive(serde::Serialize)]
struct TestReport {
    name: String,
    /// "pass" | "fail" | "error"
    status: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    message: Option<String>,
    runtime_s: f64,
    /// Simulation-only wall time: the memory preload and the cycle loop.  What
    /// the elaborated design alone determines stays out of it, whether that is
    /// the IR build before the run or the per-run build inside
    /// it; `runtime_s` covers those.
    /// `None` for non-native tests and native tests that never reached execution.
    #[serde(skip_serializing_if = "Option::is_none")]
    sim_s: Option<f64>,
    /// The build work `sim_s` excludes but the run still did: constructing and
    /// initialising the simulator and deriving the testbench from the IR,
    /// redone on every invocation even where the generated code
    /// is cached.  Diagnostic; `sim_s + derive_s` is the whole run span.
    /// Reported whenever `sim_s` is.
    #[serde(skip_serializing_if = "Option::is_none")]
    derive_s: Option<f64>,
    /// Captured `$display`/`$write` output.
    #[serde(skip_serializing_if = "Option::is_none")]
    output: Option<String>,
}

/// Load per-test run times recorded by a prior `veryl test`, used to dispatch
/// the slowest tests first. A missing or corrupt file (or bad line) is ignored,
/// so the first run falls back to declaration order.
fn load_test_timings(path: &std::path::Path) -> std::collections::HashMap<String, f64> {
    let mut map = std::collections::HashMap::new();
    let Ok(content) = std::fs::read_to_string(path) else {
        return map;
    };
    for line in content.lines() {
        let mut it = line.split_whitespace();
        if let (Some(name), Some(secs), None) = (it.next(), it.next(), it.next())
            && let Ok(secs) = secs.parse::<f64>()
        {
            map.insert(name.to_string(), secs);
        }
    }
    map
}

/// Persist per-test run times for the next run's scheduling.  `fresh` overwrites
/// `prior` per test, so entries for tests skipped by a `--test` filter survive.
fn save_test_timings(
    path: &std::path::Path,
    prior: &std::collections::HashMap<String, f64>,
    fresh: &[(String, f64)],
) {
    let mut merged = prior.clone();
    for (name, secs) in fresh {
        merged.insert(name.clone(), *secs);
    }
    let mut lines: Vec<String> = merged
        .iter()
        .map(|(name, secs)| format!("{name} {secs:.6}"))
        .collect();
    lines.sort();
    if let Some(dir) = path.parent() {
        let _ = std::fs::create_dir_all(dir);
    }
    let _ = std::fs::write(path, lines.join("\n"));
}

pub struct CmdTest {
    opt: OptTest,
    /// The process exits right after the command: the IR and the builds are
    /// left to the OS instead of freed one node at a time.
    leave_builds_to_os: bool,
}

/// `value`, freed on the way out unless the run leaves it to the OS.
struct Teardown<T> {
    value: Option<T>,
    leave: bool,
}

impl<T> Teardown<T> {
    fn new(value: T, leave: bool) -> Self {
        Self {
            value: Some(value),
            leave,
        }
    }
}

impl<T> std::ops::Deref for Teardown<T> {
    type Target = T;
    fn deref(&self) -> &T {
        self.value.as_ref().unwrap()
    }
}

impl<T> std::ops::DerefMut for Teardown<T> {
    fn deref_mut(&mut self) -> &mut T {
        self.value.as_mut().unwrap()
    }
}

impl<T> Drop for Teardown<T> {
    fn drop(&mut self) {
        if self.leave {
            std::mem::forget(self.value.take());
        }
    }
}

struct NativeTestJob {
    module_name: String,
    sim_ir: Ir,
    dump: Option<WaveDumper>,
}

enum NativeOutcome {
    ElaborateFailed(SimulatorError),
    Ran {
        result: std::result::Result<TestResult, SimulatorError>,
        wave_path: Option<PathBuf>,
    },
}

struct PendingNativeTest {
    test_name: String,
    top: Option<resource_table::StrId>,
    test_path: PathId,
}

fn wave_output_path(name: &str, test_path: PathId, metadata: &Metadata) -> PathBuf {
    let target_name = format!("{}.{}", name, metadata.test.waveform_format.extension());
    match &metadata.test.waveform_target {
        WaveFormTarget::Target => PathBuf::from(test_path.to_string())
            .parent()
            .unwrap()
            .join(target_name),
        WaveFormTarget::Directory { path } => path.join(target_name),
    }
}

fn create_wave_dumper(
    name: &str,
    test_path: PathId,
    metadata: &Metadata,
) -> std::result::Result<WaveDumper, SimulatorError> {
    let path = wave_output_path(name, test_path, metadata);
    if let Some(parent) = path.parent()
        && !parent.exists()
    {
        std::fs::create_dir_all(parent).map_err(|e| SimulatorError::IoError {
            message: format!("failed to create directory {}: {e}", parent.display()),
        })?;
    }
    let path_str = path.to_string_lossy().to_string();
    info!("  Dumping waveform to {}", path_str);
    let timescale = metadata.test.waveform_timescale;
    let dumper = match metadata.test.waveform_format {
        WaveFormFormat::Vcd => {
            let file = std::fs::File::create(&path).map_err(|e| SimulatorError::IoError {
                message: format!("failed to create waveform file {}: {e}", path.display()),
            })?;
            // The `vcd` crate writes straight through, so an unbuffered file
            // turns every value into its own write syscall.
            WaveDumper::new_vcd_with_timescale(
                Box::new(std::io::BufWriter::with_capacity(1 << 20, file)),
                timescale,
            )
        }
        WaveFormFormat::Fst => WaveDumper::new_fst_with_timescale(&path_str, timescale),
    };
    Ok(dumper.with_path(path))
}

impl CmdTest {
    pub fn new(opt: OptTest) -> Self {
        Self {
            opt,
            leave_builds_to_os: false,
        }
    }

    /// For a process that exits once the command returns.
    pub fn leave_builds_to_os(mut self) -> Self {
        self.leave_builds_to_os = true;
        self
    }

    /// The tests `--ignored` and its like leave.
    fn by_ignored(&self, tests: Vec<(StrId, TestProperty)>) -> Vec<(StrId, TestProperty)> {
        let selected = |(_, x): &(StrId, TestProperty)| {
            self.opt.include_ignored || x.ignored == self.opt.ignored
        };
        tests.into_iter().filter(selected).collect()
    }

    /// The tests of the project and the plans of those to run, when an
    /// earlier run of the same sources left them all.
    fn kept_build(
        &self,
        metadata: &Metadata,
        sources: &str,
        paths: &[PathSet],
        config: &Config,
        build_components: &impl Fn(&Metadata),
    ) -> Option<(Vec<(StrId, TestProperty)>, KeptPlans)> {
        let filter = self.opt.test.as_deref();
        let tests = KnownTests::load(metadata, sources, filter)?.into_properties();
        build_components(metadata);
        let design = incremental::design_key(sources, metadata.collect_component_manifests());
        let mut tops: Vec<StrId> = Vec::new();
        for (name, property) in self.by_ignored(tests.clone()) {
            if filter.is_none_or(|x| name.to_string().contains(x)) {
                tops.push(property.top.unwrap_or(name));
            }
        }
        // They are all in memory at once, as they are when each has a worker.
        let workers = std::thread::available_parallelism().map_or(1, |n| n.get());
        if tops.is_empty() || tops.len() > workers {
            return None;
        }
        for path in paths {
            text_table::set_current_text(text_table::TextInfo {
                text: std::fs::read_to_string(&path.src).ok()?,
                path: resource_table::insert_path(&path.src),
            });
        }
        Some((tests, KeptPlans::load(&design, config, &tops)?))
    }

    pub fn exec(&self, metadata: &mut Metadata) -> Result<bool> {
        // A dump wants every comb word.  These passes leave the words no later
        // reader needs holding stale or initial values, so waveforms would
        // disagree with a full settle while the run still passes.  Before
        // analysis: the blocklist is computed during conv and the decisions are
        // baked into the memoised pipeline.
        if self.opt.wave {
            veryl_simulator::backend::cell_locals::force_disable();
            veryl_simulator::ir::force_disable_comb_fusion();
            veryl_simulator::ir::force_disable_field_unfuse();
            veryl_simulator::ir::force_disable_dead_var_dce();
        }

        // force filelist_type to absolute which can be refered from temporary directory
        metadata.build.filelist_type = FilelistType::Absolute;

        let build = CmdBuild::new(OptBuild {
            files: self.opt.files.clone(),
            check: false,
            out_dir: None,
        });

        // Mutate metadata so external simulator runners (which read
        // metadata.test.defines directly) also see CLI --define overrides.
        metadata.test.merge_defines(&self.opt.define);
        let combined_defines = metadata.test.defines.clone();

        let runtime_args = parse_runtime_args(&self.opt.runtime_arg)?;
        // External simulator runners read their simulate args from
        // metadata, so the winning runtime arguments ride along as plusargs.
        add_runtime_plusargs(metadata, &runtime_args);

        // `[[components]]` cargo packages build during the analysis, before
        // the references to them are resolved: the analyzer reads their
        // interface manifests, so building afterwards would leave the checks
        // one edit behind — and a stale-manifest error would then block the
        // very run that refreshes the manifest. They build after the
        // packages and interfaces marked `#[export]` are analyzed,
        // whose description (`veryl.types.json`) they may import.
        // Dependency components live behind the lockfile, which `Metadata`
        // loads lazily; resolve it now (the later build reuses the result).
        if let Err(e) = metadata.update_lockfile() {
            warn!("Failed to update lockfile: {e}");
        }
        let dependency_components = match metadata.collect_dependency_components() {
            Ok(x) => x,
            Err(e) => {
                warn!("Failed to collect dependency components: {e}");
                vec![]
            }
        };
        let built_libraries = Rc::new(RefCell::new(None));
        let has_components = !metadata.components.is_empty() || !dependency_components.is_empty();
        let build_components = {
            let built_libraries = built_libraries.clone();
            Rc::new(move |metadata: &Metadata| {
                // The analysis may start over; the components build once.
                if has_components && built_libraries.borrow().is_none() {
                    *built_libraries.borrow_mut() =
                        Some(build_component_libraries(metadata, &dependency_components));
                }
            })
        };
        let build = if has_components {
            let build_components = build_components.clone();
            build.with_component_build(move |metadata| build_components(metadata))
        } else {
            build
        };

        // Freeing the design's IR and the simulation builds one node at a
        // time takes seconds on a large design.
        let leave = self.leave_builds_to_os;
        let mut ir = Teardown::new(veryl_analyzer::ir::Ir::default(), leave);
        let paths = metadata.paths(&self.opt.files, true, true)?;
        let sources = incremental::sources_key(metadata, &paths, &combined_defines);
        if let Some(n) = self.opt.sim_threads {
            veryl_simulator::set_threads(n);
        }

        use crate::Backend;
        let validate = self.opt.backend_validate.is_some();
        let validate_stride = self.opt.backend_validate.unwrap_or(0);
        let use_jit = matches!(self.opt.backend, Backend::Native);
        let mut config = Config {
            use_jit,
            disable_ff_opt: self.opt.disable_ff_opt,
            allow_multi_pass: self.opt.allow_multi_pass,
            validate: use_jit && validate,
            validate_stride,
            seed: self
                .opt
                .seed
                .or(metadata.test.seed)
                .unwrap_or_else(random_seed),
            use_4state: self.opt.four_state || metadata.test.four_state,
            shared_modules: metadata.test.shared_modules.clone(),
            abstract_reset_active_high: matches!(
                metadata.build.reset_type,
                veryl_metadata::ResetType::AsyncHigh | veryl_metadata::ResetType::SyncHigh
            ),
            abstract_reset_sync: matches!(
                metadata.build.reset_type,
                veryl_metadata::ResetType::SyncHigh | veryl_metadata::ResetType::SyncLow
            ),
            runtime_args: std::sync::Arc::new(runtime_args),
            ..Config::default()
        };
        config.apply_env();
        // Exported descriptions are made during the analysis.
        let known_sources = sources.as_deref().filter(|_| metadata.exports.is_empty());
        let filter = self.opt.test.as_deref();
        let known = known_sources
            .and_then(|x| self.kept_build(metadata, x, &paths, &config, &*build_components));
        let (tests, doc_tests, kept_plans) = if let Some((tests, plans)) = known {
            debug!("Skipped analysis (nothing changed)");
            (tests, Vec::new(), Some(plans))
        } else {
            build.exec(
                metadata,
                true,
                false,
                Some(&mut *ir),
                filter,
                &combined_defines,
                EmitPolicy::SkipIfNativeOnly,
            )?;
            let tests = symbol_table::get_tests(&metadata.project.name);
            let doc_tests = symbol_table::get_doc_tests(&metadata.project.name);
            (tests, doc_tests, None)
        };
        let component_libraries = built_libraries.borrow_mut().take();
        // A file saved while it was read leaves the design between two states.
        let sources = sources.filter(|x| {
            kept_plans.is_some()
                || incremental::sources_key(metadata, &paths, &combined_defines).as_ref() == Some(x)
        });
        if let Some(sources) = &sources
            && kept_plans.is_none()
            && metadata.exports.is_empty()
            && doc_tests.is_empty()
        {
            KnownTests::save(metadata, sources, filter, &tests);
        }

        let total_tests = tests.len();
        let tests = self.by_ignored(tests);
        let ignored_count = total_tests - tests.len();

        if ignored_count > 0 {
            info!("{ignored_count} test(s) ignored");
        }

        let (tests, doc_tests) = if let Some(ref filter) = self.opt.test {
            let tests: Vec<_> = tests
                .into_iter()
                .filter(|(test, _)| {
                    let name = test.to_string();
                    name.contains(filter.as_str())
                })
                .collect();

            let doc_tests: Vec<_> = doc_tests
                .into_iter()
                .filter(|dt| {
                    let name = dt.module_name.to_string();
                    name.contains(filter.as_str())
                })
                .collect();

            if tests.is_empty() && doc_tests.is_empty() {
                warn!("No tests matched filter '{filter}'");
            }

            (tests, doc_tests)
        } else {
            (tests, doc_tests)
        };

        let sim_type = if let Some(x) = self.opt.sim {
            x.into()
        } else {
            metadata.test.simulator
        };

        check_format_version(self.opt.format, self.opt.format_version)?;
        let json = matches!(self.opt.format, Format::Json);
        let backend_name = match self.opt.backend {
            Backend::Interpret => "interpret",
            Backend::Native => "native",
        };
        // Native workers push concurrently, so guard the per-test results.
        let reports = std::sync::Mutex::new(Vec::<TestReport>::new());

        let mut success = 0;
        let mut failure = 0;

        let mut pending_native: Vec<PendingNativeTest> = Vec::new();
        let mut non_native_tests = Vec::new();

        for (test, property) in &tests {
            match property.r#type {
                TestType::Native => {
                    pending_native.push(PendingNativeTest {
                        test_name: test.to_string(),
                        top: property.top,
                        test_path: property.path,
                    });
                }
                _ => {
                    non_native_tests.push((test, property));
                }
            }
        }

        if !pending_native.is_empty() {
            info!("Test seed: {} (reproduce with --seed)", config.seed);
            if config.use_jit && !veryl_simulator::backend::native::enabled() {
                warn!(
                    "No machine code can be generated on this system: interpreting, which is slow"
                );
            }
            if !config.runtime_args.is_empty() {
                let args: Vec<_> = self.opt.runtime_arg.iter().map(String::as_str).collect();
                info!("Runtime args: {}", args.join(" "));
            }
            if let Some(libraries) = component_libraries {
                config.component_libraries = libraries;
                config.component_file_base = Some(metadata.project_path());
            }

            let num_threads = std::thread::available_parallelism()
                .map(|n| n.get())
                .unwrap_or(1)
                .min(pending_native.len());
            // Buffer `$display` output to keep concurrent tests from interleaving.
            // A single worker can't interleave, so stream live; `--no-capture`
            // forces streaming even in parallel.
            // JSON mode also buffers: capture output into the report, keep stdout clean.
            let buffered = (num_threads > 1 && !self.opt.no_capture) || json;
            if buffered {
                info!("Building simulation model");
            }
            // Longest-first scheduling: dispatch the slowest tests first so a
            // long test can't land in the final wave and stretch the tail.
            // Reordering is safe — `instance_seed` derives from test/instance
            // name, not dispatch order. Tests with no history sort first, so a
            // possibly-slow new test is measured early.
            let timings_path = metadata.project_dot_build_path().join("test_timings");
            let prior_timings = load_test_timings(&timings_path);
            pending_native.sort_by(|a, b| {
                let ta = prior_timings.get(&a.test_name).copied();
                let tb = prior_timings.get(&b.test_name).copied();
                match (ta, tb) {
                    (None, None) => a.test_name.cmp(&b.test_name),
                    (None, Some(_)) => std::cmp::Ordering::Less,
                    (Some(_), None) => std::cmp::Ordering::Greater,
                    (Some(x), Some(y)) => y.partial_cmp(&x).unwrap_or(std::cmp::Ordering::Equal),
                }
            });
            let tops: Vec<_> = pending_native
                .iter()
                .filter_map(|p| {
                    p.top
                        .or_else(|| resource_table::get_str_id(p.test_name.clone()))
                })
                .collect();
            let session = match kept_plans {
                Some(plans) => BuildSession::from_plans(&ir, &config, plans),
                None => {
                    let mut session = BuildSession::new(&ir, &config, &tops);
                    if let Some(sources) = sources {
                        let manifests = incremental::analyzed_manifests();
                        let design = metadata.project_path().display().to_string();
                        let sources = incremental::design_key(&sources, manifests);
                        session.keep_plans(design, sources);
                    }
                    session
                }
            };
            for name in session.unmatched_shared_modules() {
                warn!("[test] shared_modules: no test instantiates {name} more than once");
            }
            // Tests left to build per top: a worker keeps a converted top only
            // while another test still needs it, so a run's memory follows the
            // tests in flight rather than every top it has seen.
            let mut tops_left: std::collections::HashMap<
                resource_table::StrId,
                std::sync::atomic::AtomicUsize,
            > = Default::default();
            for &top in &tops {
                *tops_left.entry(top).or_default().get_mut() += 1;
            }
            let pending_queue = std::sync::Mutex::new(pending_native.into_iter());
            let resource_snapshot = resource_table::export_tables();
            // `SimulatorError` snapshots source text from `text_table` eagerly
            // at construction time; without this, worker errors carry no source.
            let text_snapshot = text_table::export_tables();

            let session_ref = &session;
            let opt_ref = &self.opt;
            let metadata_ref: &Metadata = metadata;
            // Workers print each finished test's block under this lock, so results
            // stream as tests complete without interleaving between workers.
            let print_lock = std::sync::Mutex::new(());
            type ThreadTally = (i32, i32, Vec<PathBuf>, Vec<(String, f64)>);
            let results: Vec<ThreadTally> = std::thread::scope(|s| {
                let queue = &pending_queue;
                let resource_snap = &resource_snapshot;
                let text_snap = &text_snapshot;
                let print_lock = &print_lock;
                let reports = &reports;
                let tops_left = &tops_left;
                let handles: Vec<_> = (0..num_threads)
                    .map(|_| {
                        // Workers conv and emit user designs (see
                        // IR_WALK_STACK_BYTES).
                        std::thread::Builder::new()
                            .stack_size(veryl_simulator::IR_WALK_STACK_BYTES)
                            .spawn_scoped(s, move || {
                                resource_table::import_tables(resource_snap);
                                text_table::import_tables(text_snap);
                                // Per-thread cache avoids locking; cross-test
                                // reuse is rare since each top name is unique.
                                let mut thread_cache = ModuleCache::new(session_ref);
                                let (mut tally_pass, mut tally_fail) = (0, 0);
                                let mut tally_waves: Vec<PathBuf> = Vec::new();
                                let mut tally_timings: Vec<(String, f64)> = Vec::new();
                                loop {
                                    let pending = queue.lock().unwrap().next();
                                    let Some(pending) = pending else { break };
                                    if buffered {
                                        output_buffer::enable();
                                    }
                                    // With the `profile` feature, report the build
                                    // (IR build + code generation) vs run (Simulator::new
                                    // + hex + cycle sim) split.  The run boundary matches
                                    // what a warm Verilator binary re-runs (model build
                                    // mtime-skipped), so the two are comparable.  Zero
                                    // overhead when the feature is off.
                                    #[cfg(feature = "profile")]
                                    let t_build = std::time::Instant::now();
                                    let t0 = std::time::Instant::now();
                                    let build_result = prepare_native_test(
                                        &pending.test_name,
                                        &pending.top,
                                        opt_ref,
                                        pending.test_path,
                                        metadata_ref,
                                        &mut thread_cache,
                                    );
                                    let top = pending.top.or_else(|| {
                                        resource_table::get_str_id(pending.test_name.clone())
                                    });
                                    if let Some(top) = top
                                        && tops_left.get(&top).is_some_and(|n| {
                                            n.fetch_sub(1, std::sync::atomic::Ordering::Relaxed)
                                                == 1
                                        })
                                    {
                                        thread_cache.release(top);
                                    }
                                    #[cfg(feature = "profile")]
                                    let build_el = t_build.elapsed();
                                    #[cfg(feature = "profile")]
                                    let t_run = std::time::Instant::now();
                                    let mut run_secs: Option<f64> = None;
                                    let mut derive_secs = 0.0f64;
                                    let outcome = match build_result {
                                        Ok(job) => {
                                            let wave_path =
                                                job.dump.as_ref().and_then(|d| d.path().cloned());
                                            if !buffered {
                                                info!("Executing test ({})", pending.test_name);
                                            }
                                            // Time the run (not the build) — the build is
                                            // amortized by the cross-test caches, so
                                            // run time is the stable per-test cost that
                                            // longest-first scheduling sorts on.
                                            let t_run_sched = std::time::Instant::now();
                                            let timed = run_native_testbench_timed(
                                                job.sim_ir,
                                                job.dump,
                                                job.module_name,
                                            );
                                            run_secs = Some(t_run_sched.elapsed().as_secs_f64());
                                            let result = timed.map(|(r, derive)| {
                                                derive_secs = derive.as_secs_f64();
                                                r
                                            });
                                            NativeOutcome::Ran { result, wave_path }
                                        }
                                        Err(e) => NativeOutcome::ElaborateFailed(e),
                                    };
                                    if let Some(secs) = run_secs {
                                        tally_timings.push((pending.test_name.clone(), secs));
                                    }
                                    // The per-run build belongs with the build.
                                    let sim_s = run_secs.map(|s| (s - derive_secs).max(0.0));
                                    let derive_s = sim_s.map(|_| derive_secs);
                                    #[cfg(feature = "profile")]
                                    {
                                        let run_el = t_run.elapsed();
                                        eprintln!(
                                            "PROFILE_SPLIT test={} build_ms={:.1} run_ms={:.1}",
                                            pending.test_name,
                                            build_el.as_secs_f64() * 1e3,
                                            run_el.as_secs_f64() * 1e3
                                        );
                                    }
                                    let runtime_s = t0.elapsed().as_secs_f64();
                                    let output = output_buffer::take();
                                    let test_name = &pending.test_name;
                                    let _print = print_lock.lock().unwrap();
                                    let rep_status: &'static str;
                                    let mut rep_message: Option<String> = None;
                                    match outcome {
                                        NativeOutcome::ElaborateFailed(e) => {
                                            // Buffered output is from IR build; emit before the diag.
                                            if !output.is_empty() && !json {
                                                print!("{output}");
                                            }
                                            error!("Failed to elaborate test ({test_name})");
                                            let rendered = format!("{:?}", miette::Report::new(e));
                                            eprintln!("{rendered}");
                                            rep_status = "error";
                                            rep_message = Some(rendered);
                                            tally_fail += 1;
                                        }
                                        NativeOutcome::Ran { result, wave_path } => {
                                            if buffered {
                                                info!("Executing test ({test_name})");
                                            }
                                            if !output.is_empty() && !json {
                                                print!("{output}");
                                            }
                                            match result {
                                                Ok(TestResult::Pass) => {
                                                    info!("Succeeded test ({test_name})");
                                                    rep_status = "pass";
                                                    tally_pass += 1;
                                                    if let Some(path) = wave_path {
                                                        tally_waves.push(path);
                                                    }
                                                }
                                                Ok(TestResult::Fail(msg)) => {
                                                    error!("Failed test ({test_name}): {msg}");
                                                    rep_status = "fail";
                                                    rep_message = Some(msg);
                                                    tally_fail += 1;
                                                }
                                                Err(e) => {
                                                    error!("Failed test ({test_name})");
                                                    let rendered =
                                                        format!("{:?}", miette::Report::new(e));
                                                    eprintln!("{rendered}");
                                                    rep_status = "error";
                                                    rep_message = Some(rendered);
                                                    tally_fail += 1;
                                                }
                                            }
                                        }
                                    }
                                    if json {
                                        reports.lock().unwrap().push(TestReport {
                                            name: test_name.to_string(),
                                            status: rep_status,
                                            message: rep_message,
                                            runtime_s,
                                            sim_s,
                                            derive_s,
                                            output: if output.is_empty() {
                                                None
                                            } else {
                                                Some(output)
                                            },
                                        });
                                    }
                                    use std::io::Write;
                                    let _ = std::io::stdout().flush();
                                }
                                if leave {
                                    std::mem::forget(thread_cache);
                                }
                                (tally_pass, tally_fail, tally_waves, tally_timings)
                            })
                            .expect("spawn test worker")
                    })
                    .collect();
                handles.into_iter().map(|h| h.join().unwrap()).collect()
            });

            if leave {
                std::mem::forget(session);
            }
            // Workers already printed each result as it finished; fold their
            // tallies and register generated waveforms (needs `&mut metadata`).
            let mut fresh_timings: Vec<(String, f64)> = Vec::new();
            for (passed, failed, waves, timings) in results {
                success += passed;
                failure += failed;
                for path in waves {
                    metadata.add_generated_file(path);
                }
                fresh_timings.extend(timings);
            }
            // Persist this run's per-test times for the next run's ordering.
            save_test_timings(&timings_path, &prior_timings, &fresh_timings);
        }

        for (test, property) in non_native_tests {
            let mut runner = match property.r#type {
                TestType::Inline => match sim_type {
                    SimType::Verilator => Verilator::new().runner(),
                    SimType::Vcs => Vcs::new().runner(),
                    SimType::Dsim => Dsim::new().runner(),
                    SimType::Vivado => Vivado::new().runner(),
                },
                TestType::CocotbEmbed(ref x) => {
                    Cocotb::new(CocotbSource::Embed(x.clone())).runner()
                }
                TestType::CocotbInclude(x) => Cocotb::new(CocotbSource::Include(x)).runner(),
                TestType::Native => unreachable!(),
            };

            let t0 = std::time::Instant::now();
            let ok = runner.run(metadata, *test, property.top, property.path, self.opt.wave)?;
            let runtime_s = t0.elapsed().as_secs_f64();
            if ok {
                success += 1;
                if self.opt.wave {
                    let test_name = test.to_string();
                    let path = wave_output_path(&test_name, property.path, metadata);
                    metadata.add_generated_file(path);
                }
            } else {
                failure += 1;
            }
            if json {
                reports.lock().unwrap().push(TestReport {
                    name: test.to_string(),
                    status: if ok { "pass" } else { "fail" },
                    message: None,
                    runtime_s,
                    // External simulators compile+run in one step; no split.
                    sim_s: None,
                    derive_s: None,
                    output: None,
                });
            }
        }

        let doc_tops: Vec<_> = doc_tests.iter().map(|dt| dt.module_name).collect();
        let doc_session = BuildSession::new(&ir, &config, &doc_tops);
        let mut module_cache = ModuleCache::new(&doc_session);
        for dt in &doc_tests {
            let module_name = dt.module_name.to_string();
            info!("Executing doc test ({module_name})");

            let t0 = std::time::Instant::now();
            let result = run_doc_test(
                &module_name,
                &dt.wavedrom_json,
                &dt.ports,
                self.opt.wave,
                dt.path,
                metadata,
                &mut module_cache,
            );
            let runtime_s = t0.elapsed().as_secs_f64();
            let (status, message) = match result {
                Ok(wave_path) => {
                    info!("Succeeded doc test ({module_name})");
                    success += 1;
                    if let Some(path) = wave_path {
                        metadata.add_generated_file(path);
                    }
                    ("pass", None)
                }
                Err(e) => {
                    let msg = e.to_string();
                    error!("Failed doc test ({module_name}): {msg}");
                    failure += 1;
                    ("fail", Some(msg))
                }
            };
            if json {
                reports.lock().unwrap().push(TestReport {
                    name: module_name.clone(),
                    status,
                    message,
                    runtime_s,
                    sim_s: None,
                    derive_s: None,
                    output: None,
                });
            }
        }

        let ignored_msg = if ignored_count > 0 {
            format!(", {ignored_count} ignored")
        } else {
            String::new()
        };
        let summary = format!("Completed tests : {success} passed, {failure} failed{ignored_msg}");

        if self.opt.wave {
            metadata
                .save_build_info()
                .map_err(|e| miette::miette!("{e}"))?;
        }

        if json {
            let report = TestSuiteReport {
                format_version: 1,
                backend: backend_name.to_string(),
                degraded_modules: veryl_simulator::residency::degraded_modules(),
                interpreted: veryl_simulator::residency::interpreted_statements()
                    .into_iter()
                    .map(|(module, statements)| InterpretedReport { module, statements })
                    .collect(),
                passed: success,
                failed: failure,
                ignored: ignored_count,
                tests: reports.into_inner().unwrap(),
            };
            match serde_json::to_string_pretty(&report) {
                Ok(s) => println!("{s}"),
                Err(e) => eprintln!("failed to serialize test report: {e}"),
            }
            return Ok(failure == 0);
        }

        if failure == 0 {
            info!("{summary}");
            Ok(true)
        } else {
            error!("{summary}");
            Ok(false)
        }
    }
}

/// Freshens the `[[components]]` interface manifests before analysis, so
/// `$comp` names resolve on the first run of any analyzing command: the
/// project's own, and those of the dependencies given by a path, which are
/// local projects edited together with it. Dependencies from a repository
/// are left to their committed manifests, which match the locked sources by
/// construction. A failed build drops the package's stale sidecar, so
/// analysis falls back to the committed manifest rather than pre-edit
/// interface data.
pub fn build_component_manifests(metadata: &Metadata) {
    if metadata.test.component_backend == Some(ComponentBackendKind::Wasm) {
        return;
    }
    let mut projects = vec![(None, metadata.clone())];
    match metadata.collect_path_dependencies() {
        Ok(dependencies) => {
            projects.extend(dependencies.into_iter().map(|(name, x)| (Some(name), x)));
        }
        Err(e) => warn!("Failed to collect path dependencies: {e}"),
    }
    projects.retain(|(_, x)| !x.components.is_empty());
    if projects.is_empty() {
        return;
    }
    let label = |project: &Option<String>, def: &veryl_metadata::Component| match project {
        Some(project) => format!("{project}::{}", def.path.display()),
        None => def.path.display().to_string(),
    };

    // With no way to read the interface out of a freshly built library, the
    // committed manifest and the prebuilt wasm are the only sources left.
    // Reporting anything wider would fire on every command of a project that
    // works fine.
    if !native_loading_supported() {
        for (project, metadata) in &projects {
            let project_root = metadata.project_path();
            for def in &metadata.components {
                let crate_dir = project_root.join(&def.path);
                if def.wasm.is_none()
                    && veryl_metadata::read_committed_manifests(&crate_dir).is_none()
                {
                    warn!(
                        "Component package ({}): {}; its components are unavailable",
                        label(project, def),
                        static_build_reason()
                    );
                }
            }
        }
        return;
    }
    if !cargo_available() {
        return;
    }
    for (project, metadata) in &projects {
        let project_root = metadata.project_path();
        // A path dependency's sidecars live in its own target directory, where
        // the manifest collection reads them.
        let target_dir = project_root.join("target/veryl-components");
        for def in &metadata.components {
            let crate_dir = project_root.join(&def.path);
            if !crate_dir.is_dir() {
                continue;
            }
            if build_component_artifact(&label(project, def), &crate_dir, &target_dir, false)
                .is_none()
                && let Some(sidecar) = veryl_metadata::component_crate_name(&crate_dir)
                    .map(|n| veryl_metadata::sidecar_manifest_path(&target_dir, &n))
            {
                let _ = std::fs::remove_file(&sidecar);
            }
        }
    }
}

fn cargo_available() -> bool {
    std::process::Command::new("cargo")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

/// NixOS gets its own hint because the released dynamically linked binary
/// does not run there either, so the way out is a different install.
pub(crate) fn static_build_reason() -> String {
    let mut reason =
        "this veryl build is statically linked and cannot load dynamic libraries".to_string();
    if std::path::Path::new("/etc/NIXOS").exists() {
        reason.push_str(" (on NixOS, install veryl from nixpkgs or enable `programs.nix-ld`)");
    }
    reason
}

/// Builds every `[[components]]` cargo package (release, shared target
/// dir) of the project and its direct dependencies, and returns the
/// resolved library paths keyed by export name (`<project>::<name>` for
/// dependency components), enumerated from the chosen artifact's manifest.
/// Backend selection: `[test] component_backend` pins it; otherwise source
/// when cargo is available, with a fallback to a committed `wasm =`
/// prebuilt. A package that cannot be resolved is reported and left out,
/// so tests using its components fail at load time with an
/// unknown-component error.
fn build_component_libraries(
    metadata: &Metadata,
    dependencies: &[veryl_metadata::DependencyComponents],
) -> std::collections::HashMap<String, ComponentLibrary> {
    let project_root = metadata.project_path();
    let project_target_dir = project_root.join("target/veryl-components");

    struct ComponentJob {
        /// Package identity in messages: the declared path, prefixed by
        /// the dependency project for dependency packages.
        label: String,
        /// `$comp` name prefix (`<project>::`) for dependency components.
        prefix: String,
        crate_dir: PathBuf,
        target_dir: PathBuf,
        wasm: Option<PathBuf>,
        from_dependency: bool,
    }

    let mut jobs: Vec<ComponentJob> = Vec::new();
    for def in &metadata.components {
        jobs.push(ComponentJob {
            label: def.path.display().to_string(),
            prefix: String::new(),
            crate_dir: project_root.join(&def.path),
            target_dir: project_target_dir.clone(),
            wasm: def.wasm.as_ref().map(|w| project_root.join(w)),
            from_dependency: false,
        });
    }
    for dep in dependencies {
        for def in &dep.components {
            jobs.push(ComponentJob {
                label: format!("{}::{}", dep.project, def.path.display()),
                prefix: format!("{}::", dep.project),
                crate_dir: dep.root.join(&def.path),
                target_dir: dep.target_dir.clone(),
                wasm: def.wasm.as_ref().map(|w| dep.root.join(w)),
                from_dependency: true,
            });
        }
    }

    let choice = metadata.test.component_backend;
    let cargo_available = cargo_available();
    let native_available = native_loading_supported();

    let mut libraries = std::collections::HashMap::new();
    for ComponentJob {
        label,
        prefix,
        crate_dir,
        target_dir,
        wasm,
        from_dependency,
    } in jobs
    {
        let use_wasm = match choice {
            Some(ComponentBackendKind::Native) => {
                if !native_available {
                    error!("Component package ({label}): {}", static_build_reason());
                    continue;
                }
                false
            }
            Some(ComponentBackendKind::Wasm) => {
                if wasm.is_none() {
                    error!("Component package ({label}) declares no `wasm =` prebuilt binary");
                    continue;
                }
                true
            }
            None => {
                if !native_available {
                    if wasm.is_none() {
                        error!(
                            "Component package ({label}): {}; declare a `wasm =` prebuilt to use it",
                            static_build_reason()
                        );
                        continue;
                    }
                    info!(
                        "Component package ({label}): statically linked veryl, using the prebuilt wasm"
                    );
                    true
                } else if cargo_available {
                    false
                } else if wasm.is_some() {
                    info!("Component package ({label}): cargo not found, using the prebuilt wasm");
                    true
                } else {
                    false
                }
            }
        };

        // When the artifact itself yields no export list, the committed
        // manifest names the exports instead — the names the analyzer
        // resolved — so e.g. a wasm with stripped custom sections still
        // loads. Collisions are first-declaration-wins, mirroring
        // `Metadata::collect_component_manifests`, so the analyzer and
        // the simulator agree on which package a name means.
        let register = |libraries: &mut std::collections::HashMap<String, ComponentLibrary>,
                        exports: Option<Vec<String>>,
                        path: &PathBuf| {
            let exports = exports.or_else(|| {
                let committed = veryl_metadata::read_committed_manifests(&crate_dir)?;
                warn!(
                    "Component package ({label}) artifact carries no veryl manifest; using the committed manifest's export names"
                );
                Some(committed.into_keys().collect())
            });
            let Some(exports) = exports else {
                warn!(
                    "Component package ({label}) exports no veryl manifest; its components are unavailable"
                );
                return;
            };
            for type_name in exports {
                let key = format!("{prefix}{type_name}");
                if libraries.contains_key(&key) {
                    warn!(
                        "component `{type_name}` is exported by more than one [[components]] package; the first declaration wins"
                    );
                    continue;
                }
                libraries.insert(
                    key,
                    ComponentLibrary {
                        path: path.clone(),
                        type_name,
                    },
                );
            }
        };

        if use_wasm {
            let path = wasm.unwrap();
            if !path.exists() {
                error!(
                    "Component package ({label}) prebuilt wasm not found ({}); run `veryl publish` to generate it",
                    path.display()
                );
                continue;
            }
            // The fallback path above already announced itself.
            if choice == Some(ComponentBackendKind::Wasm) {
                info!("Component package ({label}): using the prebuilt wasm");
            }
            let Ok(bytes) = std::fs::read(&path) else {
                error!(
                    "Component package ({label}) prebuilt wasm is unreadable ({})",
                    path.display()
                );
                continue;
            };
            // Freshness is best-effort: when the sources are checked out
            // next to the prebuilt, a stale binary is worth a warning. A
            // veryl-version-only difference matters just for the project's
            // own components; a dependency's prebuilt cannot be
            // regenerated by the consumer.
            if crate_dir.is_dir()
                && let Ok(hash) = crate::component_publish::component_source_hash(&crate_dir)
                && let Some(stored) = veryl_metadata::wasm_custom_section(
                    &bytes,
                    veryl_component_sys::VRL_WASM_SOURCE_HASH_SECTION,
                )
            {
                use crate::component_publish::PrebuiltFreshness;
                match crate::component_publish::prebuilt_freshness(
                    stored,
                    &hash,
                    env!("CARGO_PKG_VERSION"),
                ) {
                    PrebuiltFreshness::Fresh => {}
                    PrebuiltFreshness::SourcesChanged if from_dependency => warn!(
                        "Component package ({label}) prebuilt wasm does not match the dependency sources; the dependency needs republishing"
                    ),
                    PrebuiltFreshness::SourcesChanged => warn!(
                        "Component package ({label}) prebuilt wasm is stale (sources changed); run `veryl publish` to regenerate it"
                    ),
                    PrebuiltFreshness::VerylVersionChanged if !from_dependency => warn!(
                        "Component package ({label}) prebuilt wasm was generated by a different veryl version; run `veryl publish` to regenerate it"
                    ),
                    PrebuiltFreshness::VerylVersionChanged => {}
                }
            }
            let exports = veryl_metadata::ComponentManifest::parse_all_from_wasm(&bytes)
                .map(|m| m.into_keys().collect());
            register(&mut libraries, exports, &path);
            continue;
        }

        match build_component_artifact(&label, &crate_dir, &target_dir, false) {
            Some((path, manifest_json)) => {
                let exports = manifest_json
                    .as_deref()
                    .map(veryl_metadata::parse_library_manifest)
                    .filter(|m| !m.is_empty())
                    .map(|m| m.into_keys().collect());
                register(&mut libraries, exports, &path);
            }
            None => {
                error!("Component package ({label}) is not available due to the build failure");
            }
        }
    }
    libraries
}

fn wasm_std_available() -> bool {
    std::process::Command::new("rustc")
        .args([
            "--print",
            "target-libdir",
            "--target",
            "wasm32-unknown-unknown",
        ])
        .output()
        .is_ok_and(|out| {
            out.status.success()
                && PathBuf::from(String::from_utf8_lossy(&out.stdout).trim()).exists()
        })
}

/// Runs `cargo build --release` for one component package and returns the
/// path of the produced artifact — the native cdylib, or the `.wasm`
/// binary when `wasm` is set — together with the library's aggregated
/// manifest JSON (native builds only; a wasm binary carries it in a
/// custom section). Failures are reported and return `None`.
pub(crate) fn build_component_artifact(
    name: &str,
    crate_dir: &std::path::Path,
    target_dir: &std::path::Path,
    wasm: bool,
) -> Option<(PathBuf, Option<String>)> {
    if !crate_dir.is_dir() {
        error!(
            "Component ({name}) path does not exist ({})",
            crate_dir.display()
        );
        return None;
    }
    if wasm && !wasm_std_available() {
        error!(
            "Component ({name}): the wasm32-unknown-unknown standard library is not installed; run `rustup target add wasm32-unknown-unknown`"
        );
        return None;
    }
    info!("Building component ({name})");
    let mut args = vec!["build", "--release", "--message-format=json"];
    if wasm {
        args.extend(["--target", "wasm32-unknown-unknown"]);
    }
    let output = std::process::Command::new("cargo")
        .args(&args)
        .current_dir(crate_dir)
        .env("CARGO_TARGET_DIR", target_dir)
        .output();
    let output = match output {
        Ok(output) => output,
        Err(e) => {
            error!("Failed to run cargo for component ({name}): {e}");
            return None;
        }
    };
    if !output.status.success() {
        error!("Failed to build component ({name})");
        // In --message-format=json mode the compiler diagnostics travel on
        // stdout as JSON; render them, or the failure is opaque (stderr
        // carries only the "could not compile" summary).
        for line in String::from_utf8_lossy(&output.stdout).lines() {
            if let Ok(msg) = serde_json::from_str::<serde_json::Value>(line)
                && msg["reason"] == "compiler-message"
                && let Some(rendered) = msg["message"]["rendered"].as_str()
            {
                eprint!("{rendered}");
            }
        }
        eprint!("{}", String::from_utf8_lossy(&output.stderr));
        return None;
    }
    let extensions: &[&str] = if wasm {
        &[".wasm"]
    } else {
        &[".so", ".dylib", ".dll"]
    };
    let artifact = select_component_artifact(
        &String::from_utf8_lossy(&output.stdout),
        &crate_dir.join("Cargo.toml"),
        extensions,
    );
    if artifact.is_none() {
        error!(
            "Component ({name}) did not produce a cdylib; add crate-type cdylib to its Cargo.toml"
        );
    }
    // Sidecar manifest for analysis-time interface checks: extracted once
    // right after the build, while the library is fresh. Prebuilt wasm
    // carries its manifest in a custom section instead. A library without
    // a manifest removes any leftover sidecar, so a since-deleted export
    // cannot survive through a stale file.
    let mut manifest_json = None;
    if !wasm && let Some(path) = &artifact {
        match veryl_simulator::component::loader::library_manifest(path) {
            Ok(json) => {
                manifest_json = json;
                if manifest_json.is_none() {
                    warn!(
                        "Component ({name}) library does not export a veryl manifest; analysis-time interface checks are disabled"
                    );
                }
            }
            Err(e) => warn!(
                "Component ({name}) library cannot be loaded ({e}); analysis-time interface checks are disabled"
            ),
        }
        if let Some(sidecar) = veryl_metadata::component_crate_name(crate_dir)
            .map(|n| veryl_metadata::sidecar_manifest_path(target_dir, &n))
        {
            match &manifest_json {
                Some(json) => {
                    if let Err(e) = std::fs::write(&sidecar, json) {
                        warn!(
                            "Failed to write component manifest ({}): {e}",
                            sidecar.display()
                        );
                    }
                }
                None => {
                    let _ = std::fs::remove_file(&sidecar);
                }
            }
        }
    }
    artifact.map(|path| (path, manifest_json))
}

/// Picks the component package's own cdylib artifact from cargo's
/// `--message-format=json` output, matching by manifest path so that a
/// dependency's cdylib is never selected in its place.
fn select_component_artifact(
    stdout: &str,
    manifest_path: &std::path::Path,
    extensions: &[&str],
) -> Option<PathBuf> {
    let mut artifact: Option<PathBuf> = None;
    for line in stdout.lines() {
        let Ok(msg) = serde_json::from_str::<serde_json::Value>(line) else {
            continue;
        };
        if msg["reason"] != "compiler-artifact" {
            continue;
        }
        let is_own_package = msg["manifest_path"]
            .as_str()
            .is_some_and(|p| paths_refer_to_same_file(std::path::Path::new(p), manifest_path));
        if !is_own_package {
            continue;
        }
        let is_cdylib = msg["target"]["kind"]
            .as_array()
            .is_some_and(|kinds| kinds.iter().any(|k| k == "cdylib"));
        if !is_cdylib {
            continue;
        }
        if let Some(files) = msg["filenames"].as_array() {
            for file in files {
                if let Some(path) = file.as_str()
                    && extensions.iter().any(|ext| path.ends_with(ext))
                {
                    artifact = Some(PathBuf::from(path));
                }
            }
        }
    }
    artifact
}

fn paths_refer_to_same_file(a: &std::path::Path, b: &std::path::Path) -> bool {
    a == b
        || match (a.canonicalize(), b.canonicalize()) {
            (Ok(a), Ok(b)) => a == b,
            _ => false,
        }
}

fn prepare_native_test(
    test_name: &str,
    top: &Option<resource_table::StrId>,
    opt: &OptTest,
    test_path: PathId,
    metadata: &Metadata,
    cache: &mut ModuleCache<'_>,
) -> std::result::Result<NativeTestJob, SimulatorError> {
    let top_name = if let Some(top_str) = top {
        top_str.to_string()
    } else {
        test_name.to_string()
    };

    let top_str_id = resource_table::get_str_id(top_name.clone()).ok_or_else(|| {
        SimulatorError::TopModuleNotFound {
            module_name: top_name.clone(),
        }
    })?;
    let sim_ir = build_ir_cached(top_str_id, cache)?;

    let module_name = sim_ir.name.to_string();

    let dump = if opt.wave {
        Some(create_wave_dumper(test_name, test_path, metadata)?)
    } else {
        None
    };

    Ok(NativeTestJob {
        module_name,
        sim_ir,
        dump,
    })
}

fn run_doc_test(
    module_name: &str,
    wavedrom_json: &str,
    ports: &[(String, String)],
    wave: bool,
    source_path: PathId,
    metadata: &Metadata,
    cache: &mut ModuleCache<'_>,
) -> std::result::Result<Option<PathBuf>, SimulatorError> {
    let mut scenario = parse_wavedrom(wavedrom_json).map_err(|e| SimulatorError::TestFailed {
        message: format!("WaveDrom parse error in {module_name}: {e}"),
    })?;

    classify_signals(&mut scenario, ports);
    let top_str_id = resource_table::get_str_id(module_name.to_string()).ok_or_else(|| {
        SimulatorError::TopModuleNotFound {
            module_name: module_name.to_string(),
        }
    })?;
    let sim_ir = build_ir_cached(top_str_id, cache)?;

    let dump = if wave {
        let doc_name = format!("{}_doc", module_name);
        Some(create_wave_dumper(&doc_name, source_path, metadata)?)
    } else {
        None
    };

    let mut sim = Simulator::new(sim_ir, dump);

    // Resolve clock event
    let fallback_clock = || {
        sim.ir
            .event_statements
            .keys()
            .find(|e| matches!(e, veryl_simulator::ir::Event::Clock(..)))
            .cloned()
            .unwrap_or(veryl_simulator::ir::Event::Initial)
    };
    let clock_event = scenario
        .signals
        .iter()
        .find(|s| s.kind == SignalKind::Clock)
        .and_then(|s| {
            sim.get_clock(&s.name)
                .or_else(|| sim.get_clock(&format!("i_{}", s.name)))
        })
        .unwrap_or_else(fallback_clock);

    // The scenario drives the reset like any other input; the event only
    // names the net to hold asserted for the implicit startup reset.
    let reset_event = scenario
        .signals
        .iter()
        .filter(|s| s.kind == SignalKind::Input)
        .find_map(|s| {
            sim.get_reset(&s.name)
                .or_else(|| sim.get_reset(&format!("i_{}", s.name)))
        })
        .or_else(|| {
            sim.ir
                .reset_ports()
                .first()
                .map(|id| veryl_simulator::ir::Event::reset(*id))
        });

    remap_signal_names(&mut scenario, ports);

    // Build port width map (after remap so signal names match port names)
    let mut port_widths = std::collections::HashMap::new();
    for (port_name, _) in ports {
        let var_path: veryl_simulator::ir::VarPath = port_name.parse().unwrap();
        if let Some(var_id) = sim.ir.ports.get(&var_path)
            && let Some(var) = sim.ir.module_variables.variables.get(var_id)
        {
            port_widths.insert(port_name.clone(), var.width);
        }
    }

    let result = wavedrom::run_wavedrom_test(
        &mut sim,
        &scenario,
        &clock_event,
        &reset_event,
        3,
        &port_widths,
    );

    match result {
        TestResult::Pass => {
            let wave_path = sim.dump.take().and_then(|d| d.into_path());
            Ok(wave_path)
        }
        TestResult::Fail(msg) => Err(SimulatorError::TestFailed { message: msg }),
    }
}

/// Remap WaveDrom signal names to actual port names (e.g. "clk" -> "i_clk").
fn remap_signal_names(scenario: &mut wavedrom::WaveScenario, ports: &[(String, String)]) {
    for signal in &mut scenario.signals {
        if ports.iter().any(|(name, _)| name == &signal.name) {
            continue;
        }
        if let Some((port_name, _)) = ports
            .iter()
            .find(|(port_name, _)| wavedrom::strip_port_prefix(port_name) == signal.name)
        {
            signal.name = port_name.clone();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::Path;

    fn artifact_line(manifest: &str, kind: &str, file: &str) -> String {
        format!(
            r#"{{"reason":"compiler-artifact","manifest_path":"{manifest}","target":{{"kind":["{kind}"]}},"filenames":["{file}"]}}"#
        )
    }

    #[test]
    fn artifact_selection_ignores_dependency_cdylibs() {
        let stdout = format!(
            "{}\n{}\nnot json\n{}\n",
            artifact_line("/dep/Cargo.toml", "cdylib", "/t/libdep.so"),
            artifact_line("/pkg/Cargo.toml", "lib", "/t/libpkg.rlib"),
            artifact_line("/pkg/Cargo.toml", "cdylib", "/t/libpkg.so"),
        );
        let manifest = Path::new("/pkg/Cargo.toml");
        let extensions = &[".so", ".dylib", ".dll"];
        assert_eq!(
            select_component_artifact(&stdout, manifest, extensions),
            Some(PathBuf::from("/t/libpkg.so"))
        );

        // A dependency-only cdylib must not mask the missing-cdylib error.
        let stdout = artifact_line("/dep/Cargo.toml", "cdylib", "/t/libdep.so");
        assert_eq!(
            select_component_artifact(&stdout, manifest, extensions),
            None
        );
    }

    #[test]
    fn artifact_selection_filters_extensions() {
        let stdout = artifact_line("/pkg/Cargo.toml", "cdylib", "/t/pkg.wasm");
        let manifest = Path::new("/pkg/Cargo.toml");
        assert_eq!(
            select_component_artifact(&stdout, manifest, &[".wasm"]),
            Some(PathBuf::from("/t/pkg.wasm"))
        );
        assert_eq!(
            select_component_artifact(&stdout, manifest, &[".so", ".dylib", ".dll"]),
            None
        );
    }
}
