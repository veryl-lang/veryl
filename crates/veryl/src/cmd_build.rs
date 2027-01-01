use crate::OptBuild;
use crate::StopWatch;
use crate::diff::print_diff;
use crate::incremental::OutputIntent;
use crate::pipeline::{self, AnalyzeOptions, AnalyzeOutput};
use crate::utils;
use log::{debug, info};
use miette::{IntoDiagnostic, Result, WrapErr};
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use tempfile::TempDir;
use veryl_analyzer::namespace::Namespace;
use veryl_analyzer::{symbol_table, type_dag};
use veryl_emitter::Emitter;
use veryl_metadata::{FilelistType, Metadata, SourceMapTarget, Target, sv};
use veryl_parser::resource_table;
use veryl_path::PathSet;

/// Builds the components during the analysis (see [`CmdBuild::with_component_build`]).
type ComponentBuild = Box<dyn Fn(&Metadata)>;

pub struct CmdBuild {
    opt: OptBuild,
    /// Builds the components, between the analysis of the exported
    /// packages and interfaces, whose description they may import, and
    /// that of the rest, which refers to them.
    component_build: Option<ComponentBuild>,
}

/// Whether [`CmdBuild::exec`] may skip SystemVerilog emission and the filelist.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum EmitPolicy {
    Always,
    /// The native simulator runs the analyzer IR directly, so an all-native
    /// project has no reader for the `.sv` or the filelist.
    SkipIfNativeOnly,
}

impl CmdBuild {
    pub fn new(opt: OptBuild) -> Self {
        Self {
            opt,
            component_build: None,
        }
    }

    /// Builds the components with `build` during the analysis (see
    /// [`pipeline::ExportStep::Write`]).
    pub fn with_component_build(mut self, build: impl Fn(&Metadata) + 'static) -> Self {
        self.component_build = Some(Box::new(build));
        self
    }

    #[allow(clippy::too_many_arguments)]
    pub fn exec(
        &self,
        metadata: &mut Metadata,
        include_tests: bool,
        quiet: bool,
        ir: Option<&mut veryl_analyzer::ir::Ir>,
        test_filter: Option<&str>,
        defines: &[String],
        emit_policy: EmitPolicy,
    ) -> Result<bool> {
        if let Some(ref out_dir) = self.opt.out_dir {
            let out_dir = if out_dir.is_absolute() {
                out_dir.clone()
            } else {
                std::env::current_dir()
                    .into_diagnostic()
                    .wrap_err("")?
                    .join(out_dir)
            };
            std::fs::create_dir_all(&out_dir).into_diagnostic()?;
            metadata.output_dir_override = Some(out_dir.canonicalize().into_diagnostic()?);
        }

        let paths = metadata.paths(&self.opt.files, true, true)?;

        let options = AnalyzeOptions {
            defines,
            output_intent: match emit_policy {
                EmitPolicy::Always if self.opt.check => OutputIntent::Compare,
                EmitPolicy::Always => OutputIntent::Emit,
                EmitPolicy::SkipIfNativeOnly => OutputIntent::SkipIfNativeOnly,
            },
            incremental: true,
            fail_fast: true,
            export: pipeline::ExportStep::Write {
                check: self.opt.check,
                quiet,
                build: self.component_build.as_deref(),
            },
        };
        let AnalyzeOutput {
            mut contexts,
            incremental,
            check_error,
            filelist_excluded,
            export_up_to_date,
            ..
        } = pipeline::analyze(metadata, &paths, options, ir, test_filter)?;

        let mut stopwatch = StopWatch::new();

        // Decided here rather than by the caller: the test kinds only become
        // known once analysis has populated the symbol table.
        let skip_emit = emit_policy == EmitPolicy::SkipIfNativeOnly
            && pipeline::tests_are_all_native(&metadata.project.name);

        let temp_dir = if let Target::Bundle { .. } = &metadata.build.target {
            Some(TempDir::new().into_diagnostic()?)
        } else {
            None
        };

        let mut all_pass = export_up_to_date;
        if skip_emit {
            contexts.clear();
        }
        for context in contexts.drain(..) {
            if !context.skip && !context.path.example {
                let path = &context.path;
                let bundle = temp_dir.is_some();
                // `$std` ships with the compiler: a check neither compares its
                // output nor rewrites it with this version's copy.
                if self.opt.check && !bundle && path.prj == "$std" {
                    continue;
                }
                let (dst, map) = if let Some(ref temp_dir) = temp_dir {
                    let output_dir = metadata.output_dir();
                    let dst_temp = temp_dir
                        .path()
                        .join(path.dst.strip_prefix(&output_dir).into_diagnostic()?);
                    let map_temp = temp_dir
                        .path()
                        .join(path.map.strip_prefix(&output_dir).into_diagnostic()?);
                    (dst_temp, map_temp)
                } else {
                    (path.dst.clone(), path.map.clone())
                };

                let mut emitter = Emitter::new(metadata, &path.prj, &path.src, &dst, &map);
                emitter.emit(&context.parser.veryl, &context.input);

                let dst_dir = dst.parent().unwrap();
                if (bundle || !self.opt.check) && !dst_dir.exists() {
                    std::fs::create_dir_all(dst_dir).into_diagnostic()?;
                }

                if self.opt.check && bundle {
                    // Stage in the temp dir; the bundle is compared as a whole
                    // after the loop.
                    utils::write_file_if_changed(&dst, emitter.as_str().as_bytes())?;
                } else if self.opt.check {
                    let output = fs::read_to_string(&dst).unwrap_or(String::new());
                    if output != emitter.as_str() {
                        if !quiet {
                            print_diff(&path.src, &output, emitter.as_str());
                        }
                        all_pass = false;
                        metadata.remove_generated_file(&dst);
                    } else {
                        // Up to date, as if just built: lets the next run
                        // restore the file instead of treating it as stale.
                        metadata.add_generated_file(dst);
                    }
                } else {
                    let written = utils::write_file_if_changed(&dst, emitter.as_str().as_bytes())?;
                    if written {
                        debug!("Output file ({})", dst.to_string_lossy());
                    }

                    metadata.add_generated_file(dst);

                    if metadata.build.sourcemap_target != SourceMapTarget::None {
                        let source_map = emitter.source_map();
                        source_map.set_source_content(&context.input);
                        let source_map = source_map.to_bytes().into_diagnostic()?;

                        let map_dir = map.parent().unwrap();
                        if !map_dir.exists() {
                            std::fs::create_dir_all(map.parent().unwrap()).into_diagnostic()?;
                        }

                        let written = utils::write_file_if_changed(&map, &source_map)?;
                        if written {
                            debug!("Output map ({})", map.to_string_lossy());
                        }

                        metadata.add_generated_file(map);
                    }
                }
            }
            // context (including parser AST and input string) is dropped here
        }

        debug!("Executed emit ({} milliseconds)", stopwatch.lap());

        if skip_emit {
            debug!("Skipped emit and filelist (all tests are native)");
        } else if !self.opt.check {
            self.gen_filelist(
                metadata,
                &paths,
                temp_dir,
                include_tests,
                &filelist_excluded,
            )?;
        } else if let Some(temp_dir) = &temp_dir
            && !self.check_bundle(
                metadata,
                &paths,
                temp_dir,
                include_tests,
                &filelist_excluded,
                quiet,
            )?
        {
            all_pass = false;
        }

        debug!("Executed filelist ({} milliseconds)", stopwatch.lap());

        if let Some(mut inc) = incremental {
            inc.save(&pipeline::collect_diagnosed(&check_error));
            debug!("Saved fragment cache ({} milliseconds)", stopwatch.lap());
        }

        // No-op (analyze already returned Ok), kept for symmetry with check.
        let _ = check_error.check_err()?;

        Ok(all_pass)
    }

    fn gen_filelist_line(&self, metadata: &Metadata, path: &Path) -> Result<String> {
        let base_path = metadata.output_dir();
        let path = path.canonicalize().into_diagnostic()?;
        Ok(match metadata.build.filelist_type {
            FilelistType::Absolute => format!("{}\n", path.to_string_lossy()),
            FilelistType::Relative => {
                let relative = path.strip_prefix(&base_path).into_diagnostic()?;
                format!("{}\n", relative.to_string_lossy())
            }
            FilelistType::Flgen => {
                let relative = path.strip_prefix(&base_path).into_diagnostic()?;
                format!("source_file '{}'\n", relative.to_string_lossy())
            }
        })
    }

    fn gen_sv_filelist(&self, metadata: &Metadata, sources: &sv::Sources) -> String {
        let base_path = metadata.output_dir();
        // Relative paths in `sources` are relative to the output directory
        let path_str = |path: &PathBuf| match metadata.build.filelist_type {
            FilelistType::Absolute if path.is_relative() => {
                let path = base_path.join(path);
                let path = path.canonicalize().unwrap_or(path);
                path.to_string_lossy().to_string()
            }
            _ => path.to_string_lossy().to_string(),
        };

        let mut text = String::new();
        for dir in &sources.include_dirs {
            let line = match metadata.build.filelist_type {
                FilelistType::Absolute | FilelistType::Relative => {
                    format!("+incdir+{}\n", path_str(dir))
                }
                FilelistType::Flgen => format!("include_directory '{}'\n", path_str(dir)),
            };
            text.push_str(&line);
        }
        for file in &sources.files {
            let line = match metadata.build.filelist_type {
                FilelistType::Absolute | FilelistType::Relative => {
                    format!("{}\n", path_str(file))
                }
                FilelistType::Flgen => format!("source_file '{}'\n", path_str(file)),
            };
            text.push_str(&line);
        }
        text
    }

    fn gen_filelist(
        &self,
        metadata: &mut Metadata,
        paths: &[PathSet],
        temp_dir: Option<TempDir>,
        include_tests: bool,
        excluded: &HashSet<PathBuf>,
    ) -> Result<()> {
        let filelist_path = metadata.filelist_path();
        let base_path = metadata.output_dir();

        // SystemVerilog files of [[sv.filesets]] precede the generated ones
        let sv_sources = metadata.sv_sources(true)?;
        let sv_text = self.gen_sv_filelist(metadata, &sv_sources);

        let mut paths = Self::sort_filelist(metadata, paths, include_tests);
        // Drop entries that were intentionally not emitted (examples/, or
        // testbench files filtered out by `--test`); their .sv may not
        // exist on disk.
        paths.retain(|path| !path.example && !excluded.contains(&path.src));

        let text = if let Target::Bundle { path } = &metadata.build.target {
            let temp_dir = temp_dir.unwrap();
            let mut text = String::new();
            let target_path = base_path.join(path);

            for path in paths {
                let dst = temp_dir
                    .path()
                    .join(path.dst.strip_prefix(&base_path).into_diagnostic()?);

                text.push_str(&fs::read_to_string(&dst).into_diagnostic()?);
            }

            if let Some(parent) = target_path.parent()
                && !parent.exists()
            {
                std::fs::create_dir_all(parent).into_diagnostic()?;
            }
            let written = utils::write_file_if_changed(&target_path, text.as_bytes())?;
            if written {
                debug!("Output file ({})", target_path.to_string_lossy());
            }

            metadata.add_generated_file(target_path.clone());

            self.gen_filelist_line(metadata, &target_path)?
        } else {
            let mut text = String::new();
            for path in paths {
                let line = self.gen_filelist_line(metadata, &path.dst)?;
                text.push_str(&line);
            }
            text
        };

        if let Some(parent) = filelist_path.parent()
            && !parent.exists()
        {
            std::fs::create_dir_all(parent).into_diagnostic()?;
        }
        let text = format!("{sv_text}{text}");
        utils::write_file_if_changed(&filelist_path, text.as_bytes())?;

        info!("Output filelist ({})", filelist_path.to_string_lossy());
        metadata.add_generated_file(filelist_path);

        Ok(())
    }

    /// Check-mode counterpart of the bundle branch in [`Self::gen_filelist`]:
    /// a bundle target's per-file outputs never reach disk, so compare the
    /// assembled bundle rather than each file.
    fn check_bundle(
        &self,
        metadata: &Metadata,
        paths: &[PathSet],
        temp_dir: &TempDir,
        include_tests: bool,
        excluded: &HashSet<PathBuf>,
        quiet: bool,
    ) -> Result<bool> {
        let Target::Bundle { path } = &metadata.build.target else {
            return Ok(true);
        };
        let base_path = metadata.output_dir();
        let target_path = base_path.join(path);

        let mut paths = Self::sort_filelist(metadata, paths, include_tests);
        paths.retain(|path| !path.example && !excluded.contains(&path.src));

        let mut text = String::new();
        for path in &paths {
            let dst = temp_dir
                .path()
                .join(path.dst.strip_prefix(&base_path).into_diagnostic()?);
            text.push_str(&fs::read_to_string(&dst).into_diagnostic()?);
        }

        let output = fs::read_to_string(&target_path).unwrap_or_default();
        if output == text {
            Ok(true)
        } else {
            if !quiet {
                print_diff(&target_path, &output, &text);
            }
            Ok(false)
        }
    }

    pub fn sort_filelist(
        metadata: &Metadata,
        paths: &[PathSet],
        include_tests: bool,
    ) -> Vec<PathSet> {
        let mut table = HashMap::new();
        for path in paths {
            table.insert(path.src.clone(), path);
        }

        // Collect files connected from project
        let mut prj_namespace = Namespace::new();
        prj_namespace.push(resource_table::insert_str(&metadata.project.name));

        let mut candidate_files = type_dag::connected_files(&prj_namespace);
        if include_tests {
            candidate_files.extend(symbol_table::get_test_files(&prj_namespace));
        }

        // A file is emitted as a whole, so the files it depends on are required too
        // even when the symbol holding the dependency is unreachable from the project.
        let candidate_files = type_dag::required_files(&candidate_files);

        // `PathId`'s `Display` is lossy; the table is keyed on the interned path.
        let mut used_paths = HashMap::new();
        for file in candidate_files {
            if let Some(path) = resource_table::get_path_value(file)
                && let Some(x) = table.remove(&path)
            {
                used_paths.insert(path, x);
            }
        }

        let mut ret = vec![];
        for file in type_dag::toposort_file() {
            if let Some(path) = resource_table::get_path_value(file)
                && let Some(x) = used_paths.remove(&path)
            {
                ret.push(x.clone());
            }
        }

        let mut remaining: Vec<_> = used_paths.into_values().collect();
        remaining.sort_by(|a, b| a.src.cmp(&b.src));
        for path in remaining {
            ret.push(path.clone());
        }

        ret
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Mutex;
    use std::time::{Duration, SystemTime};
    use veryl_analyzer::Analyzer;

    static BUILD_TEST_LOCK: Mutex<()> = Mutex::new(());

    struct CurrentDirGuard {
        path: PathBuf,
    }

    impl Drop for CurrentDirGuard {
        fn drop(&mut self) {
            std::env::set_current_dir(&self.path).unwrap();
        }
    }

    fn set_current_dir(path: &Path) -> CurrentDirGuard {
        let current = std::env::current_dir().unwrap();
        std::env::set_current_dir(path).unwrap();
        CurrentDirGuard { path: current }
    }

    fn create_project(root: &Path, name: &str, filelist_type: FilelistType) -> (Metadata, PathBuf) {
        let project_path = root.join(name);
        let src_path = project_path.join("src");
        fs::create_dir_all(&src_path).unwrap();

        let filelist_type = match filelist_type {
            FilelistType::Absolute => "absolute",
            FilelistType::Relative => "relative",
            FilelistType::Flgen => "flgen",
        };
        fs::write(
            project_path.join("Veryl.toml"),
            format!(
                r#"[project]
name = "{name}"
version = "0.1.0"

[build]
sources = ["src"]
target = {{type = "directory", path = "target"}}
filelist_type = "{filelist_type}"
sourcemap_target = {{type = "none"}}
exclude_std = true
"#
            ),
        )
        .unwrap();
        fs::write(src_path.join("foo.veryl"), "module Foo {}\n").unwrap();

        let metadata = Metadata::load(project_path.join("Veryl.toml")).unwrap();
        (metadata, project_path)
    }

    fn run_build(metadata: &mut Metadata, out_dir: Option<PathBuf>) {
        Analyzer::new(metadata).clear();

        let build = CmdBuild::new(OptBuild {
            files: Vec::new(),
            check: false,
            out_dir,
        });
        build
            .exec(metadata, false, true, None, None, &[], EmitPolicy::Always)
            .expect("build should succeed");

        Analyzer::new(metadata).clear();
    }

    #[test]
    fn build_without_out_dir_uses_project_output_dir() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, project_path) =
            create_project(tempdir.path(), "default_out", FilelistType::Absolute);

        run_build(&mut metadata, None);

        assert!(project_path.join("target/foo.sv").exists());
        assert!(project_path.join("default_out.f").exists());
        assert!(project_path.join("dependencies").is_dir());
    }

    #[test]
    fn build_with_absolute_out_dir_moves_generated_outputs() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, project_path) =
            create_project(tempdir.path(), "absolute_out", FilelistType::Absolute);
        let out_dir = tempdir.path().join("outside-project");

        run_build(&mut metadata, Some(out_dir.clone()));

        let out_dir = out_dir.canonicalize().unwrap();
        let generated = out_dir.join("target/foo.sv");
        let filelist = out_dir.join("absolute_out.f");
        assert!(generated.exists());
        assert!(filelist.exists());
        assert!(out_dir.join("dependencies").is_dir());
        assert!(!project_path.join("target/foo.sv").exists());
        assert!(!project_path.join("absolute_out.f").exists());
        assert!(!project_path.join("dependencies").exists());

        let filelist_text = fs::read_to_string(filelist).unwrap();
        assert!(
            filelist_text
                .lines()
                .any(|line| line == generated.to_string_lossy())
        );
    }

    #[test]
    fn build_with_relative_out_dir_resolves_from_current_dir() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, project_path) =
            create_project(tempdir.path(), "relative_out", FilelistType::Relative);
        let _guard = set_current_dir(&project_path);

        run_build(&mut metadata, Some(PathBuf::from("build-output")));

        let out_dir = project_path.join("build-output");
        let filelist = out_dir.join("relative_out.f");
        assert!(out_dir.join("target/foo.sv").exists());
        assert!(filelist.exists());
        assert!(out_dir.join("dependencies").is_dir());

        let filelist_text = fs::read_to_string(filelist).unwrap();
        let relative_path = Path::new("target").join("foo.sv");
        assert!(
            filelist_text
                .lines()
                .any(|line| line == relative_path.to_string_lossy())
        );
    }

    const INC_FILE_A: &str = r#"
    package PackageA {
        const WIDTH: u32 = 8;
    }
    "#;

    const INC_FILE_B: &str = r#"
    module ModuleB (
        o_dat: output logic<PackageA::WIDTH>,
    ) {
        assign o_dat = 0;
    }
    "#;

    const INC_FILE_B2: &str = r#"
    module ModuleB (
        o_dat: output logic<PackageA::WIDTH>,
    ) {
        assign o_dat = 1;
    }

    module ModuleB2 (
        o_dat: output logic<PackageA::WIDTH>,
    ) {
        inst u0: ModuleB (o_dat);
    }
    "#;

    fn write_incremental_project(
        root: &Path,
        name: &str,
        files: &[(&str, &str)],
    ) -> (Metadata, PathBuf) {
        let project_path = root.join(name);
        let src_path = project_path.join("src");
        fs::create_dir_all(&src_path).unwrap();

        fs::write(
            project_path.join("Veryl.toml"),
            format!(
                r#"[project]
name = "{name}"
version = "0.1.0"

[build]
sources = ["src"]
target = {{type = "directory", path = "target"}}
sourcemap_target = {{type = "none"}}
exclude_std = true
incremental = true
"#
            ),
        )
        .unwrap();
        for (file_name, content) in files {
            fs::write(src_path.join(file_name), content).unwrap();
        }

        // The cache is keyed on the binary, and the in-memory metadata carries
        // generated_files across runs — so these tests need no info.toml.
        let metadata = Metadata::load(project_path.join("Veryl.toml")).unwrap();
        (metadata, project_path)
    }

    fn create_incremental_project(root: &Path, name: &str) -> (Metadata, PathBuf) {
        write_incremental_project(
            root,
            name,
            &[("a.veryl", INC_FILE_A), ("b.veryl", INC_FILE_B)],
        )
    }

    const CLEAN_MODULE: &str = r#"
    module Clean (
        o_dat: output logic,
    ) {
        assign o_dat = 0;
    }
    "#;

    // Pass1-clean, but warns (`unused_var`) in post-pass2. That pass runs every
    // build over the restored symbol table, so a warm run re-derives the warning
    // and also replays the cached copy — the dedup keeps it to one.
    const WARNING_MODULE: &str = r#"
    module Warn {
        let unused_var: logic = 1;
    }
    "#;

    const ERROR_MODULE: &str = r#"
    module Bad {
        let broken: logic = undefined_signal;
    }
    "#;

    // Distinct module name from CLEAN_MODULE to avoid a duplicate definition.
    const FIXED_MODULE: &str = r#"
    module Fixed (
        o_dat: output logic,
    ) {
        assign o_dat = 0;
    }
    "#;

    fn run_native_test(metadata: &mut Metadata) -> bool {
        run_native_test_with_defines(metadata, Vec::new())
    }

    fn run_native_test_with_defines(metadata: &mut Metadata, define: Vec<String>) -> bool {
        Analyzer::new(metadata).clear();
        let test = crate::cmd_test::CmdTest::new(crate::OptTest {
            files: Vec::new(),
            test: None,
            sim: None,
            wave: false,
            backend: crate::Backend::Interpret,
            backend_validate: None,
            sim_threads: None,
            disable_ff_opt: false,
            allow_multi_pass: false,
            ignored: false,
            include_ignored: false,
            define,
            no_capture: false,
            seed: None,
            runtime_arg: vec![],
            four_state: false,
            format: crate::Format::Pretty,
            format_version: None,
        });
        let ret = test.exec(metadata).expect("test run should succeed");
        Analyzer::new(metadata).clear();
        ret
    }

    /// For runs expected to fail (no external simulator installed); only their
    /// side effects are under test.
    fn run_native_test_allow_failure(metadata: &mut Metadata) -> Result<bool> {
        Analyzer::new(metadata).clear();
        let test = crate::cmd_test::CmdTest::new(crate::OptTest {
            files: Vec::new(),
            test: None,
            sim: None,
            wave: false,
            backend: crate::Backend::Interpret,
            backend_validate: None,
            sim_threads: None,
            disable_ff_opt: false,
            allow_multi_pass: false,
            ignored: false,
            include_ignored: false,
            define: Vec::new(),
            no_capture: false,
            seed: None,
            runtime_arg: vec![],
            four_state: false,
            format: crate::Format::Pretty,
            format_version: None,
        });
        let ret = test.exec(metadata);
        Analyzer::new(metadata).clear();
        ret
    }

    fn run_check(metadata: &mut Metadata) -> Result<bool> {
        Analyzer::new(metadata).clear();

        let check = crate::cmd_check::CmdCheck::new(crate::OptCheck {
            files: Vec::new(),
            ..Default::default()
        });
        let ret = check.exec(metadata);

        Analyzer::new(metadata).clear();
        ret
    }

    const BUNDLE_TOP: &str = r#"
    module Top (
        o_dat: output logic,
    ) {
        inst u: Sub (o_dat);
    }
    "#;

    const BUNDLE_SUB: &str = r#"
    module Sub (
        o_dat: output logic,
    ) {
        assign o_dat = 0;
    }
    "#;

    fn create_bundle_project(root: &Path, name: &str) -> (Metadata, PathBuf) {
        let project_path = root.join(name);
        let src_path = project_path.join("src");
        fs::create_dir_all(&src_path).unwrap();

        fs::write(
            project_path.join("Veryl.toml"),
            format!(
                r#"[project]
name = "{name}"
version = "0.1.0"

[build]
sources = ["src"]
target = {{type = "bundle", path = "bundled.sv"}}
sourcemap_target = {{type = "none"}}
exclude_std = true
"#
            ),
        )
        .unwrap();
        fs::write(src_path.join("top.veryl"), BUNDLE_TOP).unwrap();
        fs::write(src_path.join("sub.veryl"), BUNDLE_SUB).unwrap();

        let metadata = Metadata::load(project_path.join("Veryl.toml")).unwrap();
        (metadata, project_path)
    }

    fn run_build_check(metadata: &mut Metadata) -> bool {
        Analyzer::new(metadata).clear();

        let build = CmdBuild::new(OptBuild {
            files: Vec::new(),
            check: true,
            out_dir: None,
        });
        let pass = build
            .exec(metadata, false, true, None, None, &[], EmitPolicy::Always)
            .expect("check should run");

        Analyzer::new(metadata).clear();
        pass
    }

    #[test]
    fn build_check_leaves_std_output_alone() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (_, project_path) = create_project(tempdir.path(), "check_std", FilelistType::Absolute);
        let toml = project_path.join("Veryl.toml");
        let text = fs::read_to_string(&toml).unwrap();
        fs::write(&toml, text.replace("exclude_std = true\n", "")).unwrap();

        fs::write(
            project_path.join("src/foo.veryl"),
            "module Foo (\n    i: input logic<4>,\n    o: output logic<4>,\n) {\n    inst u: $std::gray_encoder #(WIDTH: 4) (i_bin: i, o_gray: o);\n}\n",
        )
        .unwrap();
        let mut metadata = Metadata::load(&toml).unwrap();
        run_build(&mut metadata, None);
        // As if built by another version: the check neither flags nor
        // rewrites it.
        let mut dirs = vec![project_path.join("dependencies")];
        let mut std_output = None;
        while let (None, Some(dir)) = (&std_output, dirs.pop()) {
            for entry in fs::read_dir(dir).unwrap() {
                let path = entry.unwrap().path();
                if path.is_dir() {
                    dirs.push(path);
                } else if path.extension().is_some_and(|x| x == "sv") {
                    std_output = Some(path);
                }
            }
        }
        let std_output = std_output.unwrap();
        fs::write(&std_output, "// other version\n").unwrap();

        assert!(run_build_check(&mut metadata));
        assert_eq!(
            fs::read_to_string(&std_output).unwrap(),
            "// other version\n"
        );
    }

    // Regression: check mode compared each file against an empty temp path, so
    // `build --check` never passed on a freshly built bundle.
    #[test]
    fn bundle_check_passes_after_build() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, project_path) = create_bundle_project(tempdir.path(), "bundle_check");

        run_build(&mut metadata, None);
        assert!(project_path.join("bundled.sv").exists());

        assert!(
            run_build_check(&mut metadata),
            "check must pass on the just-built bundle"
        );
    }

    #[test]
    fn bundle_check_detects_change() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, project_path) =
            create_bundle_project(tempdir.path(), "bundle_check_change");

        run_build(&mut metadata, None);

        // Edit a source so the regenerated bundle differs.
        fs::write(
            project_path.join("src/sub.veryl"),
            r#"
    module Sub (
        o_dat: output logic,
    ) {
        assign o_dat = 1;
    }
    "#,
        )
        .unwrap();

        assert!(
            !run_build_check(&mut metadata),
            "check must detect the changed bundle"
        );
    }

    #[test]
    fn incremental_build_restores_fragments_and_matches_cold_output() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, project_path) =
            create_incremental_project(tempdir.path(), "incremental");

        // Cold build: populates the cache, restores nothing.
        run_build(&mut metadata, None);
        assert_eq!(crate::incremental::last_restored_count(), 0);
        assert!(project_path.join(".build/cache/manifest.toml").exists());
        let cold_a = fs::read_to_string(project_path.join("target/a.sv")).unwrap();
        let cold_b = fs::read_to_string(project_path.join("target/b.sv")).unwrap();

        // Warm build with no changes: everything is restored, outputs stay.
        run_build(&mut metadata, None);
        assert_eq!(crate::incremental::last_restored_count(), 2);
        assert_eq!(
            fs::read_to_string(project_path.join("target/a.sv")).unwrap(),
            cold_a
        );
        assert_eq!(
            fs::read_to_string(project_path.join("target/b.sv")).unwrap(),
            cold_b
        );

        // Change b.veryl: a.veryl is restored, and b's pass2/emit resolve
        // PackageA through the restored symbols.
        fs::write(project_path.join("src/b.veryl"), INC_FILE_B2).unwrap();
        run_build(&mut metadata, None);
        assert_eq!(crate::incremental::last_restored_count(), 1);
        let warm_b = fs::read_to_string(project_path.join("target/b.sv")).unwrap();
        assert!(warm_b.contains("ModuleB2"));
        assert_eq!(
            fs::read_to_string(project_path.join("target/a.sv")).unwrap(),
            cold_a
        );

        // The warm output must match a from-scratch build of the same
        // sources (same project name in a separate root, because the
        // project name prefixes emitted module names).
        let cold_tempdir = tempfile::tempdir().unwrap();
        let (mut cold_metadata, cold_path) =
            create_incremental_project(cold_tempdir.path(), "incremental");
        fs::write(cold_path.join("src/b.veryl"), INC_FILE_B2).unwrap();
        run_build(&mut cold_metadata, None);
        assert_eq!(
            fs::read_to_string(cold_path.join("target/b.sv")).unwrap(),
            warm_b
        );
    }

    #[test]
    fn incremental_build_change_in_dependency_rebuilds_dependents() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, project_path) =
            create_incremental_project(tempdir.path(), "incremental_dep");

        run_build(&mut metadata, None);

        // Changing the package invalidates its dependent b.veryl too.
        fs::write(
            project_path.join("src/a.veryl"),
            INC_FILE_A.replace("8", "16"),
        )
        .unwrap();
        run_build(&mut metadata, None);
        assert_eq!(crate::incremental::last_restored_count(), 0);
        let b = fs::read_to_string(project_path.join("target/b.sv")).unwrap();
        assert!(b.contains("WIDTH"));
    }

    /// All emitted `.sv` files under `root` (outside `.build`), keyed by the
    /// path relative to `root`.
    fn collect_sv_outputs(root: &Path) -> std::collections::BTreeMap<PathBuf, String> {
        fn walk(root: &Path, dir: &Path, ret: &mut std::collections::BTreeMap<PathBuf, String>) {
            for entry in fs::read_dir(dir).unwrap().flatten() {
                let path = entry.path();
                if path.is_dir() {
                    if path.file_name().is_some_and(|x| x == ".build") {
                        continue;
                    }
                    walk(root, &path, ret);
                } else if path.extension().is_some_and(|x| x == "sv") {
                    let relative = path.strip_prefix(root).unwrap().to_path_buf();
                    ret.insert(relative, fs::read_to_string(&path).unwrap());
                }
            }
        }

        let mut ret = std::collections::BTreeMap::new();
        walk(root, root, &mut ret);
        ret
    }

    /// Builds `initial`, applies `edits` (`None` removes the file), builds
    /// again incrementally, and asserts every output of the warm build matches
    /// a from-scratch build of the edited sources. Returns the warm outputs.
    fn assert_incremental_edit_matches_cold(
        name: &str,
        initial: &[(&str, &str)],
        edits: &[(&str, Option<&str>)],
    ) -> std::collections::BTreeMap<PathBuf, String> {
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, project_path) = write_incremental_project(tempdir.path(), name, initial);
        run_build(&mut metadata, None);

        let mut files: Vec<(String, String)> = initial
            .iter()
            .map(|(x, y)| (x.to_string(), y.to_string()))
            .collect();
        for (file_name, content) in edits {
            let path = project_path.join("src").join(file_name);
            files.retain(|(x, _)| x != file_name);
            if let Some(content) = content {
                fs::write(path, content).unwrap();
                files.push((file_name.to_string(), content.to_string()));
            } else {
                fs::remove_file(path).unwrap();
            }
        }
        run_build(&mut metadata, None);
        let warm = collect_sv_outputs(&project_path);

        let cold_tempdir = tempfile::tempdir().unwrap();
        let files: Vec<(&str, &str)> = files
            .iter()
            .map(|(x, y)| (x.as_str(), y.as_str()))
            .collect();
        let (mut cold_metadata, cold_path) =
            write_incremental_project(cold_tempdir.path(), name, &files);
        run_build(&mut cold_metadata, None);
        let cold = collect_sv_outputs(&cold_path);

        // Outputs of removed sources may linger in the warm tree; only the
        // files a cold build produces are compared.
        for (path, cold_text) in &cold {
            assert_eq!(
                warm.get(path),
                Some(cold_text),
                "{} differs from the cold build",
                path.display()
            );
        }
        warm
    }

    const GEN_PKG: &str = r#"
    package GenPkg::<W: u32> {
        const X: u32 = W;
    }
    "#;

    const GEN_PKG_USER_8: &str = r#"
    module GenPkgUser (
        o_d: output logic<32>,
    ) {
        assign o_d = GenPkg::<8>::X;
    }
    "#;

    const GEN_PKG_USER_16: &str = r#"
    module GenPkgUser (
        o_d: output logic<32>,
    ) {
        assign o_d = GenPkg::<16>::X;
    }
    "#;

    const GEN_PKG_USER_8_16: &str = r#"
    module GenPkgUser (
        o_d: output logic<32>,
        o_e: output logic<32>,
    ) {
        assign o_d = GenPkg::<8>::X;
        assign o_e = GenPkg::<16>::X;
    }
    "#;

    const GEN_PKG_USER_NONE: &str = r#"
    module GenPkgUser (
        o_d: output logic<32>,
    ) {
        assign o_d = 0;
    }
    "#;

    const GEN_PKG_OTHER_USER_32: &str = r#"
    module GenPkgOtherUser (
        o_d: output logic<32>,
    ) {
        assign o_d = GenPkg::<32>::X;
    }
    "#;

    // Regression for #3567: changing a generic argument at the reference
    // site must emit the new instance in the (unchanged) defining file.
    #[test]
    fn incremental_generic_package_arg_change() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let warm = assert_incremental_edit_matches_cold(
            "inc_gen_pkg",
            &[("a.veryl", GEN_PKG), ("b.veryl", GEN_PKG_USER_8)],
            &[("b.veryl", Some(GEN_PKG_USER_16))],
        );
        assert!(warm[Path::new("target/a.sv")].contains("__GenPkg__16"));
    }

    #[test]
    fn incremental_generic_package_arg_added() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let warm = assert_incremental_edit_matches_cold(
            "inc_gen_pkg_add",
            &[("a.veryl", GEN_PKG), ("b.veryl", GEN_PKG_USER_8)],
            &[("b.veryl", Some(GEN_PKG_USER_8_16))],
        );
        let a = &warm[Path::new("target/a.sv")];
        assert!(a.contains("__GenPkg__8"));
        assert!(a.contains("__GenPkg__16"));
    }

    #[test]
    fn incremental_generic_package_arg_from_new_file() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let warm = assert_incremental_edit_matches_cold(
            "inc_gen_pkg_new",
            &[("a.veryl", GEN_PKG), ("b.veryl", GEN_PKG_USER_8)],
            &[("c.veryl", Some(GEN_PKG_OTHER_USER_32))],
        );
        let a = &warm[Path::new("target/a.sv")];
        assert!(a.contains("__GenPkg__8"));
        assert!(a.contains("__GenPkg__32"));
    }

    #[test]
    fn incremental_generic_package_arg_removed() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let warm = assert_incremental_edit_matches_cold(
            "inc_gen_pkg_rm",
            &[("a.veryl", GEN_PKG), ("b.veryl", GEN_PKG_USER_8_16)],
            &[("b.veryl", Some(GEN_PKG_USER_NONE))],
        );
        assert!(!warm[Path::new("target/a.sv")].contains("__GenPkg__8"));
    }

    #[test]
    fn incremental_generic_package_arg_of_removed_file() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let warm = assert_incremental_edit_matches_cold(
            "inc_gen_pkg_rm_file",
            &[
                ("a.veryl", GEN_PKG),
                ("b.veryl", GEN_PKG_USER_8),
                ("c.veryl", GEN_PKG_OTHER_USER_32),
            ],
            &[("c.veryl", None)],
        );
        assert!(!warm[Path::new("target/a.sv")].contains("__GenPkg__32"));
    }

    #[test]
    fn incremental_generic_package_unchanged_restores_all() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, _project_path) = write_incremental_project(
            tempdir.path(),
            "inc_gen_pkg_keep",
            &[("a.veryl", GEN_PKG), ("b.veryl", GEN_PKG_USER_8)],
        );

        run_build(&mut metadata, None);
        run_build(&mut metadata, None);
        assert_eq!(crate::incremental::last_restored_count(), 2);
    }

    // A check in between restores a.veryl without emitting it, so the
    // following build must still notice its instances changed.
    #[test]
    fn incremental_generic_package_arg_change_across_check() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, project_path) = write_incremental_project(
            tempdir.path(),
            "inc_gen_pkg_check",
            &[("a.veryl", GEN_PKG), ("b.veryl", GEN_PKG_USER_8)],
        );

        run_build(&mut metadata, None);
        fs::write(project_path.join("src/b.veryl"), GEN_PKG_USER_16).unwrap();
        run_check(&mut metadata).expect("clean check passes");
        run_build(&mut metadata, None);

        let a = fs::read_to_string(project_path.join("target/a.sv")).unwrap();
        assert!(a.contains("__GenPkg__16"));
        assert!(!a.contains("__GenPkg__8"));
    }

    // A check re-analyzes a file whose generic instances changed, but only
    // once: the next check finds them unchanged.
    #[test]
    fn incremental_check_reanalyzes_generic_instance_change_once() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, project_path) = write_incremental_project(
            tempdir.path(),
            "inc_gen_pkg_check_twice",
            &[("a.veryl", GEN_PKG), ("b.veryl", GEN_PKG_USER_8)],
        );

        run_build(&mut metadata, None);
        fs::write(project_path.join("src/b.veryl"), GEN_PKG_USER_16).unwrap();

        // b.veryl is edited and a.veryl gains an instance: both are analyzed.
        run_check(&mut metadata).expect("clean check passes");
        assert_eq!(crate::incremental::last_restored_count(), 0);

        // Nothing changed since the last check: both are restored.
        run_check(&mut metadata).expect("clean check passes");
        assert_eq!(crate::incremental::last_restored_count(), 2);
    }

    const GEN_MOD_USING_PKG: &str = r#"
    module GenModUsingPkg::<W: u32> (
        o_d: output logic<32>,
    ) {
        assign o_d = GenPkg::<W>::X;
    }
    "#;

    const GEN_MOD_USING_PKG_USER_8: &str = r#"
    module Top {
        inst u: GenModUsingPkg::<8>;
    }
    "#;

    const GEN_MOD_USING_PKG_USER_16: &str = r#"
    module Top {
        inst u: GenModUsingPkg::<16>;
    }
    "#;

    // The new argument reaches a.veryl only through the instance emitted in
    // b.veryl, neither of which is edited.
    #[test]
    fn incremental_generic_arg_change_propagates_transitively() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let warm = assert_incremental_edit_matches_cold(
            "inc_gen_trans",
            &[
                ("a.veryl", GEN_PKG),
                ("b.veryl", GEN_MOD_USING_PKG),
                ("c.veryl", GEN_MOD_USING_PKG_USER_8),
            ],
            &[("c.veryl", Some(GEN_MOD_USING_PKG_USER_16))],
        );
        assert!(warm[Path::new("target/a.sv")].contains("__GenPkg__16"));
        assert!(warm[Path::new("target/b.sv")].contains("__GenModUsingPkg__16"));
    }

    const DEP_GEN_PKG: &str = r#"
    pub package GenPkg::<W: u32> {
        const X: u32 = W;
    }
    "#;

    // Same as #3567: the generic package lives in a dependency, whose output
    // goes under `dependencies/`.
    #[test]
    fn incremental_generic_arg_change_in_dependency() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();

        let create = |root: &Path, top: &str| -> (Metadata, PathBuf) {
            let dep_path = root.join("dep");
            fs::create_dir_all(dep_path.join("src")).unwrap();
            fs::write(
                dep_path.join("Veryl.toml"),
                r#"[project]
name = "dep"
version = "0.1.0"

[build]
sources = ["src"]
target = {type = "directory", path = "target"}
exclude_std = true
"#,
            )
            .unwrap();
            fs::write(dep_path.join("src/gen_pkg.veryl"), DEP_GEN_PKG).unwrap();

            let main_path = root.join("main");
            fs::create_dir_all(main_path.join("src")).unwrap();
            fs::write(
                main_path.join("Veryl.toml"),
                r#"[project]
name = "main"
version = "0.1.0"

[build]
sources = ["src"]
target = {type = "directory", path = "target"}
sourcemap_target = {type = "none"}
exclude_std = true
incremental = true

[dependencies]
dep = {path = "../dep"}
"#,
            )
            .unwrap();
            fs::write(main_path.join("src/top.veryl"), top).unwrap();

            let metadata = Metadata::load(main_path.join("Veryl.toml")).unwrap();
            (metadata, main_path)
        };

        let top = |width: u32| {
            format!(
                r#"
    module Top (
        o_d: output logic<32>,
    ) {{
        assign o_d = dep::GenPkg::<{width}>::X;
    }}
    "#
            )
        };

        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, main_path) = create(tempdir.path(), &top(8));
        run_build(&mut metadata, None);
        fs::write(main_path.join("src/top.veryl"), top(16)).unwrap();
        run_build(&mut metadata, None);
        let warm = collect_sv_outputs(&main_path);

        let cold_tempdir = tempfile::tempdir().unwrap();
        let (mut cold_metadata, cold_path) = create(cold_tempdir.path(), &top(16));
        run_build(&mut cold_metadata, None);
        let cold = collect_sv_outputs(&cold_path);

        assert!(
            cold.values().any(|x| x.contains("__GenPkg__16")),
            "the cold build must emit the new instance for this to test anything"
        );
        assert_eq!(warm, cold);
    }

    const SV_USER_A: &str = r#"
    module SvUserA {
        inst u_if: $sv::foo_if;
    }
    "#;

    const SV_USER_B: &str = r#"
    module SvUserB {
        inst u_if: $sv::foo_if;
    }
    "#;

    // A restored fragment must define the `$sv::` members it uses: only one
    // file registers each, and that file may be gone by the next build.
    #[test]
    fn incremental_restore_defines_sv_members_of_removed_files() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();

        // The source scan order decides which file registers the member, so
        // drop each in turn: one of the two rounds drops that file.
        for (round, removed) in ["a.veryl", "b.veryl"].iter().enumerate() {
            let tempdir = tempfile::tempdir().unwrap();
            let (mut metadata, project_path) = write_incremental_project(
                tempdir.path(),
                &format!("inc_sv{round}"),
                &[("a.veryl", SV_USER_A), ("b.veryl", SV_USER_B)],
            );

            run_build(&mut metadata, None);
            fs::remove_file(project_path.join("src").join(removed)).unwrap();

            run_build(&mut metadata, None);
            assert_eq!(
                crate::incremental::last_restored_count(),
                1,
                "the surviving file must be restored for this to test anything"
            );
        }
    }

    const INC_FILE_T: &str = r#"
    #[test(test_modb)]
    module test_modb {
        var d: logic<PackageA::WIDTH>;

        inst u0: ModuleB (
            o_dat: d,
        );
    }
    "#;

    fn run_build_with_ir(metadata: &mut Metadata) -> veryl_analyzer::ir::Ir {
        Analyzer::new(metadata).clear();

        let build = CmdBuild::new(OptBuild {
            files: Vec::new(),
            check: false,
            out_dir: None,
        });
        let mut ir = veryl_analyzer::ir::Ir::default();
        build
            .exec(
                metadata,
                true,
                true,
                Some(&mut ir),
                None,
                &[],
                EmitPolicy::Always,
            )
            .expect("build should succeed");

        Analyzer::new(metadata).clear();
        ir
    }

    fn ir_module_names(ir: &veryl_analyzer::ir::Ir) -> Vec<String> {
        ir.components
            .iter()
            .filter_map(|x| match x {
                veryl_analyzer::ir::Component::Module(m) => Some(m.name.to_string()),
                _ => None,
            })
            .collect()
    }

    #[test]
    fn incremental_test_build_keeps_test_ir() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, project_path) =
            create_incremental_project(tempdir.path(), "incremental_test");
        fs::write(project_path.join("src/t.veryl"), INC_FILE_T).unwrap();

        // Cold build with a caller-supplied IR (the `veryl test` path).
        let ir = run_build_with_ir(&mut metadata);
        assert!(ir_module_names(&ir).iter().any(|x| x == "test_modb"));

        // Warm build: a.veryl/b.veryl are restored, but the test file must
        // be re-analyzed so the simulated top stays in the IR (it
        // elaborates its instance tree from the restored definitions).
        let ir = run_build_with_ir(&mut metadata);
        assert_eq!(crate::incremental::last_restored_count(), 2);
        assert!(ir_module_names(&ir).iter().any(|x| x == "test_modb"));
    }

    const KEPT_TEST: &str = r#"
    #[test(test_kept)]
    module test_kept {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen (clk);

        var cnt: logic<8>;
        always_ff (clk, rst) {
            if_reset {
                cnt = 0;
            } else {
                cnt += PackageA::STEP;
            }
        }
        let twice: logic<8> = cnt * 2;

        initial {
            rst.assert();
            clk.next (10);
            $assert (twice == 8'd20);
            $finish ();
        }
    }
    "#;

    #[test]
    fn unchanged_sources_are_tested_without_analysis() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let package = |step: u32| format!("package PackageA {{ const STEP: u32 = {step}; }}\n");
        let (mut metadata, project_path) = write_incremental_project(
            tempdir.path(),
            "kept_test",
            &[("a.veryl", &package(1)), ("t.veryl", KEPT_TEST)],
        );
        let mut run = || {
            Analyzer::new(&metadata).clear();
            let test = crate::cmd_test::CmdTest::new(crate::OptTest {
                files: Vec::new(),
                test: None,
                sim: None,
                wave: false,
                backend: crate::Backend::Native,
                backend_validate: None,
                sim_threads: None,
                disable_ff_opt: false,
                allow_multi_pass: false,
                ignored: false,
                include_ignored: false,
                define: Vec::new(),
                no_capture: false,
                seed: None,
                runtime_arg: vec![],
                four_state: false,
                format: crate::Format::Pretty,
                format_version: None,
            });
            let pass = test.exec(&mut metadata).expect("test run should succeed");
            // The analysis is what fills the symbol table.
            let tests = veryl_analyzer::symbol_table::get_tests("kept_test");
            Analyzer::new(&metadata).clear();
            (pass, !tests.is_empty())
        };
        assert_eq!(run(), (true, true));
        assert_eq!(
            run(),
            (
                true,
                !cfg!(any(target_arch = "x86_64", target_arch = "aarch64"))
            )
        );
        // The dependency alone changes, and with it the verdict.
        fs::write(project_path.join("src/a.veryl"), package(2)).unwrap();
        assert_eq!(run(), (false, true));
        assert!(!run().0);
        fs::write(project_path.join("src/a.veryl"), package(1)).unwrap();
        assert!(run().0);
    }

    #[test]
    fn design_key_tells_component_interfaces_apart() {
        use veryl_metadata::ComponentManifest;
        let key = |requires: &[&str]| {
            let manifest = ComponentManifest {
                requires: requires.iter().map(|x| x.to_string()).collect(),
                ..Default::default()
            };
            crate::incremental::design_key("a", vec![("c".to_string(), manifest)])
        };
        assert_eq!(key(&["x"]), key(&["x"]));
        assert_ne!(key(&["x"]), key(&[]));
        assert_ne!(key(&[]), crate::incremental::design_key("a", vec![]));
    }

    #[test]
    fn sources_key_tells_designs_apart() {
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, project_path) =
            create_incremental_project(tempdir.path(), "sources_key");
        let mut key = |defines: &[&str], incremental: bool| {
            metadata.build.incremental = incremental;
            let paths = metadata.paths::<PathBuf>(&[], true, true).unwrap();
            let defines: Vec<_> = defines.iter().map(|x| x.to_string()).collect();
            crate::incremental::sources_key(&metadata, &paths, &defines)
        };
        let first = key(&[], true).unwrap();
        assert_eq!(key(&[], true), Some(first.clone()));
        assert_eq!(key(&[], false), None);
        let mut keys = vec![first, key(&["X"], true).unwrap()];
        fs::write(project_path.join("src/t.veryl"), INC_FILE_T).unwrap();
        keys.push(key(&[], true).unwrap());
        fs::write(
            project_path.join("src/t.veryl"),
            format!("{INC_FILE_T}\n// edited\n"),
        )
        .unwrap();
        keys.push(key(&[], true).unwrap());
        for (i, a) in keys.iter().enumerate() {
            assert!(!keys[..i].contains(a), "key {i}");
        }
    }

    #[test]
    fn incremental_test_build_keeps_doc_test_ir() {
        const DOCUMENTED: &str = "/// ```wavedrom,test\n/// {signal: [{name: 'i', wave: '01'}, {name: 'o', wave: '01'}]}\n/// ```\npub module Documented (i: input logic, o: output logic) {\n    assign o = i;\n}\n";

        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, project_path) =
            create_incremental_project(tempdir.path(), "incremental_doc_test");
        fs::write(project_path.join("src/t.veryl"), INC_FILE_T).unwrap();
        fs::write(project_path.join("src/d.veryl"), DOCUMENTED).unwrap();

        for restored in [0, 2] {
            let ir = run_build_with_ir(&mut metadata);
            assert_eq!(crate::incremental::last_restored_count(), restored);
            assert!(ir_module_names(&ir).iter().any(|x| x == "Documented"));
        }
    }

    #[test]
    fn incremental_build_corrupt_cache_falls_back() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, project_path) =
            create_incremental_project(tempdir.path(), "incremental_corrupt");

        run_build(&mut metadata, None);
        let cold_b = fs::read_to_string(project_path.join("target/b.sv")).unwrap();

        // Truncate every fragment blob; restore must fall back cleanly.
        let fragments = project_path.join(".build/cache/fragments");
        for dir in fs::read_dir(&fragments).unwrap().flatten() {
            for file in fs::read_dir(dir.path()).unwrap().flatten() {
                fs::write(file.path(), b"garbage").unwrap();
            }
        }
        run_build(&mut metadata, None);
        assert_eq!(crate::incremental::last_restored_count(), 0);
        assert_eq!(
            fs::read_to_string(project_path.join("target/b.sv")).unwrap(),
            cold_b
        );
    }

    #[test]
    fn incremental_check_restores_on_warm_run() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, _project_path) =
            create_incremental_project(tempdir.path(), "inc_check_warm");

        run_check(&mut metadata).expect("clean check passes");
        assert_eq!(crate::incremental::last_restored_count(), 0);

        // Warm: both clean files restore even though check emits nothing.
        run_check(&mut metadata).expect("clean check passes");
        assert_eq!(crate::incremental::last_restored_count(), 2);
    }

    #[test]
    fn build_and_check_share_cache() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, _project_path) =
            create_incremental_project(tempdir.path(), "build_check_share");

        run_build(&mut metadata, None);
        assert_eq!(crate::incremental::last_restored_count(), 0);

        // Check reuses the build's clean fragments (consider_output is false,
        // so output freshness never blocks the hit).
        run_check(&mut metadata).expect("clean check passes");
        assert!(crate::incremental::last_restored_count() > 0);
    }

    /// Drops the cache and the generated-file records but keeps the outputs,
    /// as `rm -rf .build` does.
    fn forget_build(metadata: &mut Metadata, project_path: &Path) {
        fs::remove_dir_all(project_path.join(".build")).unwrap();
        metadata.build_info.generated_files.clear();
    }

    #[test]
    fn incremental_build_check_restores_on_warm_run() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, project_path) =
            create_incremental_project(tempdir.path(), "inc_build_check_warm");

        run_build(&mut metadata, None);
        forget_build(&mut metadata, &project_path);

        assert!(run_build_check(&mut metadata));
        assert_eq!(crate::incremental::last_restored_count(), 0);

        // The outputs matched, so they count as up to date.
        assert!(run_build_check(&mut metadata));
        assert_eq!(crate::incremental::last_restored_count(), 2);
    }

    #[test]
    fn incremental_build_check_compares_rewritten_output() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, project_path) =
            create_incremental_project(tempdir.path(), "inc_build_check_rewritten");

        run_build(&mut metadata, None);
        assert!(run_build_check(&mut metadata));
        assert_eq!(crate::incremental::last_restored_count(), 2);

        let output = project_path.join("target/b.sv");
        let mut content = fs::read_to_string(&output).unwrap();
        content.push_str("// edited\n");
        fs::write(&output, content).unwrap();
        // As restored from a backup with its old mtime kept.
        set_modified(&output, SystemTime::now() - Duration::from_secs(3600));

        assert!(!run_build_check(&mut metadata));
    }

    fn set_modified(path: &Path, time: SystemTime) {
        fs::File::options()
            .write(true)
            .open(path)
            .unwrap()
            .set_modified(time)
            .unwrap();
    }

    // The output's mtime comes from the filesystem clock, which may run ahead
    // of ours; it must not make a later source change look already checked.
    #[test]
    fn incremental_build_check_with_output_mtime_ahead() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, project_path) =
            create_incremental_project(tempdir.path(), "inc_build_check_ahead");

        run_build(&mut metadata, None);
        let now = SystemTime::now();
        set_modified(
            &project_path.join("target/b.sv"),
            now + Duration::from_secs(60),
        );
        assert!(run_build_check(&mut metadata));

        let source = project_path.join("src/b.veryl");
        fs::write(&source, INC_FILE_B2).unwrap();
        set_modified(&source, now + Duration::from_secs(2));

        assert!(!run_build_check(&mut metadata));
        assert!(!run_build_check(&mut metadata));
    }

    // build --check writes no sourcemap, so a following build must not take
    // the outputs it recorded as complete.
    #[test]
    fn incremental_build_after_build_check_writes_sourcemaps() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (_, project_path) = create_incremental_project(tempdir.path(), "inc_build_check_map");
        let toml_path = project_path.join("Veryl.toml");
        let toml = fs::read_to_string(&toml_path).unwrap().replace(
            r#"sourcemap_target = {type = "none"}"#,
            r#"sourcemap_target = {type = "directory", path = "map"}"#,
        );
        fs::write(&toml_path, toml).unwrap();
        let mut metadata = Metadata::load(&toml_path).unwrap();

        run_build(&mut metadata, None);
        forget_build(&mut metadata, &project_path);
        fs::remove_dir_all(project_path.join("map")).unwrap();

        assert!(run_build_check(&mut metadata));
        run_build(&mut metadata, None);

        let paths = metadata.paths::<PathBuf>(&[], false, false).unwrap();
        for path in &paths {
            assert!(path.map.exists(), "{}", path.map.display());
        }
    }

    #[test]
    fn incremental_check_restores_warning_file_and_re_reports() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, _project_path) = write_incremental_project(
            tempdir.path(),
            "inc_check_warn",
            &[
                ("clean.veryl", CLEAN_MODULE),
                ("warn.veryl", WARNING_MODULE),
            ],
        );

        // Cold check fails on the warning; both files are cached.
        assert!(run_check(&mut metadata).is_err());

        // Warm: both files restore, yet check still fails — the warning is
        // re-reported (post-pass2 re-derives it; the cached copy is deduped).
        assert!(run_check(&mut metadata).is_err());
        assert_eq!(crate::incremental::last_restored_count(), 2);
    }

    /// One analyze pass through the same pipeline `veryl check` uses, persisting
    /// the cache for the next call. Returns (diagnostic count, restored count).
    fn analyze_diagnostic_count(metadata: &mut Metadata) -> (usize, usize) {
        Analyzer::new(metadata).clear();
        let paths = metadata
            .paths(&Vec::<PathBuf>::new(), true, true)
            .expect("paths");
        let options = AnalyzeOptions {
            defines: &[],
            output_intent: OutputIntent::Never,
            incremental: true,
            fail_fast: true,
            export: pipeline::ExportStep::None,
        };
        let AnalyzeOutput {
            incremental,
            check_error,
            ..
        } = pipeline::analyze(metadata, &paths, options, None, None).expect("analyze");
        let restored = incremental.as_ref().map_or(0, |x| x.restored);
        let count = check_error.related.len();
        if let Some(mut inc) = incremental {
            inc.save(&pipeline::collect_diagnosed(&check_error));
        }
        Analyzer::new(metadata).clear();
        (count, restored)
    }

    #[test]
    fn incremental_warm_run_reports_each_warning_once() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, _project_path) = write_incremental_project(
            tempdir.path(),
            "inc_warn_once",
            &[
                ("clean.veryl", CLEAN_MODULE),
                ("warn.veryl", WARNING_MODULE),
            ],
        );

        // Cold: the single `unused_var` warning is produced once.
        let (cold, cold_restored) = analyze_diagnostic_count(&mut metadata);
        assert_eq!(cold_restored, 0);
        assert_eq!(cold, 1);

        // Warm: both files restore. post-pass2 re-derives the warning from the
        // restored symbol table while the cache also replays it; the dedup must
        // collapse them so the warning is reported exactly once, not twice.
        let (warm, warm_restored) = analyze_diagnostic_count(&mut metadata);
        assert_eq!(warm_restored, 2);
        assert_eq!(warm, cold);
    }

    #[test]
    fn incremental_build_restores_warning_file() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, _project_path) = write_incremental_project(
            tempdir.path(),
            "inc_build_warn",
            &[
                ("clean.veryl", CLEAN_MODULE),
                ("warn.veryl", WARNING_MODULE),
            ],
        );

        // Cold build caches both files (warnings don't fail a build).
        run_build(&mut metadata, None);
        assert_eq!(crate::incremental::last_restored_count(), 0);

        // Warm build restores both, including the warning file.
        run_build(&mut metadata, None);
        assert_eq!(crate::incremental::last_restored_count(), 2);
    }

    #[test]
    fn incremental_check_error_file_not_cached() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, project_path) = write_incremental_project(
            tempdir.path(),
            "inc_check_err",
            &[("clean.veryl", CLEAN_MODULE), ("bad.veryl", ERROR_MODULE)],
        );

        // A fatal error aborts before save; must error without panicking.
        assert!(run_check(&mut metadata).is_err());

        // Fixing it passes: no stale error state lingers from the aborted run.
        fs::write(project_path.join("src/bad.veryl"), FIXED_MODULE).unwrap();
        run_check(&mut metadata).expect("check passes after the fix");
    }

    const TF_DUT: &str = r#"
    module Dut (
        o: output logic,
    ) {
        assign o = 0;
    }
    "#;

    const TF_TEST_A: &str = r#"
    #[test(test_a)]
    module test_a {
        initial {
            $display("a");
        }
    }
    "#;

    const TF_TEST_B: &str = r#"
    #[test(test_b)]
    module test_b {
        initial {
            $display("b");
        }
    }
    "#;

    // Regression for #2812: `veryl test --test <filter>` on a clean tree marks
    // non-matching testbench files skip (never emitted), but the filelist
    // generator used to canonicalize their dst .sv -> ENOENT.
    #[test]
    fn test_filter_on_clean_tree_excludes_unemitted_tests_from_filelist() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, project_path) =
            create_project(tempdir.path(), "test_filter", FilelistType::Absolute);
        let src = project_path.join("src");
        fs::write(src.join("dut.veryl"), TF_DUT).unwrap();
        fs::write(src.join("test_a.veryl"), TF_TEST_A).unwrap();
        fs::write(src.join("test_b.veryl"), TF_TEST_B).unwrap();

        // Emit into a fresh out_dir so no prior `.sv` exists (clean tree).
        let out_dir = tempdir.path().join("clean-out");

        Analyzer::new(&metadata).clear();
        let build = CmdBuild::new(OptBuild {
            files: Vec::new(),
            check: false,
            out_dir: Some(out_dir.clone()),
        });
        let mut ir = veryl_analyzer::ir::Ir::default();
        build
            .exec(
                &mut metadata,
                true,
                true,
                Some(&mut ir),
                Some("test_a"),
                &[],
                EmitPolicy::Always,
            )
            .expect("filtered test build on a clean tree should succeed");
        Analyzer::new(&metadata).clear();

        let out_dir = out_dir.canonicalize().unwrap();
        let filelist = fs::read_to_string(out_dir.join("test_filter.f")).unwrap();
        assert!(
            filelist.contains("test_a.sv"),
            "matching testbench must be listed: {filelist}"
        );
        assert!(
            filelist.contains("dut.sv"),
            "DUT must be listed: {filelist}"
        );
        assert!(
            !filelist.contains("test_b.sv"),
            "filtered-out testbench (never emitted) must not be listed: {filelist}"
        );
    }

    // Instantiates the src module, so a successful analysis also proves that
    // examples/ shares the project namespace with src/.
    const EXAMPLE_MODULE: &str = r#"
    module ExampleTop (
        o_dat: output logic,
    ) {
        inst u: Foo;
        assign o_dat = 0;
    }
    "#;

    const EXAMPLE_BROKEN: &str = r#"
    module ExampleBroken {
        inst u: NoSuchModule;
    }
    "#;

    const EXAMPLE_TEST: &str = r#"
    #[test(test_example)]
    module test_example {
        var o: logic;
        inst u: ExampleDut (o);
        initial {
            $assert(o == 0, "o must be 0");
            $finish();
        }
    }
    "#;

    // Needs an external simulator, so a project holding one must emit.
    const INLINE_TEST: &str = r#"
    #[test(test_inline)]
    embed (inline) sv{{{
    module test_inline;
        initial begin
            $finish();
        end
    endmodule
    }}}
    "#;

    const EXAMPLE_DUT: &str = r#"
    module ExampleDut (
        o: output logic,
    ) {
        assign o = 0;
    }
    "#;

    #[test]
    fn examples_are_analyzed_but_excluded_from_emit_and_filelist() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, project_path) =
            create_project(tempdir.path(), "with_examples", FilelistType::Absolute);
        let examples = project_path.join("examples");
        fs::create_dir_all(&examples).unwrap();
        fs::write(examples.join("example_top.veryl"), EXAMPLE_MODULE).unwrap();

        run_build(&mut metadata, None);

        assert!(project_path.join("target/foo.sv").exists());
        assert!(!project_path.join("target/example_top.sv").exists());
        assert!(!examples.join("example_top.sv").exists());

        let filelist = fs::read_to_string(project_path.join("with_examples.f")).unwrap();
        assert!(filelist.contains("foo.sv"), "{filelist}");
        assert!(!filelist.contains("example_top.sv"), "{filelist}");
    }

    #[test]
    fn examples_work_with_default_sources() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let project_path = tempdir.path().join("default_sources");
        fs::create_dir_all(project_path.join("src")).unwrap();
        fs::write(
            project_path.join("Veryl.toml"),
            r#"[project]
name = "default_sources"
version = "0.1.0"

[build]
target = {type = "directory", path = "target"}
filelist_type = "absolute"
sourcemap_target = {type = "none"}
exclude_std = true
"#,
        )
        .unwrap();
        fs::write(project_path.join("src/foo.veryl"), "module Foo {}\n").unwrap();
        let examples = project_path.join("examples");
        fs::create_dir_all(&examples).unwrap();
        fs::write(examples.join("example_top.veryl"), EXAMPLE_MODULE).unwrap();

        let mut metadata = Metadata::load(project_path.join("Veryl.toml")).unwrap();
        run_build(&mut metadata, None);

        assert!(project_path.join("target/src/foo.sv").exists());
        assert!(!project_path.join("target/example_top.sv").exists());
        assert!(!examples.join("example_top.sv").exists());

        let filelist = fs::read_to_string(project_path.join("default_sources.f")).unwrap();
        assert!(filelist.contains("foo.sv"), "{filelist}");
        assert!(!filelist.contains("example_top.sv"), "{filelist}");
    }

    #[test]
    fn examples_error_fails_root_check() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, project_path) =
            create_project(tempdir.path(), "broken_examples", FilelistType::Absolute);
        let examples = project_path.join("examples");
        fs::create_dir_all(&examples).unwrap();
        fs::write(examples.join("broken.veryl"), EXAMPLE_BROKEN).unwrap();

        assert!(
            run_check(&mut metadata).is_err(),
            "examples of the root project must be analyzed"
        );
    }

    #[test]
    fn examples_test_module_runs_with_veryl_test() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, project_path) =
            create_project(tempdir.path(), "example_test", FilelistType::Absolute);
        fs::write(project_path.join("src/dut.veryl"), EXAMPLE_DUT).unwrap();
        let examples = project_path.join("examples");
        fs::create_dir_all(&examples).unwrap();
        fs::write(examples.join("tb.veryl"), EXAMPLE_TEST).unwrap();

        Analyzer::new(&metadata).clear();
        let test = crate::cmd_test::CmdTest::new(crate::OptTest {
            files: Vec::new(),
            test: None,
            sim: None,
            wave: false,
            backend: crate::Backend::Interpret,
            backend_validate: None,
            sim_threads: None,
            disable_ff_opt: false,
            allow_multi_pass: false,
            ignored: false,
            include_ignored: false,
            define: Vec::new(),
            no_capture: false,
            seed: None,
            runtime_arg: vec![],
            four_state: false,
            format: crate::Format::Pretty,
            format_version: None,
        });
        let all_pass = test.exec(&mut metadata).expect("test run should succeed");
        Analyzer::new(&metadata).clear();

        assert!(all_pass, "the example testbench must be collected and pass");
        // Every test here is native, so the run emits nothing.
        assert!(!project_path.join("target/dut.sv").exists());
        assert!(!project_path.join("example_test.f").exists());

        // `include_tests` on, as `veryl test` has it: the only combination
        // where `gen_filelist` sees a `SymbolKind::Test` under examples/.
        Analyzer::new(&metadata).clear();
        CmdBuild::new(OptBuild {
            files: Vec::new(),
            check: false,
            out_dir: None,
        })
        .exec(
            &mut metadata,
            true,
            true,
            None,
            None,
            &[],
            EmitPolicy::Always,
        )
        .expect("build should succeed");
        Analyzer::new(&metadata).clear();

        assert!(project_path.join("target/dut.sv").exists());
        assert!(!project_path.join("target/tb.sv").exists());
        let filelist = fs::read_to_string(project_path.join("example_test.f")).unwrap();
        assert!(filelist.contains("dut.sv"), "{filelist}");
        assert!(!filelist.contains("tb.sv"), "{filelist}");
    }

    const DEFINE_TEST: &str = r#"
    #[test(test_define)]
    module test_define {
        const W: u32 = $define::WIDTH;
        initial {
            $assert(W == 16, "W must be 16");
            $finish();
        }
    }
    "#;

    #[test]
    fn cli_define_overrides_toml_define_value() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, _project_path) = write_incremental_project(
            tempdir.path(),
            "define_override",
            &[("tb.veryl", DEFINE_TEST)],
        );
        metadata.test.defines = vec!["WIDTH=8".into()];

        assert!(!run_native_test_with_defines(&mut metadata, Vec::new()));
        assert!(run_native_test_with_defines(
            &mut metadata,
            vec!["WIDTH=16".into()]
        ));
        assert_eq!(metadata.test.defines, ["WIDTH=16"]);
    }

    /// Emitting nothing records no generated files, and `output_is_stale` reads a
    /// missing record as stale — so without care every file misses on every
    /// run, in exactly the workflow the emit skip is meant to speed up.
    #[test]
    fn incremental_survives_a_native_only_test_run() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, _project_path) = write_incremental_project(
            tempdir.path(),
            "inc_native_test",
            &[("dut.veryl", EXAMPLE_DUT), ("tb.veryl", EXAMPLE_TEST)],
        );

        // Cold `veryl test`: populates the cache, restores nothing.
        run_native_test(&mut metadata);
        assert_eq!(crate::incremental::last_restored_count(), 0);

        // Warm `veryl test`, nothing edited. tb.veryl holds the selected test
        // so it must miss for its IR; dut.veryl has no reason to.
        run_native_test(&mut metadata);
        assert_eq!(crate::incremental::last_restored_count(), 1);
    }

    /// The store describes the last analysis, so adding a test that needs an
    /// external simulator makes the guess wrong; without the restart the files
    /// it restored would never be emitted.
    #[test]
    fn incremental_recovers_when_a_non_native_test_appears() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        // `extra.veryl` is the one that matters: untouched, so the wrong guess
        // restores it and it never reaches the emitter. `dut.veryl` is edited
        // and `tb.veryl` holds a selected test, so both miss either way.
        let (mut metadata, project_path) = write_incremental_project(
            tempdir.path(),
            "inc_kind_change",
            &[
                ("dut.veryl", EXAMPLE_DUT),
                ("tb.veryl", EXAMPLE_TEST),
                ("extra.veryl", CLEAN_MODULE),
            ],
        );

        // Warm the store while every test is native, so the next run guesses
        // "no emit" from it.
        run_native_test(&mut metadata);
        run_native_test(&mut metadata);
        assert_eq!(crate::incremental::last_restored_count(), 2);
        assert!(!project_path.join("target/extra.sv").exists());

        // dut.veryl now also declares an inline test, which needs the emitted
        // SystemVerilog. It is the file being re-analyzed, so only the restart
        // can catch it.
        fs::write(
            project_path.join("src/dut.veryl"),
            format!("{EXAMPLE_DUT}\n{INLINE_TEST}"),
        )
        .unwrap();

        // The external simulator is not run here; reaching emit is the point.
        let _ = run_native_test_allow_failure(&mut metadata);
        assert!(
            project_path.join("target/extra.sv").exists(),
            "a file restored under the wrong guess must still be emitted"
        );
        assert!(project_path.join("inc_kind_change.f").exists());
    }

    #[test]
    fn dependency_examples_are_not_analyzed() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();

        // A dependency whose examples/ would fail analysis (unresolvable
        // reference) if it were collected.
        let dep_path = tempdir.path().join("dep");
        fs::create_dir_all(dep_path.join("src")).unwrap();
        fs::create_dir_all(dep_path.join("examples")).unwrap();
        fs::write(
            dep_path.join("Veryl.toml"),
            r#"[project]
name = "dep"
version = "0.1.0"

[build]
sources = ["src"]
target = {type = "directory", path = "target"}
exclude_std = true
"#,
        )
        .unwrap();
        fs::write(dep_path.join("src/sub.veryl"), "module Sub {}\n").unwrap();
        fs::write(dep_path.join("examples/broken.veryl"), EXAMPLE_BROKEN).unwrap();

        let main_path = tempdir.path().join("main");
        fs::create_dir_all(main_path.join("src")).unwrap();
        fs::write(
            main_path.join("Veryl.toml"),
            r#"[project]
name = "main"
version = "0.1.0"

[build]
sources = ["src"]
target = {type = "directory", path = "target"}
exclude_std = true

[dependencies]
dep = {path = "../dep"}
"#,
        )
        .unwrap();
        fs::write(main_path.join("src/top.veryl"), "module Top {}\n").unwrap();

        let mut main_metadata = Metadata::load(main_path.join("Veryl.toml")).unwrap();
        run_check(&mut main_metadata)
            .expect("broken examples of a dependency must not be analyzed");

        // The same project checked as root does analyze its examples.
        let mut dep_metadata = Metadata::load(dep_path.join("Veryl.toml")).unwrap();
        assert!(run_check(&mut dep_metadata).is_err());
    }

    fn write_sv_files(root: &Path, files: &[&str]) {
        for file in files {
            let path = root.join(file);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(&path, format!("// {file}\n")).unwrap();
        }
    }

    fn create_sv_project(
        root: &Path,
        name: &str,
        build: &str,
        extra: &str,
        sv_files: &[&str],
        sv_dirs: &[&str],
    ) -> (Metadata, PathBuf) {
        let project_path = root.join(name);
        let src_path = project_path.join("src");
        fs::create_dir_all(&src_path).unwrap();

        fs::write(
            project_path.join("Veryl.toml"),
            format!(
                r#"[project]
name = "{name}"
version = "0.1.0"

[build]
sources = ["src"]
sourcemap_target = {{type = "none"}}
exclude_std = true
{build}

{extra}
"#
            ),
        )
        .unwrap();
        fs::write(src_path.join("foo.veryl"), "module Foo {}\n").unwrap();
        write_sv_files(&project_path, sv_files);
        for dir in sv_dirs {
            fs::create_dir_all(project_path.join(dir)).unwrap();
        }

        let metadata = Metadata::load(project_path.join("Veryl.toml")).unwrap();
        let project_path = project_path.canonicalize().unwrap();
        (metadata, project_path)
    }

    fn read_filelist(metadata: &Metadata) -> Vec<String> {
        fs::read_to_string(metadata.filelist_path())
            .unwrap()
            .lines()
            .map(|x| x.to_string())
            .collect()
    }

    fn path_str(path: &Path) -> String {
        path.to_string_lossy().to_string()
    }

    fn toml_path_str(path: &Path) -> String {
        path.to_string_lossy().replace('\\', "/")
    }

    const SV_TARGET_DIRECTORY: &str = r#"target = {type = "directory", path = "target"}"#;

    const SV_FILESETS: &str = r#"
[[sv.filesets]]
root         = "ip"
files        = ["rtl/a.sv", "rtl/b.sv"]
include_dirs = ["include"]
"#;

    const SV_FILES: &[&str] = &["ip/rtl/a.sv", "ip/rtl/b.sv"];
    const SV_DIRS: &[&str] = &["ip/include"];

    #[test]
    fn sv_filesets_absolute_filelist() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, prj) = create_sv_project(
            tempdir.path(),
            "sv_absolute",
            &format!("{SV_TARGET_DIRECTORY}\nfilelist_type = \"absolute\""),
            SV_FILESETS,
            SV_FILES,
            SV_DIRS,
        );

        run_build(&mut metadata, None);

        assert_eq!(
            read_filelist(&metadata),
            vec![
                format!("+incdir+{}", path_str(&prj.join("ip/include"))),
                path_str(&prj.join("ip/rtl/a.sv")),
                path_str(&prj.join("ip/rtl/b.sv")),
                path_str(&prj.join("target/foo.sv")),
            ]
        );
    }

    #[test]
    fn sv_filesets_relative_filelist() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, _) = create_sv_project(
            tempdir.path(),
            "sv_relative",
            &format!("{SV_TARGET_DIRECTORY}\nfilelist_type = \"relative\""),
            SV_FILESETS,
            SV_FILES,
            SV_DIRS,
        );

        run_build(&mut metadata, None);

        assert_eq!(
            read_filelist(&metadata),
            vec![
                format!("+incdir+{}", path_str(&Path::new("ip").join("include"))),
                path_str(&Path::new("ip").join("rtl").join("a.sv")),
                path_str(&Path::new("ip").join("rtl").join("b.sv")),
                path_str(&Path::new("target").join("foo.sv")),
            ]
        );
    }

    #[test]
    fn sv_filesets_relative_filelist_keeps_absolute_path() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let vendor = tempdir.path().join("vendor");
        write_sv_files(&vendor, &["rtl/vendor.sv"]);
        fs::create_dir_all(vendor.join("include")).unwrap();
        let vendor = vendor.canonicalize().unwrap();

        let filesets = format!(
            r#"
[[sv.filesets]]
files        = ["{}", "ip/rtl/a.sv"]
include_dirs = ["{}"]
"#,
            toml_path_str(&vendor.join("rtl/vendor.sv")),
            toml_path_str(&vendor.join("include"))
        );
        let (mut metadata, _) = create_sv_project(
            tempdir.path(),
            "sv_relative_abs",
            &format!("{SV_TARGET_DIRECTORY}\nfilelist_type = \"relative\""),
            &filesets,
            SV_FILES,
            &[],
        );

        run_build(&mut metadata, None);

        assert_eq!(
            read_filelist(&metadata),
            vec![
                format!("+incdir+{}", path_str(&vendor.join("include"))),
                path_str(&vendor.join("rtl").join("vendor.sv")),
                path_str(&Path::new("ip").join("rtl").join("a.sv")),
                path_str(&Path::new("target").join("foo.sv")),
            ]
        );
    }

    #[test]
    fn sv_filesets_relative_filelist_with_out_dir() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, _) = create_sv_project(
            tempdir.path(),
            "sv_relative_out",
            &format!("{SV_TARGET_DIRECTORY}\nfilelist_type = \"relative\""),
            SV_FILESETS,
            SV_FILES,
            SV_DIRS,
        );
        let out_dir = tempdir.path().join("out");

        run_build(&mut metadata, Some(out_dir));

        let base = Path::new("..").join("sv_relative_out").join("ip");
        assert_eq!(
            read_filelist(&metadata),
            vec![
                format!("+incdir+{}", path_str(&base.join("include"))),
                path_str(&base.join("rtl").join("a.sv")),
                path_str(&base.join("rtl").join("b.sv")),
                path_str(&Path::new("target").join("foo.sv")),
            ]
        );
    }

    #[test]
    fn sv_filesets_flgen_filelist() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, _) = create_sv_project(
            tempdir.path(),
            "sv_flgen",
            &format!("{SV_TARGET_DIRECTORY}\nfilelist_type = \"flgen\""),
            SV_FILESETS,
            SV_FILES,
            SV_DIRS,
        );

        run_build(&mut metadata, None);

        assert_eq!(
            read_filelist(&metadata),
            vec![
                format!(
                    "include_directory '{}'",
                    path_str(&Path::new("ip").join("include"))
                ),
                format!(
                    "source_file '{}'",
                    path_str(&Path::new("ip").join("rtl").join("a.sv"))
                ),
                format!(
                    "source_file '{}'",
                    path_str(&Path::new("ip").join("rtl").join("b.sv"))
                ),
                format!(
                    "source_file '{}'",
                    path_str(&Path::new("target").join("foo.sv"))
                ),
            ]
        );
    }

    #[test]
    fn sv_filesets_bundle_target() {
        let _lock = BUILD_TEST_LOCK.lock().unwrap();
        let tempdir = tempfile::tempdir().unwrap();
        let (mut metadata, prj) = create_sv_project(
            tempdir.path(),
            "sv_bundle",
            "target = {type = \"bundle\", path = \"bundled.sv\"}\nfilelist_type = \"absolute\"",
            SV_FILESETS,
            SV_FILES,
            SV_DIRS,
        );

        run_build(&mut metadata, None);

        assert_eq!(
            read_filelist(&metadata),
            vec![
                format!("+incdir+{}", path_str(&prj.join("ip/include"))),
                path_str(&prj.join("ip/rtl/a.sv")),
                path_str(&prj.join("ip/rtl/b.sv")),
                path_str(&prj.join("bundled.sv")),
            ]
        );

        // SV files are not concatenated into the bundle
        let bundle = fs::read_to_string(prj.join("bundled.sv")).unwrap();
        assert!(!bundle.contains("ip/rtl/a.sv"));
        assert!(!bundle.contains("ip/rtl/b.sv"));
    }
}
