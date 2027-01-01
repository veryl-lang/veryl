//! Analysis pipeline (parse → pass1 → post_pass1 → pass2 → post_pass2) shared by
//! every command that analyzes Veryl: build/check/test/publish/doc/dump/synth.
//!
//! With `fail_fast` a stage that ends with an error short-circuits to `Err`
//! before the next one starts. Each stage still covers every file, so the
//! errors of all files are reported together, while a later stage never runs
//! on a tree it would only report knock-on errors for. Otherwise an `Ok` still
//! carries any warnings in `check_error` for the caller's failure policy. A
//! syntax error stops the analysis after parsing either way.
//!
//! The fragment cache is keyed on a binary fingerprint plus the build config,
//! so a toolchain or config change discards it wholesale.

use crate::StopWatch;
use crate::context::Context;
use crate::incremental::{Incremental, OutputIntent};
use log::{debug, info};
use miette::{
    self, Diagnostic, IntoDiagnostic, LabeledSpan, Result, Severity, SourceCode, WrapErr,
};
use std::collections::{HashMap, HashSet};
use std::fmt;
use std::fs;
use std::path::PathBuf;
use std::sync::Arc;
use thiserror::Error;
use veryl_analyzer::conv::unit_cache;
use veryl_analyzer::post_pass1_scope::PostPass1Scope;
use veryl_analyzer::symbol::TestType;
use veryl_analyzer::symbol_table;
use veryl_analyzer::{Analyzer, AnalyzerError, CachedDiagnostic, SuggestedFix};
use veryl_metadata::{Metadata, split_define};
use veryl_parser::resource_table::PathId;
use veryl_parser::{Parser, ParserError, resource_table};
use veryl_path::PathSet;

/// A diagnostic in [`CheckError`]: freshly produced this build (`Analyzer`
/// or `Parser`), or restored from the cache (`Cached`) and re-reported on a
/// warm run.
#[derive(Debug)]
pub enum Diag {
    Analyzer(AnalyzerError),
    Parser(Box<ParserError>),
    Cached(CachedDiagnostic),
}

/// Identity of a diagnostic for cross-source dedup: same owning file, code,
/// message, and label spans mean the same warning, whether freshly produced or
/// restored from the cache.
type DiagKey = (Option<PathBuf>, Option<String>, String, Vec<(usize, usize)>);

impl Diag {
    pub fn is_error(&self) -> bool {
        match self {
            Diag::Analyzer(x) => x.is_error(),
            Diag::Parser(_) => true,
            Diag::Cached(x) => x.is_error(),
        }
    }

    /// The source file owning this diagnostic, for cache attribution.
    pub fn path(&self) -> Option<PathBuf> {
        match self {
            Diag::Analyzer(x) => x
                .token_source()
                .get_path()
                .and_then(resource_table::get_path_value),
            Diag::Parser(_) => None,
            Diag::Cached(x) => x.token_path().map(PathBuf::from),
        }
    }

    pub fn suggested_fix(&self) -> Option<SuggestedFix> {
        match self {
            Diag::Analyzer(x) => x.suggested_fix(),
            Diag::Parser(_) | Diag::Cached(_) => None,
        }
    }

    fn dedup_key(&self) -> DiagKey {
        let labels = self
            .labels()
            .map(|labels| labels.map(|x| (x.offset(), x.len())).collect())
            .unwrap_or_default();
        (
            self.path(),
            self.code().map(|x| x.to_string()),
            self.to_string(),
            labels,
        )
    }

    fn as_diagnostic(&self) -> &dyn Diagnostic {
        match self {
            Diag::Analyzer(x) => x,
            Diag::Parser(x) => x.as_ref(),
            Diag::Cached(x) => x,
        }
    }
}

impl fmt::Display for Diag {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Diag::Analyzer(x) => write!(f, "{x}"),
            Diag::Parser(x) => write!(f, "{x}"),
            Diag::Cached(x) => write!(f, "{x}"),
        }
    }
}

impl std::error::Error for Diag {}

impl Diagnostic for Diag {
    fn code(&self) -> Option<Box<dyn fmt::Display + '_>> {
        self.as_diagnostic().code()
    }
    fn severity(&self) -> Option<Severity> {
        self.as_diagnostic().severity()
    }
    fn help(&self) -> Option<Box<dyn fmt::Display + '_>> {
        self.as_diagnostic().help()
    }
    fn url(&self) -> Option<Box<dyn fmt::Display + '_>> {
        self.as_diagnostic().url()
    }
    fn source_code(&self) -> Option<&dyn SourceCode> {
        self.as_diagnostic().source_code()
    }
    fn labels(&self) -> Option<Box<dyn Iterator<Item = LabeledSpan> + '_>> {
        self.as_diagnostic().labels()
    }
    fn related<'a>(&'a self) -> Option<Box<dyn Iterator<Item = &'a dyn Diagnostic> + 'a>> {
        self.as_diagnostic().related()
    }
    fn diagnostic_source(&self) -> Option<&dyn Diagnostic> {
        self.as_diagnostic().diagnostic_source()
    }
}

#[derive(Error, Diagnostic, Debug)]
#[error("veryl check failed")]
pub struct CheckError {
    #[related]
    pub related: Vec<Diag>,
    error_count: u32,
    error_count_limit: u32,
    dropped_errors: bool,
}

impl CheckError {
    pub fn new(error_count_limit: u32) -> Self {
        Self {
            related: Vec::new(),
            error_count: 0,
            error_count_limit,
            dropped_errors: false,
        }
    }

    pub fn append(mut self, x: &mut Vec<AnalyzerError>) -> Self {
        for x in x.drain(0..) {
            if !x.is_error() || self.error_count_limit == 0 {
                self.related.push(Diag::Analyzer(x));
            } else if self.error_count < self.error_count_limit {
                self.related.push(Diag::Analyzer(x));
                self.error_count += 1;
            } else {
                self.dropped_errors = true;
            }
        }
        self
    }

    fn push_parser_error(&mut self, x: ParserError) {
        if self.error_count_limit == 0 {
            self.related.push(Diag::Parser(Box::new(x)));
        } else if self.error_count < self.error_count_limit {
            self.related.push(Diag::Parser(Box::new(x)));
            self.error_count += 1;
        } else {
            self.dropped_errors = true;
        }
    }

    pub fn has_error(&self) -> bool {
        self.related.iter().any(Diag::is_error)
    }

    /// Whether errors past the error-count limit were left out of `related`.
    pub fn dropped_errors(&self) -> bool {
        self.dropped_errors
    }

    /// Appends diagnostics restored from the incremental cache. These are
    /// always warnings (files with errors are never cached), so they bypass
    /// the error-count limit.
    pub fn append_cached(&mut self, diagnostics: Vec<CachedDiagnostic>) {
        self.related
            .extend(diagnostics.into_iter().map(Diag::Cached));
    }

    /// Drops a cached diagnostic when a freshly produced one already covers it.
    /// A restored file replays its cached warnings, but a global post-pass
    /// (e.g. the unused-variable check) re-derives some of them fresh from the
    /// restored symbol table; without this, those would be reported twice.
    fn drop_cached_duplicates(&mut self) {
        let fresh: HashSet<DiagKey> = self
            .related
            .iter()
            .filter(|x| matches!(x, Diag::Analyzer(_)))
            .map(Diag::dedup_key)
            .collect();
        self.related
            .retain(|x| !matches!(x, Diag::Cached(_)) || !fresh.contains(&x.dedup_key()));
    }

    pub fn check_err(self) -> Result<Self> {
        if self.has_error() {
            Err(self.into())
        } else {
            Ok(self)
        }
    }

    pub fn check_all(self) -> Result<Self> {
        if self.related.is_empty() {
            Ok(self)
        } else {
            Err(self.into())
        }
    }

    /// `false` keeps analyzing a broken tree best-effort.
    fn check_err_if(self, fail_fast: bool) -> Result<Self> {
        if fail_fast {
            self.check_err()
        } else {
            Ok(self)
        }
    }
}

pub struct AnalyzeOutput {
    pub contexts: Vec<Context>,
    pub incremental: Option<Incremental>,
    pub check_error: CheckError,
    /// Files skipped from emit by the `--test` filter; the filelist omits them.
    pub filelist_excluded: HashSet<PathBuf>,
    /// Whether every `veryl.types.json` is up to date
    /// ([`ExportStep::Write`] with `check`).
    pub export_up_to_date: bool,
    /// The `veryl.types.json` files written.
    pub export_written: Vec<PathBuf>,
}

/// What [`analyze`] does with the description of the packages and
/// interfaces marked `#[export]`, between the analysis of those and
/// that of the rest, which refers to the components that may import it.
#[derive(Clone, Copy)]
pub enum ExportStep<'a> {
    /// Nothing: the components are taken as they are.
    None,
    /// Writes it into the `[[exports]]` packages (with `check`, compares it
    /// instead), then calls `build`, which builds the components.
    Write {
        check: bool,
        quiet: bool,
        build: Option<&'a dyn Fn(&Metadata)>,
    },
}

pub struct AnalyzeOptions<'a> {
    pub defines: &'a [String],
    pub output_intent: OutputIntent,
    /// `false` for doc/dump/synth: they need every file's full pass2 IR/tables,
    /// which a restore (pass2 skipped) would leave incomplete.
    pub incremental: bool,
    /// `false` only for `dump`, which analyzes a broken tree best-effort.
    pub fail_fast: bool,
    pub export: ExportStep<'a>,
}

/// Requires a populated symbol table, i.e. call after pass1.
pub fn tests_are_all_native(project_name: &str) -> bool {
    let tests = symbol_table::get_tests(project_name);
    !tests.is_empty()
        && tests
            .iter()
            .all(|(_, property)| matches!(property.r#type, TestType::Native))
}

/// Whether any package or interface is marked `#[export]`; call
/// after pass1.
fn has_exported_items() -> bool {
    !symbol_table::get_filtered(veryl_analyzer::post_pass1_scope::is_exported_item).is_empty()
}

/// Split out so [`analyze`] can redo it after a wrong `SkipIfNativeOnly`
/// guess, while `ir` is still untouched.
struct Pass1Phase {
    contexts: Vec<Context>,
    incremental: Option<Incremental>,
    check_error: CheckError,
    export_up_to_date: bool,
    export_written: Vec<PathBuf>,
}

fn pass1_phase(
    metadata: &Metadata,
    paths: &[PathSet],
    opts: &AnalyzeOptions<'_>,
    selected_tests: Option<Option<&str>>,
    intent: OutputIntent,
    forced_miss: &HashSet<PathBuf>,
) -> Result<Pass1Phase> {
    let mut check_error = CheckError::new(metadata.build.error_count_limit);
    let mut contexts = Vec::new();
    let mut stopwatch = StopWatch::new();
    unit_cache::clear();

    let mut incremental = opts
        .incremental
        .then(|| {
            Incremental::open(
                metadata,
                paths,
                opts.defines,
                selected_tests,
                intent,
                forced_miss,
            )
        })
        .flatten();

    // The components are registered after the exported part is analyzed:
    // they may import its description.
    let analyzer = Analyzer::new_without_components(metadata);
    // Name resolution from pass1 on picks among ifdef variants by the defines.
    veryl_analyzer::symbol_table::set_defines(
        &opts
            .defines
            .iter()
            .map(|x| resource_table::insert_str(split_define(x).0))
            .collect(),
    );

    let mut syntax_error = false;
    for path in paths {
        info!("Processing file ({})", path.src.to_string_lossy());

        if let Some(x) = incremental.as_mut()
            && x.try_restore(path)
        {
            continue;
        }

        let input = match incremental.as_mut().and_then(|x| x.take_input(&path.src)) {
            Some(x) => x,
            None => fs::read_to_string(&path.src)
                .into_diagnostic()
                .wrap_err_with(|| format!("failed to read {}", path.src.display()))?,
        };

        let watermark = incremental
            .as_ref()
            .map(|_| veryl_analyzer::fragment_cache::watermark());
        let parser = match Parser::parse(&input, &path.src) {
            Ok(x) => x,
            Err(x) => {
                check_error.push_parser_error(x);
                syntax_error = true;
                continue;
            }
        };

        let mut errors = analyzer.analyze_pass1(&path.prj, &parser.veryl);
        if let (Some(x), Some(watermark)) = (incremental.as_mut(), watermark.as_ref()) {
            x.capture(
                path,
                &input,
                watermark,
                !errors.iter().any(|x| x.is_error()),
            );
        }
        check_error = check_error.append(&mut errors);

        let context = Context::new(path.clone(), input, parser, analyzer.clone())?;
        contexts.push(context);
    }

    // The files left out by a syntax error would be missing from every later stage.
    if syntax_error {
        return Err(check_error.into());
    }
    check_error = check_error.check_err_if(opts.fail_fast)?;

    // Re-report warnings cached for restored files (their pass2 didn't run).
    if let Some(x) = incremental.as_mut() {
        check_error.append_cached(x.take_restored_diagnostics());
    }

    if let Some(x) = incremental.as_ref() {
        info!("Restored {}/{} files from cache", x.restored, paths.len());
    }
    debug!(
        "Executed parse/analyze_pass1 ({} milliseconds, {} files)",
        stopwatch.lap(),
        paths.len(),
    );

    // The exported part is analyzed apart when its description is written
    // before the rest, which refers to the components that may import it.
    let split = matches!(opts.export, ExportStep::Write { .. }) && has_exported_items();
    let mut export_valid = true;
    let mut descriptions = HashMap::new();
    if split {
        let mut errors =
            Analyzer::analyze_post_pass1_scoped(PostPass1Scope::Export, Some(&mut descriptions));
        export_valid = !errors.iter().any(|x| x.is_error());
        check_error = check_error
            .append(&mut errors)
            .check_err_if(opts.fail_fast)?;
    }

    let mut export_up_to_date = true;
    let mut export_written = Vec::new();
    if let ExportStep::Write {
        check,
        quiet,
        build,
    } = opts.export
    {
        // With nothing exported, an earlier description is removed.
        if export_valid {
            (export_up_to_date, export_written) =
                crate::export_types::write(metadata, &descriptions, check, quiet)?;
        }
        if let Some(build) = build {
            build(metadata);
        }
    }
    Analyzer::register_components(metadata);

    let scope = if split {
        PostPass1Scope::Rest
    } else {
        PostPass1Scope::All
    };
    let mut errors = Analyzer::analyze_post_pass1_scoped(scope, None);
    check_error = check_error
        .append(&mut errors)
        .check_err_if(opts.fail_fast)?;

    debug!(
        "Executed analyze_post_pass1 ({} milliseconds)",
        stopwatch.lap()
    );

    Ok(Pass1Phase {
        contexts,
        incremental,
        check_error,
        export_up_to_date,
        export_written,
    })
}

/// A supplied `ir` is populated by pass2 (the `veryl test` path); files holding
/// a selected test are then forced to miss so their IR is available.
pub fn analyze(
    metadata: &Metadata,
    paths: &[PathSet],
    opts: AnalyzeOptions<'_>,
    mut ir: Option<&mut veryl_analyzer::ir::Ir>,
    test_filter: Option<&str>,
) -> Result<AnalyzeOutput> {
    // A selected test's file must miss: pass2 elaborates its instance tree from
    // the definition_table, which restored fragments also populate.
    let ir_requested = ir.is_some();
    let selected_tests = ir_requested.then_some(test_filter);

    let mut intent = opts.output_intent;
    let mut forced_miss = HashSet::new();
    let Pass1Phase {
        mut contexts,
        incremental,
        mut check_error,
        export_up_to_date,
        export_written,
    } = loop {
        let mut phase = pass1_phase(metadata, paths, &opts, selected_tests, intent, &forced_miss)?;
        // The guess came from the store, and files were restored on it. If a
        // file re-analyzed this run introduced a test needing an external
        // simulator, those restored files could never be emitted — so start
        // over. Only the run that first adds such a test pays for it.
        if phase
            .incremental
            .as_ref()
            .is_some_and(|x| x.predicted_no_emit)
            && !tests_are_all_native(&metadata.project.name)
        {
            debug!("A test needs an external simulator: re-analyzing to emit");
            Analyzer::new(metadata).clear();
            intent = OutputIntent::Emit;
            continue;
        }
        // A restored file whose generic instances changed (a referencing file
        // added, changed or dropped an argument) must be analyzed (and
        // emitted) again, but it has no AST — so start over with it forced to
        // miss. Forced files
        // are never restored again, so this terminates.
        if let Some(x) = phase.incremental.as_mut() {
            let changed = x.generic_instance_changes();
            if !changed.is_empty() {
                debug!("Generic instances changed: re-analyzing {changed:?}");
                Analyzer::new(metadata).clear();
                forced_miss.extend(changed);
                continue;
            }
        }
        break phase;
    };

    let mut stopwatch = StopWatch::new();

    // Skip pass2/emit for testbench files whose tests don't match `--test`;
    // they are never simulated. Matching ones stay unskipped for their IR.
    // Skipped files are collected so the filelist can omit their unemitted .sv.
    let mut filelist_excluded: HashSet<PathBuf> = HashSet::new();
    let mut simulated = HashSet::new();
    if ir_requested {
        let tests = veryl_analyzer::symbol_table::get_tests(&metadata.project.name);
        let mut test_file_ids: HashSet<PathId> = HashSet::new();
        let mut matching_file_ids: HashSet<PathId> = HashSet::new();
        for (name, prop) in &tests {
            test_file_ids.insert(prop.path);
            let name = name.to_string();
            if test_filter.is_none_or(|filter| name.contains(filter)) {
                matching_file_ids.insert(prop.path);
                simulated.extend(prop.top.or_else(|| resource_table::get_str_id(name)));
            }
        }
        simulated.extend(
            symbol_table::get_doc_tests(&metadata.project.name)
                .iter()
                .map(|x| x.module_name),
        );
        let mut skipped = 0usize;
        for context in contexts.iter_mut() {
            let path_id = resource_table::insert_path(&context.path.src);
            if test_file_ids.contains(&path_id) && !matching_file_ids.contains(&path_id) {
                if !context.skip {
                    context.skip = true;
                    skipped += 1;
                }
                filelist_excluded.insert(context.path.src.clone());
            }
        }
        debug!(
            "test filter {:?}: skipped {} non-matching testbench files",
            test_filter, skipped
        );
    }

    // Components of restored files are replayed from their records instead of
    // converted, but for the bodies a simulation reads.
    let simulated = Arc::new(simulated.into_iter().collect());
    match incremental.as_ref() {
        Some(x) => {
            unit_cache::set_recording(true);
            unit_cache::set_reusable_files(Some(
                x.restored_files()
                    .map(|x| resource_table::insert_path(x))
                    .collect(),
            ));
        }
        None => unit_cache::clear(),
    }

    // A local IR when the caller supplied none, so post-pass2's combinational-
    // loop check has something to inspect (cheap — it shares most work with pass2).
    let mut local_ir = veryl_analyzer::ir::Ir::default();
    let ir_for_pass2: &mut veryl_analyzer::ir::Ir = match ir {
        Some(ref mut x) => x,
        None => &mut local_ir,
    };
    // Converted again when the analysis of a replayed unit is missing a
    // result, with that unit converted instead.
    let (pass2_errors, mut post_pass2_errors) = loop {
        unit_cache::begin_pass();
        let mut analyzer_context = veryl_analyzer::Context::default();
        if unit_cache::is_active() {
            analyzer_context.instance_history.track_keys();
        }
        analyzer_context.config.set_defines(opts.defines);
        analyzer_context.config.simulated = Arc::clone(&simulated);
        analyzer_context.enable_conv_profiler();

        let mut pass2_errors = Vec::new();
        for context in &contexts {
            if !context.skip {
                let path = &context.path;
                analyzer_context.set_project_name(&path.prj);
                let errors = context.analyzer.analyze_pass2(
                    &context.parser.veryl,
                    &mut analyzer_context,
                    Some(ir_for_pass2),
                );
                pass2_errors.push(errors);
            }
        }

        debug!("Executed analyze_pass2 ({} milliseconds)", stopwatch.lap());
        analyzer_context.finalize_conv_profiler()?;
        let failed = opts.fail_fast && pass2_errors.iter().flatten().any(|x| x.is_error());
        if failed {
            break (pass2_errors, Vec::new());
        }

        let errors = Analyzer::analyze_post_pass2(ir_for_pass2);
        if !unit_cache::force_requested() {
            if !unit_cache::simulates_header_only(ir_for_pass2, &simulated) {
                break (pass2_errors, errors);
            }
            // Simulating a missing body would go wrong silently.
            debug_assert!(false, "a simulated module lacks a body");
            unit_cache::set_reusable_files(None);
        }
        // Not `msb_table`: post_pass1 fills it too, and pass2 rewrites its own
        // entries identically.
        debug!("Converting replayed units again");
        veryl_analyzer::resolved_type_table::clear();
        *ir_for_pass2 = veryl_analyzer::ir::Ir::default();
    };
    for mut errors in pass2_errors {
        check_error = check_error.append(&mut errors);
    }
    check_error = check_error.check_err_if(opts.fail_fast)?;
    check_error = check_error.append(&mut post_pass2_errors);

    // After all passes, so the re-derived diagnostics are present to dedup against.
    check_error.drop_cached_duplicates();

    check_error = check_error.check_err_if(opts.fail_fast)?;

    debug!(
        "Executed analyze_post_pass2 ({} milliseconds)",
        stopwatch.lap()
    );

    Ok(AnalyzeOutput {
        contexts,
        incremental,
        check_error,
        filelist_excluded,
        export_up_to_date,
        export_written,
    })
}

/// The diagnostics of each file with a freshly produced one, flattened to
/// [`CachedDiagnostic`]s for storage. A warm run reloads these and re-reports
/// the warning instead of re-running pass2.
///
/// They replace what the file is stored with, so the `Cached` ones of a
/// restored file are included. Without a fresh one `Store::keep` already
/// preserves its blob.
///
/// A warning whose token resolves to no file (`Builtin`/`External`) can't be
/// cached, so it would vanish on a warm restore rather than be re-reported.
/// None exist today; one is logged at `debug` to surface the violation, so
/// anchor new warnings on user tokens.
pub fn collect_diagnosed(check_error: &CheckError) -> HashMap<PathBuf, Vec<CachedDiagnostic>> {
    let mut ret: HashMap<PathBuf, Vec<CachedDiagnostic>> = HashMap::new();
    for diag in &check_error.related {
        if !matches!(diag, Diag::Analyzer(_)) {
            continue;
        }
        if let Some(path) = diag.path() {
            ret.entry(path).or_default();
        } else {
            debug!("diagnostic without a source path, not cached for warm restore: {diag}");
        }
    }
    for diag in &check_error.related {
        let Some(stored) = diag.path().and_then(|x| ret.get_mut(&x)) else {
            continue;
        };
        match diag {
            Diag::Analyzer(x) => stored.push(CachedDiagnostic::from_error(x)),
            Diag::Cached(x) => stored.push(x.clone()),
            Diag::Parser(_) => (),
        }
    }
    ret
}
