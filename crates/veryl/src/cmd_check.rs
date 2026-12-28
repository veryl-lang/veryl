use crate::incremental::OutputIntent;
use crate::pipeline::{self, AnalyzeOptions, AnalyzeOutput, CheckError, Diag};
use crate::utils;
use crate::{Format, OptCheck, check_format_version};
use log::{info, warn};
use miette::{Diagnostic, IntoDiagnostic, Report, Result, Severity, WrapErr};
use serde::Serialize;
use std::cmp::Reverse;
use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};
use veryl_analyzer::SuggestedFix;
use veryl_metadata::Metadata;
use veryl_parser::resource_table;

/// One diagnostic in the report of `veryl check --format json`.
#[derive(Serialize, Debug, Clone, PartialEq, Eq)]
pub(crate) struct CheckDiagnostic {
    #[serde(skip_serializing_if = "Option::is_none")]
    code: Option<String>,
    /// `error`, `warning` or `advice`.
    severity: &'static str,
    message: String,
    /// Relative to the project root when the file is inside it.
    #[serde(skip_serializing_if = "Option::is_none")]
    path: Option<String>,
    /// 1-based.
    #[serde(skip_serializing_if = "Option::is_none")]
    line: Option<usize>,
    /// 1-based, counted in characters rather than bytes.
    #[serde(skip_serializing_if = "Option::is_none")]
    column: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    help: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    url: Option<String>,
    /// Notes attached to this diagnostic, such as the instantiation of the
    /// generic instance it was reported in.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    related: Vec<CheckDiagnostic>,
    /// A fix that `veryl check --fix` applies unattended.
    #[serde(skip_serializing_if = "Option::is_none")]
    fix: Option<CheckFix>,
}

/// Replaces `length` bytes at byte `offset` of the diagnostic's file.
#[derive(Serialize, Debug, Clone, PartialEq, Eq)]
pub(crate) struct CheckFix {
    offset: usize,
    length: usize,
    replacement: String,
}

/// Emitted by `veryl check --format json`.
#[derive(Serialize, Debug, Clone, PartialEq, Eq)]
pub(crate) struct CheckReport {
    /// Bump on any breaking change to the report shape.
    pub(crate) format_version: u32,
    pub(crate) success: bool,
    pub(crate) error_count: usize,
    pub(crate) warning_count: usize,
    pub(crate) diagnostics: Vec<CheckDiagnostic>,
}

struct Location {
    path: Option<String>,
    line: usize,
    column: usize,
}

pub(crate) fn display_path(path: &Path, root: &Path) -> String {
    path.strip_prefix(root)
        .unwrap_or(path)
        .to_string_lossy()
        .replace('\\', "/")
}

fn locate(diag: &dyn Diagnostic, root: &Path) -> Option<Location> {
    let source = diag.source_code()?;
    let label = diag.labels()?.next()?;
    let contents = source.read_span(label.inner(), 0, 0).ok()?;
    let byte_column = contents.column();
    let column = if byte_column == 0 {
        0
    } else {
        let line_head = (label.offset() - byte_column, byte_column).into();
        source
            .read_span(&line_head, 0, 0)
            .map(|x| String::from_utf8_lossy(x.data()).chars().count())
            .unwrap_or(byte_column)
    };
    Some(Location {
        path: contents.name().map(|x| display_path(Path::new(x), root)),
        line: contents.line() + 1,
        column: column + 1,
    })
}

impl CheckDiagnostic {
    fn new(diag: &dyn Diagnostic, owner: Option<PathBuf>, root: &Path) -> Self {
        let severity = match diag.severity() {
            Some(Severity::Error) | None => "error",
            Some(Severity::Warning) => "warning",
            Some(Severity::Advice) => "advice",
        };
        let location = locate(diag, root);
        let path = location
            .as_ref()
            .and_then(|x| x.path.clone())
            .or_else(|| owner.map(|x| display_path(&x, root)));
        let related = diag
            .related()
            .map(|x| x.map(|x| Self::new(x, None, root)).collect())
            .unwrap_or_default();

        Self {
            code: diag.code().map(|x| x.to_string()),
            severity,
            message: diag.to_string(),
            path,
            line: location.as_ref().map(|x| x.line),
            column: location.as_ref().map(|x| x.column),
            help: diag.help().map(|x| x.to_string()).filter(|x| !x.is_empty()),
            url: diag.url().map(|x| x.to_string()),
            related,
            fix: None,
        }
    }
}

impl CheckReport {
    fn new(diagnostics: Vec<CheckDiagnostic>) -> Self {
        let error_count = diagnostics.iter().filter(|x| x.severity == "error").count();
        let warning_count = diagnostics.len() - error_count;
        Self {
            format_version: 1,
            // Mirrors the pretty output: check fails on warnings, not just errors.
            success: diagnostics.is_empty(),
            error_count,
            warning_count,
            diagnostics,
        }
    }

    fn from_check_error(check_error: &CheckError, root: &Path) -> Self {
        Self::new(
            check_error
                .related
                .iter()
                .map(|x| CheckDiagnostic {
                    fix: x.suggested_fix().map(|x| CheckFix {
                        offset: x.location.offset(),
                        length: x.location.len(),
                        replacement: x.replacement,
                    }),
                    ..CheckDiagnostic::new(x, x.path(), root)
                })
                .collect(),
        )
    }

    /// A failed analysis is still reported as JSON, so that a syntax error
    /// reaches the consumer the same way a semantic one does.
    fn from_failure(report: &Report, root: &Path) -> Self {
        match report.downcast_ref::<CheckError>() {
            Some(x) => Self::from_check_error(x, root),
            None => {
                let mut diag = CheckDiagnostic::new(report.as_ref(), None, root);
                // The outermost message alone can be an empty context, such as
                // the one around a file read error.
                diag.message = report
                    .chain()
                    .map(|x| x.to_string())
                    .filter(|x| !x.is_empty())
                    .collect::<Vec<_>>()
                    .join(": ");
                Self::new(vec![diag])
            }
        }
    }
}

pub struct CmdCheck {
    opt: OptCheck,
}

impl CmdCheck {
    pub fn new(opt: OptCheck) -> Self {
        Self { opt }
    }

    pub fn exec(&self, metadata: &mut Metadata) -> Result<bool> {
        check_format_version(self.opt.format, self.opt.format_version)?;

        if let Some(code) = &self.opt.explain {
            return crate::explain::exec(code.as_deref(), self.opt.format);
        }

        if self.opt.fix {
            // Fixing needs every diagnostic, not just those before the first error.
            // A failed analysis is left to the check below, which reports it in
            // the requested format.
            if let Ok(check_error) = self.analyze(metadata, false) {
                apply_fixes(&check_error, &metadata.project_path())?;
            }
            veryl_analyzer::Analyzer::new(metadata).clear();
        }

        match self.opt.format {
            Format::Pretty => {
                // check fails on warnings, not just errors.
                let _ = self.analyze(metadata, true)?.check_all()?;
                Ok(true)
            }
            Format::Json => {
                let report = self.report(metadata);
                let json = serde_json::to_string_pretty(&report).into_diagnostic()?;
                println!("{json}");
                Ok(report.success)
            }
        }
    }

    pub(crate) fn report(&self, metadata: &mut Metadata) -> CheckReport {
        let result = self.analyze(metadata, true);
        let root = metadata.project_path();
        match &result {
            Ok(x) => CheckReport::from_check_error(x, &root),
            Err(x) => CheckReport::from_failure(x, &root),
        }
    }

    pub(crate) fn analyze(&self, metadata: &mut Metadata, fail_fast: bool) -> Result<CheckError> {
        let paths = metadata.paths(&self.opt.files, true, true)?;

        let options = AnalyzeOptions {
            defines: &[],
            output_intent: OutputIntent::Never,
            incremental: true,
            fail_fast,
            export: pipeline::ExportStep::Write {
                check: false,
                quiet: false,
                build: Some(&crate::cmd_test::build_component_manifests),
            },
        };
        let AnalyzeOutput {
            incremental,
            check_error,
            ..
        } = pipeline::analyze(metadata, &paths, options, None, None)?;

        // Save clean files before failing on warnings, so a second check warms.
        // Without `fail_fast` errors get here too, and a stored one would come
        // back after what caused it is corrected.
        if let Some(mut inc) = incremental
            && !check_error.has_error()
        {
            inc.save(&pipeline::collect_diagnosed(&check_error));
        }

        Ok(check_error)
    }
}

/// Rewrites the sources with every suggested fix. Nothing is applied while an
/// error without a fix remains: analysis past such an error can miss
/// references, so a variable reported unused may in fact be used.
pub(crate) fn apply_fixes(check_error: &CheckError, project_path: &Path) -> Result<()> {
    if check_error.dropped_errors()
        || check_error
            .related
            .iter()
            .any(|x| x.is_error() && x.suggested_fix().is_none())
    {
        warn!("No fix applied: resolve the errors without an automatic fix first");
        return Ok(());
    }

    let mut fixes_by_file: HashMap<PathBuf, Vec<SuggestedFix>> = HashMap::new();
    for fix in check_error.related.iter().filter_map(Diag::suggested_fix) {
        if let Some(path) = fix
            .token_source
            .get_path()
            .and_then(resource_table::get_path_value)
        {
            fixes_by_file.entry(path).or_default().push(fix);
        }
    }

    for (path, mut fixes) in fixes_by_file {
        // From the end of the file, so pending offsets stay valid.
        fixes.sort_by_key(|x| Reverse(x.location.offset()));
        fixes.dedup_by_key(|x| x.location.offset());

        let original = fs::read_to_string(&path)
            .into_diagnostic()
            .wrap_err_with(|| format!("failed to read file: {}", path.to_string_lossy()))?;
        let mut modified = original.clone();
        let mut unpatched_end = original.len();
        let mut applied = Vec::new();

        for fix in fixes {
            let range = fix.location.offset()..fix.location.offset() + fix.location.len();
            let Some(before) = original.get(range.clone()) else {
                continue;
            };
            if range.end > unpatched_end {
                continue;
            }
            let (line, column) = line_column(&original, range.start);
            applied.push(format!(
                "Fixed {}:{line}:{column}: `{before}` -> `{}`",
                display_path(&path, project_path),
                fix.replacement
            ));
            unpatched_end = range.start;
            modified.replace_range(range, &fix.replacement);
        }
        for message in applied.iter().rev() {
            info!("{message}");
        }

        utils::write_file_if_changed(&path, modified.as_bytes())?;
    }
    Ok(())
}

fn line_column(text: &str, offset: usize) -> (usize, usize) {
    let before = &text[..offset];
    let line_start = before.rfind('\n').map_or(0, |x| x + 1);
    (
        before.matches('\n').count() + 1,
        before[line_start..].chars().count() + 1,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    const TEST_TOML: &str = r#"
[project]
name = "test_check"
version = "0.1.0"
"#;

    fn check(source: &str, format: Format) -> (Metadata, tempfile::TempDir, CmdCheck) {
        check_files(&[("a.veryl", source)], format)
    }

    fn check_files(
        sources: &[(&str, &str)],
        format: Format,
    ) -> (Metadata, tempfile::TempDir, CmdCheck) {
        let tempdir = tempfile::tempdir().unwrap();
        let project_dir = tempdir.path().join("test_check");
        fs::create_dir_all(project_dir.join("src")).unwrap();
        let toml_path = project_dir.join("Veryl.toml");
        fs::write(&toml_path, TEST_TOML).unwrap();
        for (name, source) in sources {
            fs::write(project_dir.join("src").join(name), source).unwrap();
        }
        let metadata = Metadata::load(&toml_path).unwrap();
        let cmd = CmdCheck::new(OptCheck {
            files: Vec::new(),
            fix: false,
            format,
            format_version: None,
            explain: None,
        });
        (metadata, tempdir, cmd)
    }

    fn report(source: &str) -> CheckReport {
        let (mut metadata, _tempdir, cmd) = check(source, Format::Json);
        cmd.report(&mut metadata)
    }

    fn report_files(sources: &[(&str, &str)]) -> CheckReport {
        let (mut metadata, _tempdir, cmd) = check_files(sources, Format::Json);
        cmd.report(&mut metadata)
    }

    fn codes(report: &CheckReport) -> Vec<(&str, &str)> {
        let mut ret: Vec<_> = report
            .diagnostics
            .iter()
            .map(|x| (x.path.as_deref().unwrap(), x.code.as_deref().unwrap()))
            .collect();
        ret.sort();
        ret
    }

    #[test]
    fn syntax_errors_of_every_file_are_reported() {
        let report = report_files(&[
            ("a.veryl", "module ModuleA {\n    let _a: logic =\n}\n"),
            ("b.veryl", "module ModuleB {\n    let _b: logic =\n}\n"),
            ("c.veryl", "module ModuleC {\n    let _c: logic = x;\n}\n"),
        ]);
        assert_eq!(
            codes(&report),
            [
                ("src/a.veryl", "ParserError::SyntaxError"),
                ("src/b.veryl", "ParserError::SyntaxError"),
            ]
        );
    }

    #[test]
    fn syntax_errors_respect_the_error_count_limit() {
        let source = "module ModuleA {\n    let _a: logic =\n}\n";
        let (mut metadata, _tempdir, cmd) = check_files(
            &[
                ("a.veryl", source),
                ("b.veryl", source),
                ("c.veryl", source),
            ],
            Format::Json,
        );
        metadata.build.error_count_limit = 2;
        assert_eq!(cmd.report(&mut metadata).error_count, 2);
    }

    #[test]
    fn errors_of_every_file_are_reported_without_knock_on_errors() {
        let report = report_files(&[
            (
                "a.veryl",
                "module ModuleA {\n    var a: logic;\n    always_ff (clk) {\n        a = 1;\n    }\n}\n",
            ),
            ("b.veryl", "module ModuleB {\n    let _b: logic = x;\n}\n"),
        ]);
        assert_eq!(
            codes(&report),
            [
                ("src/a.veryl", "undefined_identifier"),
                ("src/b.veryl", "undefined_identifier"),
            ]
        );
    }

    #[test]
    fn pass2_errors_of_every_file_are_reported() {
        let report = report_files(&[
            (
                "a.veryl",
                "module ModuleA (\n    i: input logic<8>,\n    o: output logic,\n) {\n    assign o = i[9];\n}\n",
            ),
            (
                "b.veryl",
                "module ModuleB (\n    i: input logic<8>,\n    o: output logic,\n) {\n    assign o = i[10];\n}\n",
            ),
        ]);
        assert_eq!(
            codes(&report),
            [
                ("src/a.veryl", "invalid_select"),
                ("src/b.veryl", "invalid_select"),
            ]
        );
    }

    #[test]
    fn clean_project_succeeds() {
        let (mut metadata, _tempdir, cmd) = check(
            "module ModuleA {\n    let _a: logic = 1'b0;\n}\n",
            Format::Json,
        );
        assert!(cmd.exec(&mut metadata).unwrap());
    }

    #[test]
    fn error_is_located_in_characters() {
        let report = report(
            "module ModuleA {\n    let _s: string = \"日本語\"; let _a: logic = undefined;\n}\n",
        );
        assert!(!report.success);
        assert_eq!(report.error_count, 1);
        let diag = &report.diagnostics[0];
        assert_eq!(diag.code.as_deref(), Some("undefined_identifier"));
        assert_eq!(diag.severity, "error");
        assert_eq!(diag.path.as_deref(), Some("src/a.veryl"));
        assert_eq!((diag.line, diag.column), (Some(2), Some(45)));
        assert_eq!(diag.help, None);
        assert!(diag.url.is_some());
    }

    #[test]
    fn warnings_fail_the_check() {
        let report = report("module ModuleA {\n    var a: logic;\n}\n");
        assert!(!report.success);
        assert_eq!(report.error_count, 0);
        assert!(report.warning_count > 0);
        assert!(report.diagnostics.iter().all(|x| x.severity == "warning"));
    }

    #[test]
    fn syntax_error_is_reported() {
        let report = report("module ModuleA {\n    let _a: logic =\n}\n");
        assert_eq!(report.error_count, 1);
        let diag = &report.diagnostics[0];
        assert_eq!(diag.code.as_deref(), Some("ParserError::SyntaxError"));
        assert_eq!(diag.path.as_deref(), Some("src/a.veryl"));
        assert_eq!((diag.line, diag.column), (Some(3), Some(1)));
    }

    #[test]
    fn read_error_keeps_its_cause() {
        let (mut metadata, _tempdir, _) = check("", Format::Json);
        let unreadable = metadata.project_path().join("src").join("b.veryl");
        fs::create_dir(&unreadable).unwrap();
        let cmd = CmdCheck::new(OptCheck {
            files: vec![unreadable],
            fix: false,
            format: Format::Json,
            format_version: None,
            explain: None,
        });
        let report = cmd.report(&mut metadata);
        assert_eq!(report.error_count, 1);
        let message = &report.diagnostics[0].message;
        assert!(message.starts_with("failed to read "), "{message}");
        assert!(message.contains("b.veryl: "), "{message}");
    }

    #[test]
    fn generic_instance_note_is_related() {
        let report = report(
            r#"module ModuleA::<W: u32> (
    i: input  logic<8>,
    o: output logic   ,
) {
    assign o = i[W];
}
module ModuleB (
    i: input  logic<8>,
    o: output logic   ,
) {
    inst u: ModuleA::<9> (i, o);
}
"#,
        );
        let diag = &report.diagnostics[0];
        assert_eq!(diag.code.as_deref(), Some("invalid_select"));
        assert_eq!(diag.related.len(), 1);
        let note = &diag.related[0];
        assert_eq!(note.severity, "advice");
        assert_eq!(note.path.as_deref(), Some("src/a.veryl"));
        assert_eq!(note.line, Some(11));
    }

    #[test]
    fn format_version_is_validated() {
        let (mut metadata, _tempdir, _) = check("", Format::Json);
        let cmd = CmdCheck::new(OptCheck {
            files: Vec::new(),
            fix: false,
            format: Format::Json,
            format_version: Some(2),
            explain: None,
        });
        let err = cmd.exec(&mut metadata).unwrap_err();
        assert!(err.to_string().contains("unsupported --format-version 2"));

        let cmd = CmdCheck::new(OptCheck {
            files: Vec::new(),
            fix: false,
            format: Format::Pretty,
            format_version: Some(1),
            explain: None,
        });
        let err = cmd.exec(&mut metadata).unwrap_err();
        assert!(
            err.to_string()
                .contains("--format-version is only supported with --format json")
        );
    }

    #[test]
    fn check_fix_unused_variable() {
        let (mut metadata, _tempdir, _) = check("", Format::Pretty);
        let src_file = metadata.project_path().join("src").join("unused.veryl");
        fs::write(
            &src_file,
            r#"
module ModuleUnused {
    let a: logic = 1'b0;
}
"#,
        )
        .unwrap();

        let opt = OptCheck {
            files: Vec::new(),
            fix: true,
            format: Format::Pretty,
            format_version: None,
            explain: None,
        };
        let cmd = CmdCheck::new(opt);
        let ret = cmd.exec(&mut metadata);
        assert!(ret.is_ok(), "fix should succeed: {:?}", ret.err());
        assert!(ret.unwrap());

        let fixed_content = fs::read_to_string(&src_file).unwrap();
        assert!(
            fixed_content.contains("let _a: logic = 1'b0;"),
            "content was: {fixed_content}"
        );
    }

    #[test]
    fn check_fix_skips_unused_variable_when_renamed_symbol_visible() {
        let (mut metadata, _tempdir, _) = check("", Format::Pretty);
        let src_file = metadata.project_path().join("src").join("collision.veryl");
        fs::write(
            &src_file,
            r#"
module ModuleA (
    _a: input  logic,
    o : output logic,
) {
    always_comb {
        let a: logic = 0;
        o = _a;
    }
}
"#,
        )
        .unwrap();

        let opt = OptCheck {
            files: Vec::new(),
            fix: true,
            format: Format::Pretty,
            format_version: None,
            explain: None,
        };
        let cmd = CmdCheck::new(opt);
        let ret = cmd.exec(&mut metadata);
        assert!(
            ret.is_err(),
            "unfixed unused warning should still fail check"
        );

        let content = fs::read_to_string(&src_file).unwrap();
        assert!(
            content.contains("let a: logic = 0;"),
            "colliding rename should be skipped, content was: {content}"
        );
    }

    fn fix(source: &str, format: Format) -> (Result<bool>, String) {
        let (mut metadata, _tempdir, _) = check(source, format);
        let cmd = CmdCheck::new(OptCheck {
            files: Vec::new(),
            fix: true,
            format,
            format_version: None,
            explain: None,
        });
        let ret = cmd.exec(&mut metadata);
        let path = metadata.project_path().join("src").join("a.veryl");
        (ret, fs::read_to_string(path).unwrap())
    }

    #[test]
    fn check_fix_without_anything_to_fix_succeeds() {
        let source = "module ModuleA (\n    o: output logic,\n) {\n    assign o = 0;\n}\n";
        let (ret, content) = fix(source, Format::Pretty);
        assert!(ret.is_ok(), "{:?}", ret.err());
        assert_eq!(content, source);
    }

    #[test]
    fn check_fix_drops_raw_identifier_prefix() {
        let (ret, content) = fix(
            "module ModuleA {\n    let r#inst: logic = 0;\n}\n",
            Format::Pretty,
        );
        assert!(ret.is_ok(), "{:?}", ret.err());
        assert!(content.contains("let _inst: logic = 0;"), "{content}");
    }

    #[test]
    fn check_fix_applies_separator_and_rename_together() {
        let (ret, content) = fix(
            r#"
package PkgA {
    const C: u32 = 1;
}
module ModuleA (
    o: output logic,
) {
    let a: logic = 0;
    assign o = PkgA.C;
}
"#,
            Format::Pretty,
        );
        assert!(ret.is_ok(), "{:?}", ret.err());
        assert!(content.contains("let _a: logic = 0;"), "{content}");
        assert!(content.contains("assign o = PkgA::C;"), "{content}");
    }

    #[test]
    fn check_fix_skips_when_error_has_no_fix() {
        let source = r#"
module ModuleA (
    o: output logic,
) {
    let a: logic = 0;
    assign o = undefined_x;
}
"#;
        let (ret, content) = fix(source, Format::Pretty);
        assert!(ret.is_err());
        assert_eq!(content, source);
    }

    #[test]
    fn json_reports_fix() {
        let report = report("module ModuleA {\n    let a: logic = 0;\n}\n");
        let fix = report.diagnostics[0].fix.as_ref().unwrap();
        assert_eq!(fix.replacement, "_a");
        assert_eq!(fix.length, 1);
    }

    #[test]
    fn json_with_fix_reports_the_fixed_sources() {
        let (ret, content) = fix("module ModuleA {\n    let a: logic = 0;\n}\n", Format::Json);
        assert!(ret.unwrap());
        assert!(content.contains("let _a: logic = 0;"), "{content}");
    }

    #[test]
    fn json_with_fix_reports_a_failed_analysis() {
        let (ret, _) = fix("module ModuleA {\n    let _a: logic =\n}\n", Format::Json);
        assert!(!ret.unwrap());
    }

    #[test]
    fn check_fix_skips_when_errors_were_dropped() {
        let source = r#"
package PkgA {
    const C: u32 = 1;
}
module ModuleA (
    o: output logic,
    p: output logic,
) {
    assign o = PkgA.C;
    assign p = PkgA.C;
}
"#;
        let (mut metadata, _tempdir, _) = check(source, Format::Pretty);
        metadata.build.error_count_limit = 1;
        let cmd = CmdCheck::new(OptCheck {
            files: Vec::new(),
            fix: true,
            format: Format::Pretty,
            format_version: None,
            explain: None,
        });
        assert!(cmd.exec(&mut metadata).is_err());
        let path = metadata.project_path().join("src").join("a.veryl");
        assert_eq!(fs::read_to_string(path).unwrap(), source);
    }

    #[test]
    fn check_explain_with_dummy_metadata_succeeds() {
        let mut metadata = Metadata::create_default("dummy").unwrap();
        let cmd = CmdCheck::new(OptCheck {
            explain: Some(Some("unused_variable".to_string())),
            format: Format::Json,
            ..Default::default()
        });
        assert!(cmd.exec(&mut metadata).unwrap());
    }

    #[test]
    fn an_error_left_by_fix_is_gone_once_corrected() {
        const SUB: &str = "module Sub #(param W: u32 = 1) (i: input logic<4>, o: output logic) { assign o = i[W]; }\n";
        let top = |w: u32| {
            format!(
                "module Top (i: input logic<4>, o: output logic) {{ inst u: Sub #(W: {w}) (i, o); }}\n"
            )
        };
        let (mut metadata, tempdir, mut cmd) =
            check_files(&[("sub.veryl", SUB), ("top.veryl", &top(9))], Format::Json);
        metadata.build.incremental = true;
        cmd.opt.fix = true;
        assert!(!cmd.exec(&mut metadata).unwrap());
        assert_eq!(crate::incremental::last_restored_count(), 0);
        fs::write(tempdir.path().join("test_check/src/top.veryl"), top(2)).unwrap();
        cmd.opt.fix = false;
        veryl_analyzer::Analyzer::new(&metadata).clear();
        let report = cmd.report(&mut metadata);
        assert!(report.success, "{:?}", codes(&report));
    }
}
