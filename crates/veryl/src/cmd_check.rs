use crate::incremental::OutputIntent;
use crate::pipeline::{self, AnalyzeOptions, AnalyzeOutput, CheckError, Diag};
use crate::utils;
use crate::{Format, OptCheck, check_format_version};
use log::info;
use miette::{Diagnostic, IntoDiagnostic, Report, Result, Severity, WrapErr};
use serde::Serialize;
use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};
use veryl_analyzer::AnalyzerError;
use veryl_metadata::Metadata;
/// One diagnostic in the report of `veryl check --format json`.
#[derive(Serialize, Debug, Clone, PartialEq, Eq)]
struct CheckDiagnostic {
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
}

/// Emitted by `veryl check --format json`.
#[derive(Serialize, Debug, Clone, PartialEq, Eq)]
struct CheckReport {
    /// Bump on any breaking change to the report shape.
    format_version: u32,
    success: bool,
    error_count: usize,
    warning_count: usize,
    diagnostics: Vec<CheckDiagnostic>,
}

struct Location {
    path: Option<String>,
    line: usize,
    column: usize,
}

fn display_path(path: &Path, root: &Path) -> String {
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
                .map(|x| CheckDiagnostic::new(x, x.path(), root))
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

        if self.opt.fix {
            let paths = metadata.paths(&self.opt.files, true, true)?;
            let check_error = self.analyze(metadata)?;
            let patches = collect_patches(&check_error);
            let count = apply_patches(patches)?;
            if count > 0 {
                info!("Applied {count} fixes");
                veryl_analyzer::Analyzer::new(metadata).clear();
                // Re-run check after applying fixes to verify
                let recheck_options = AnalyzeOptions {
                    defines: &[],
                    output_intent: OutputIntent::Never,
                    incremental: false,
                    fail_fast: true,
                };
                let recheck_output =
                    pipeline::analyze(metadata, &paths, recheck_options, None, None)?;
                let _ = recheck_output.check_error.check_all()?;
                return Ok(true);
            }
        }

        match self.opt.format {
            Format::Pretty => {
                // check fails on warnings, not just errors.
                let _ = self.analyze(metadata)?.check_all()?;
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

    fn report(&self, metadata: &mut Metadata) -> CheckReport {
        let result = self.analyze(metadata);
        let root = metadata.project_path();
        match &result {
            Ok(x) => CheckReport::from_check_error(x, &root),
            Err(x) => CheckReport::from_failure(x, &root),
        }
    }

    fn analyze(&self, metadata: &mut Metadata) -> Result<CheckError> {
        let paths = metadata.paths(&self.opt.files, true, true)?;

        let options = AnalyzeOptions {
            defines: &[],
            output_intent: OutputIntent::Never,
            incremental: true,
            fail_fast: true,
        };
        let AnalyzeOutput {
            incremental,
            check_error,
            ..
        } = pipeline::analyze(metadata, &paths, options, None, None)?;

        // Save clean files before failing on warnings, so a second check warms.
        if let Some(mut inc) = incremental {
            inc.save(&pipeline::collect_diagnosed(&check_error));
        }

        Ok(check_error)
    }
}

struct Patch {
    offset: usize,
    len: usize,
    replacement: String,
}

fn collect_patches(check_error: &CheckError) -> HashMap<PathBuf, Vec<Patch>> {
    let mut patches: HashMap<PathBuf, Vec<Patch>> = HashMap::new();
    for diag in &check_error.related {
        if let Diag::Analyzer(error) = diag {
            match error {
                AnalyzerError::UnusedVariable {
                    identifier,
                    error_location,
                    token_source,
                    ..
                } => {
                    if can_rename_unused_variable(identifier, error_location, token_source)
                        && let Some(path) = token_source
                            .get_path()
                            .and_then(veryl_parser::resource_table::get_path_value)
                    {
                        patches.entry(path).or_default().push(Patch {
                            offset: error_location.offset(),
                            len: error_location.len(),
                            replacement: format!("_{identifier}"),
                        });
                    }
                }
                AnalyzerError::WrongSeparator {
                    valid_separator,
                    error_location,
                    token_source,
                    ..
                } => {
                    if let Some(path) = token_source
                        .get_path()
                        .and_then(veryl_parser::resource_table::get_path_value)
                    {
                        patches.entry(path).or_default().push(Patch {
                            offset: error_location.offset(),
                            len: error_location.len(),
                            replacement: valid_separator.clone(),
                        });
                    }
                }
                _ => {}
            }
        }
    }
    patches
}

fn apply_patches(patches_by_file: HashMap<PathBuf, Vec<Patch>>) -> Result<usize> {
    let mut total_applied = 0;
    for (path, mut file_patches) in patches_by_file {
        if file_patches.is_empty() {
            continue;
        }
        // Sort descending by offset so edits at end of file preserve earlier offsets
        file_patches.sort_by_key(|p| std::cmp::Reverse(p.offset));

        let content = fs::read_to_string(&path)
            .into_diagnostic()
            .wrap_err_with(|| format!("failed to read file: {}", path.to_string_lossy()))?;
        let mut modified = content;

        for patch in &file_patches {
            if patch.offset <= modified.len() && patch.offset + patch.len <= modified.len() {
                modified.replace_range(patch.offset..patch.offset + patch.len, &patch.replacement);
                total_applied += 1;
            }
        }

        utils::write_file_if_changed(&path, modified.as_bytes())?;
    }
    Ok(total_applied)
}

fn can_rename_unused_variable(
    identifier: &str,
    error_location: &miette::SourceSpan,
    token_source: &veryl_parser::veryl_token::TokenSource,
) -> bool {
    let renamed = format!("_{identifier}");
    let renamed_id = veryl_parser::resource_table::insert_str(&renamed);
    let path = veryl_analyzer::symbol_path::SymbolPath::new(&[renamed_id]);
    let offset = error_location.offset() as u32;

    let all_symbols = veryl_analyzer::symbol_table::get_all();
    let Some(symbol) = all_symbols
        .iter()
        .find(|s| s.token.source == *token_source && s.token.pos == offset)
    else {
        return true;
    };

    // Reject the rename if `_<identifier>` is already visible in this scope.
    veryl_analyzer::symbol_table::resolve((&path, &symbol.namespace)).is_err()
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
        });
        let err = cmd.exec(&mut metadata).unwrap_err();
        assert!(err.to_string().contains("unsupported --format-version 2"));

        let cmd = CmdCheck::new(OptCheck {
            files: Vec::new(),
            fix: false,
            format: Format::Pretty,
            format_version: Some(1),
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
}
