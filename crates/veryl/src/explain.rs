use crate::Format;
use miette::{IntoDiagnostic, Result, bail};
use serde::Serialize;
use veryl_analyzer::{DIAGNOSTIC_DOCS, DiagnosticDoc};

#[derive(Serialize, Debug, Clone, PartialEq, Eq)]
struct ExplainEntry {
    code: &'static str,
    severity: &'static str,
    message: &'static str,
    #[serde(skip_serializing_if = "str::is_empty")]
    help: &'static str,
    #[serde(skip_serializing_if = "str::is_empty")]
    url: &'static str,
}

impl From<&DiagnosticDoc> for ExplainEntry {
    fn from(doc: &DiagnosticDoc) -> Self {
        Self {
            code: doc.code,
            severity: doc.severity,
            message: doc.message,
            help: doc.help,
            url: doc.url,
        }
    }
}

/// Emitted by `veryl check --explain --format json`.
#[derive(Serialize, Debug, Clone, PartialEq, Eq)]
struct ExplainReport {
    /// Bump on any breaking change to the report shape.
    format_version: u32,
    success: bool,
    /// A code shared by several diagnostics has one entry for each.
    entries: Vec<ExplainEntry>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    suggestions: Vec<&'static str>,
}

struct Lookup {
    docs: Vec<&'static DiagnosticDoc>,
    suggestions: Vec<&'static str>,
}

fn lookup(code: Option<&str>) -> Lookup {
    let Some(code) = code else {
        return Lookup {
            docs: DIAGNOSTIC_DOCS.iter().collect(),
            suggestions: vec![],
        };
    };
    let docs: Vec<_> = DIAGNOSTIC_DOCS.iter().filter(|d| d.code == code).collect();
    let mut suggestions = vec![];
    if docs.is_empty() {
        suggestions = DIAGNOSTIC_DOCS
            .iter()
            .map(|d| d.code)
            .filter(|x| x.contains(code))
            .collect();
        suggestions.dedup();
        suggestions.truncate(5);
    }
    Lookup { docs, suggestions }
}

pub(crate) fn exec(code: Option<&str>, format: Format) -> Result<bool> {
    let (output, success) = render(code, format)?;
    println!("{output}");
    Ok(success)
}

pub(crate) fn render(code: Option<&str>, format: Format) -> Result<(String, bool)> {
    let Lookup { docs, suggestions } = lookup(code);
    let success = !docs.is_empty();

    match format {
        Format::Json => {
            let report = ExplainReport {
                format_version: 1,
                success,
                entries: docs.into_iter().map(ExplainEntry::from).collect(),
                suggestions,
            };
            let json = serde_json::to_string_pretty(&report).into_diagnostic()?;
            Ok((json, success))
        }
        Format::Pretty => {
            if !success {
                let code = code.unwrap_or_default();
                if suggestions.is_empty() {
                    bail!(
                        "unknown analyzer diagnostic code `{code}`; run `veryl check --explain` to see all codes"
                    );
                }
                bail!(
                    "unknown analyzer diagnostic code `{code}`; did you mean: {}?",
                    suggestions.join(", ")
                );
            }
            let output = if code.is_some() {
                docs.into_iter()
                    .map(format_pretty_entry)
                    .collect::<Vec<_>>()
                    .join("\n\n")
            } else {
                format_pretty_list(&docs)
            };
            Ok((output, true))
        }
    }
}

fn format_pretty_list(docs: &[&DiagnosticDoc]) -> String {
    let width = docs.iter().map(|d| d.code.len()).max().unwrap_or_default();
    docs.iter()
        .map(|d| format!("{:<width$} [{}] {}", d.code, d.severity, d.message))
        .collect::<Vec<_>>()
        .join("\n")
}

fn format_pretty_entry(doc: &DiagnosticDoc) -> String {
    let mut out = format!("{} [{}]\n\n  {}", doc.code, doc.severity, doc.message);
    if !doc.help.is_empty() {
        out.push_str(&format!("\n\nHelp:\n  {}", doc.help));
    }
    if !doc.url.is_empty() {
        out.push_str(&format!("\n\nDocs:\n  {}", doc.url));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Commands, Opt};
    use clap::Parser;

    fn json(code: Option<&str>) -> (serde_json::Value, bool) {
        let (out, success) = render(code, Format::Json).unwrap();
        (serde_json::from_str(&out).unwrap(), success)
    }

    #[test]
    fn explain_known_code() {
        let (out, success) = render(Some("unused_variable"), Format::Pretty).unwrap();
        assert!(success);
        assert!(out.contains("unused_variable [warning]"), "{out}");
        assert!(
            out.contains("02_semantic_error.html#unused_variable"),
            "{out}"
        );
    }

    #[test]
    fn explain_json_output() {
        let (val, success) = json(Some("unused_variable"));
        assert!(success);
        assert_eq!(val["format_version"], 1);
        assert_eq!(val["success"], true);
        assert_eq!(val["entries"][0]["code"], "unused_variable");
        assert_eq!(val["entries"][0]["severity"], "warning");
    }

    #[test]
    fn explain_shared_code_lists_every_diagnostic() {
        let (val, _) = json(Some("last_item_with_define"));
        assert_eq!(val["entries"].as_array().unwrap().len(), 2, "{val}");
    }

    #[test]
    fn explain_without_code_lists_all() {
        let (val, success) = json(None);
        assert!(success);
        assert_eq!(
            val["entries"].as_array().unwrap().len(),
            DIAGNOSTIC_DOCS.len()
        );
    }

    #[test]
    fn explain_unknown_code() {
        let err = render(Some("nonexistent_code_xyz"), Format::Pretty).unwrap_err();
        assert!(err.to_string().contains("unknown analyzer diagnostic code"));

        let (val, success) = json(Some("unused"));
        assert!(!success);
        assert_eq!(val["success"], false);
        assert!(val["entries"].as_array().unwrap().is_empty());
        assert!(
            val["suggestions"]
                .as_array()
                .unwrap()
                .contains(&"unused_variable".into()),
            "{val}"
        );
    }

    #[test]
    fn explain_option_parsing() {
        let explain = |args: &[&str]| match Opt::try_parse_from(args).map(|x| x.command) {
            Ok(Some(Commands::Check(x))) => Ok(x.explain),
            Ok(_) => unreachable!(),
            Err(err) => Err(err.kind()),
        };
        assert_eq!(explain(&["veryl", "check", "--explain"]), Ok(Some(None)));
        assert_eq!(
            explain(&["veryl", "check", "--explain", "unused_variable"]),
            Ok(Some(Some("unused_variable".to_string())))
        );
        assert_eq!(
            explain(&["veryl", "check", "--explain", "x", "--fix"]),
            Err(clap::error::ErrorKind::ArgumentConflict)
        );
        assert_eq!(
            explain(&["veryl", "check", "a.veryl", "--explain", "x"]),
            Err(clap::error::ErrorKind::ArgumentConflict)
        );
    }
}
