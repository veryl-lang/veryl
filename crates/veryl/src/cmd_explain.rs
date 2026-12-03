use crate::{Format, OptExplain};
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

pub struct CmdExplain {
    opt: OptExplain,
}

impl CmdExplain {
    pub fn new(opt: OptExplain) -> Self {
        Self { opt }
    }

    pub fn exec(&self) -> Result<bool> {
        let output = self.render()?;
        println!("{output}");
        Ok(true)
    }

    fn render(&self) -> Result<String> {
        if self.opt.list {
            return self.render_list();
        }

        let Some(code) = self.opt.code.as_deref() else {
            bail!(
                "provide a diagnostic code (e.g. `veryl explain unused_variable`) or pass `--list`"
            );
        };

        let Some(doc) = DIAGNOSTIC_DOCS.iter().find(|d| d.code == code) else {
            let suggestions: Vec<&str> = DIAGNOSTIC_DOCS
                .iter()
                .filter(|d| d.code.contains(code))
                .take(5)
                .map(|d| d.code)
                .collect();
            if suggestions.is_empty() {
                bail!(
                    "unknown diagnostic code `{code}`; run `veryl explain --list` to see all codes"
                );
            } else {
                bail!(
                    "unknown diagnostic code `{code}`; did you mean: {}?",
                    suggestions.join(", ")
                );
            }
        };

        match self.opt.format {
            Format::Json => {
                let entry = ExplainEntry::from(doc);
                serde_json::to_string_pretty(&entry).into_diagnostic()
            }
            Format::Pretty => Ok(format_pretty_entry(doc)),
        }
    }

    fn render_list(&self) -> Result<String> {
        match self.opt.format {
            Format::Json => {
                let entries: Vec<ExplainEntry> =
                    DIAGNOSTIC_DOCS.iter().map(ExplainEntry::from).collect();
                serde_json::to_string_pretty(&entries).into_diagnostic()
            }
            Format::Pretty => {
                let mut lines = Vec::with_capacity(DIAGNOSTIC_DOCS.len());
                for doc in DIAGNOSTIC_DOCS {
                    lines.push(format!(
                        "{:<42} [{}] {}",
                        doc.code, doc.severity, doc.message
                    ));
                }
                Ok(lines.join("\n"))
            }
        }
    }
}

fn format_pretty_entry(doc: &DiagnosticDoc) -> String {
    let mut out = format!("{} [{}]\n\n  {}", doc.code, doc.severity, doc.message);
    if !doc.help.is_empty() {
        out.push_str(&format!("\n\nHelp:\n  {}", doc.help));
    }
    out.push_str(&format!("\n\nDocs:\n  {}", doc.url));
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn explain_known_code() {
        let cmd = CmdExplain::new(OptExplain {
            code: Some("unused_variable".to_string()),
            list: false,
            format: Format::Pretty,
        });
        let out = cmd.render().unwrap();
        assert!(out.contains("unused_variable [warning]"), "{out}");
        assert!(out.contains("Docs:"), "{out}");
    }

    #[test]
    fn explain_json_output() {
        let cmd = CmdExplain::new(OptExplain {
            code: Some("unused_variable".to_string()),
            list: false,
            format: Format::Json,
        });
        let out = cmd.render().unwrap();
        let val: serde_json::Value = serde_json::from_str(&out).unwrap();
        assert_eq!(val["code"], "unused_variable");
        assert_eq!(val["severity"], "warning");
    }

    #[test]
    fn explain_list_succeeds() {
        let cmd = CmdExplain::new(OptExplain {
            code: None,
            list: true,
            format: Format::Pretty,
        });
        let out = cmd.render().unwrap();
        assert!(out.contains("unused_variable"), "{out}");
    }

    #[test]
    fn explain_unknown_code_errors() {
        let cmd = CmdExplain::new(OptExplain {
            code: Some("nonexistent_code_xyz".to_string()),
            list: false,
            format: Format::Pretty,
        });
        let err = cmd.render().unwrap_err();
        assert!(err.to_string().contains("unknown diagnostic code"), "{err}");
    }
}
