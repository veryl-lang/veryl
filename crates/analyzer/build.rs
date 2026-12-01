use std::env;
use std::fs;
use std::path::Path;

struct Entry {
    code: String,
    severity: String,
    message: String,
    help: String,
}

fn find_balanced_parens(src: &str, open_idx: usize) -> Option<(usize, &str)> {
    let bytes = src.as_bytes();
    let mut i = open_idx + 1;
    let mut depth = 1usize;
    let mut in_str = false;
    let mut escape = false;

    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            if escape {
                escape = false;
            } else if b == b'\\' {
                escape = true;
            } else if b == b'"' {
                in_str = false;
            }
        } else {
            match b {
                b'"' => in_str = true,
                b'(' => depth += 1,
                b')' => {
                    depth -= 1;
                    if depth == 0 {
                        return Some((i + 1, &src[open_idx + 1..i]));
                    }
                }
                _ => {}
            }
        }
        i += 1;
    }
    None
}

fn extract_ident_arg(body: &str, key: &str) -> Option<String> {
    let needle = format!("{key}(");
    let idx = body.find(&needle)?;
    let (_, inner) = find_balanced_parens(body, idx + key.len())?;
    Some(inner.trim().to_string())
}

fn extract_first_string_literal(s: &str) -> Option<String> {
    let start = s.find('"')?;
    let bytes = s.as_bytes();
    let mut i = start + 1;
    let mut out = String::new();
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\\' && i + 1 < bytes.len() {
            let next = bytes[i + 1];
            match next {
                b'n' => out.push('\n'),
                b't' => out.push('\t'),
                b'r' => out.push('\r'),
                b'\\' => out.push('\\'),
                b'"' => out.push('"'),
                _ => {
                    out.push('\\');
                    out.push(next as char);
                }
            }
            i += 2;
        } else if b == b'"' {
            return Some(out);
        } else {
            let ch = s[i..].chars().next()?;
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    None
}

fn extract_help(body: &str) -> String {
    let Some(idx) = body.find("help(") else {
        return String::new();
    };
    let Some((_, inner)) = find_balanced_parens(body, idx + 4) else {
        return String::new();
    };
    extract_first_string_literal(inner).unwrap_or_default()
}

fn main() {
    println!("cargo:rerun-if-changed=src/analyzer_error.rs");

    let src =
        fs::read_to_string("src/analyzer_error.rs").expect("failed to read src/analyzer_error.rs");

    let mut entries = Vec::new();
    let mut pos = 0usize;

    while let Some(rel) = src[pos..].find("#[diagnostic(") {
        let diag_start = pos + rel;
        let open_paren = diag_start + "#[diagnostic".len();
        let Some((diag_end, diag_body)) = find_balanced_parens(&src, open_paren) else {
            break;
        };

        let code = extract_ident_arg(diag_body, "code").unwrap_or_default();
        let severity = extract_ident_arg(diag_body, "severity")
            .unwrap_or_else(|| "Error".to_string())
            .to_lowercase();
        let help = extract_help(diag_body);

        let rest = &src[diag_end..];
        let message = if let Some(err_rel) = rest.find("#[error(") {
            // Only pair with #[error(...)] before the next #[diagnostic(
            let next_diag = rest.find("#[diagnostic(").unwrap_or(usize::MAX);
            if err_rel < next_diag {
                let err_open = diag_end + err_rel + "#[error".len();
                find_balanced_parens(&src, err_open)
                    .and_then(|(_, inner)| extract_first_string_literal(inner))
                    .unwrap_or_default()
            } else {
                String::new()
            }
        } else {
            String::new()
        };

        if !code.is_empty() {
            entries.push(Entry {
                code,
                severity,
                message,
                help,
            });
        }

        pos = diag_end;
    }

    entries.sort_by(|a, b| a.code.cmp(&b.code));
    entries.dedup_by(|a, b| a.code == b.code);

    let mut out = String::from(
        "#[derive(Debug, Clone, Copy, PartialEq, Eq)]\n\
         pub struct DiagnosticDoc {\n\
         \x20   pub code: &'static str,\n\
         \x20   pub severity: &'static str,\n\
         \x20   pub message: &'static str,\n\
         \x20   pub help: &'static str,\n\
         \x20   pub url: &'static str,\n\
         }\n\n\
         pub const DIAGNOSTIC_DOCS: &[DiagnosticDoc] = &[\n",
    );

    for e in &entries {
        let url = format!(
            "https://doc.veryl-lang.org/book/07_appendix/02_semantic_error.html#{}",
            e.code
        );
        out.push_str(&format!(
            "    DiagnosticDoc {{ code: {:?}, severity: {:?}, message: {:?}, help: {:?}, url: {:?} }},\n",
            e.code, e.severity, e.message, e.help, url
        ));
    }
    out.push_str("];\n");

    let out_dir = env::var_os("OUT_DIR").expect("OUT_DIR not set");
    let dest = Path::new(&out_dir).join("diagnostic_docs.rs");
    fs::write(dest, out).expect("failed to write diagnostic_docs.rs");
}
