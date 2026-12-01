use std::env;
use std::fs;
use std::path::Path;
use syn::parse::ParseStream;
use syn::{Item, LitStr, parenthesized};

struct Entry {
    code: String,
    severity: String,
    message: String,
    help: String,
}

fn consume_remaining(input: ParseStream<'_>) -> syn::Result<()> {
    input.step(|cursor| {
        let mut rest = *cursor;
        while let Some((_, next)) = rest.token_tree() {
            rest = next;
        }
        Ok(((), rest))
    })
}

fn parse_diagnostic_attr(
    attr: &syn::Attribute,
    code: &mut String,
    severity: &mut String,
    help: &mut String,
) {
    let _ = attr.parse_nested_meta(|meta| {
        if meta.path.is_ident("code") {
            let content;
            parenthesized!(content in meta.input);
            if let Ok(ident) = content.parse::<syn::Ident>() {
                *code = ident.to_string();
            } else {
                consume_remaining(&content)?;
            }
        } else if meta.path.is_ident("severity") {
            let content;
            parenthesized!(content in meta.input);
            if let Ok(ident) = content.parse::<syn::Ident>() {
                *severity = ident.to_string().to_lowercase();
            } else {
                consume_remaining(&content)?;
            }
        } else if meta.path.is_ident("help") {
            let content;
            parenthesized!(content in meta.input);
            if let Ok(lit) = content.parse::<LitStr>() {
                *help = lit.value();
            }
            consume_remaining(&content)?;
        } else if meta.input.peek(syn::token::Paren) {
            let content;
            parenthesized!(content in meta.input);
            consume_remaining(&content)?;
        }
        Ok(())
    });
}

fn parse_error_attr(attr: &syn::Attribute) -> Option<String> {
    attr.parse_args_with(|input: ParseStream<'_>| {
        let lit: LitStr = input.parse()?;
        consume_remaining(input)?;
        Ok(lit.value())
    })
    .ok()
}

fn main() {
    println!("cargo:rerun-if-changed=src/analyzer_error.rs");

    let src =
        fs::read_to_string("src/analyzer_error.rs").expect("failed to read src/analyzer_error.rs");
    let file = syn::parse_file(&src).expect("failed to parse src/analyzer_error.rs");

    let mut entries = Vec::new();
    for item in &file.items {
        let Item::Enum(en) = item else {
            continue;
        };
        if en.ident != "AnalyzerError" {
            continue;
        }
        for variant in &en.variants {
            let mut code = String::new();
            let mut severity = String::from("error");
            let mut help = String::new();
            let mut message = String::new();

            for attr in &variant.attrs {
                if attr.path().is_ident("diagnostic") {
                    parse_diagnostic_attr(attr, &mut code, &mut severity, &mut help);
                } else if attr.path().is_ident("error")
                    && let Some(msg) = parse_error_attr(attr)
                {
                    message = msg;
                }
            }

            if !code.is_empty() {
                entries.push(Entry {
                    code,
                    severity,
                    message,
                    help,
                });
            }
        }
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
