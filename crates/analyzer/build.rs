use std::env;
use std::fs;
use std::path::Path;
use syn::meta::ParseNestedMeta;
use syn::parse::ParseStream;
use syn::{Item, LitStr, Variant, parenthesized};

struct Entry {
    code: String,
    severity: String,
    message: String,
    help: String,
    url: String,
}

fn skip_rest(input: ParseStream<'_>) -> syn::Result<()> {
    input.step(|cursor| {
        let mut rest = *cursor;
        while let Some((_, next)) = rest.token_tree() {
            rest = next;
        }
        Ok(((), rest))
    })
}

/// Reads the leading string literal of a `key("...", args...)` item.
fn leading_lit(meta: &ParseNestedMeta) -> syn::Result<String> {
    let content;
    parenthesized!(content in meta.input);
    let lit: LitStr = content.parse()?;
    skip_rest(&content)?;
    Ok(lit.value())
}

fn parse_variant(variant: &Variant) -> syn::Result<Entry> {
    let mut code = None;
    let mut severity = String::from("error");
    let mut help = String::new();
    let mut url = None;
    let mut message = None;

    for attr in &variant.attrs {
        if attr.path().is_ident("diagnostic") {
            attr.parse_nested_meta(|meta| {
                if meta.path.is_ident("code") {
                    let content;
                    parenthesized!(content in meta.input);
                    code = Some(content.parse::<syn::Ident>()?.to_string());
                } else if meta.path.is_ident("severity") {
                    let content;
                    parenthesized!(content in meta.input);
                    let ident: syn::Ident = content.parse()?;
                    severity = match ident.to_string().as_str() {
                        "Error" => "error",
                        "Warning" => "warning",
                        "Advice" => "advice",
                        _ => return Err(syn::Error::new(ident.span(), "unknown severity")),
                    }
                    .to_string();
                } else if meta.path.is_ident("help") {
                    help = leading_lit(&meta)?;
                } else if meta.path.is_ident("url") {
                    url = Some(leading_lit(&meta)?);
                } else {
                    return Err(meta.error("unsupported diagnostic item"));
                }
                Ok(())
            })?;
        } else if attr.path().is_ident("error") {
            message = Some(attr.parse_args_with(|input: ParseStream<'_>| {
                let lit: LitStr = input.parse()?;
                skip_rest(input)?;
                Ok(lit.value())
            })?);
        }
    }

    let missing = |what: &str| syn::Error::new_spanned(&variant.ident, format!("missing {what}"));
    let code = code.ok_or_else(|| missing("diagnostic code"))?;
    let url = url.ok_or_else(|| missing("diagnostic url"))?;
    // A non-empty url is formatted with the code as its only argument.
    if !url.is_empty() && url.matches("{}").count() != 1 {
        return Err(missing("`{}` placeholder for the code in the url"));
    }
    let url = url.replace("{}", &code);
    let message = message.ok_or_else(|| missing("error message"))?;

    Ok(Entry {
        code,
        severity,
        message,
        help,
        url,
    })
}

fn main() {
    println!("cargo:rerun-if-changed=src/analyzer_error.rs");

    let src =
        fs::read_to_string("src/analyzer_error.rs").expect("failed to read src/analyzer_error.rs");
    let file = syn::parse_file(&src).expect("failed to parse src/analyzer_error.rs");

    let analyzer_error = file
        .items
        .iter()
        .find_map(|item| match item {
            Item::Enum(x) if x.ident == "AnalyzerError" => Some(x),
            _ => None,
        })
        .expect("AnalyzerError is not found in src/analyzer_error.rs");

    let mut entries: Vec<Entry> = analyzer_error
        .variants
        .iter()
        .map(|variant| {
            parse_variant(variant).unwrap_or_else(|err| {
                panic!(
                    "failed to read diagnostic metadata of AnalyzerError::{}: {err}",
                    variant.ident
                )
            })
        })
        .collect();

    // Variants sharing a code are all kept, in declaration order.
    entries.sort_by(|a, b| a.code.cmp(&b.code));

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
        out.push_str(&format!(
            "    DiagnosticDoc {{ code: {:?}, severity: {:?}, message: {:?}, help: {:?}, url: {:?} }},\n",
            e.code, e.severity, e.message, e.help, e.url
        ));
    }
    out.push_str("];\n");

    let out_dir = env::var_os("OUT_DIR").expect("OUT_DIR not set");
    let dest = Path::new(&out_dir).join("diagnostic_docs.rs");
    fs::write(dest, out).expect("failed to write diagnostic_docs.rs");
}
