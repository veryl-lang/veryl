use std::env;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

fn main() {
    let manifest_dir =
        PathBuf::from(env::var("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR set"));
    let doc_src = manifest_dir.join("../../doc/book/src");
    let summary = doc_src.join("SUMMARY.md");

    // Re-run if the doc submodule is initialized or updated locally.
    println!("cargo:rerun-if-changed={}", summary.display());

    let out_dir = PathBuf::from(env::var("OUT_DIR").expect("OUT_DIR set"));
    let out_file = out_dir.join("bundled_docs.json");

    // Only embed `doc/book/src` when explicitly opted in via
    // `--features mcp-bundled-docs` so default installs stay lean.
    if env::var_os("CARGO_FEATURE_MCP_BUNDLED_DOCS").is_none() || !summary.is_file() {
        fs::write(&out_file, "[]").expect("write empty bundled_docs.json");
        return;
    }

    let mut files = Vec::new();
    collect_markdown(&doc_src, &doc_src, &mut files);
    files.sort();

    let mut json = String::from("[");
    let mut first = true;
    for rel in files {
        let full = doc_src.join(&rel);
        println!("cargo:rerun-if-changed={}", full.display());
        let Ok(content) = fs::read_to_string(&full) else {
            continue;
        };
        if !first {
            json.push(',');
        }
        first = false;
        let rel_posix = rel.replace('\\', "/");
        let title = extract_title(&content, &rel_posix);
        json.push_str("{\"path\":");
        push_json_str(&mut json, &rel_posix);
        json.push_str(",\"title\":");
        push_json_str(&mut json, &title);
        json.push_str(",\"content\":");
        push_json_str(&mut json, &content);
        json.push('}');
    }
    json.push(']');

    fs::write(&out_file, json).expect("write bundled_docs.json");
}

fn collect_markdown(root: &Path, dir: &Path, out: &mut Vec<String>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            collect_markdown(root, &path, out);
        } else if path.extension().is_some_and(|ext| ext == "md")
            && let Ok(rel) = path.strip_prefix(root)
        {
            out.push(rel.to_string_lossy().into_owned());
        }
    }
}

fn extract_title(content: &str, fallback: &str) -> String {
    for line in content.lines() {
        let trimmed = line.trim();
        if let Some(heading) = trimmed.strip_prefix("# ") {
            let h = heading.trim();
            if !h.is_empty() {
                return h.to_string();
            }
        }
    }
    fallback.to_string()
}

fn push_json_str(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}
