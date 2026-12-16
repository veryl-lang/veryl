//! Embedded Veryl reference book lookup for `veryl mcp`.
//!
//! Uses `rust-embed` (with `compression` and `allow_missing = true`) to bundle
//! `doc/book/src/*.md` into the binary when the `doc` submodule is present.
//! Builds without the submodule (such as from crates.io) cleanly produce an
//! empty documentation set and direct users to <https://doc.veryl-lang.org>.

use rust_embed::RustEmbed;
use serde_json::{Value, json};
use std::sync::OnceLock;

const DOCS_URL: &str = "https://doc.veryl-lang.org";
const WEB_BOOK_BASE: &str = "https://doc.veryl-lang.org/book";
const DOC_URI_PREFIX: &str = "veryl://doc/";

#[derive(RustEmbed)]
#[folder = "../../doc/book/src"]
#[include = "*.md"]
#[allow_missing = true]
struct BookDocs;

#[derive(Clone, Debug)]
pub(crate) struct DocPage {
    pub(crate) path: String,
    pub(crate) title: String,
    pub(crate) content: String,
}

#[derive(Clone, Debug)]
pub(crate) struct DocListing {
    pub(crate) path: String,
    pub(crate) title: String,
    pub(crate) uri: String,
    pub(crate) web_url: String,
}

fn bundled_pages() -> &'static [DocPage] {
    static PAGES: OnceLock<Vec<DocPage>> = OnceLock::new();
    PAGES.get_or_init(|| {
        let mut paths: Vec<String> = BookDocs::iter().map(|p| p.replace('\\', "/")).collect();
        paths.sort();
        paths
            .into_iter()
            .filter_map(|path| {
                let file = BookDocs::get(&path)?;
                let content = std::str::from_utf8(file.data.as_ref()).ok()?.to_string();
                let title = extract_heading_title(&content, &path);
                Some(DocPage {
                    path,
                    title,
                    content,
                })
            })
            .collect()
    })
}

pub(crate) fn doc_uri(rel_path: &str) -> String {
    format!("{DOC_URI_PREFIX}{rel_path}")
}

pub(crate) fn web_url(rel_path: &str) -> String {
    if rel_path.eq_ignore_ascii_case("SUMMARY.md") {
        format!("{WEB_BOOK_BASE}/")
    } else if let Some(stem) = rel_path.strip_suffix(".md") {
        format!("{WEB_BOOK_BASE}/{stem}.html")
    } else {
        format!("{WEB_BOOK_BASE}/{rel_path}")
    }
}

/// Normalizes a user- or URI-supplied relative doc path and rejects traversal.
pub(crate) fn normalize_doc_path(raw: &str) -> Result<String, String> {
    let mut s = raw.trim().replace('\\', "/");
    if let Some(rest) = s.strip_prefix(DOC_URI_PREFIX) {
        s = rest.to_string();
    }
    while let Some(rest) = s.strip_prefix("./") {
        s = rest.to_string();
    }
    let trimmed = s.trim_start_matches('/').trim();
    if trimmed.is_empty() {
        return Err("empty documentation path".to_string());
    }
    let with_ext = if trimmed.ends_with(".md") {
        trimmed.to_string()
    } else {
        format!("{trimmed}.md")
    };
    let parts: Vec<&str> = with_ext.split('/').collect();
    if parts
        .iter()
        .any(|p| p.is_empty() || *p == "." || *p == "..")
    {
        return Err(format!("invalid documentation path `{raw}`"));
    }
    Ok(parts.join("/"))
}

fn extract_heading_title(content: &str, fallback: &str) -> String {
    for line in content.lines() {
        let trimmed = line.trim();
        if let Some(h) = trimmed.strip_prefix("# ") {
            let h = h.trim();
            if !h.is_empty() {
                return h.to_string();
            }
        }
    }
    fallback.to_string()
}

pub(crate) fn list_doc_listings() -> Vec<DocListing> {
    bundled_pages()
        .iter()
        .map(|p| DocListing {
            uri: doc_uri(&p.path),
            web_url: web_url(&p.path),
            path: p.path.clone(),
            title: p.title.clone(),
        })
        .collect()
}

pub(crate) fn get_doc_page(raw_path: &str) -> Result<DocPage, String> {
    let rel = normalize_doc_path(raw_path)?;
    let pages = bundled_pages();
    if pages.is_empty() {
        return Err(format!(
            "Veryl documentation is not bundled in this build; see {DOCS_URL}"
        ));
    }
    pages
        .iter()
        .find(|p| p.path == rel)
        .cloned()
        .ok_or_else(|| {
            format!("documentation page `{rel}` was not found in the bundled book; see {DOCS_URL}")
        })
}

fn score_page(page: &DocPage, terms: &[String], phrase: &str) -> u32 {
    let title_lower = page.title.to_ascii_lowercase();
    let path_lower = page.path.to_ascii_lowercase();
    let body_lower = page.content.to_ascii_lowercase();

    let mut matched_terms = 0usize;
    let mut score = 0u32;

    if !phrase.is_empty() {
        if title_lower.contains(phrase) {
            score += 120;
        }
        if path_lower.contains(phrase) {
            score += 80;
        }
        if body_lower.contains(phrase) {
            score += 40;
        }
    }

    let headings_lower: Vec<String> = page
        .content
        .lines()
        .filter(|l| l.trim_start().starts_with('#'))
        .map(|l| l.to_ascii_lowercase())
        .collect();

    for term in terms {
        let mut hit = false;
        if title_lower.contains(term.as_str()) {
            score += 35;
            hit = true;
        }
        if path_lower.contains(term.as_str()) {
            score += 20;
            hit = true;
        }
        if headings_lower.iter().any(|h| h.contains(term.as_str())) {
            score += 20;
            hit = true;
        }
        let body_hits = body_lower.matches(term.as_str()).take(8).count() as u32;
        if body_hits > 0 {
            score += 6 + body_hits * 2;
            hit = true;
        }
        if hit {
            matched_terms += 1;
        }
    }

    if matched_terms == 0 {
        return 0;
    }
    if matched_terms == terms.len() && terms.len() > 1 {
        score += 40;
    }
    score
}

fn excerpt_for(content: &str, terms: &[String]) -> String {
    for line in content.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let lower = trimmed.to_ascii_lowercase();
        if terms.iter().any(|t| lower.contains(t.as_str())) {
            return truncate_chars(trimmed, 240);
        }
    }
    let fallback: String = content
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .take(3)
        .collect::<Vec<_>>()
        .join(" ");
    truncate_chars(&fallback, 240)
}

fn truncate_chars(s: &str, max_chars: usize) -> String {
    let mut chars = s.chars();
    let head: String = chars.by_ref().take(max_chars).collect();
    if chars.next().is_some() {
        format!("{head}...")
    } else {
        head
    }
}

pub(crate) fn search_pages(pages: &[DocPage], query: &str, limit: usize) -> Vec<Value> {
    let phrase = query.trim().to_ascii_lowercase();
    let terms: Vec<String> = phrase.split_whitespace().map(str::to_string).collect();
    let mut ranked: Vec<(u32, &DocPage)> = pages
        .iter()
        .filter_map(|p| {
            let s = score_page(p, &terms, &phrase);
            (s > 0).then_some((s, p))
        })
        .collect();
    ranked.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.path.cmp(&b.1.path)));
    ranked.truncate(limit);
    ranked
        .into_iter()
        .map(|(score, p)| {
            json!({
                "path": p.path,
                "title": p.title,
                "uri": doc_uri(&p.path),
                "web_url": web_url(&p.path),
                "score": score,
                "excerpt": excerpt_for(&p.content, &terms),
            })
        })
        .collect()
}

pub(crate) fn tool_search_docs(args: &Value) -> Result<String, String> {
    let query = args
        .get("query")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .ok_or_else(|| "missing required argument `query`".to_string())?;
    let limit = args
        .get("limit")
        .and_then(Value::as_u64)
        .unwrap_or(5)
        .clamp(1, 20) as usize;

    let pages = bundled_pages();
    if pages.is_empty() {
        let payload = json!({
            "query": query,
            "bundled": false,
            "doc_url": DOCS_URL,
            "message": format!("Veryl documentation is not bundled in this build. Browse online at {DOCS_URL}"),
            "count": 0,
            "results": [],
        });
        return serde_json::to_string_pretty(&payload).map_err(|e| e.to_string());
    }

    let results = search_pages(pages, query, limit);
    let payload = json!({
        "query": query,
        "bundled": true,
        "doc_url": DOCS_URL,
        "indexed_pages": pages.len(),
        "count": results.len(),
        "results": results,
    });
    serde_json::to_string_pretty(&payload).map_err(|e| e.to_string())
}

pub(crate) fn tool_get_doc(args: &Value) -> Result<String, String> {
    let raw_path = args
        .get("path")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .unwrap_or("SUMMARY.md");
    let max_chars = args
        .get("max_chars")
        .and_then(Value::as_u64)
        .map(|n| n as usize);

    let pages = bundled_pages();
    if pages.is_empty() {
        let rel = normalize_doc_path(raw_path)?;
        let payload = json!({
            "path": rel,
            "bundled": false,
            "doc_url": DOCS_URL,
            "web_url": web_url(&rel),
            "message": format!("Veryl documentation is not bundled in this build. Browse online at {DOCS_URL}"),
        });
        return serde_json::to_string_pretty(&payload).map_err(|e| e.to_string());
    }

    let page = get_doc_page(raw_path)?;
    let (content, truncated) = match max_chars {
        Some(max) => {
            let total_chars = page.content.chars().count();
            if total_chars > max {
                (page.content.chars().take(max).collect::<String>(), true)
            } else {
                (page.content.clone(), false)
            }
        }
        None => (page.content.clone(), false),
    };

    let payload = json!({
        "path": page.path,
        "title": page.title,
        "uri": doc_uri(&page.path),
        "doc_url": DOCS_URL,
        "web_url": web_url(&page.path),
        "bundled": true,
        "truncated": truncated,
        "content": content,
    });
    serde_json::to_string_pretty(&payload).map_err(|e| e.to_string())
}
