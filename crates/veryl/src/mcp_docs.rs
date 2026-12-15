//! Hybrid offline-bundled + live-synced documentation engine for `veryl mcp`.
//!
//! Resolution order for any lookup:
//! 1. Local OS cache (`veryl_path::cache_path().join("doc")` or `VERYL_DOC_CACHE_DIR`),
//!    synced on demand from `veryl-lang/doc` `main` (`book/src/`).
//! 2. Compile-time bundled docs (`OUT_DIR/bundled_docs.json`), populated automatically
//!    when the `doc` submodule is present at build time (empty otherwise so builds
//!    without submodules always succeed).

use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

const DEFAULT_RAW_BASE: &str = "https://raw.githubusercontent.com/veryl-lang/doc/main/book/src";
const WEB_BOOK_BASE: &str = "https://doc.veryl-lang.org/book";
const DOC_URI_PREFIX: &str = "veryl://doc/";
const CACHE_TTL_SECS: u64 = 24 * 60 * 60;
const HTTP_TIMEOUT: Duration = Duration::from_secs(15);
const BUNDLED_DOCS_JSON: &str = include_str!(concat!(env!("OUT_DIR"), "/bundled_docs.json"));

#[derive(Clone, Debug, Deserialize, Serialize)]
pub(crate) struct BundledDoc {
    pub(crate) path: String,
    pub(crate) title: String,
    pub(crate) content: String,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
struct CacheManifest {
    synced_at_epoch_s: u64,
    source: String,
    pages: Vec<ManifestEntry>,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
struct ManifestEntry {
    path: String,
    title: String,
}

#[derive(Clone, Debug)]
pub(crate) struct DocPage {
    pub(crate) path: String,
    pub(crate) title: String,
    pub(crate) content: String,
    pub(crate) source: &'static str,
}

#[derive(Clone, Debug, Serialize)]
pub(crate) struct DocListing {
    pub(crate) path: String,
    pub(crate) title: String,
    pub(crate) uri: String,
    pub(crate) web_url: String,
    pub(crate) source: &'static str,
}

fn bundled_docs() -> &'static [BundledDoc] {
    static CACHE: OnceLock<Vec<BundledDoc>> = OnceLock::new();
    CACHE.get_or_init(|| serde_json::from_str(BUNDLED_DOCS_JSON).unwrap_or_default())
}

fn doc_cache_dir() -> Option<PathBuf> {
    if let Ok(custom) = std::env::var("VERYL_DOC_CACHE_DIR") {
        let trimmed = custom.trim();
        if !trimmed.is_empty() {
            return Some(PathBuf::from(trimmed));
        }
    }
    Some(veryl_path::cache_path().join("doc"))
}

fn raw_doc_base() -> String {
    std::env::var("VERYL_DOC_RAW_BASE")
        .ok()
        .map(|s| s.trim().trim_end_matches('/').to_string())
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| DEFAULT_RAW_BASE.to_string())
}

fn is_offline_forced() -> bool {
    std::env::var("VERYL_DOC_OFFLINE")
        .ok()
        .is_some_and(|v| matches!(v.trim().to_ascii_lowercase().as_str(), "1" | "true" | "yes"))
}

fn now_epoch_secs() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0)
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

fn cache_manifest_path(cache_dir: &Path) -> PathBuf {
    cache_dir.join("manifest.json")
}

fn cache_page_path(cache_dir: &Path, rel: &str) -> PathBuf {
    let mut p = cache_dir.join("pages");
    for seg in rel.split('/') {
        p.push(seg);
    }
    p
}

fn read_manifest(cache_dir: &Path) -> Option<CacheManifest> {
    let text = fs::read_to_string(cache_manifest_path(cache_dir)).ok()?;
    serde_json::from_str(&text).ok()
}

fn is_manifest_fresh(manifest: &CacheManifest) -> bool {
    now_epoch_secs().saturating_sub(manifest.synced_at_epoch_s) < CACHE_TTL_SECS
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

/// Parses mdBook `SUMMARY.md` lines such as `- [Module](./04_code_examples/01_module.md)`.
fn parse_summary_links(summary: &str) -> Vec<ManifestEntry> {
    let mut out = vec![ManifestEntry {
        path: "SUMMARY.md".to_string(),
        title: "Summary".to_string(),
    }];
    let mut seen = BTreeMap::new();
    seen.insert("SUMMARY.md".to_string(), ());

    for line in summary.lines() {
        let Some(open_br) = line.find('[') else {
            continue;
        };
        let rest = &line[open_br + 1..];
        let Some(close_br) = rest.find("](") else {
            continue;
        };
        let title = rest[..close_br].trim();
        let after_paren = &rest[close_br + 2..];
        let Some(close_paren) = after_paren.find(')') else {
            continue;
        };
        let raw_link = after_paren[..close_paren].trim();
        if let Ok(path) = normalize_doc_path(raw_link)
            && !seen.contains_key(&path)
        {
            seen.insert(path.clone(), ());
            out.push(ManifestEntry {
                path,
                title: if title.is_empty() {
                    "Untitled".to_string()
                } else {
                    title.to_string()
                },
            });
        }
    }
    out
}

/// Runs blocking HTTP work on a dedicated non-Tokio OS thread so
/// `reqwest::blocking::Client` never drops an inner runtime inside a Tokio context.
fn run_off_tokio<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> Result<T, String> {
    std::thread::spawn(f)
        .join()
        .map_err(|_| "HTTP worker thread panicked".to_string())
}

fn build_http_client() -> Result<reqwest::blocking::Client, String> {
    reqwest::blocking::Client::builder()
        .timeout(HTTP_TIMEOUT)
        .user_agent(concat!("veryl-mcp/", env!("CARGO_PKG_VERSION")))
        .build()
        .map_err(|e| format!("failed to build HTTP client: {e}"))
}

fn fetch_url_text(url: String) -> Result<String, String> {
    run_off_tokio(move || {
        let client = build_http_client()?;
        let resp = client
            .get(&url)
            .send()
            .and_then(|r| r.error_for_status())
            .map_err(|e| format!("failed fetching {url}: {e}"))?;
        resp.text()
            .map_err(|e| format!("failed reading {url}: {e}"))
    })?
}

fn fetch_many_pages(base: String, paths: Vec<String>) -> Result<Vec<(String, String)>, String> {
    run_off_tokio(move || {
        let client = build_http_client()?;
        let mut fetched = Vec::with_capacity(paths.len());
        if !paths.is_empty() {
            let workers = std::thread::available_parallelism()
                .map(|n| n.get().clamp(1, 4))
                .unwrap_or(2)
                .min(paths.len());
            let chunk_size = paths.len().div_ceil(workers);
            std::thread::scope(|s| {
                let handles: Vec<_> = paths
                    .chunks(chunk_size)
                    .map(|chunk| {
                        let client_ref = &client;
                        let base_ref = &base;
                        s.spawn(move || {
                            let mut out = Vec::with_capacity(chunk.len());
                            for path in chunk {
                                let url = format!("{base_ref}/{path}");
                                if let Ok(resp) = client_ref
                                    .get(&url)
                                    .send()
                                    .and_then(|r| r.error_for_status())
                                    && let Ok(text) = resp.text()
                                {
                                    out.push((path.clone(), text));
                                }
                            }
                            out
                        })
                    })
                    .collect();
                for h in handles {
                    if let Ok(part) = h.join() {
                        fetched.extend(part);
                    }
                }
            });
        }
        Ok(fetched)
    })?
}

fn sync_from_remote_in(
    force: bool,
    cache_dir: Option<&Path>,
    offline: bool,
) -> (Option<CacheManifest>, Option<String>) {
    let Some(cache_dir) = cache_dir else {
        return (
            None,
            Some("unable to resolve OS cache directory".to_string()),
        );
    };
    let existing = read_manifest(cache_dir);
    if !force
        && let Some(ref m) = existing
        && is_manifest_fresh(m)
        && !m.pages.is_empty()
    {
        return (Some(m.clone()), None);
    }
    if offline {
        return (
            existing,
            Some("live doc sync skipped because VERYL_DOC_OFFLINE is set".to_string()),
        );
    }

    let base = raw_doc_base();
    let summary_url = format!("{base}/SUMMARY.md");
    let summary_text = match fetch_url_text(summary_url) {
        Ok(t) => t,
        Err(e) => return (existing, Some(e)),
    };

    let entries = parse_summary_links(&summary_text);
    if entries.is_empty() {
        return (
            existing,
            Some("SUMMARY.md contained no valid chapter links".to_string()),
        );
    }

    let mut fetched: Vec<(String, String)> = vec![("SUMMARY.md".to_string(), summary_text)];
    let fetch_targets: Vec<String> = entries
        .iter()
        .filter(|e| e.path != "SUMMARY.md")
        .map(|e| e.path.clone())
        .collect();
    if let Ok(pages) = fetch_many_pages(base.clone(), fetch_targets) {
        fetched.extend(pages);
    } else if existing.is_some() {
        return (
            existing,
            Some("failed initializing HTTP client for live doc sync".to_string()),
        );
    }

    let mut saved_paths = BTreeMap::new();
    for (rel, body) in &fetched {
        let dest = cache_page_path(cache_dir, rel);
        if let Some(parent) = dest.parent()
            && fs::create_dir_all(parent).is_ok()
            && fs::write(&dest, body).is_ok()
        {
            saved_paths.insert(rel.clone(), ());
        }
    }

    let manifest = CacheManifest {
        synced_at_epoch_s: now_epoch_secs(),
        source: base,
        pages: entries
            .into_iter()
            .filter(|e| saved_paths.contains_key(&e.path))
            .collect(),
    };
    if let Ok(json_text) = serde_json::to_string_pretty(&manifest) {
        let _ = fs::create_dir_all(cache_dir);
        let _ = fs::write(cache_manifest_path(cache_dir), json_text);
    }

    let warning = if manifest.pages.len() <= 1 {
        Some("synced SUMMARY.md only; chapter pages could not be saved".to_string())
    } else {
        None
    };
    (Some(manifest), warning)
}

fn load_cached_pages(cache_dir: &Path) -> Vec<DocPage> {
    let Some(manifest) = read_manifest(cache_dir) else {
        return Vec::new();
    };
    let mut pages = Vec::with_capacity(manifest.pages.len());
    for entry in manifest.pages {
        if let Ok(content) = fs::read_to_string(cache_page_path(cache_dir, &entry.path)) {
            pages.push(DocPage {
                path: entry.path,
                title: entry.title,
                content,
                source: "live_cache",
            });
        }
    }
    pages
}

fn load_bundled_pages() -> Vec<DocPage> {
    bundled_docs()
        .iter()
        .map(|d| DocPage {
            path: d.path.clone(),
            title: d.title.clone(),
            content: d.content.clone(),
            source: "release_bundled",
        })
        .collect()
}

fn resolve_corpus_in(
    sync: bool,
    cache_dir: Option<&Path>,
    offline: bool,
) -> (Vec<DocPage>, Option<u64>, Option<String>) {
    let mut warning = None;
    if sync {
        let (_, w) = sync_from_remote_in(true, cache_dir, offline);
        warning = w;
    }

    if let Some(cache_dir) = cache_dir {
        let cached = load_cached_pages(cache_dir);
        if !cached.is_empty() {
            let synced_at = read_manifest(cache_dir).map(|m| m.synced_at_epoch_s);
            return (cached, synced_at, warning);
        }
    }

    let bundled = load_bundled_pages();
    if !bundled.is_empty() {
        return (bundled, None, warning);
    }

    if !sync && !offline {
        let (_, w) = sync_from_remote_in(false, cache_dir, offline);
        if warning.is_none() {
            warning = w;
        }
        if let Some(cache_dir) = cache_dir {
            let cached = load_cached_pages(cache_dir);
            if !cached.is_empty() {
                let synced_at = read_manifest(cache_dir).map(|m| m.synced_at_epoch_s);
                return (cached, synced_at, warning);
            }
        }
    }

    (Vec::new(), None, warning)
}

pub(crate) fn list_doc_listings() -> Vec<DocListing> {
    list_doc_listings_in(doc_cache_dir().as_deref())
}

pub(crate) fn list_doc_listings_in(cache_dir: Option<&Path>) -> Vec<DocListing> {
    if let Some(cache_dir) = cache_dir
        && let Some(manifest) = read_manifest(cache_dir)
        && !manifest.pages.is_empty()
    {
        return manifest
            .pages
            .into_iter()
            .filter(|e| cache_page_path(cache_dir, &e.path).is_file())
            .map(|e| DocListing {
                uri: doc_uri(&e.path),
                web_url: web_url(&e.path),
                path: e.path,
                title: e.title,
                source: "live_cache",
            })
            .collect();
    }

    bundled_docs()
        .iter()
        .map(|d| DocListing {
            uri: doc_uri(&d.path),
            web_url: web_url(&d.path),
            path: d.path.clone(),
            title: d.title.clone(),
            source: "release_bundled",
        })
        .collect()
}

pub(crate) fn get_doc_page(
    raw_path: &str,
    sync: bool,
) -> Result<(DocPage, Option<String>), String> {
    get_doc_page_in(
        raw_path,
        sync,
        doc_cache_dir().as_deref(),
        is_offline_forced(),
    )
}

pub(crate) fn get_doc_page_in(
    raw_path: &str,
    sync: bool,
    cache_dir: Option<&Path>,
    offline: bool,
) -> Result<(DocPage, Option<String>), String> {
    let rel = normalize_doc_path(raw_path)?;
    let mut warning = None;
    if sync {
        let (_, w) = sync_from_remote_in(true, cache_dir, offline);
        warning = w;
    }

    if let Some(cache_dir) = cache_dir {
        let disk_path = cache_page_path(cache_dir, &rel);
        if let Ok(content) = fs::read_to_string(&disk_path) {
            let title = read_manifest(cache_dir)
                .and_then(|m| m.pages.into_iter().find(|p| p.path == rel).map(|p| p.title))
                .unwrap_or_else(|| extract_heading_title(&content, &rel));
            return Ok((
                DocPage {
                    path: rel,
                    title,
                    content,
                    source: "live_cache",
                },
                warning,
            ));
        }
    }

    if let Some(bundled) = bundled_docs().iter().find(|d| d.path == rel) {
        return Ok((
            DocPage {
                path: bundled.path.clone(),
                title: bundled.title.clone(),
                content: bundled.content.clone(),
                source: "release_bundled",
            },
            warning,
        ));
    }

    if !offline {
        let url = format!("{}/{rel}", raw_doc_base());
        match fetch_url_text(url) {
            Ok(content) => {
                if let Some(cache_dir) = cache_dir {
                    let dest = cache_page_path(cache_dir, &rel);
                    if let Some(parent) = dest.parent() {
                        let _ = fs::create_dir_all(parent);
                        let _ = fs::write(&dest, &content);
                    }
                }
                let title = extract_heading_title(&content, &rel);
                return Ok((
                    DocPage {
                        path: rel,
                        title,
                        content,
                        source: "live_fetch",
                    },
                    warning,
                ));
            }
            Err(extra) => {
                warning = Some(match warning {
                    Some(prev) => format!("{prev}; {extra}"),
                    None => extra,
                });
            }
        }
    }

    let hint = warning.map(|w| format!(" ({w})")).unwrap_or_default();
    Err(format!(
        "documentation page `{rel}` not found in cache or release bundle{hint}"
    ))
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

pub(crate) fn tool_search_docs(args: &Value) -> Result<String, String> {
    tool_search_docs_in(args, doc_cache_dir().as_deref(), is_offline_forced())
}

pub(crate) fn tool_search_docs_in(
    args: &Value,
    cache_dir: Option<&Path>,
    offline: bool,
) -> Result<String, String> {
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
    let sync = args.get("sync").and_then(Value::as_bool).unwrap_or(false);

    let (pages, synced_at, warning) = resolve_corpus_in(sync, cache_dir, offline);
    let phrase = query.to_ascii_lowercase();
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

    let source = pages.first().map(|p| p.source).unwrap_or("none");
    let results: Vec<Value> = ranked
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
        .collect();

    let payload = json!({
        "query": query,
        "source": source,
        "indexed_pages": pages.len(),
        "synced_at_epoch_s": synced_at,
        "warning": warning,
        "count": results.len(),
        "results": results,
    });
    serde_json::to_string_pretty(&payload).map_err(|e| e.to_string())
}

pub(crate) fn tool_get_doc(args: &Value) -> Result<String, String> {
    tool_get_doc_in(args, doc_cache_dir().as_deref(), is_offline_forced())
}

pub(crate) fn tool_get_doc_in(
    args: &Value,
    cache_dir: Option<&Path>,
    offline: bool,
) -> Result<String, String> {
    let raw_path = args
        .get("path")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .unwrap_or("SUMMARY.md");
    let sync = args.get("sync").and_then(Value::as_bool).unwrap_or(false);
    let max_chars = args
        .get("max_chars")
        .and_then(Value::as_u64)
        .map(|n| n as usize);

    let (page, warning) = get_doc_page_in(raw_path, sync, cache_dir, offline)?;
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
        "web_url": web_url(&page.path),
        "source": page.source,
        "truncated": truncated,
        "warning": warning,
        "content": content,
    });
    serde_json::to_string_pretty(&payload).map_err(|e| e.to_string())
}
