use crate::cmd_build::{CmdBuild, EmitPolicy};
use crate::cmd_check::{CheckReport, CmdCheck, apply_fixes, display_path};
use crate::cmd_fmt::CmdFmt;
use crate::{Format, OptBuild, OptCheck, OptFmt, OptMcp};
use miette::{IntoDiagnostic, Result};
use serde::Serialize;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::io::{self, BufRead, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process::Command;
use veryl_metadata::Metadata;
use veryl_parser::Parser;
use veryl_parser::resource_table;
use veryl_parser::token_range::{TokenExt, TokenRange};
use veryl_parser::veryl_grammar_trait::*;
use veryl_parser::veryl_walker::VerylWalker;

const MCP_PROTOCOL_VERSION: &str = "2024-11-05";
const SUPPORTED_PROTOCOL_VERSIONS: [&str; 3] = ["2025-06-18", "2025-03-26", "2024-11-05"];
const MAX_SAMPLE_LOCATIONS: usize = 3;

/// Tool names, in the order returned by `tools/list`.
const TOOL_NAMES: [&str; 11] = [
    "veryl_check",
    "veryl_fmt",
    "veryl_build",
    "veryl_metadata",
    "veryl_outline",
    "veryl_hierarchy",
    "veryl_repair",
    "veryl_explain",
    "veryl_test",
    "veryl_search_tools",
    "veryl_server_info",
];

/// Tools that do not need a loaded project.
const PROJECT_FREE_TOOLS: [&str; 3] = ["veryl_explain", "veryl_search_tools", "veryl_server_info"];

/// Per-tool usage counters surfaced by `veryl_server_info`.
#[derive(Serialize, Default)]
struct ToolStat {
    calls: u64,
    response_bytes: u64,
    errors: u64,
}

/// Mutable server state threaded through the stdio loop.
#[derive(Default)]
struct McpState {
    protocol_version: String,
    stats: BTreeMap<String, ToolStat>,
}

impl McpState {
    fn negotiated(&self) -> &str {
        if self.protocol_version.is_empty() {
            MCP_PROTOCOL_VERSION
        } else {
            &self.protocol_version
        }
    }

    fn record(&mut self, name: &str, text_len: usize, is_error: bool) {
        let stat = self.stats.entry(name.to_string()).or_default();
        stat.calls += 1;
        stat.response_bytes += text_len as u64;
        if is_error {
            stat.errors += 1;
        }
    }
}

/// Result of one tool execution.
struct ToolOutcome {
    text: String,
    is_error: bool,
}

impl ToolOutcome {
    fn succeeded(text: String) -> Self {
        Self {
            text,
            is_error: false,
        }
    }
}

/// Native Model Context Protocol (MCP) server over stdio.
pub struct CmdMcp {
    _opt: OptMcp,
}

impl CmdMcp {
    pub fn new(opt: OptMcp) -> Self {
        Self { _opt: opt }
    }

    /// Runs the JSON-RPC 2.0 MCP server loop on stdin/stdout until EOF.
    ///
    /// # Errors
    /// Returns an error if reading from stdin or writing to stdout fails.
    pub fn exec(&self) -> Result<bool> {
        let stdin = io::stdin();
        let stdout = io::stdout();
        let mut writer = BufWriter::new(stdout.lock());
        let mut state = McpState::default();

        for line in stdin.lock().lines() {
            let line = line.into_diagnostic()?;
            let trimmed = line.trim();
            if trimmed.is_empty() {
                continue;
            }
            if let Some(response) = handle_line_state(trimmed, &mut state) {
                let encoded = serde_json::to_string(&response).into_diagnostic()?;
                writeln!(writer, "{encoded}").into_diagnostic()?;
                writer.flush().into_diagnostic()?;
            }
        }
        Ok(true)
    }
}

#[cfg(test)]
fn handle_line(line: &str) -> Option<Value> {
    handle_line_state(line, &mut McpState::default())
}

fn handle_line_state(line: &str, state: &mut McpState) -> Option<Value> {
    let req: Value = match serde_json::from_str(line) {
        Ok(v) => v,
        Err(err) => {
            return Some(json_error(
                Value::Null,
                -32700,
                &format!("parse error: {err}"),
            ));
        }
    };

    if !req.is_object() {
        return Some(json_error(
            Value::Null,
            -32600,
            "invalid request: expected a JSON object",
        ));
    }

    // Notifications (objects without `id`) do not receive a response.
    let id = req.get("id")?.clone();

    if req.get("jsonrpc").and_then(Value::as_str) != Some("2.0") {
        return Some(json_error(
            id,
            -32600,
            "invalid request: jsonrpc must be \"2.0\"",
        ));
    }
    let Some(method) = req.get("method").and_then(Value::as_str) else {
        return Some(json_error(
            id,
            -32600,
            "invalid request: method must be a string",
        ));
    };
    let method = method.to_string();
    let params = req.get("params").cloned().unwrap_or(Value::Null);

    let response = match method.as_str() {
        "initialize" => {
            let requested = params.get("protocolVersion").and_then(Value::as_str);
            let negotiated = match requested {
                Some(v) if SUPPORTED_PROTOCOL_VERSIONS.contains(&v) => v.to_string(),
                _ => MCP_PROTOCOL_VERSION.to_string(),
            };
            state.protocol_version = negotiated.clone();
            json_ok(
                id,
                json!({
                    "protocolVersion": negotiated,
                    "capabilities": { "tools": {} },
                    "serverInfo": {
                        "name": "veryl-mcp",
                        "version": env!("CARGO_PKG_VERSION"),
                    },
                    "instructions": "Local stdio server; tools operate only on the given project_dir. Read-only: veryl_check, veryl_metadata, veryl_outline, veryl_hierarchy, veryl_explain, veryl_search_tools, veryl_server_info. Mutating (write project files): veryl_fmt, veryl_build, veryl_repair, veryl_test.",
                }),
            )
        }
        "ping" => json_ok(id, json!({})),
        "tools/list" => {
            if params.get("cursor").is_some() {
                json_error(
                    id,
                    -32602,
                    "invalid params: pagination is not supported, omit cursor",
                )
            } else {
                json_ok(
                    id,
                    json!({ "tools": tool_definitions(state.negotiated() != MCP_PROTOCOL_VERSION) }),
                )
            }
        }
        "tools/call" => {
            let name = params.get("name").and_then(Value::as_str).unwrap_or("");
            let args = params.get("arguments").cloned().unwrap_or(Value::Null);
            if !TOOL_NAMES.contains(&name) {
                json_error(id, -32602, &format!("unknown tool: {name}"))
            } else if let Err(err) = validate_call(name, &args) {
                json_error(id, -32602, &err)
            } else {
                match call_tool(name, &args, state) {
                    Ok(outcome) => {
                        state.record(name, outcome.text.len(), outcome.is_error);
                        json_ok(
                            id,
                            json!({
                                "content": [{ "type": "text", "text": outcome.text }],
                                "isError": outcome.is_error,
                            }),
                        )
                    }
                    Err(err) => {
                        state.record(name, err.len(), true);
                        json_ok(
                            id,
                            json!({
                                "content": [{ "type": "text", "text": err }],
                                "isError": true,
                            }),
                        )
                    }
                }
            }
        }
        _ => json_error(id, -32601, &format!("method not found: {method}")),
    };

    Some(response)
}

/// Validates tool arguments that must be rejected as JSON-RPC `-32602`
/// (unknown/invalid arguments), as opposed to execution failures.
fn validate_call(name: &str, args: &Value) -> Result<(), String> {
    if !args.is_object() && !args.is_null() {
        return Err(format!(
            "invalid params: arguments for {name} must be an object"
        ));
    }
    if !PROJECT_FREE_TOOLS.contains(&name)
        && args.get("project_dir").and_then(Value::as_str).is_none()
    {
        return Err("invalid params: missing required argument `project_dir` (string)".into());
    }
    for flag in ["compact", "snippet", "check"] {
        if let Some(v) = args.get(flag)
            && !v.is_boolean()
        {
            return Err(format!("invalid params: `{flag}` must be a boolean"));
        }
    }
    for num in ["max_diagnostics", "limit"] {
        if let Some(v) = args.get(num)
            && !v.is_u64()
        {
            return Err(format!(
                "invalid params: `{num}` must be a non-negative integer"
            ));
        }
    }
    Ok(())
}

fn json_ok(id: Value, result: Value) -> Value {
    json!({ "jsonrpc": "2.0", "id": id, "result": result })
}

fn json_error(id: Value, code: i64, message: &str) -> Value {
    json!({
        "jsonrpc": "2.0",
        "id": id,
        "error": { "code": code, "message": message },
    })
}

fn tool_definitions(annotated: bool) -> Value {
    let mut tools = json!([
        {
            "name": "veryl_check",
            "description": "Parse and analyze a Veryl project and return structured diagnostics.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "project_dir": { "type": "string", "description": "Directory inside the Veryl project (containing Veryl.toml)." },
                    "compact": { "type": "boolean", "description": "Group repeated diagnostics by (code, severity, message) with a count and up to 3 sample locations." },
                    "snippet": { "type": "boolean", "description": "Attach a 3-line source snippet around each diagnostic location." },
                    "max_diagnostics": { "type": "integer", "minimum": 0, "description": "Cap the number of diagnostics returned; sets truncated_diagnostics when cut." }
                },
                "required": ["project_dir"]
            }
        },
        {
            "name": "veryl_fmt",
            "description": "Format Veryl source files in a project (or check formatting).",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "project_dir": { "type": "string", "description": "Directory inside the Veryl project (containing Veryl.toml)." },
                    "check": { "type": "boolean", "description": "Check formatting without modifying files." }
                },
                "required": ["project_dir"]
            }
        },
        {
            "name": "veryl_build",
            "description": "Generate SystemVerilog from a Veryl project.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "project_dir": { "type": "string", "description": "Directory inside the Veryl project (containing Veryl.toml)." },
                    "check": { "type": "boolean", "description": "Verify generated SystemVerilog matches disk without writing." }
                },
                "required": ["project_dir"]
            }
        },
        {
            "name": "veryl_metadata",
            "description": "Load Veryl.toml metadata and resolved source paths for a project.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "project_dir": { "type": "string", "description": "Directory inside the Veryl project (containing Veryl.toml)." }
                },
                "required": ["project_dir"]
            }
        },
        {
            "name": "veryl_outline",
            "description": "List module, interface, and package declarations with parameters, ports, and line ranges, without file bodies.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "project_dir": { "type": "string", "description": "Directory inside the Veryl project (containing Veryl.toml)." }
                },
                "required": ["project_dir"]
            }
        },
        {
            "name": "veryl_hierarchy",
            "description": "Return the module instantiation hierarchy as an adjacency map (parent module to instantiated modules).",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "project_dir": { "type": "string", "description": "Directory inside the Veryl project (containing Veryl.toml)." }
                },
                "required": ["project_dir"]
            }
        },
        {
            "name": "veryl_repair",
            "description": "Format sources, apply automatic check fixes, then re-check and return the final check report.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "project_dir": { "type": "string", "description": "Directory inside the Veryl project (containing Veryl.toml)." },
                    "compact": { "type": "boolean", "description": "Group repeated diagnostics in the final report." },
                    "snippet": { "type": "boolean", "description": "Attach 3-line source snippets in the final report." },
                    "max_diagnostics": { "type": "integer", "minimum": 0, "description": "Cap the number of diagnostics/groups returned; sets truncated_diagnostics when cut." }
                },
                "required": ["project_dir"]
            }
        },
        {
            "name": "veryl_explain",
            "description": "Explain a diagnostic code (e.g. unused_variable), or list all codes when omitted. Returns entries with message, help, and doc URL, plus suggestions on a miss. No project required.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "code": { "type": "string", "description": "Diagnostic code to explain; omit to list all codes." }
                }
            }
        },
        {
            "name": "veryl_test",
            "description": "Run project tests via `veryl test --format json` (subprocess, so stdout stays pure JSON-RPC) and return the parsed report. Mutating: may write build products.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "project_dir": { "type": "string", "description": "Directory inside the Veryl project (containing Veryl.toml)." },
                    "test": { "type": "string", "description": "Test name filter (substring match), like `veryl test -t`." },
                    "files": { "type": "array", "items": { "type": "string" }, "description": "Optional target files passed to `veryl test`." }
                },
                "required": ["project_dir"]
            }
        },
        {
            "name": "veryl_search_tools",
            "description": "Search tool definitions by keywords in name/description. Use to discover tools without loading every schema.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "query": { "type": "string", "description": "Space-separated keywords; all must match." },
                    "limit": { "type": "integer", "minimum": 1, "description": "Maximum tools returned (default 5)." }
                },
                "required": ["query"]
            }
        },
        {
            "name": "veryl_server_info",
            "description": "Server banner: negotiated protocol version, tool names, and per-tool call/byte/error counters for this session.",
            "inputSchema": { "type": "object", "properties": {} }
        }
    ]);
    if let Some(tools) = tools.as_array_mut() {
        for tool in tools.iter_mut() {
            if let Some(schema) = tool.get_mut("inputSchema") {
                schema["additionalProperties"] = json!(false);
            }
            if annotated && let Some(name) = tool.get("name").and_then(Value::as_str) {
                let annotations = match name {
                    "veryl_fmt" | "veryl_build" | "veryl_repair" | "veryl_test" => json!({
                        "readOnlyHint": false,
                        "destructiveHint": true,
                        "idempotentHint": true,
                        "openWorldHint": false,
                    }),
                    _ => json!({
                        "readOnlyHint": true,
                        "idempotentHint": true,
                        "openWorldHint": false,
                    }),
                };
                tool["annotations"] = annotations;
            }
        }
    }
    tools
}

fn call_tool(
    name: &str,
    args: &Value,
    state: &McpState,
) -> std::result::Result<ToolOutcome, String> {
    match name {
        "veryl_explain" => return tool_explain(args),
        "veryl_server_info" => {
            return Ok(ToolOutcome::succeeded(
                serde_json::to_string_pretty(&server_info_value(state))
                    .map_err(|e| e.to_string())?,
            ));
        }
        "veryl_search_tools" => return tool_search_tools(args),
        _ => {}
    }
    let dir = args
        .get("project_dir")
        .and_then(Value::as_str)
        .ok_or_else(|| "missing required argument `project_dir`".to_string())?;
    let mut metadata = load_metadata(Path::new(dir))?;

    match name {
        "veryl_check" => {
            let compact = args
                .get("compact")
                .and_then(Value::as_bool)
                .unwrap_or(false);
            let snippet = args
                .get("snippet")
                .and_then(Value::as_bool)
                .unwrap_or(false);
            let cmd = CmdCheck::new(OptCheck {
                files: Vec::new(),
                fix: false,
                format: Format::Json,
                format_version: Some(1),
                explain: None,
            });
            let report = cmd.report(&mut metadata);
            let root = metadata.project_path();
            let max_diagnostics = args
                .get("max_diagnostics")
                .and_then(Value::as_u64)
                .map(|n| n as usize);
            let value = check_report_value(&report, &root, compact, snippet, max_diagnostics)?;
            serde_json::to_string_pretty(&value)
                .map(ToolOutcome::succeeded)
                .map_err(|e| e.to_string())
        }
        "veryl_fmt" => {
            let check = args.get("check").and_then(Value::as_bool).unwrap_or(false);
            let cmd = CmdFmt::new(OptFmt {
                files: Vec::new(),
                check,
            });
            let ok = cmd.exec(&mut metadata, true).map_err(|e| e.to_string())?;
            Ok(ToolOutcome {
                text: json!({ "ok": ok, "check": check }).to_string(),
                is_error: check && !ok,
            })
        }
        "veryl_build" => {
            let check = args.get("check").and_then(Value::as_bool).unwrap_or(false);
            let cmd = CmdBuild::new(OptBuild {
                files: Vec::new(),
                check,
                out_dir: None,
            })
            .with_component_build(crate::cmd_test::build_component_manifests);
            let ok = cmd
                .exec(
                    &mut metadata,
                    false,
                    true,
                    None,
                    None,
                    &[],
                    EmitPolicy::Always,
                )
                .map_err(|e| e.to_string())?;
            metadata.save_build_info().map_err(|e| e.to_string())?;
            Ok(ToolOutcome {
                text: json!({ "ok": ok, "check": check }).to_string(),
                is_error: check && !ok,
            })
        }
        "veryl_metadata" => {
            let paths = metadata
                .paths::<&str>(&[], true, true)
                .map_err(|e| e.to_string())?;
            let files: Vec<String> = paths
                .iter()
                .map(|p| p.src.to_string_lossy().into_owned())
                .collect();
            let summary = json!({
                "name": metadata.project.name,
                "version": metadata.project.version.as_ref().map(ToString::to_string),
                "project_path": metadata.project_path().to_string_lossy(),
                "files": files,
            });
            serde_json::to_string_pretty(&summary)
                .map(ToolOutcome::succeeded)
                .map_err(|e| e.to_string())
        }
        "veryl_outline" => {
            let collector = collect_project(&mut metadata)?;
            let limit = args
                .get("limit")
                .and_then(Value::as_u64)
                .map(|n| n as usize);
            let value = match limit {
                Some(limit) if collector.entries.len() > limit => json!({
                    "total": collector.entries.len(),
                    "returned": limit,
                    "entries": collector.entries[..limit].iter().collect::<Vec<_>>(),
                }),
                _ => serde_json::to_value(&collector.entries).map_err(|e| e.to_string())?,
            };
            serde_json::to_string_pretty(&value)
                .map(ToolOutcome::succeeded)
                .map_err(|e| e.to_string())
        }
        "veryl_hierarchy" => {
            let collector = collect_project(&mut metadata)?;
            let value = hierarchy_value(&collector);
            serde_json::to_string_pretty(&value)
                .map(ToolOutcome::succeeded)
                .map_err(|e| e.to_string())
        }
        "veryl_repair" => {
            let compact = args
                .get("compact")
                .and_then(Value::as_bool)
                .unwrap_or(false);
            let snippet = args
                .get("snippet")
                .and_then(Value::as_bool)
                .unwrap_or(false);
            let fmt = CmdFmt::new(OptFmt {
                files: Vec::new(),
                check: false,
            });
            fmt.exec(&mut metadata, true).map_err(|e| e.to_string())?;
            // CmdFmt ran a pass1 analysis; reset the shared symbol table so
            // the check below starts from the same state as `check --fix`.
            veryl_analyzer::Analyzer::new(&metadata).clear();
            let cmd = CmdCheck::new(OptCheck {
                files: Vec::new(),
                fix: false,
                format: Format::Json,
                format_version: Some(1),
                explain: None,
            });
            if let Ok(check_error) = cmd.analyze(&mut metadata, false) {
                apply_fixes(&check_error, &metadata.project_path()).map_err(|e| e.to_string())?;
                veryl_analyzer::Analyzer::new(&metadata).clear();
            }
            let report = cmd.report(&mut metadata);
            let root = metadata.project_path();
            let max_diagnostics = args
                .get("max_diagnostics")
                .and_then(Value::as_u64)
                .map(|n| n as usize);
            let value = check_report_value(&report, &root, compact, snippet, max_diagnostics)?;
            serde_json::to_string_pretty(&value)
                .map(ToolOutcome::succeeded)
                .map_err(|e| e.to_string())
        }
        "veryl_test" => tool_test(&metadata, args),
        _ => Err(format!("unknown tool: {name}")),
    }
}

fn load_metadata(dir: &Path) -> std::result::Result<Metadata, String> {
    let candidate = if dir.is_dir() {
        dir.join("Veryl.toml")
    } else {
        dir.to_path_buf()
    };
    let manifest = Metadata::search_from(&candidate).map_err(|e| e.to_string())?;
    Metadata::load(manifest).map_err(|e| e.to_string())
}

/// Serializes a check report, optionally grouping repeated diagnostics and
/// attaching source snippets. Top-level counts always describe the full,
/// ungrouped diagnostic set.
fn check_report_value(
    report: &CheckReport,
    root: &Path,
    compact: bool,
    snippet: bool,
    max_diagnostics: Option<usize>,
) -> std::result::Result<Value, String> {
    let mut value = serde_json::to_value(report).map_err(|e| e.to_string())?;
    if compact {
        value = compact_diagnostics(&value);
    }
    if snippet {
        attach_snippets(&mut value, root);
    }
    if let Some(max) = max_diagnostics
        && let Some(diagnostics) = value.get_mut("diagnostics").and_then(Value::as_array_mut)
        && diagnostics.len() > max
    {
        let omitted = diagnostics.len() - max;
        diagnostics.truncate(max);
        value["truncated_diagnostics"] = json!(omitted);
    }
    Ok(value)
}

fn server_info_value(state: &McpState) -> Value {
    json!({
        "protocolVersion": state.negotiated(),
        "serverInfo": {
            "name": "veryl-mcp",
            "version": env!("CARGO_PKG_VERSION"),
        },
        "tools": TOOL_NAMES,
        "stats": serde_json::to_value(&state.stats).unwrap_or(Value::Null),
    })
}

fn tool_explain(args: &Value) -> std::result::Result<ToolOutcome, String> {
    let code = args.get("code").and_then(Value::as_str);
    // `render` (not `exec`) so nothing is printed to the JSON-RPC stdout.
    let (rendered, _success) =
        crate::explain::render(code, Format::Json).map_err(|e| e.to_string())?;
    if code.is_none() {
        let parsed: Value = serde_json::from_str(&rendered).map_err(|e| e.to_string())?;
        let codes: Vec<&str> = parsed
            .get("entries")
            .and_then(Value::as_array)
            .map(|entries| {
                entries
                    .iter()
                    .filter_map(|e| e.get("code").and_then(Value::as_str))
                    .collect()
            })
            .unwrap_or_default();
        let value = json!({ "format_version": 1, "count": codes.len(), "codes": codes });
        return Ok(ToolOutcome::succeeded(
            serde_json::to_string_pretty(&value).map_err(|e| e.to_string())?,
        ));
    }
    Ok(ToolOutcome::succeeded(rendered))
}

fn tool_search_tools(args: &Value) -> std::result::Result<ToolOutcome, String> {
    let query = args
        .get("query")
        .and_then(Value::as_str)
        .ok_or_else(|| "missing required argument `query`".to_string())?;
    let limit = args
        .get("limit")
        .and_then(Value::as_u64)
        .unwrap_or(5)
        .clamp(1, 50) as usize;
    let terms: Vec<String> = query
        .to_lowercase()
        .split_whitespace()
        .map(str::to_string)
        .collect();
    let definitions = tool_definitions(false);
    let mut matches = Vec::new();
    if let Some(tools) = definitions.as_array() {
        for tool in tools {
            let haystack = format!(
                "{} {}",
                tool.get("name").and_then(Value::as_str).unwrap_or(""),
                tool.get("description")
                    .and_then(Value::as_str)
                    .unwrap_or(""),
            )
            .to_lowercase();
            if terms.iter().all(|t| haystack.contains(t)) {
                matches.push(tool.clone());
                if matches.len() >= limit {
                    break;
                }
            }
        }
    }
    let value = json!({ "query": query, "matches": matches.len(), "tools": matches });
    Ok(ToolOutcome::succeeded(
        serde_json::to_string_pretty(&value).map_err(|e| e.to_string())?,
    ))
}

/// Runs `veryl test` as a subprocess (argv only, no shell).
///
/// `CmdTest::exec` prints the JSON report itself, so calling it in-process
/// would corrupt the JSON-RPC stream on stdout.
fn tool_test(metadata: &Metadata, args: &Value) -> std::result::Result<ToolOutcome, String> {
    let exe = veryl_exe()?;
    let mut cmd = Command::new(exe);
    cmd.arg("test")
        .arg("--format")
        .arg("json")
        .arg("--format-version")
        .arg("1");
    if let Some(filter) = args.get("test").and_then(Value::as_str) {
        cmd.arg("-t").arg(filter);
    }
    if let Some(files) = args.get("files").and_then(Value::as_array) {
        for file in files {
            if let Some(file) = file.as_str() {
                cmd.arg(file);
            }
        }
    }
    let output = cmd
        .current_dir(metadata.project_path())
        .output()
        .map_err(|e| format!("failed to run `veryl test`: {e}"))?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let Some(start) = stdout.find('{') else {
        return Err(format!(
            "`veryl test` produced no JSON report ({}).\nstdout tail: {}\nstderr tail: {}",
            output.status,
            tail(&stdout, 2000),
            tail(&stderr, 2000),
        ));
    };
    let report: Value = serde_json::from_str(&stdout[start..])
        .map_err(|e| format!("failed to parse `veryl test` report: {e}"))?;
    Ok(ToolOutcome {
        text: serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?,
        is_error: !output.status.success(),
    })
}

/// Locates the `veryl` CLI binary to spawn for `veryl_test`.
///
/// Under `cargo test`, `current_exe()` is the test harness in
/// `target/<profile>/deps/`; the CLI binary sits one directory up.
fn veryl_exe() -> std::result::Result<PathBuf, String> {
    if let Some(path) = option_env!("CARGO_BIN_EXE_veryl") {
        return Ok(PathBuf::from(path));
    }
    let exe = std::env::current_exe()
        .map_err(|e| format!("cannot locate veryl executable: {e}"))?;
    if exe.parent().and_then(|p| p.file_name()) == Some(std::ffi::OsStr::new("deps"))
        && let Some(profile_dir) = exe.parent().and_then(|p| p.parent())
    {
        let mut candidate = profile_dir.join("veryl");
        if let Some(ext) = exe.extension() {
            candidate.set_extension(ext);
        }
        if candidate.exists() {
            return Ok(candidate);
        }
    }
    Ok(exe)
}

fn tail(s: &str, max: usize) -> &str {
    if s.len() <= max {
        return s;
    }
    let mut idx = s.len() - max;
    while !s.is_char_boundary(idx) {
        idx += 1;
    }
    &s[idx..]
}

/// Groups diagnostics by (code, severity, message), preserving first-seen
/// order. Each group carries a `count` and up to `MAX_SAMPLE_LOCATIONS`
/// sample locations.
fn compact_diagnostics(value: &Value) -> Value {
    let Some(diagnostics) = value.get("diagnostics").and_then(Value::as_array) else {
        return value.clone();
    };
    let mut groups: Vec<Value> = Vec::new();
    let mut index_by_key: HashMap<(String, String, String), usize> = HashMap::new();
    for diag in diagnostics {
        let key = (
            diag.get("code")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_string(),
            diag.get("severity")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_string(),
            diag.get("message")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_string(),
        );
        let idx = if let Some(&idx) = index_by_key.get(&key) {
            idx
        } else {
            let idx = groups.len();
            groups.push(Value::Null);
            index_by_key.insert(key.clone(), idx);
            idx
        };
        if groups[idx].is_null() {
            let mut group = json!({
                "severity": key.1,
                "message": key.2,
                "count": 0,
                "locations": [],
            });
            if !key.0.is_empty() {
                group["code"] = Value::String(key.0.clone());
            }
            for field in ["help", "url"] {
                if let Some(field_value) = diag.get(field) {
                    group[field] = field_value.clone();
                }
            }
            groups[idx] = group;
        }
        let group = &mut groups[idx];
        group["count"] = json!(group["count"].as_u64().unwrap_or(0) + 1);
        let mut location = json!({});
        for field in ["path", "line", "column"] {
            if let Some(field_value) = diag.get(field) {
                location[field] = field_value.clone();
            }
        }
        if let Some(locations) = group["locations"].as_array_mut()
            && locations.len() < MAX_SAMPLE_LOCATIONS
        {
            locations.push(location);
        }
    }
    let mut out = value.clone();
    out["diagnostics"] = Value::Array(groups);
    out
}

fn attach_snippets(value: &mut Value, root: &Path) {
    let mut cache: HashMap<String, String> = HashMap::new();
    let Some(diagnostics) = value.get_mut("diagnostics").and_then(Value::as_array_mut) else {
        return;
    };
    for diag in diagnostics.iter_mut() {
        if let Some(locations) = diag.get_mut("locations").and_then(Value::as_array_mut) {
            for location in locations.iter_mut() {
                attach_snippet(location, root, &mut cache);
            }
        } else {
            attach_snippet(diag, root, &mut cache);
        }
    }
}

fn attach_snippet(target: &mut Value, root: &Path, cache: &mut HashMap<String, String>) {
    let Some(path) = target.get("path").and_then(Value::as_str) else {
        return;
    };
    let Some(line) = target.get("line").and_then(Value::as_u64) else {
        return;
    };
    if let Some(snippet) = source_snippet(cache, root, path, line as usize) {
        target["snippet"] = Value::String(snippet);
    }
}

/// Returns the diagnostic line plus one line of context on each side.
fn source_snippet(
    cache: &mut HashMap<String, String>,
    root: &Path,
    path: &str,
    line: usize,
) -> Option<String> {
    if line == 0 {
        return None;
    }
    let content = cache
        .entry(path.to_string())
        .or_insert_with(|| fs::read_to_string(root.join(path)).unwrap_or_default());
    let lines: Vec<&str> = content.lines().collect();
    let start = line.saturating_sub(2);
    if start >= lines.len() {
        return None;
    }
    let end = (line + 1).min(lines.len());
    let snippet = lines[start..end].join("\n");
    if snippet.is_empty() {
        None
    } else {
        Some(snippet)
    }
}

#[derive(Serialize)]
struct OutlinePort {
    name: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    direction: Option<String>,
}

#[derive(Serialize)]
struct OutlineEntry {
    kind: &'static str,
    name: String,
    path: String,
    start_line: u32,
    end_line: u32,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    parameters: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    ports: Vec<OutlinePort>,
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum CollectMode {
    #[default]
    None,
    Parameters,
    Ports,
}

#[derive(Default)]
struct OutlineCollector {
    entries: Vec<OutlineEntry>,
    hierarchy: BTreeMap<String, BTreeSet<String>>,
    current_path: String,
    current_module: Vec<String>,
    mode: CollectMode,
}

impl OutlineCollector {
    fn push_entry(&mut self, kind: &'static str, name: String, range: &TokenRange) {
        self.entries.push(OutlineEntry {
            kind,
            name,
            path: self.current_path.clone(),
            start_line: range.beg.line,
            end_line: range.end.line,
            parameters: Vec::new(),
            ports: Vec::new(),
        });
    }

    fn push_parameter(&mut self, name: String) {
        if self.mode != CollectMode::Parameters || name.is_empty() {
            return;
        }
        if let Some(entry) = self.entries.last_mut() {
            entry.parameters.push(name);
        }
    }
}

impl VerylWalker for OutlineCollector {
    fn module_declaration(&mut self, arg: &ModuleDeclaration) {
        let name = identifier_text(&arg.identifier);
        self.push_entry("module", name.clone(), &arg.range());
        self.current_module.push(name);
        self.module(&arg.module);
        self.identifier(&arg.identifier);
        if let Some(x) = &arg.module_declaration_opt {
            self.mode = CollectMode::Parameters;
            self.with_generic_parameter(&x.with_generic_parameter);
            self.mode = CollectMode::None;
        }
        if let Some(x) = &arg.module_declaration_opt0 {
            self.r#for(&x.r#for);
            self.scoped_identifier(&x.scoped_identifier);
        }
        if let Some(x) = &arg.module_declaration_opt1 {
            self.mode = CollectMode::Parameters;
            self.with_parameter(&x.with_parameter);
            self.mode = CollectMode::None;
        }
        if let Some(x) = &arg.module_declaration_opt2 {
            self.mode = CollectMode::Ports;
            self.port_declaration(&x.port_declaration);
            self.mode = CollectMode::None;
        }
        self.l_brace(&arg.l_brace);
        for x in &arg.module_declaration_list {
            self.module_group(&x.module_group);
        }
        self.r_brace(&arg.r_brace);
        self.current_module.pop();
    }

    fn interface_declaration(&mut self, arg: &InterfaceDeclaration) {
        let name = identifier_text(&arg.identifier);
        self.push_entry("interface", name, &arg.range());
        self.interface(&arg.interface);
        self.identifier(&arg.identifier);
        if let Some(x) = &arg.interface_declaration_opt {
            self.mode = CollectMode::Parameters;
            self.with_generic_parameter(&x.with_generic_parameter);
            self.mode = CollectMode::None;
        }
        if let Some(x) = &arg.interface_declaration_opt0 {
            self.r#for(&x.r#for);
            self.scoped_identifier(&x.scoped_identifier);
        }
        if let Some(x) = &arg.interface_declaration_opt1 {
            self.mode = CollectMode::Parameters;
            self.with_parameter(&x.with_parameter);
            self.mode = CollectMode::None;
        }
        self.l_brace(&arg.l_brace);
        for x in &arg.interface_declaration_list {
            self.interface_group(&x.interface_group);
        }
        self.r_brace(&arg.r_brace);
    }

    fn package_declaration(&mut self, arg: &PackageDeclaration) {
        let name = identifier_text(&arg.identifier);
        self.push_entry("package", name, &arg.range());
        self.package(&arg.package);
        self.identifier(&arg.identifier);
        if let Some(x) = &arg.package_declaration_opt {
            self.mode = CollectMode::Parameters;
            self.with_generic_parameter(&x.with_generic_parameter);
            self.mode = CollectMode::None;
        }
        if let Some(x) = &arg.package_declaration_opt0 {
            self.r#for(&x.r#for);
            self.scoped_identifier(&x.scoped_identifier);
        }
        self.l_brace(&arg.l_brace);
        for x in &arg.package_declaration_list {
            self.package_group(&x.package_group);
        }
        self.r_brace(&arg.r_brace);
    }

    fn with_parameter_item(&mut self, arg: &WithParameterItem) {
        self.push_parameter(identifier_text(&arg.identifier));
    }

    fn with_generic_parameter_item(&mut self, arg: &WithGenericParameterItem) {
        self.push_parameter(identifier_text(&arg.identifier));
    }

    fn port_declaration_item(&mut self, arg: &PortDeclarationItem) {
        if self.mode != CollectMode::Ports {
            return;
        }
        let name = identifier_text(&arg.identifier);
        if name.is_empty() {
            return;
        }
        let direction = match &*arg.port_declaration_item_group {
            PortDeclarationItemGroup::PortTypeConcrete(x) => {
                Some(x.port_type_concrete.direction.to_string())
            }
            PortDeclarationItemGroup::PortTypeAbstract(_) => None,
        };
        if let Some(entry) = self.entries.last_mut() {
            entry.ports.push(OutlinePort { name, direction });
        }
    }

    fn inst_declaration(&mut self, arg: &InstDeclaration) {
        let Some(parent) = self.current_module.last() else {
            return;
        };
        let child = scoped_identifier_text(&arg.component_instantiation.scoped_identifier);
        if !child.is_empty() {
            self.hierarchy
                .entry(parent.clone())
                .or_default()
                .insert(child);
        }
    }
}

fn identifier_text(identifier: &Identifier) -> String {
    resource_table::get_str_value(identifier.text()).unwrap_or_default()
}

fn scoped_identifier_text(arg: &ScopedIdentifier) -> String {
    let mut parts = Vec::new();
    match &*arg.scoped_identifier_group {
        ScopedIdentifierGroup::DollarIdentifier(x) => {
            parts.push(
                resource_table::get_str_value(
                    x.dollar_identifier.dollar_identifier_token.token.text,
                )
                .unwrap_or_default(),
            );
        }
        ScopedIdentifierGroup::IdentifierScopedIdentifierOpt(x) => {
            parts.push(identifier_text(&x.identifier));
        }
    }
    for x in &arg.scoped_identifier_list {
        parts.push(identifier_text(&x.identifier));
    }
    parts
        .into_iter()
        .filter(|x| !x.is_empty())
        .collect::<Vec<_>>()
        .join("::")
}

fn collect_project(metadata: &mut Metadata) -> std::result::Result<OutlineCollector, String> {
    let paths = metadata
        .paths::<&str>(&[], true, false)
        .map_err(|e| e.to_string())?;
    let root = metadata.project_path();
    let mut collector = OutlineCollector::default();
    for path in &paths {
        let input = fs::read_to_string(&path.src)
            .map_err(|e| format!("failed to read {}: {e}", path.src.to_string_lossy()))?;
        let parser = Parser::parse(&input, &path.src)
            .map_err(|e| format!("failed to parse {}: {e}", path.src.to_string_lossy()))?;
        collector.current_path = display_path(&path.src, &root);
        collector.veryl(&parser.veryl);
    }
    Ok(collector)
}

fn hierarchy_value(collector: &OutlineCollector) -> Value {
    let mut map: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for entry in &collector.entries {
        if entry.kind == "module" {
            map.entry(entry.name.clone()).or_default();
        }
    }
    for (parent, children) in &collector.hierarchy {
        map.entry(parent.clone())
            .or_default()
            .extend(children.iter().cloned());
    }
    serde_json::to_value(map).unwrap_or(Value::Null)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use tempfile::TempDir;

    #[test]
    fn mcp_initialize_and_tools_list() {
        let init = handle_line(r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#)
            .expect("initialize returns response");
        assert_eq!(init["result"]["protocolVersion"], MCP_PROTOCOL_VERSION);
        assert_eq!(init["result"]["serverInfo"]["name"], "veryl-mcp");

        let list = handle_line(r#"{"jsonrpc":"2.0","id":2,"method":"tools/list"}"#)
            .expect("tools/list returns response");
        let tools = list["result"]["tools"].as_array().unwrap();
        assert_eq!(tools.len(), TOOL_NAMES.len());
        let names: Vec<&str> = tools.iter().map(|x| x["name"].as_str().unwrap()).collect();
        for expected in [
            "veryl_check",
            "veryl_fmt",
            "veryl_build",
            "veryl_metadata",
            "veryl_outline",
            "veryl_hierarchy",
            "veryl_repair",
            "veryl_explain",
            "veryl_test",
            "veryl_search_tools",
            "veryl_server_info",
        ] {
            assert!(names.contains(&expected), "missing tool {expected}");
        }
        let check = tools.iter().find(|x| x["name"] == "veryl_check").unwrap();
        let properties = &check["inputSchema"]["properties"];
        assert!(properties.get("compact").is_some());
        assert!(properties.get("snippet").is_some());
    }

    #[test]
    fn mcp_notification_returns_none_and_unknown_method_errors() {
        assert!(handle_line(r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#).is_none());
        let err = handle_line(r#"{"jsonrpc":"2.0","id":3,"method":"unknown/method"}"#).unwrap();
        assert_eq!(err["error"]["code"], -32601);
    }

    #[test]
    fn mcp_check_and_metadata_tools_work_on_project() {
        let dir = TempDir::new().unwrap();
        fs::create_dir_all(dir.path().join("src")).unwrap();
        fs::write(
            dir.path().join("Veryl.toml"),
            "[project]\nname = \"mcp_test\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
        fs::write(dir.path().join("src").join("top.veryl"), "module Top {}\n").unwrap();

        let proj = dir.path().to_string_lossy().replace('\\', "\\\\");
        let meta_req = format!(
            r#"{{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{{"name":"veryl_metadata","arguments":{{"project_dir":"{proj}"}}}}}}"#
        );
        let meta_resp = handle_line(&meta_req).unwrap();
        assert_eq!(meta_resp["result"]["isError"], false);
        let meta_text = meta_resp["result"]["content"][0]["text"].as_str().unwrap();
        assert!(meta_text.contains("mcp_test"), "{meta_text}");

        let chk_req = format!(
            r#"{{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{{"name":"veryl_check","arguments":{{"project_dir":"{proj}"}}}}}}"#
        );
        let chk_resp = handle_line(&chk_req).unwrap();
        assert_eq!(chk_resp["result"]["isError"], false);
        let chk_text = chk_resp["result"]["content"][0]["text"].as_str().unwrap();
        let report: Value = serde_json::from_str(chk_text).unwrap();
        assert_eq!(report["success"], true);
    }

    fn make_project(files: &[(&str, &str)]) -> TempDir {
        let dir = TempDir::new().unwrap();
        fs::create_dir_all(dir.path().join("src")).unwrap();
        fs::write(
            dir.path().join("Veryl.toml"),
            "[project]\nname = \"mcp_test\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
        for (name, source) in files {
            fs::write(dir.path().join("src").join(name), source).unwrap();
        }
        dir
    }

    fn call_tool_json(name: &str, dir: &TempDir, extra: Value) -> Value {
        let mut args = json!({ "project_dir": dir.path().to_string_lossy() });
        if let Value::Object(map) = extra {
            args.as_object_mut().unwrap().extend(map);
        }
        let text = call_tool(name, &args, &McpState::default()).unwrap().text;
        serde_json::from_str(&text).unwrap()
    }

    #[test]
    fn compact_diagnostics_groups_repeated_diagnostics() {
        let mut diagnostics = Vec::new();
        for line in 1..=4 {
            diagnostics.push(json!({
                "code": "undefined_identifier",
                "severity": "error",
                "message": "undefined identifier",
                "path": "src/a.veryl",
                "line": line,
                "column": 2,
            }));
        }
        diagnostics.push(json!({
            "code": "other_code",
            "severity": "warning",
            "message": "something else",
            "path": "src/b.veryl",
            "line": 9,
            "column": 1,
        }));
        let report = json!({
            "format_version": 1,
            "success": false,
            "error_count": 4,
            "warning_count": 1,
            "diagnostics": diagnostics,
        });

        let compact = compact_diagnostics(&report);
        let groups = compact["diagnostics"].as_array().unwrap();
        assert_eq!(groups.len(), 2);
        assert_eq!(groups[0]["code"], "undefined_identifier");
        assert_eq!(groups[0]["count"], 4);
        let locations = groups[0]["locations"].as_array().unwrap();
        assert_eq!(locations.len(), 3);
        assert_eq!(locations[0]["line"], 1);
        assert_eq!(locations[2]["line"], 3);
        assert_eq!(groups[1]["count"], 1);
        assert_eq!(compact["error_count"], 4);
        assert_eq!(compact["warning_count"], 1);
    }

    #[test]
    fn check_compact_groups_repeated_diagnostics_across_files() {
        let dir = make_project(&[
            (
                "a.veryl",
                "module ModuleA {\n    let _a: logic = undefined_x;\n}\n",
            ),
            (
                "b.veryl",
                "module ModuleB {\n    let _b: logic = undefined_x;\n}\n",
            ),
        ]);
        let report = call_tool_json("veryl_check", &dir, json!({ "compact": true }));
        let groups = report["diagnostics"].as_array().unwrap();
        assert_eq!(groups.len(), 1, "{report}");
        assert_eq!(groups[0]["code"], "undefined_identifier");
        assert_eq!(groups[0]["count"], 2);
        assert_eq!(groups[0]["locations"].as_array().unwrap().len(), 2);
        assert_eq!(report["error_count"], 2);
    }

    #[test]
    fn check_snippet_attaches_source_context() {
        let dir = make_project(&[(
            "a.veryl",
            "module ModuleA {\n    let _a: logic = undefined_x;\n}\n",
        )]);
        let report = call_tool_json("veryl_check", &dir, json!({ "snippet": true }));
        let snippet = report["diagnostics"][0]["snippet"].as_str().unwrap();
        assert!(snippet.contains("module ModuleA"), "{snippet}");
        assert!(snippet.contains("undefined_x"), "{snippet}");
        assert_eq!(snippet.lines().count(), 3, "{snippet}");
    }

    #[test]
    fn check_compact_snippet_attaches_snippets_to_sample_locations() {
        let dir = make_project(&[(
            "a.veryl",
            "module ModuleA {\n    let _a: logic = undefined_x;\n}\n",
        )]);
        let report = call_tool_json(
            "veryl_check",
            &dir,
            json!({ "compact": true, "snippet": true }),
        );
        let snippet = report["diagnostics"][0]["locations"][0]["snippet"]
            .as_str()
            .unwrap();
        assert!(snippet.contains("undefined_x"), "{snippet}");
    }

    const OUTLINE_SOURCE: &str = "\
package PkgA {
    const C: u32 = 1;
}
interface IfA {
    var v: logic;
}
module Sub (
    o: output logic,
) {
    assign o = 1'b0;
}
module Top #(
    param W: u32 = 8,
) (
    clk: input  logic,
    o  : output logic,
) {
    inst u_sub: Sub (o);
}
";

    #[test]
    fn outline_lists_declarations_with_parameters_and_ports() {
        let dir = make_project(&[("a.veryl", OUTLINE_SOURCE)]);
        let outline = call_tool_json("veryl_outline", &dir, json!({}));
        let entries = outline.as_array().unwrap();
        assert_eq!(entries.len(), 4, "{outline}");

        assert_eq!(entries[0]["kind"], "package");
        assert_eq!(entries[0]["name"], "PkgA");
        assert_eq!(entries[0]["path"], "src/a.veryl");

        assert_eq!(entries[1]["kind"], "interface");
        assert_eq!(entries[1]["name"], "IfA");

        assert_eq!(entries[2]["kind"], "module");
        assert_eq!(entries[2]["name"], "Sub");
        assert_eq!(entries[2]["ports"][0]["name"], "o");
        assert_eq!(entries[2]["ports"][0]["direction"], "output");

        let top = &entries[3];
        assert_eq!(top["kind"], "module");
        assert_eq!(top["name"], "Top");
        assert_eq!(top["start_line"], 12);
        assert_eq!(top["parameters"][0], "W");
        assert_eq!(top["ports"].as_array().unwrap().len(), 2);
        assert_eq!(top["ports"][0]["name"], "clk");
        assert_eq!(top["ports"][0]["direction"], "input");
        assert_eq!(top["ports"][1]["name"], "o");
        assert_eq!(top["ports"][1]["direction"], "output");
    }

    #[test]
    fn hierarchy_maps_parent_modules_to_instantiated_modules() {
        let dir = make_project(&[("a.veryl", OUTLINE_SOURCE)]);
        let hierarchy = call_tool_json("veryl_hierarchy", &dir, json!({}));
        assert_eq!(hierarchy["Top"], json!(["Sub"]), "{hierarchy}");
        assert_eq!(hierarchy["Sub"], json!([]), "{hierarchy}");
        assert!(hierarchy.get("PkgA").is_none(), "{hierarchy}");
    }

    #[test]
    fn repair_formats_applies_fixes_and_rechecks() {
        let dir = make_project(&[("a.veryl", "module ModuleA {\n    let a: logic = 0;\n}\n")]);
        let report = call_tool_json("veryl_repair", &dir, json!({}));
        assert_eq!(report["success"], true, "{report}");
        let content = fs::read_to_string(dir.path().join("src").join("a.veryl")).unwrap();
        assert!(content.contains("let _a: logic = 0;"), "{content}");
    }

    #[test]
    fn negotiation_echoes_2025_and_gates_annotations() {
        let mut state = McpState::default();
        let init = handle_line_state(
            r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-03-26"}}"#,
            &mut state,
        )
        .unwrap();
        assert_eq!(init["result"]["protocolVersion"], "2025-03-26");
        let list = handle_line_state(
            r#"{"jsonrpc":"2.0","id":2,"method":"tools/list"}"#,
            &mut state,
        )
        .unwrap();
        let check = list["result"]["tools"]
            .as_array()
            .unwrap()
            .iter()
            .find(|x| x["name"] == "veryl_check")
            .unwrap();
        assert_eq!(check["annotations"]["readOnlyHint"], true);
        assert_eq!(check["inputSchema"]["additionalProperties"], false);

        let list24 = handle_line(r#"{"jsonrpc":"2.0","id":2,"method":"tools/list"}"#).unwrap();
        let check24 = list24["result"]["tools"]
            .as_array()
            .unwrap()
            .iter()
            .find(|x| x["name"] == "veryl_check")
            .unwrap();
        assert!(check24.get("annotations").is_none());
    }

    #[test]
    fn unknown_tool_and_bad_args_are_invalid_params() {
        let err = handle_line(
            r#"{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"veryl_nope","arguments":{}}}"#,
        )
        .unwrap();
        assert_eq!(err["error"]["code"], -32602);

        let missing = handle_line(
            r#"{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"veryl_check","arguments":{}}}"#,
        )
        .unwrap();
        assert_eq!(missing["error"]["code"], -32602, "{missing}");

        let bad_type = handle_line(
            r#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"veryl_check","arguments":{"project_dir":".","compact":"yes"}}}"#,
        )
        .unwrap();
        assert_eq!(bad_type["error"]["code"], -32602, "{bad_type}");
    }

    #[test]
    fn explain_tool_hit_and_list() {
        let hit = call_tool(
            "veryl_explain",
            &json!({"code": "unused_variable"}),
            &McpState::default(),
        )
        .unwrap();
        let value: Value = serde_json::from_str(&hit.text).unwrap();
        assert_eq!(value["success"], true, "{value}");
        assert_eq!(value["entries"][0]["code"], "unused_variable");

        let all = call_tool("veryl_explain", &json!({}), &McpState::default()).unwrap();
        let value: Value = serde_json::from_str(&all.text).unwrap();
        assert!(value["count"].as_u64().unwrap() > 10, "{value}");
        assert!(
            value["codes"]
                .as_array()
                .unwrap()
                .iter()
                .any(|c| c == "unused_variable"),
            "{value}"
        );
    }

    #[test]
    fn search_tools_finds_by_keyword() {
        let out = call_tool(
            "veryl_search_tools",
            &json!({"query": "explain diagnostic"}),
            &McpState::default(),
        )
        .unwrap();
        let value: Value = serde_json::from_str(&out.text).unwrap();
        assert!(
            value["tools"]
                .as_array()
                .unwrap()
                .iter()
                .any(|t| t["name"] == "veryl_explain"),
            "{value}"
        );
    }

    #[test]
    fn server_info_counts_calls() {
        let dir = make_project(&[("a.veryl", "module ModuleA {}\n")]);
        let proj = dir.path().to_string_lossy().replace('\\', "\\\\");
        let mut state = McpState::default();
        let chk = format!(
            r#"{{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{{"name":"veryl_check","arguments":{{"project_dir":"{proj}"}}}}}}"#
        );
        let resp = handle_line_state(&chk, &mut state).unwrap();
        assert_eq!(resp["result"]["isError"], false);

        let info_req = r#"{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"veryl_server_info","arguments":{}}}"#;
        let resp = handle_line_state(info_req, &mut state).unwrap();
        let text = resp["result"]["content"][0]["text"].as_str().unwrap();
        let info: Value = serde_json::from_str(text).unwrap();
        assert_eq!(info["stats"]["veryl_check"]["calls"], 1, "{info}");
        assert!(
            info["stats"]["veryl_check"]["response_bytes"]
                .as_u64()
                .unwrap()
                > 0
        );
    }

    #[test]
    fn check_max_diagnostics_truncates_with_count() {
        let dir = make_project(&[(
            "a.veryl",
            "module ModuleA {\n    let _a: logic = undefined_x;\n    let _b: logic = undefined_y;\n}\n",
        )]);
        let report = call_tool_json("veryl_check", &dir, json!({"max_diagnostics": 1}));
        assert_eq!(
            report["diagnostics"].as_array().unwrap().len(),
            1,
            "{report}"
        );
        assert_eq!(report["truncated_diagnostics"], 1, "{report}");
        assert_eq!(report["error_count"], 2);
    }

    #[test]
    fn test_tool_runs_native_test() {
        let source = "\
module Dut (i: input logic<8>, o: output logic<8>) { assign o = i; }
#[test(test_dut)]
module test_dut {
    inst clk: $tb::clock_gen;
    var i: logic<8>;
    var o: logic<8>;
    inst dut: Dut (i, o);
    initial {
        i = 8'd3;
        clk.next();
        $assert(o == 8'd3);
        $finish();
    }
}
";
        let dir = make_project(&[("a.veryl", source)]);
        fs::write(
            dir.path().join("Veryl.toml"),
            "[project]\nname = \"mcp_test\"\nversion = \"0.1.0\"\n\
             [build]\nclock_type = \"posedge\"\nreset_type = \"async_low\"\nsources = [\"src\"]\n",
        )
        .unwrap();
        let out = call_tool(
            "veryl_test",
            &json!({"project_dir": dir.path().to_string_lossy()}),
            &McpState::default(),
        )
        .unwrap();
        let value: Value = serde_json::from_str(&out.text).unwrap();
        assert!(!out.is_error, "{value}");
        assert_eq!(value["passed"], 1, "{value}");
        assert_eq!(value["failed"], 0, "{value}");
    }
}
