use crate::cmd_build::{CmdBuild, EmitPolicy};
use crate::cmd_check::{CheckReport, CmdCheck, apply_fixes, display_path};
use crate::cmd_fmt::CmdFmt;
use crate::{Format, OptBuild, OptCheck, OptFmt, OptMcp};
use miette::{IntoDiagnostic, Result};
use rmcp::handler::server::ServerHandler;
use rmcp::model::{
    CallToolRequestParams, CallToolResponse, CallToolResult, ContentBlock, Implementation,
    InitializeRequestParams, InitializeResult, ListResourceTemplatesResult, ListResourcesResult,
    ListToolsResult, PaginatedRequestParams, ProtocolVersion, ReadResourceRequestParams,
    ReadResourceResponse, ReadResourceResult, Resource, ResourceContents, ResourceTemplate,
    ServerCapabilities, ServerConfig, TextContent, Tool, ToolAnnotations,
};
use rmcp::service::{RequestContext, RoleServer, ServiceExt};
use rmcp::{ErrorData as McpError, transport::io::stdio};
use serde::Serialize;
use serde_json::{Map, Value, json};
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Arc, Mutex};
use veryl_metadata::Metadata;
use veryl_parser::Parser;
use veryl_parser::resource_table;
use veryl_parser::token_range::{TokenExt, TokenRange};
use veryl_parser::veryl_grammar_trait::*;
use veryl_parser::veryl_walker::VerylWalker;

const MAX_SAMPLE_LOCATIONS: usize = 3;

/// Tool names, in the order returned by `tools/list`.
const TOOL_NAMES: [&str; 14] = [
    "veryl_check",
    "veryl_fmt",
    "veryl_build",
    "veryl_metadata",
    "veryl_outline",
    "veryl_hierarchy",
    "veryl_context",
    "veryl_repair",
    "veryl_explain",
    "veryl_search_docs",
    "veryl_get_doc",
    "veryl_test",
    "veryl_search_tools",
    "veryl_server_info",
];

/// Tools that do not need a loaded project.
const PROJECT_FREE_TOOLS: [&str; 5] = [
    "veryl_explain",
    "veryl_search_docs",
    "veryl_get_doc",
    "veryl_search_tools",
    "veryl_server_info",
];

/// Per-tool usage counters surfaced by `veryl_server_info`.
#[derive(Clone, Serialize, Default)]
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
            ProtocolVersion::LATEST_WITH_INITIALIZE.as_str()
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

/// Native Model Context Protocol (MCP) server over stdio powered by `rmcp`.
pub struct CmdMcp {
    _opt: OptMcp,
}

impl CmdMcp {
    pub fn new(opt: OptMcp) -> Self {
        Self { _opt: opt }
    }

    /// Runs the `rmcp` stdio MCP server until EOF.
    ///
    /// # Errors
    /// Returns an error if the Tokio runtime or `rmcp` stdio transport fails.
    pub fn exec(&self) -> Result<bool> {
        let rt = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .into_diagnostic()?;
        rt.block_on(async {
            let server = VerylMcpServer::default();
            let running = server
                .serve(stdio())
                .await
                .map_err(|e| miette::miette!("{e}"))?;
            running
                .waiting()
                .await
                .map_err(|e| miette::miette!("{e}"))?;
            Ok(true)
        })
    }
}

#[derive(Clone, Default)]
struct VerylMcpServer {
    state: Arc<Mutex<McpState>>,
    tool_lock: Arc<tokio::sync::Mutex<()>>,
}

impl ServerHandler for VerylMcpServer {
    async fn initialize(
        &self,
        request: InitializeRequestParams,
        context: RequestContext<RoleServer>,
    ) -> std::result::Result<InitializeResult, McpError> {
        context.peer.set_peer_info(request.clone());
        let result = self.negotiate_initialize(&request)?;
        if let Ok(mut guard) = self.state.lock() {
            guard.protocol_version = result.protocol_version.as_str().to_string();
        }
        Ok(result)
    }

    fn get_info(&self) -> ServerConfig {
        ServerConfig::new(
            ServerCapabilities::builder()
                .enable_tools()
                .enable_resources()
                .build(),
        )
        .with_server_info(Implementation::new("veryl-mcp", env!("CARGO_PKG_VERSION")))
        .with_instructions(
            "Local stdio server; project tools operate on the given project_dir while doc/explain tools work without a project. \
             Read-only: veryl_check, veryl_metadata, veryl_outline, veryl_hierarchy, \
             veryl_context, veryl_explain, veryl_search_docs, veryl_get_doc, veryl_search_tools, veryl_server_info. \
             Mutating (write project files): veryl_fmt, veryl_build, veryl_repair, veryl_test.",
        )
    }

    async fn list_resources(
        &self,
        request: Option<PaginatedRequestParams>,
        _context: RequestContext<RoleServer>,
    ) -> std::result::Result<ListResourcesResult, McpError> {
        if request.as_ref().and_then(|r| r.cursor.as_ref()).is_some() {
            return Err(McpError::invalid_params(
                "invalid params: pagination is not supported, omit cursor",
                None,
            ));
        }
        let resources = crate::mcp_docs::list_doc_listings()
            .into_iter()
            .map(|item| {
                Resource::new(item.uri, item.path)
                    .with_title(item.title)
                    .with_description(format!("Veryl documentation ({})", item.web_url))
                    .with_mime_type("text/markdown")
            })
            .collect();
        Ok(ListResourcesResult::with_all_items(resources))
    }

    async fn list_resource_templates(
        &self,
        request: Option<PaginatedRequestParams>,
        _context: RequestContext<RoleServer>,
    ) -> std::result::Result<ListResourceTemplatesResult, McpError> {
        if request.as_ref().and_then(|r| r.cursor.as_ref()).is_some() {
            return Err(McpError::invalid_params(
                "invalid params: pagination is not supported, omit cursor",
                None,
            ));
        }
        let template = ResourceTemplate::new("veryl://doc/{path}", "veryl-doc-page")
            .with_title("Veryl Reference Book Page")
            .with_description("Markdown chapter from the bundled Veryl reference book.")
            .with_mime_type("text/markdown");
        Ok(ListResourceTemplatesResult::with_all_items(vec![template]))
    }

    async fn read_resource(
        &self,
        request: ReadResourceRequestParams,
        _context: RequestContext<RoleServer>,
    ) -> std::result::Result<ReadResourceResponse, McpError> {
        let uri = request.uri;
        if !uri.starts_with("veryl://doc/") {
            return Err(McpError::invalid_params(
                format!("unsupported resource URI: {uri}"),
                None,
            ));
        }
        let uri_clone = uri.clone();
        let page = tokio::task::spawn_blocking(move || crate::mcp_docs::get_doc_page(&uri_clone))
            .await
            .map_err(|e| McpError::internal_error(format!("doc worker failed: {e}"), None))?
            .map_err(|e| McpError::invalid_params(e, None))?;
        let contents = ResourceContents::text(page.content, uri).with_mime_type("text/markdown");
        Ok(ReadResourceResponse::from(ReadResourceResult::new(vec![
            contents,
        ])))
    }

    async fn list_tools(
        &self,
        request: Option<PaginatedRequestParams>,
        _context: RequestContext<RoleServer>,
    ) -> std::result::Result<ListToolsResult, McpError> {
        if request.as_ref().and_then(|r| r.cursor.as_ref()).is_some() {
            return Err(McpError::invalid_params(
                "invalid params: pagination is not supported, omit cursor",
                None,
            ));
        }
        Ok(ListToolsResult::with_all_items(build_rmcp_tools()))
    }

    async fn call_tool(
        &self,
        request: CallToolRequestParams,
        _context: RequestContext<RoleServer>,
    ) -> std::result::Result<CallToolResponse, McpError> {
        let name = request.name.to_string();
        let args = match request.arguments {
            Some(map) => Value::Object(map),
            None => Value::Null,
        };
        if !TOOL_NAMES.contains(&name.as_str()) {
            return Err(McpError::invalid_params(
                format!("unknown tool: {name}"),
                None,
            ));
        }
        if let Err(err) = validate_call(&name, &args) {
            return Err(McpError::invalid_params(err, None));
        }

        // Serialize blocking tool execution so shared analyzer tables stay isolated per call
        // and response order stays deterministic while keeping the async loop free for pings.
        let _tool_guard = self.tool_lock.lock().await;
        let state_snapshot = {
            let guard = self
                .state
                .lock()
                .map_err(|_| McpError::internal_error("MCP state mutex poisoned", None))?;
            guard.clone_for_read()
        };

        let tool_name = name.clone();
        let outcome = tokio::task::spawn_blocking(move || {
            match call_tool(&tool_name, &args, &state_snapshot) {
                Ok(outcome) => outcome,
                Err(err) => ToolOutcome {
                    text: err,
                    is_error: true,
                },
            }
        })
        .await
        .map_err(|e| McpError::internal_error(format!("tool worker failed: {e}"), None))?;

        if let Ok(mut guard) = self.state.lock() {
            guard.record(&name, outcome.text.len(), outcome.is_error);
        }

        let block = ContentBlock::Text(TextContent::new(outcome.text));
        let res = if outcome.is_error {
            CallToolResult::error(vec![block])
        } else {
            CallToolResult::success(vec![block])
        };
        Ok(CallToolResponse::from(res))
    }
}

impl McpState {
    fn clone_for_read(&self) -> Self {
        Self {
            protocol_version: self.protocol_version.clone(),
            stats: self.stats.clone(),
        }
    }
}

fn build_rmcp_tools() -> Vec<Tool> {
    let defs = tool_definitions();
    let Some(arr) = defs.as_array() else {
        return Vec::new();
    };
    arr.iter()
        .filter_map(|item| {
            let name = item.get("name").and_then(Value::as_str)?.to_string();
            let desc = item
                .get("description")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_string();
            let schema_map: Map<String, Value> = item
                .get("inputSchema")
                .and_then(Value::as_object)
                .cloned()
                .unwrap_or_default();
            let is_mutating = matches!(
                name.as_str(),
                "veryl_fmt" | "veryl_build" | "veryl_repair" | "veryl_test"
            );
            let annotations = if is_mutating {
                ToolAnnotations::new()
                    .read_only(false)
                    .destructive(true)
                    .idempotent(true)
                    .open_world(false)
            } else {
                ToolAnnotations::new()
                    .read_only(true)
                    .idempotent(true)
                    .open_world(false)
            };
            Some(Tool::new(name, desc, Arc::new(schema_map)).with_annotations(annotations))
        })
        .collect()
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
    for num in ["max_diagnostics", "limit", "hops", "max_chars"] {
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

fn tool_definitions() -> Value {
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
                    "project_dir": { "type": "string", "description": "Directory inside the Veryl project (containing Veryl.toml)." },
                    "limit": { "type": "integer", "minimum": 1, "description": "Optional maximum declarations returned." }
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
            "name": "veryl_context",
            "description": "Diagnose and slice project context: combines compact diagnostics with source snippets, inline diagnostic rule explanations, and k-hop module outlines around failing or target modules.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "project_dir": { "type": "string", "description": "Directory inside the Veryl project (containing Veryl.toml)." },
                    "module": { "type": "string", "description": "Optional target module name; when omitted, seeds from modules with check errors." },
                    "hops": { "type": "integer", "minimum": 0, "description": "Dependency graph BFS radius around seed modules (default 1, max 3)." },
                    "max_diagnostics": { "type": "integer", "minimum": 0, "description": "Maximum grouped diagnostics to return (default 20)." }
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
            "name": "veryl_search_docs",
            "description": "Search the bundled Veryl Language Reference book by keywords (points to https://doc.veryl-lang.org if docs are not bundled). No project required.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "query": { "type": "string", "description": "Keywords or phrase to search across book titles, headings, and prose." },
                    "limit": { "type": "integer", "minimum": 1, "description": "Maximum matching pages returned (default 5, max 20)." }
                },
                "required": ["query"]
            }
        },
        {
            "name": "veryl_get_doc",
            "description": "Read a bundled Veryl Language Reference Markdown chapter by path or `veryl://doc/...` URI (or SUMMARY.md when omitted), or return the doc URL if not bundled. No project required.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "path": { "type": "string", "description": "Relative book path (e.g. `05_language_reference/04_expression/05_case_switch.md`) or `veryl://doc/...` URI; defaults to `SUMMARY.md`." },
                    "max_chars": { "type": "integer", "minimum": 0, "description": "Optional character limit on returned Markdown content." }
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
        "veryl_search_docs" => {
            return crate::mcp_docs::tool_search_docs(args).map(ToolOutcome::succeeded);
        }
        "veryl_get_doc" => return crate::mcp_docs::tool_get_doc(args).map(ToolOutcome::succeeded),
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
    // Serialize and isolate analyzer global/thread-local tables across every project
    // tool call so back-to-back calls (including fmt -> build -> check) stay clean.
    static PROJECT_TOOL_LOCK: Mutex<()> = Mutex::new(());
    let _guard = PROJECT_TOOL_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    veryl_analyzer::Analyzer::new(&metadata).clear();
    let result = call_project_tool(name, args, &mut metadata);
    veryl_analyzer::Analyzer::new(&metadata).clear();
    result
}

fn call_project_tool(
    name: &str,
    args: &Value,
    metadata: &mut Metadata,
) -> std::result::Result<ToolOutcome, String> {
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
            let report = cmd.report(metadata);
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
            let ok = cmd.exec(metadata, true).map_err(|e| e.to_string())?;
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
                .exec(metadata, false, true, None, None, &[], EmitPolicy::Always)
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
            let collector = collect_project(metadata)?;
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
            let collector = collect_project(metadata)?;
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
            fmt.exec(metadata, true).map_err(|e| e.to_string())?;
            // CmdFmt ran a pass1 analysis; reset the shared symbol table so
            // the check below starts from the same state as `check --fix`.
            veryl_analyzer::Analyzer::new(metadata).clear();
            let cmd = CmdCheck::new(OptCheck {
                files: Vec::new(),
                fix: false,
                format: Format::Json,
                format_version: Some(1),
                explain: None,
            });
            if let Ok(check_error) = cmd.analyze(metadata, false) {
                apply_fixes(&check_error, &metadata.project_path()).map_err(|e| e.to_string())?;
                veryl_analyzer::Analyzer::new(metadata).clear();
            }
            let report = cmd.report(metadata);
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
        "veryl_context" => tool_context(metadata, args),
        "veryl_test" => tool_test(metadata, args),
        _ => Err(format!("unknown tool: {name}")),
    }
}

fn tool_context(metadata: &mut Metadata, args: &Value) -> std::result::Result<ToolOutcome, String> {
    let target_module = args
        .get("module")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty());
    let hops = args.get("hops").and_then(Value::as_u64).unwrap_or(1).min(3) as usize;
    let max_diagnostics = args
        .get("max_diagnostics")
        .and_then(Value::as_u64)
        .map(|n| n as usize)
        .or(Some(20));

    let cmd = CmdCheck::new(OptCheck {
        files: Vec::new(),
        fix: false,
        format: Format::Json,
        format_version: Some(1),
        explain: None,
    });
    let report = cmd.report(metadata);
    let root = metadata.project_path();
    let diag_val = check_report_value(&report, &root, true, true, max_diagnostics)?;

    let mut explain_hints: BTreeMap<String, Value> = BTreeMap::new();
    if let Some(arr) = diag_val.get("diagnostics").and_then(Value::as_array) {
        for d in arr {
            if let Some(code) = d.get("code").and_then(Value::as_str)
                && !explain_hints.contains_key(code)
                && let Ok((rendered, _)) = crate::explain::render(Some(code), Format::Json)
                && let Ok(parsed) = serde_json::from_str::<Value>(&rendered)
            {
                explain_hints.insert(code.to_string(), parsed);
            }
        }
    }

    let collector = collect_project(metadata)?;
    let mut adj: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut rev_adj: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for entry in &collector.entries {
        if entry.kind == "module" {
            adj.entry(entry.name.clone()).or_default();
            rev_adj.entry(entry.name.clone()).or_default();
        }
    }
    for (parent, children) in &collector.hierarchy {
        adj.entry(parent.clone())
            .or_default()
            .extend(children.iter().cloned());
        for child in children {
            rev_adj
                .entry(child.clone())
                .or_default()
                .insert(parent.clone());
        }
    }

    let mut seeds: BTreeSet<String> = BTreeSet::new();
    if let Some(m) = target_module {
        seeds.insert(m.to_string());
    } else if let Some(arr) = diag_val.get("diagnostics").and_then(Value::as_array) {
        let mut diag_files: BTreeSet<String> = BTreeSet::new();
        for d in arr {
            if let Some(locs) = d.get("locations").and_then(Value::as_array) {
                for loc in locs {
                    if let Some(f) = loc.get("path").and_then(Value::as_str) {
                        diag_files.insert(f.to_string());
                    }
                }
            }
            if let Some(f) = d.get("path").and_then(Value::as_str) {
                diag_files.insert(f.to_string());
            }
        }
        for entry in &collector.entries {
            if entry.kind == "module" && diag_files.contains(&entry.path) {
                seeds.insert(entry.name.clone());
            }
        }
    }
    if seeds.is_empty() {
        for entry in &collector.entries {
            if entry.kind == "module" {
                seeds.insert(entry.name.clone());
                break;
            }
        }
    }

    let mut visited: BTreeSet<String> = seeds.clone();
    let mut queue: VecDeque<(String, usize)> = seeds.iter().cloned().map(|s| (s, 0)).collect();
    while let Some((node, depth)) = queue.pop_front() {
        if depth >= hops {
            continue;
        }
        if let Some(children) = adj.get(&node) {
            for c in children {
                if visited.insert(c.clone()) {
                    queue.push_back((c.clone(), depth + 1));
                }
            }
        }
        if let Some(parents) = rev_adj.get(&node) {
            for p in parents {
                if visited.insert(p.clone()) {
                    queue.push_back((p.clone(), depth + 1));
                }
            }
        }
    }

    let mut subgraph: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for m in &visited {
        let children = adj
            .get(m)
            .map(|s| s.iter().cloned().collect())
            .unwrap_or_default();
        subgraph.insert(m.clone(), children);
    }

    let module_outlines: Vec<Value> = collector
        .entries
        .iter()
        .filter(|e| visited.contains(&e.name))
        .map(|e| serde_json::to_value(e).unwrap_or(Value::Null))
        .collect();

    let payload = json!({
        "diagnostics": diag_val,
        "explain_hints": explain_hints,
        "seed_modules": seeds,
        "hops": hops,
        "dependency_subgraph": subgraph,
        "module_outlines": module_outlines,
    });
    serde_json::to_string_pretty(&payload)
        .map(ToolOutcome::succeeded)
        .map_err(|e| e.to_string())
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
    let definitions = tool_definitions();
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
        .stdin(std::process::Stdio::null())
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
    let exe =
        std::env::current_exe().map_err(|e| format!("cannot locate veryl executable: {e}"))?;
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
    fn mcp_server_info_and_rmcp_tools_list() {
        let server = VerylMcpServer::default();
        let info = server.get_info();
        assert!(info.capabilities.tools.is_some());
        assert_eq!(info.server_info.name, "veryl-mcp");

        let tools = build_rmcp_tools();
        assert_eq!(tools.len(), TOOL_NAMES.len());
        let names: Vec<&str> = tools.iter().map(|t| t.name.as_ref()).collect();
        for expected in TOOL_NAMES {
            assert!(names.contains(&expected), "missing tool {expected}");
        }
        let check = tools.iter().find(|t| t.name == "veryl_check").unwrap();
        let properties = &check.input_schema["properties"];
        assert!(properties.get("compact").is_some());
        assert!(properties.get("snippet").is_some());
        assert_eq!(
            check.annotations.as_ref().and_then(|a| a.read_only_hint),
            Some(true)
        );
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

        let proj = dir.path().to_string_lossy().to_string();
        let state = McpState::default();
        let meta = call_tool("veryl_metadata", &json!({"project_dir": proj}), &state).unwrap();
        assert!(!meta.is_error);
        assert!(meta.text.contains("mcp_test"), "{}", meta.text);

        let chk = call_tool("veryl_check", &json!({"project_dir": proj}), &state).unwrap();
        assert!(!chk.is_error);
        let report: Value = serde_json::from_str(&chk.text).unwrap();
        assert_eq!(report["success"], true);
    }

    #[test]
    fn mcp_context_slices_dependency_subgraph_and_explains() {
        let dir = make_project(&[
            (
                "leaf.veryl",
                "module Leaf (o: output logic) { assign o = 1'b0; }\n",
            ),
            (
                "mid.veryl",
                "module Mid (o: output logic) { inst u: Leaf (o); }\n",
            ),
            (
                "top.veryl",
                "module Top (o: output logic) { inst u: Mid (o); }\n",
            ),
        ]);
        let ctx = call_tool_json("veryl_context", &dir, json!({"module": "Leaf", "hops": 1}));
        let seeds = ctx["seed_modules"].as_array().unwrap();
        assert!(seeds.iter().any(|s| s == "Leaf"));
        let outlines = ctx["module_outlines"].as_array().unwrap();
        let outline_names: Vec<&str> = outlines
            .iter()
            .map(|o| o["name"].as_str().unwrap())
            .collect();
        assert!(outline_names.contains(&"Leaf"));
        assert!(outline_names.contains(&"Mid"));
        assert!(!outline_names.contains(&"Top"));
    }

    #[test]
    fn mcp_context_seeds_from_failing_file_even_when_second() {
        let dir = make_project(&[
            ("a_ok.veryl", "module OkMod {}\n"),
            (
                "b_bad.veryl",
                "module BadMod {\n    let _x: logic = undefined_sym;\n}\n",
            ),
        ]);
        let ctx = call_tool_json("veryl_context", &dir, json!({"hops": 0}));
        let seeds: Vec<&str> = ctx["seed_modules"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(Value::as_str)
            .collect();
        assert_eq!(seeds, vec!["BadMod"], "{ctx}");
    }

    #[test]
    fn mcp_multi_call_session_isolates_analyzer_globals() {
        let dir_a = make_project(&[(
            "top.veryl",
            "module SharedTop (clk: input clock, rst: input reset, d: input logic, q: output logic) {\n    always_ff {\n        if_reset {\n            q = 1'b0;\n        } else {\n            q = d;\n        }\n    }\n}\n",
        )]);
        let dir_b = make_project(&[(
            "other.veryl",
            "module OtherTop {\n    let _a: logic = 1'b0;\n    let _b: logic = _a;\n}\n",
        )]);
        let state = McpState::default();
        let proj_a = dir_a.path().to_string_lossy().to_string();
        let proj_b = dir_b.path().to_string_lossy().to_string();

        for (tool, args) in [
            ("veryl_check", json!({"project_dir": proj_a})),
            ("veryl_fmt", json!({"project_dir": proj_a})),
            ("veryl_build", json!({"project_dir": proj_a})),
            ("veryl_outline", json!({"project_dir": proj_a, "limit": 1})),
            ("veryl_check", json!({"project_dir": proj_b})),
            ("veryl_check", json!({"project_dir": proj_a})),
        ] {
            let out = call_tool(tool, &args, &state).unwrap();
            assert!(!out.is_error, "{tool} failed: {}", out.text);
        }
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
    fn unknown_tool_and_bad_args_are_invalid_params() {
        assert!(validate_call("veryl_check", &json!({})).is_err());
        assert!(
            validate_call(
                "veryl_check",
                &json!({"project_dir": ".", "compact": "yes"})
            )
            .is_err()
        );
        assert!(validate_call("veryl_context", &json!({"project_dir": ".", "hops": 1})).is_ok());
        assert!(
            validate_call("veryl_context", &json!({"project_dir": ".", "hops": "one"})).is_err()
        );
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
        let mut state = McpState::default();
        let out = call_tool(
            "veryl_check",
            &json!({"project_dir": dir.path().to_string_lossy()}),
            &state,
        )
        .unwrap();
        assert!(!out.is_error);
        state.record("veryl_check", out.text.len(), out.is_error);

        let info_out = call_tool("veryl_server_info", &json!({}), &state).unwrap();
        let info: Value = serde_json::from_str(&info_out.text).unwrap();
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
    fn mcp_docs_embedded_search_get_and_path_traversal_guard() {
        assert_eq!(
            crate::mcp_docs::normalize_doc_path("veryl://doc/05_language_reference/always_ff")
                .unwrap(),
            "05_language_reference/always_ff.md"
        );
        assert!(crate::mcp_docs::normalize_doc_path("../secrets.md").is_err());

        let pages = vec![
            crate::mcp_docs::DocPage {
                path: "SUMMARY.md".to_string(),
                title: "Summary".to_string(),
                content: "# Summary\n- [Always FF](./05_language_reference/always_ff.md)\n"
                    .to_string(),
            },
            crate::mcp_docs::DocPage {
                path: "05_language_reference/always_ff.md".to_string(),
                title: "Always FF".to_string(),
                content: "# Always FF\n\n`always_ff` infers synchronous flip-flops with explicit `if_reset`.\n"
                    .to_string(),
            },
        ];
        let results = crate::mcp_docs::search_pages(&pages, "if_reset flip-flops", 5);
        assert_eq!(
            results[0]["uri"],
            "veryl://doc/05_language_reference/always_ff.md"
        );

        let search_out = crate::mcp_docs::tool_search_docs(&json!({"query": "always_ff"})).unwrap();
        let search_val: Value = serde_json::from_str(&search_out).unwrap();
        assert_eq!(search_val["doc_url"], "https://doc.veryl-lang.org");

        let doc_out =
            crate::mcp_docs::tool_get_doc(&json!({"path": "SUMMARY.md", "max_chars": 24})).unwrap();
        let doc_val: Value = serde_json::from_str(&doc_out).unwrap();
        assert_eq!(doc_val["doc_url"], "https://doc.veryl-lang.org");
        if doc_val["bundled"] == json!(true) {
            assert_eq!(doc_val["path"], "SUMMARY.md");
            assert!(doc_val["content"].as_str().unwrap().chars().count() <= 24);
        }
    }
}
