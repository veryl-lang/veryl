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
use std::path::Path;
use veryl_metadata::Metadata;
use veryl_parser::Parser;
use veryl_parser::resource_table;
use veryl_parser::token_range::{TokenExt, TokenRange};
use veryl_parser::veryl_grammar_trait::*;
use veryl_parser::veryl_walker::VerylWalker;

const MCP_PROTOCOL_VERSION: &str = "2024-11-05";
const MAX_SAMPLE_LOCATIONS: usize = 3;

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

        for line in stdin.lock().lines() {
            let line = line.into_diagnostic()?;
            let trimmed = line.trim();
            if trimmed.is_empty() {
                continue;
            }
            if let Some(response) = handle_line(trimmed) {
                let encoded = serde_json::to_string(&response).into_diagnostic()?;
                writeln!(writer, "{encoded}").into_diagnostic()?;
                writer.flush().into_diagnostic()?;
            }
        }
        Ok(true)
    }
}

fn handle_line(line: &str) -> Option<Value> {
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

    let id = req.get("id").cloned();
    let method = req.get("method").and_then(Value::as_str).unwrap_or("");
    let params = req.get("params").cloned().unwrap_or(Value::Null);

    // Notifications (requests without `id`) do not receive a JSON-RPC response.
    let id = id?;

    let response = match method {
        "initialize" => json_ok(
            id,
            json!({
                "protocolVersion": MCP_PROTOCOL_VERSION,
                "capabilities": { "tools": {} },
                "serverInfo": {
                    "name": "veryl-mcp",
                    "version": env!("CARGO_PKG_VERSION"),
                }
            }),
        ),
        "ping" => json_ok(id, json!({})),
        "tools/list" => json_ok(id, json!({ "tools": tool_definitions() })),
        "tools/call" => {
            let name = params.get("name").and_then(Value::as_str).unwrap_or("");
            let args = params.get("arguments").cloned().unwrap_or(Value::Null);
            match call_tool(name, &args) {
                Ok(text) => json_ok(
                    id,
                    json!({
                        "content": [{ "type": "text", "text": text }],
                        "isError": false,
                    }),
                ),
                Err(err) => json_ok(
                    id,
                    json!({
                        "content": [{ "type": "text", "text": err }],
                        "isError": true,
                    }),
                ),
            }
        }
        _ => json_error(id, -32601, &format!("method not found: {method}")),
    };

    Some(response)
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

fn tool_definitions() -> Value {
    json!([
        {
            "name": "veryl_check",
            "description": "Parse and analyze a Veryl project and return structured diagnostics.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "project_dir": { "type": "string", "description": "Directory inside the Veryl project (containing Veryl.toml)." },
                    "compact": { "type": "boolean", "description": "Group repeated diagnostics by (code, severity, message) with a count and up to 3 sample locations." },
                    "snippet": { "type": "boolean", "description": "Attach a 3-line source snippet around each diagnostic location." }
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
                    "snippet": { "type": "boolean", "description": "Attach 3-line source snippets in the final report." }
                },
                "required": ["project_dir"]
            }
        }
    ])
}

fn call_tool(name: &str, args: &Value) -> std::result::Result<String, String> {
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
            let value = check_report_value(&report, &root, compact, snippet)?;
            serde_json::to_string_pretty(&value).map_err(|e| e.to_string())
        }
        "veryl_fmt" => {
            let check = args.get("check").and_then(Value::as_bool).unwrap_or(false);
            let cmd = CmdFmt::new(OptFmt {
                files: Vec::new(),
                check,
            });
            let ok = cmd.exec(&mut metadata, true).map_err(|e| e.to_string())?;
            Ok(json!({ "ok": ok, "check": check }).to_string())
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
            Ok(json!({ "ok": ok, "check": check }).to_string())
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
            serde_json::to_string_pretty(&summary).map_err(|e| e.to_string())
        }
        "veryl_outline" => {
            let collector = collect_project(&mut metadata)?;
            let value = serde_json::to_value(&collector.entries).map_err(|e| e.to_string())?;
            serde_json::to_string_pretty(&value).map_err(|e| e.to_string())
        }
        "veryl_hierarchy" => {
            let collector = collect_project(&mut metadata)?;
            let value = hierarchy_value(&collector);
            serde_json::to_string_pretty(&value).map_err(|e| e.to_string())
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
            let value = check_report_value(&report, &root, compact, snippet)?;
            serde_json::to_string_pretty(&value).map_err(|e| e.to_string())
        }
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
) -> std::result::Result<Value, String> {
    let mut value = serde_json::to_value(report).map_err(|e| e.to_string())?;
    if compact {
        value = compact_diagnostics(&value);
    }
    if snippet {
        attach_snippets(&mut value, root);
    }
    Ok(value)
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
        assert_eq!(tools.len(), 7);
        let names: Vec<&str> = tools.iter().map(|x| x["name"].as_str().unwrap()).collect();
        for expected in [
            "veryl_check",
            "veryl_fmt",
            "veryl_build",
            "veryl_metadata",
            "veryl_outline",
            "veryl_hierarchy",
            "veryl_repair",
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
        let text = call_tool(name, &args).unwrap();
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
}
