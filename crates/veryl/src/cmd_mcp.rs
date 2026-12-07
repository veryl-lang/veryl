use crate::cmd_build::{CmdBuild, EmitPolicy};
use crate::cmd_check::CmdCheck;
use crate::cmd_fmt::CmdFmt;
use crate::{Format, OptBuild, OptCheck, OptFmt, OptMcp};
use miette::{IntoDiagnostic, Result};
use serde_json::{Value, json};
use std::io::{self, BufRead, BufWriter, Write};
use std::path::Path;
use veryl_metadata::Metadata;

const MCP_PROTOCOL_VERSION: &str = "2024-11-05";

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
                    "project_dir": { "type": "string", "description": "Directory inside the Veryl project (containing Veryl.toml)." }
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
            let cmd = CmdCheck::new(OptCheck {
                files: Vec::new(),
                fix: false,
                format: Format::Json,
                format_version: Some(1),
            });
            let report = cmd.report(&mut metadata);
            serde_json::to_string_pretty(&report).map_err(|e| e.to_string())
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
        assert_eq!(tools.len(), 4);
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
}
