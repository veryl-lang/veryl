//! End-to-end smoke test for `veryl mcp`: spawn the real binary, speak
//! line-delimited JSON-RPC over stdio, and assert framed responses.

use std::io::{BufRead, BufReader, Write};
use std::process::{Command, Stdio};

/// Spawns `veryl mcp`, sends each request line while keeping `stdin` open
/// until every non-notification response arrives (matching a real MCP client so
/// `rmcp`'s 5s stdin-EOF drain window does not cut off slower debug calls),
/// then closes `stdin` and parses every stdout line as JSON-RPC.
fn run_mcp(requests: &[String]) -> Vec<serde_json::Value> {
    let mut child = Command::new(env!("CARGO_BIN_EXE_veryl"))
        .arg("mcp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    let expected = requests.iter().filter(|r| r.contains("\"id\":")).count();
    let mut stdin = child.stdin.take().unwrap();
    for req in requests {
        writeln!(stdin, "{req}").unwrap();
    }
    stdin.flush().unwrap();

    let mut reader = BufReader::new(child.stdout.take().unwrap());
    let mut lines = Vec::with_capacity(expected);
    for _ in 0..expected {
        let mut line = String::new();
        if reader.read_line(&mut line).unwrap() == 0 {
            break;
        }
        if !line.trim().is_empty() {
            lines.push(line);
        }
    }
    drop(stdin);

    let mut tail = String::new();
    loop {
        tail.clear();
        if reader.read_line(&mut tail).unwrap() == 0 {
            break;
        }
        if !tail.trim().is_empty() {
            lines.push(std::mem::take(&mut tail));
        }
    }

    let status = child.wait().unwrap();
    assert!(status.success(), "veryl mcp exited with {status}");
    lines
        .iter()
        .map(|l| serde_json::from_str(l).expect("each stdout line is one JSON-RPC response"))
        .collect()
}

fn make_project(name: &str, toml: &str, files: &[(&str, &str)]) -> std::path::PathBuf {
    let base = std::env::temp_dir().join(format!("veryl_mcp_stdio_{name}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(base.join("src")).unwrap();
    std::fs::write(base.join("Veryl.toml"), toml).unwrap();
    for (file, source) in files {
        std::fs::write(base.join("src").join(file), source).unwrap();
    }
    base
}

#[test]
fn mcp_stdio_smoke() {
    let base = std::env::temp_dir().join(format!("veryl_mcp_stdio_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(base.join("src")).unwrap();
    std::fs::write(
        base.join("Veryl.toml"),
        "[project]\nname = \"mcp_stdio\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    std::fs::write(
        base.join("src").join("top.veryl"),
        "module Sub (o: output logic) { assign o = 1'b0; }\n\
         module Top (o: output logic) { inst u_sub: Sub (o); }\n",
    )
    .unwrap();

    let proj = base.to_string_lossy().replace('\\', "\\\\");
    let requests = [
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2024-11-05","capabilities":{},"clientInfo":{"name":"mcp-stdio-test","version":"1.0"}}}"#.to_string(),
        r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#.to_string(),
        r#"{"jsonrpc":"2.0","id":2,"method":"tools/list"}"#.to_string(),
        format!(
            r#"{{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{{"name":"veryl_metadata","arguments":{{"project_dir":"{proj}"}}}}}}"#
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{{"name":"veryl_check","arguments":{{"project_dir":"{proj}","compact":true}}}}}}"#
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{{"name":"veryl_hierarchy","arguments":{{"project_dir":"{proj}"}}}}}}"#
        ),
        r#"{"jsonrpc":"2.0","id":6,"method":"tools/call","params":{"name":"veryl_server_info","arguments":{}}}"#.to_string(),
    ];

    let responses = run_mcp(&requests);
    let _ = std::fs::remove_dir_all(&base);
    let ids: Vec<i64> = responses
        .iter()
        .map(|r| r["id"].as_i64().expect("response id"))
        .collect();
    assert_eq!(
        ids,
        [1, 2, 3, 4, 5, 6],
        "notification must not get a response"
    );

    let tools = responses[1]["result"]["tools"].as_array().unwrap();
    assert_eq!(tools.len(), 14);
    let outline = tools
        .iter()
        .find(|t| t["name"] == "veryl_outline")
        .expect("veryl_outline schema");
    assert!(outline["inputSchema"]["properties"].get("limit").is_some());

    let text_of = |i: usize| {
        responses[i]["result"]["content"][0]["text"]
            .as_str()
            .expect("tool text")
            .to_string()
    };
    assert!(text_of(2).contains("mcp_stdio"), "metadata: {}", text_of(2));

    let report: serde_json::Value = serde_json::from_str(&text_of(3)).unwrap();
    assert_eq!(report["success"], true, "{report}");

    let hierarchy: serde_json::Value = serde_json::from_str(&text_of(4)).unwrap();
    assert_eq!(hierarchy["Top"], serde_json::json!(["Sub"]), "{hierarchy}");

    let info: serde_json::Value = serde_json::from_str(&text_of(5)).unwrap();
    assert_eq!(
        info["protocolVersion"], responses[0]["result"]["protocolVersion"],
        "{info}"
    );
    assert_eq!(info["stats"]["veryl_check"]["calls"], 1, "{info}");
    assert!(
        info["stats"]["veryl_check"]["response_bytes"]
            .as_u64()
            .unwrap()
            > 0
    );
}

#[test]
fn mcp_stdio_multi_call_session() {
    let base = make_project(
        "multicall",
        "[project]\nname = \"mcp_multicall\"\nversion = \"0.1.0\"\n\
         [build]\nclock_type = \"posedge\"\nreset_type = \"async_low\"\nsources = [\"src\"]\n",
        &[(
            "top.veryl",
            "module Top (clk: input clock, rst: input reset, d: input logic, q: output logic) {\n    always_ff {\n        if_reset {\n            q = 1'b0;\n        } else {\n            q = d;\n        }\n    }\n}\n",
        )],
    );
    let proj = base.to_string_lossy().replace('\\', "\\\\");
    let requests = [
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-06-18","capabilities":{},"clientInfo":{"name":"mcp-stdio-test","version":"1.0"}}}"#.to_string(),
        r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#.to_string(),
        format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{{"name":"veryl_check","arguments":{{"project_dir":"{proj}"}}}}}}"#
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{{"name":"veryl_fmt","arguments":{{"project_dir":"{proj}"}}}}}}"#
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{{"name":"veryl_build","arguments":{{"project_dir":"{proj}"}}}}}}"#
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{{"name":"veryl_outline","arguments":{{"project_dir":"{proj}","limit":1}}}}}}"#
        ),
        format!(
            r#"{{"jsonrpc":"2.0","id":6,"method":"tools/call","params":{{"name":"veryl_check","arguments":{{"project_dir":"{proj}"}}}}}}"#
        ),
        r#"{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"veryl_server_info","arguments":{}}}"#.to_string(),
    ];

    let responses = run_mcp(&requests);
    let _ = std::fs::remove_dir_all(&base);
    let ids: Vec<i64> = responses
        .iter()
        .map(|r| r["id"].as_i64().expect("response id"))
        .collect();
    assert_eq!(ids, [1, 2, 3, 4, 5, 6, 7]);
    assert_eq!(responses[0]["result"]["protocolVersion"], "2025-06-18");
    for (idx, resp) in responses.iter().enumerate().skip(1) {
        assert_eq!(resp["result"]["isError"], false, "response {idx}: {resp}");
    }
    let info: serde_json::Value = serde_json::from_str(
        responses[6]["result"]["content"][0]["text"]
            .as_str()
            .unwrap(),
    )
    .unwrap();
    assert_eq!(info["protocolVersion"], "2025-06-18", "{info}");
    assert_eq!(info["stats"]["veryl_check"]["calls"], 2, "{info}");
    assert_eq!(info["stats"]["veryl_build"]["calls"], 1, "{info}");
}

#[test]
fn mcp_test_tool_runs_native_test() {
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
    let base = make_project(
        "testtool",
        "[project]\nname = \"mcp_testtool\"\nversion = \"0.1.0\"\n\
         [build]\nclock_type = \"posedge\"\nreset_type = \"async_low\"\nsources = [\"src\"]\n",
        &[("a.veryl", source)],
    );
    let proj = base.to_string_lossy().replace('\\', "\\\\");
    let requests = [
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2024-11-05","capabilities":{},"clientInfo":{"name":"mcp-stdio-test","version":"1.0"}}}"#.to_string(),
        r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#.to_string(),
        format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{{"name":"veryl_test","arguments":{{"project_dir":"{proj}"}}}}}}"#
        ),
    ];
    let responses = run_mcp(&requests);
    let _ = std::fs::remove_dir_all(&base);
    assert_eq!(responses.len(), 2);
    assert_eq!(responses[1]["result"]["isError"], false, "{}", responses[1]);
    let text = responses[1]["result"]["content"][0]["text"]
        .as_str()
        .unwrap();
    let report: serde_json::Value = serde_json::from_str(text).unwrap();
    assert_eq!(report["passed"], 1, "{report}");
    assert_eq!(report["failed"], 0, "{report}");
}
