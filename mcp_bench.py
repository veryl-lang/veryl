#!/usr/bin/env python3
"""Token-consumption bench for `veryl mcp` (proof harness, fork-only).

Arms per fixture: CLI human check, CLI `check --format json`, MCP
`veryl_check` full / compact / compact+snippet. Measures inner tool-text
bytes (what the model reads), wire bytes, approx tokens (bytes/4),
wall time, plus cross-arm correctness invariants. Stdlib only.
"""
import argparse
import json
import pathlib
import statistics
import subprocess
import sys
import tempfile
import time

TOML = '[project]\nname="tokfix"\nversion="0.1.0"\n[build]\nclock_type="posedge"\nreset_type="async_low"\nsources=["src"]\n'


def make_project(files):
    d = pathlib.Path(tempfile.mkdtemp(prefix="veryl-bench-"))
    (d / "Veryl.toml").write_text(TOML)
    for rel, text in files.items():
        p = d / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)
    return d


def clean_src():
    body = "\n".join(f"    let _a{i}: logic = i_d;" for i in range(5))
    return (
        "module Dut (i_d: input logic<8>, o_d: output logic<8>) {\n"
        + body
        + "\n    assign o_d = i_d;\n}\n"
    )


def flood_src(n=50):
    body = "\n".join(f"    let _a{i}: logic = undefined_x;" for i in range(n))
    return "module Flood {\n" + body + "\n}\n"


def distinct_src(n=50):
    body = "\n".join(f"    let _a{i}: logic = undefined_{i};" for i in range(n))
    return "module Distinct {\n" + body + "\n}\n"


def repair_src(n=10):
    body = "\n".join(f"    let a{i}: logic = 1'b0;" for i in range(n))
    return "module FixMe {\n" + body + "\n}\n"


def hierarchy_src(root):
    f = root / "testcases" / "veryl" / "14_inst.veryl"
    if f.exists():
        return {"src/top.veryl": f.read_text()}
    return {"src/top.veryl": "module Top (o: output logic) { inst u_s: Sub (o); }\n"
                              "module Sub (o: output logic) { assign o = 1'b0; }\n"}


def run_cli(veryl, proj, args):
    t0 = time.perf_counter()
    r = subprocess.run([str(veryl), *args], cwd=proj, capture_output=True)
    dt = time.perf_counter() - t0
    return {
        "stdout_bytes": len(r.stdout),
        "stderr_bytes": len(r.stderr),
        "total_bytes": len(r.stdout) + len(r.stderr),
        "rc": r.returncode,
        "seconds": dt,
        "stdout": r.stdout.decode(errors="replace"),
    }


def run_mcp(veryl, proj, tool_calls):
    """tool_calls: list of (name, arguments). Returns per-call results."""
    reqs = [{"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}}]
    for i, (name, args) in enumerate(tool_calls, start=2):
        reqs.append({
            "jsonrpc": "2.0", "id": i, "method": "tools/call",
            "params": {"name": name, "arguments": {"project_dir": str(proj), **args}},
        })
    inp = "".join(json.dumps(r) + "\n" for r in reqs).encode()
    t0 = time.perf_counter()
    r = subprocess.run([str(veryl), "mcp"], input=inp, capture_output=True)
    dt = time.perf_counter() - t0
    lines = r.stdout.decode(errors="replace").splitlines()
    results = []
    for i, line in enumerate(lines):
        if i == 0:
            continue  # initialize response
        resp = json.loads(line)
        text = resp["result"]["content"][0]["text"]
        parsed = None
        try:
            parsed = json.loads(text)
        except json.JSONDecodeError:
            pass
        results.append({
            "text_bytes": len(text.encode()),
            "wire_bytes": len(line.encode()),
            "is_error": resp["result"].get("isError", False),
            "parsed": parsed,
        })
    return results, dt


def approx_tokens(nbytes):
    return round(nbytes / 4)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--veryl", required=True)
    ap.add_argument("--root", default=".")
    ap.add_argument("--out", default="mcp-token-report.md")
    ap.add_argument("--runs", type=int, default=3)
    a = ap.parse_args()
    veryl = pathlib.Path(a.veryl).resolve()
    root = pathlib.Path(a.root).resolve()
    rows = []
    invariants = []

    def arm_row(fixture, arm, bytes_n, seconds, extra=""):
        rows.append((fixture, arm, bytes_n, approx_tokens(bytes_n), round(seconds, 3), extra))

    fixtures = {
        "clean": {"src/top.veryl": clean_src()},
        "flood50-same-error": {"src/top.veryl": flood_src()},
        "flood50-distinct-errors": {"src/top.veryl": distinct_src()},
        "hierarchy": hierarchy_src(root),
    }

    for name, files in fixtures.items():
        # CLI arms (fresh copies share one dir; check is read-only)
        proj = make_project(files)
        human = [run_cli(veryl, proj, ["check"]) for _ in range(a.runs)]
        js = [run_cli(veryl, proj, ["check", "--format", "json", "--format-version", "1"])
              for _ in range(a.runs)]
        arm_row(name, "cli-check-human (stdout+stderr)",
                round(statistics.median(x["total_bytes"] for x in human)),
                statistics.median(x["seconds"] for x in human),
                f"rc={human[0]['rc']}")
        arm_row(name, "cli-check-json (stdout)",
                round(statistics.median(x["stdout_bytes"] for x in js)),
                statistics.median(x["seconds"] for x in js))
        json_report = json.loads(js[0]["stdout"]) if js[0]["stdout"].strip() else {}

        mcp_arms = [
            ("mcp-full", {"compact": False, "snippet": False}),
            ("mcp-compact", {"compact": True, "snippet": False}),
            ("mcp-compact-snippet", {"compact": True, "snippet": True}),
        ]
        parsed_by_arm = {}
        for arm, extra in mcp_arms:
            samples, worst = [], None
            for _ in range(a.runs):
                res, dt = run_mcp(veryl, proj, [("veryl_check", extra)])
                samples.append(res[0]["text_bytes"])
                worst = res[0]
                dt_med = dt
            arm_row(name, arm, round(statistics.median(samples)), dt_med)
            parsed_by_arm[arm] = worst["parsed"]

        # Invariants
        full = parsed_by_arm.get("mcp-full") or {}
        invariants.append((f"{name}: mcp-full == cli-json report",
                           full == json_report))
        comp = parsed_by_arm.get("mcp-compact") or {}
        full_diags = full.get("diagnostics", [])
        comp_diags = comp.get("diagnostics", [])
        if isinstance(comp_diags, list) and comp_diags and "count" in comp_diags[0]:
            total = sum(g.get("count", 0) for g in comp_diags)
            invariants.append((f"{name}: compact conservation sum(count)={total} == full {len(full_diags)}",
                               total == len(full_diags)))
        else:
            invariants.append((f"{name}: compact conservation (no groups/full empty)",
                               len(full_diags) == 0))

        if name == "hierarchy":
            res, _ = run_mcp(veryl, proj, [("veryl_outline", {}), ("veryl_hierarchy", {})])
            outline, hier = res[0]["parsed"], res[1]["parsed"]
            src_bytes = sum(len(s.encode()) for s in files.values())
            arm_row(name, "mcp-outline", res[0]["text_bytes"], 0,
                    f"entries={len(outline) if isinstance(outline, list) else '?'}; sources={src_bytes}B")
            arm_row(name, "mcp-hierarchy", res[1]["text_bytes"], 0,
                    f"modules={len(hier) if isinstance(hier, dict) else '?'}")

    # Repair arm: fresh copy per run (mutating), 10 unused variables.
    samples, ok_runs = [], 0
    for _ in range(a.runs):
        proj = make_project({"src/top.veryl": repair_src()})
        res, dt = run_mcp(veryl, proj, [("veryl_repair", {})])
        samples.append(res[0]["text_bytes"])
        if res[0]["parsed"] and res[0]["parsed"].get("success"):
            ok_runs += 1
    arm_row("repair10-unused", "mcp-repair (fmt+fix+recheck)",
            round(statistics.median(samples)), dt, f"success {ok_runs}/{a.runs}")
    invariants.append((f"repair10: final success in {ok_runs}/{a.runs} runs", ok_runs == a.runs))

    # Ratios vs CLI json on the flood fixture (headline number).
    def find(fixture, arm):
        for r in rows:
            if r[0] == fixture and r[1] == arm:
                return r[2]
        return None

    lines = [
        "# veryl-mcp token-consumption proof",
        "",
        f"Binary: `{veryl}` · runs/arm: {a.runs} (median bytes) · tokens ≈ bytes/4",
        "",
        "| fixture | arm | bytes | ~tokens | seconds | note |",
        "|---|---|---|---|---|---|",
    ]
    for fixture, arm, b, tok, sec, extra in rows:
        lines.append(f"| {fixture} | {arm} | {b} | {tok} | {sec} | {extra} |")
    lines += ["", "## Headline ratios (vs CLI `--format json` text bytes)", ""]
    for fixture in fixtures:
        base = find(fixture, "cli-check-json (stdout)")
        for arm in ("mcp-full", "mcp-compact", "mcp-compact-snippet"):
            v = find(fixture, arm)
            if base and v is not None:
                lines.append(f"- {fixture} / {arm}: {v} B vs {base} B = **{base / max(v,1):.2f}x smaller**"
                             if v < base else
                             f"- {fixture} / {arm}: {v} B vs {base} B = {v / base:.2f}x")
    lines += ["", "## Invariants", ""]
    all_ok = True
    for label, ok in invariants:
        all_ok &= ok
        lines.append(f"- [{'PASS' if ok else 'FAIL'}] {label}")
    lines.append("")
    lines.append(f"**Overall: {'PASS' if all_ok else 'FAIL'}**")
    report = "\n".join(lines) + "\n"
    pathlib.Path(a.out).write_text(report)
    print(report)
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
