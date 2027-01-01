use crate::ir::Config;
use crate::output_buffer;
use crate::simulator::Simulator;
use crate::tests::{analyze, analyze_top};
use veryl_analyzer::value::Value;

fn native_config(validate: bool) -> Config {
    Config {
        use_jit: true,
        validate,
        ..Default::default()
    }
}

#[test]
fn validated_event_keeps_the_marks_of_the_code_it_keeps() {
    // A validated fire keeps the compiled code's result, so the readers' marks
    // must come from that code (or mark everything), never from the
    // interpreter's run, whose stores were rolled back.
    let code = r#"
    module Top (clk: input clock, rst: input reset, o: output logic<8>) {
        var r: logic<8>;
        var c: logic<8>;
        always_ff (clk, rst) {
            if_reset { r = 0; c = 0; } else {
                c = c + 1;
                for i in 0..4 {
                    if i == 0 { r = c; if c[0] { break; } }
                }
            }
        }
        assign o = r;
    }
    "#;
    for validate in [false, true] {
        let ir = analyze(code, &native_config(validate));
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("clk").unwrap();
        let rst = sim.get_reset("rst").unwrap();
        sim.step_reset(&clk, &rst);
        let mut v = Vec::new();
        for _ in 0..8 {
            sim.step(&clk);
            sim.ensure_comb_updated();
            v.push(sim.get("o").unwrap().payload_u64());
        }
        assert_eq!(v, (0..8u64).collect::<Vec<_>>(), "validate={validate}");
    }
}

#[test]
fn validated_wide_select_reaches_its_readers() {
    let code = r#"
    module Top (
        i_clk: input  '_ clock,
        i_rst: input  '_ reset,
        i_v  : input  signed logic<32>,
        o_hi : output logic<32>,
        o_lo : output logic<32>,
    ) {
        var x: logic<1184>;
        always_ff {
            if_reset {
                x = 0;
            } else {
                x[1183:512] = i_v;
            }
        }
        assign o_hi = x[1183:1152];
        assign o_lo = x[543:512];
    }
    "#;
    let run = |config: &Config| {
        let ir = analyze(code, config);
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("i_clk").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();
        let mut out = vec![];
        for v in [0xFFFF_FFFFu64, 0x0000_0001, 0x8000_0000, 0x1234_5678] {
            sim.set("i_v", Value::new(v, 32, true));
            sim.step_reset(&clk, &rst);
            sim.step(&clk);
            out.push((
                sim.get("o_hi").unwrap().payload_u64(),
                sim.get("o_lo").unwrap().payload_u64(),
            ));
        }
        out
    };
    let interp = run(&Config::default());
    assert_eq!(run(&native_config(false)), interp, "plain");
    assert_eq!(run(&native_config(true)), interp, "validate");
}

#[test]
fn check_reruns_the_comb_without_repeating_its_output() {
    let code = r#"
    module Top (
        clk: input  clock   ,
        a  : input  logic<8>,
        o  : output logic<8>,
    ) {
        var t: logic<8>;
        always_comb {
            t = a + 1;
            if a == 8'd7 {
                $display("hit a=%h t=%h", a, t);
            }
        }
        always_ff (clk) {
            o = t;
        }
    }
    "#;
    output_buffer::enable();
    let ir = analyze(code, &native_config(false));
    ir.dataflow_check.set(1);
    let mut sim = Simulator::new(ir, None);
    let clk = sim.get_clock("clk").unwrap();
    for a in [5u64, 7, 9] {
        sim.set("a", Value::new(a, 8, false));
        sim.step(&clk);
    }
    let output = output_buffer::take();
    assert_eq!(output.matches("hit a=07 t=08").count(), 1, "{output:?}");
}

#[test]
fn check_reports_a_suppressed_mark() {
    if !crate::tests::native_on() {
        return;
    }
    let code = r#"
    module Top (
        a: input  logic<8>,
        o: output logic<8>,
    ) {
        assign o = a + 1;
    }
    "#;
    let ir = analyze(code, &native_config(false));
    assert!(ir.dataflow.is_some());
    ir.dataflow_check.set(1);
    ir.dataflow_check_panic.set(false);
    let mut sim = Simulator::new(ir, None);
    sim.set("a", Value::new(1, 8, false));
    assert_eq!(sim.get("o").unwrap().payload_u64(), 2);
    assert_eq!(sim.ir.dataflow_check_mismatches.get(), 0);

    sim.set("a", Value::new(5, 8, false));
    sim.ir.dataflow_dirty.borrow_mut().fill(0);
    // The reference value is kept even though the cell did not run.
    assert_eq!(sim.get("o").unwrap().payload_u64(), 6);
    assert_eq!(sim.ir.dataflow_check_mismatches.get(), 1);
    assert!(!sim.ir.dataflow_live.get());
}

/// `h` names `f` but its truncation drops it, so the sort puts `h` ahead of
/// the writer of `f`: that read is no read of the previous settle.
#[test]
fn a_truncation_dropping_a_variable_whole_keeps_the_cells() {
    if !crate::tests::dataflow_on() {
        return;
    }
    let code = r#"
    module Top (
        a: input  logic   ,
        b: input  logic<8>,
        o: output logic<8>,
        p: output logic   ,
    ) {
        var f: logic   ;
        var g: logic<8>;
        var h: logic<8>;
        assign h = {f, g} as 8;
        assign g = b + 8'd1;
        assign f = h[0] ^ a;
        assign o = h;
        assign p = f;
    }
    "#;
    let config = Config {
        use_jit: true,
        ..Default::default()
    };
    let ir = analyze(code, &config);
    assert!(ir.dataflow.as_ref().and_then(|d| d.root_set()).is_some());
    let mut sim = Simulator::new(ir, None);
    for (a, b) in [(0u64, 0u64), (1, 4), (0, 255), (1, 255)] {
        sim.set("a", Value::new(a, 1, false));
        sim.set("b", Value::new(b, 8, false));
        sim.ensure_comb_updated();
        let h = (b + 1) & 0xff;
        assert_eq!(sim.get("o").unwrap().payload_u64(), h);
        assert_eq!(sim.get("p").unwrap().payload_u64(), (h & 1) ^ a);
    }
}

/// Two cells (`x`, and `o` reading it with other inputs) and one apart.
const TWO_CELLS: &str = r#"
    module Top (
        a : input  logic<8>,
        z1: input  logic<8>,
        z2: input  logic<8>,
        c : input  logic<8>,
        o : output logic<8>,
        q : output logic<8>,
    ) {
        var x: logic<8>;
        assign x = a & 8'h0f;
        assign o = x + (z1 ^ z2);
        assign q = c + 1;
    }
"#;

#[test]
fn a_print_running_alone_finds_what_the_other_cells_left() {
    if !crate::tests::native_on() {
        return;
    }
    let code = r#"
    module Top (
        a: input  logic<8>,
        b: input  logic<8>,
        u: input  logic<8>,
        o: output logic<8>,
    ) {
        let x: logic<8> = a + 8'd1;
        always_comb {
            if b == 8'd1 {
                $display("x=%h", x);
            }
        }
        assign o = b;
    }
    "#;
    output_buffer::enable();
    let ir = analyze(code, &native_config(false));
    assert!(ir.dataflow.is_some());
    let mut sim = Simulator::new(ir, None);
    let v = |x: u64| Value::new(x, 8, false);
    sim.set("b", v(0));
    sim.set("a", v(0x50));
    sim.get("o").unwrap();
    output_buffer::take();
    output_buffer::enable();
    sim.set("b", v(1));
    sim.get("o").unwrap();
    // `u` has no reader: only the side-effect cell runs.
    sim.set("u", v(7));
    sim.get("o").unwrap();
    let out = output_buffer::take();
    assert!(out.contains("x="), "{out:?}");
    assert_eq!(
        out.matches("x=51").count(),
        out.matches("x=").count(),
        "{out:?}"
    );
}

#[test]
fn readmemh_in_an_event_reaches_its_comb_readers() {
    let hex = std::env::temp_dir().join(format!("df_readmemh_{}.hex", std::process::id()));
    std::fs::write(&hex, "0A 14 1E 28\n").unwrap();
    let code = format!(
        r#"
    module Top (clk: input '_ clock, o: output logic<8>, p: output logic<8>) {{
        #[allow(initial_assign)]
        var mem: logic<8> [4];
        #[allow(initial_assign)]
        var q: logic<8>;
        initial {{
            $readmemh("{}", mem);
            q = 8'h33;
        }}
        always_ff (clk) {{ q = q + 1; }}
        assign o = mem[1] + mem[2];
        assign p = q;
    }}
    "#,
        hex.to_str().unwrap().replace('\\', "\\\\")
    );
    for config in [native_config(false), native_config(true)] {
        let ir = analyze(&code, &config);
        let mut sim = Simulator::new(ir, None);
        let mut trace = vec![];
        let mut rec = |sim: &mut Simulator| {
            trace.push((
                sim.get("o").unwrap().payload_u64(),
                sim.get("p").unwrap().payload_u64(),
            ));
        };
        rec(&mut sim);
        sim.step(&crate::ir::Event::Initial);
        rec(&mut sim);
        let clk = sim.get_clock("clk").unwrap();
        sim.step(&clk);
        rec(&mut sim);
        assert_eq!(trace[1..], [(0x32, 0x33), (0x32, 0x34)], "{config:?}");
    }
    let _ = std::fs::remove_file(&hex);
}

#[test]
fn validate_checks_the_dataflow_settle() {
    if !crate::tests::native_on() {
        return;
    }
    let code = r#"
    module Top (
        a: input  logic<8>,
        o: output logic<8>,
    ) {
        assign o = a + 1;
    }
    "#;
    let ir = analyze(code, &native_config(true));
    assert!(ir.dataflow.is_some());
    let mut sim = Simulator::new(ir, None);
    sim.set("a", Value::new(1, 8, false));
    assert_eq!(sim.get("o").unwrap().payload_u64(), 2);
    sim.set("a", Value::new(5, 8, false));
    sim.ir.dataflow_dirty.borrow_mut().fill(0);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| sim.get("o")));
    assert!(r.is_err(), "a suppressed mark must fail --backend-validate");
}

/// The report names a module with statements left to the interpreter, in a
/// cell or in an event, and none whose statements all compiled.
#[test]
fn statements_left_to_the_interpreter_are_reported() {
    if !crate::tests::dataflow_on() || !crate::backend::lir::enabled() {
        return;
    }
    let config = Config {
        use_jit: true,
        ..Default::default()
    };
    let left = |name: &str, op: &str| -> Option<usize> {
        let code = format!(
            "module {name} (
                clk: input clock, rst: input reset,
                a: input logic<200>, b: input logic<200>,
                o: output logic<200>, q: output logic<200>,
            ) {{
                assign o = a {op} b;
                always_ff {{
                    if_reset {{ q = 0; }}
                    else {{ q = b {op} a; }}
                }}
            }}"
        );
        let mut sim = Simulator::new(
            crate::tests::analyze_top(&code, &config, name).unwrap(),
            None,
        );
        let clk = sim.get_clock("clk").unwrap();
        let rst = sim.get_reset("rst").unwrap();
        sim.step_reset(&clk, &rst);
        sim.set("a", Value::new(7, 200, false));
        sim.set("b", Value::new(7, 200, false));
        sim.step(&clk);
        let same = if op == "/" { 1 } else { 14 };
        assert_eq!(sim.get("o").unwrap().payload_u64(), same);
        assert_eq!(sim.get("q").unwrap().payload_u64(), same);
        let all = crate::residency::interpreted_statements();
        all.into_iter().find(|x| x.0 == name).map(|x| x.1)
    };
    assert_eq!(left("InterpLeftNone", "+"), None);
    // The cell's assignment, and the event's branch with what is in it.
    assert!(left("InterpLeftWideDiv", "/").is_some_and(|n| n >= 3));
}

#[test]
fn a_flop_driven_clock_beside_a_gated_one_fires_on_the_master_step() {
    let code = r#"
    module Top (
        i_clk: input  '_ clock,
        i_rst: input  '_ reset,
        i_en : input     logic,
        o_cnt: output    logic<8>,
        o_g  : output    logic<8>,
    ) {
        var half: logic;
        always_ff (i_clk, i_rst) {
            if_reset { half = 0; } else { half = !half; }
        }
        let clk_half: '_ clock = half;
        let clk_g   : '_ clock = i_clk & i_en;
        var cnt: logic<8>;
        always_ff (clk_half, i_rst) {
            if_reset { cnt = 0; } else { cnt += 1; }
        }
        var g: logic<8>;
        always_ff (clk_g, i_rst) {
            if_reset { g = 0; } else { g += 1; }
        }
        assign o_cnt = cnt;
        assign o_g   = g;
    }
    "#;
    for config in Config::all() {
        let ir = analyze(code, &config);
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("i_clk").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();
        sim.set("i_en", Value::new(1, 1, false));
        sim.step_reset(&clk, &rst);
        for step in 1..=8u64 {
            sim.step(&clk);
            let cnt = sim.get("o_cnt").unwrap().payload_u64();
            assert_eq!(cnt, step.div_ceil(2), "step {step}, {config:?}");
        }
    }
}

#[test]
fn the_native_cells_settle_the_comb() {
    if !crate::tests::dataflow_on() {
        return;
    }
    let code = r#"
    module Top (
        clk: input  clock   ,
        rst: input  reset   ,
        a  : input  logic<8>,
        o  : output logic<8>,
        p  : output logic<8>,
    ) {
        var r: logic<8>;
        always_ff (clk, rst) {
            if_reset { r = 0; } else { r = r + 1; }
        }
        let x: logic<8> = a + 8'd3;
        assign o = x ^ r;
        assign p = a * 8'd2;
    }
    "#;
    let config = Config {
        use_jit: true,
        ..Default::default()
    };
    let ir = analyze(code, &config);
    assert!(ir.dataflow.as_ref().is_some_and(|d| d.root_set().is_some()));
    let mut sim = Simulator::new(ir, None);
    let clk = sim.get_clock("clk").unwrap();
    let rst = sim.get_reset("rst").unwrap();
    sim.step_reset(&clk, &rst);
    let v = |x: u64| Value::new(x, 8, false);
    for (i, a) in [5u64, 5, 9, 250, 250, 0].into_iter().enumerate() {
        sim.set("a", v(a));
        sim.step(&clk);
        let r = (i as u64 + 1) & 0xff;
        assert_eq!(
            sim.get("o").unwrap().payload_u64(),
            ((a + 3) & 0xff) ^ r,
            "cycle {i}"
        );
        assert_eq!(
            sim.get("p").unwrap().payload_u64(),
            (a * 2) & 0xff,
            "cycle {i}"
        );
    }
}

#[test]
fn cells_settle_without_compiling_the_chunks() {
    if !crate::tests::dataflow_on() {
        return;
    }
    let config = Config {
        use_jit: true,
        ..Default::default()
    };
    let mut ir = analyze(TWO_CELLS, &config);
    // The self-checks run the chunks.
    ir.skip_settle_converge_check();
    ir.dataflow_check.set(0);
    let mut sim = Simulator::new(ir, None);
    for x in 0..4096u64 {
        let (a, c) = (x & 0xff, x >> 4 & 0xff);
        sim.set("a", Value::new(a, 8, false));
        sim.set("c", Value::new(c, 8, false));
        assert_eq!(sim.get("o").unwrap().payload_u64(), a & 15);
        assert_eq!(sim.get("q").unwrap().payload_u64(), (c + 1) & 0xff);
    }
    assert!(sim.ir.comb_statements.built().is_none());
}

/// A counter under `validate`, after `tamper` has changed what the
/// interpreter runs beside it.
fn run_tampered(tamper: impl Fn(&mut crate::ir::run::reference::Reference)) {
    let code = r#"
    module Top (clk: input clock, rst: input reset, o: output logic<8>) {
        var r: logic<8>;
        always_ff {
            if_reset { r = 0; } else { r += 1; }
        }
        assign o = r ^ 8'h55;
    }
    "#;
    let config = Config {
        use_jit: true,
        validate: true,
        ..Default::default()
    };
    let mut sim = Simulator::new(analyze(code, &config), None);
    tamper(sim.ir.reference.as_mut().unwrap());
    let clk = sim.get_clock("clk").unwrap();
    let rst = sim.get_reset("rst").unwrap();
    sim.step(&rst);
    for _ in 0..4 {
        sim.step(&clk);
    }
    assert_eq!(sim.get("o").unwrap().payload_u64(), 4 ^ 0x55);
}

#[test]
fn validation_accepts_the_same_code() {
    run_tampered(|_| ());
}

#[test]
#[should_panic(expected = "CHECK MISMATCH")]
fn validation_sees_a_settle_that_differs() {
    run_tampered(|r| r.comb.clear());
}

#[test]
#[should_panic(expected = "the compiled event differs")]
fn validation_sees_an_event_that_differs() {
    run_tampered(|r| r.events.values_mut().for_each(Vec::clear));
}

/// Two halves that change in turn but read the same rarely changing `k`, a
/// memory and a print. Tests share settles compiled in one process, so each
/// passes a `start` of its own.
#[cfg(not(target_family = "wasm"))]
fn mixed_code(start: u32) -> String {
    let mut body = String::new();
    for i in 0..64 {
        let (p, q) = match i {
            0 => ("a".to_string(), "b".to_string()),
            _ => (format!("x{}", i - 1), format!("y{}", i - 1)),
        };
        let i8 = i % 8;
        body.push_str(&format!(
            "        var x{i}: logic<32>;\n        var y{i}: logic<32>;\n        \
             assign x{i} = ({p} ^ ({p} >> 3)) + (k{i8} ^ 32'd{i});\n        \
             assign y{i} = ({q} ^ ({q} << 5)) - (k{i8} & 32'd{i});\n",
        ));
    }
    let each = |f: &dyn Fn(usize) -> String| (0..8).map(f).collect::<String>();
    let decls = each(&|i| format!("        var k{i}: logic<32>;\n"));
    let resets = each(&|i| format!("k{i} = {i}; "));
    let steps = each(&|i| format!("k{i} = k{i} + x{i}; "));
    format!(
        r#"
    module Top (
        clk: input  clock    ,
        rst: input  reset    ,
        o  : output logic<32>,
        p  : output logic<32>,
        r  : output logic<32>,
    ) {{
        var a: logic<32>;
        var b: logic<32>;
{decls}
        var n: logic<16>;
        var m: logic<32> [16];
{body}
        always_ff (clk, rst) {{
            if_reset {{
                a = {start}; b = 2; n = 0; {resets}
                for i in 0..16 {{ m[i] = 0; }}
            }} else {{
                n = n + 1;
                if n[0] {{ a = x63; }} else {{ b = y63; }}
                if n[7:0] == 0 {{ {steps} }}
                m[n[3:0]] = y11;
            }}
        }}
        always_comb {{
            if n == 16'd9 {{ $display("nine %h", x63); }}
        }}
        assign o = x63;
        assign p = y63;
        assign r = m[a[3:0]] + x11 + 32'd{start};
    }}
    "#
    )
}

#[cfg(not(target_family = "wasm"))]
fn run_mixed(code: &str, config: &Config, steps: usize) -> (Vec<u64>, String) {
    output_buffer::enable();
    crate::backend::cells::cache_clear();
    let mut sim = Simulator::new(analyze(code, config), None);
    let clk = sim.get_clock("clk").unwrap();
    let rst = sim.get_reset("rst").unwrap();
    sim.step_reset(&clk, &rst);
    let mut out = Vec::new();
    for i in 0..steps {
        sim.step(&clk);
        if i < 100 || i + 100 > steps {
            sim.ensure_comb_updated();
            out.extend(["o", "p", "r"].map(|v| sim.get(v).unwrap().payload_u64()));
        }
    }
    drop(sim);
    (out, output_buffer::take())
}

#[cfg(not(target_family = "wasm"))]
#[test]
fn any_grouping_of_the_units_settles_the_same() {
    use crate::ir::opt::regroup::{Mode, TEST_MODE};
    let code = mixed_code(1);
    for use_4state in [false, true] {
        let config = |validate| Config {
            use_4state,
            ..native_config(validate)
        };
        let want = run_mixed(&code, &config(false), 200);
        assert_eq!(want.1.matches("nine").count(), 1);
        for seed in 0..12 {
            TEST_MODE.set(Some(Mode::Random(seed)));
            let got = run_mixed(&code, &config(seed % 2 == 0), 200);
            TEST_MODE.set(None);
            assert_eq!(got, want, "seed {seed}");
        }
    }
}

#[cfg(not(target_family = "wasm"))]
#[test]
fn a_run_leaves_better_cells_for_the_next_build() {
    use crate::backend::code_cache::TEST_DIR;
    use crate::ir::opt::regroup::{Mode, TEST_MODE};
    if !crate::tests::native_on() {
        return;
    }
    let code = mixed_code(3);
    let config = native_config(false);
    let thread = std::thread::current().id();
    let dir = std::env::temp_dir().join(format!("veryl_groups_{}_{thread:?}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    TEST_DIR.with(|d| *d.borrow_mut() = Some(dir.clone()));
    let cells = || {
        crate::backend::cells::cache_clear();
        let ir = analyze(&code, &config);
        let rt = ir.dataflow.as_ref().and_then(|d| d.root_set()).unwrap();
        (rt.plan.cells.clone(), rt.laid_out.iter().all(|&l| l))
    };
    let before = cells();
    TEST_MODE.set(Some(Mode::Wait));
    let short = run_mixed(&code, &config, 200);
    assert_eq!(cells(), before, "a short run shows nothing");
    let first = run_mixed(&code, &config, 80_000);
    let after = cells();
    assert_ne!(after.0, before.0);
    assert!(after.1, "the code is laid out by the counts");
    let second = run_mixed(&code, &config, 80_000);
    assert_eq!(cells(), after, "the cells still fit");
    assert_eq!(run_mixed(&code, &config, 200), short);
    TEST_MODE.set(None);
    TEST_DIR.with(|d| *d.borrow_mut() = None);
    std::fs::remove_dir_all(&dir).unwrap();
    assert_eq!(first, second);
}

/// The instances of a template share the cells their runs asked for.
#[cfg(not(target_family = "wasm"))]
#[test]
fn a_run_leaves_better_cells_for_a_template() {
    use crate::backend::code_cache::TEST_DIR;
    use crate::ir::opt::regroup::{Mode, TEST_MODE};
    if !crate::tests::native_on() {
        return;
    }
    let cell = mixed_code(3)
        .replace(
            "module Top (",
            "module Cell (\n        by: input logic<16>,",
        )
        .replace("n = n + 1;", "n = n + by;");
    assert_eq!(cell.matches("by").count(), 2);
    let mut code = cell;
    code.push_str("module Top (clk: input clock, rst: input reset, ");
    code.push_str("o: output logic<32>, p: output logic<32>, r: output logic<32>) {\n");
    for i in 0..3 {
        code.push_str(&format!(
            "var o{i}: logic<32>; var p{i}: logic<32>; var r{i}: logic<32>;\n"
        ));
        let by = 2 * i + 1;
        code.push_str(&format!(
            "inst c{i}: Cell (by: 16'd{by}, clk, rst, o: o{i}, p: p{i}, r: r{i});\n"
        ));
    }
    for v in ["o", "p", "r"] {
        code.push_str(&format!(
            "assign {v} = {v}0 ^ {{{v}1[30:0], {v}1[31]}} ^ {{{v}2[28:0], {v}2[31:29]}};\n"
        ));
    }
    code.push_str("}\n");
    let flat = native_config(false);
    let config = Config {
        hier_templates: Some(1),
        ..flat.clone()
    };
    let thread = std::thread::current().id();
    let dir = std::env::temp_dir().join(format!("veryl_shared_{}_{thread:?}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    TEST_DIR.with(|d| *d.borrow_mut() = Some(dir.clone()));
    let cells = || {
        let ir = analyze(&code, &config);
        let mut runs = ir.hier_runs.iter().flatten();
        let cells = &runs.next().expect("no template class runs").cells;
        assert!(runs.all(|r| std::sync::Arc::ptr_eq(&r.cells, cells)));
        cells.fingerprint
    };
    TEST_MODE.set(Some(Mode::Wait));
    let before = cells();
    let first = run_mixed(&code, &config, 30_000);
    let after = cells();
    assert_ne!(after, before);
    let second = run_mixed(&code, &config, 30_000);
    assert_eq!(cells(), after, "the cells still fit");
    TEST_MODE.set(Some(Mode::Off));
    let want = run_mixed(&code, &flat, 30_000);
    TEST_MODE.set(None);
    TEST_DIR.with(|d| *d.borrow_mut() = None);
    std::fs::remove_dir_all(&dir).unwrap();
    assert_eq!(first, want);
    assert_eq!(second, want);
}

#[cfg(not(target_family = "wasm"))]
#[test]
fn cells_may_change_during_a_run() {
    use crate::ir::opt::regroup::{Mode, TEST_MODE};
    if !crate::tests::native_on() {
        return;
    }
    let run = |code: &str, config: &Config, mode| {
        TEST_MODE.set(Some(mode));
        let out = run_mixed(code, config, 80_000);
        TEST_MODE.set(None);
        out
    };
    let code = mixed_code(5);
    for use_4state in [false, true] {
        let config = |validate_stride| Config {
            use_4state,
            validate_stride,
            ..native_config(validate_stride != 0)
        };
        let want = run(&code, &config(0), Mode::Off);
        for seed in 0..4 {
            assert_eq!(run(&code, &config(0), Mode::Shuffle(seed)), want);
        }
        assert_eq!(run(&code, &config(64), Mode::Shuffle(9)), want);
        assert_eq!(run(&code, &config(0), Mode::Wait), want);
        assert_eq!(run(&code, &config(0), Mode::On), want);
    }
}

#[cfg(not(target_family = "wasm"))]
#[test]
fn a_run_takes_better_cells() {
    use crate::ir::opt::regroup::{Mode, TEST_MODE};
    if !crate::tests::native_on() {
        return;
    }
    let code = mixed_code(7);
    TEST_MODE.set(Some(Mode::Wait));
    crate::backend::cells::cache_clear();
    let mut sim = Simulator::new(analyze(&code, &native_config(false)), None);
    let cells = |sim: &Simulator| {
        let rt = sim.ir.dataflow.as_ref().and_then(|d| d.root_set()).unwrap();
        (rt.plan.cells.clone(), rt.laid_out.iter().all(|&l| l))
    };
    let clk = sim.get_clock("clk").unwrap();
    let rst = sim.get_reset("rst").unwrap();
    sim.step_reset(&clk, &rst);
    let mut used = vec![cells(&sim)];
    for _ in 0..200_000 {
        sim.step(&clk);
        let now = cells(&sim);
        if used.last() != Some(&now) {
            used.push(now);
        }
    }
    TEST_MODE.set(None);
    // The new cells count, the old ones run meanwhile, and as the design
    // keeps its habits, the code laid out by the counts stays.
    let [old, counting, back, new] = &used[..] else {
        panic!("{} changes", used.len() - 1);
    };
    assert_eq!(old, back);
    assert_ne!(old.0, new.0);
    assert_eq!(counting.0, new.0);
    assert!(!old.1 && !counting.1 && new.1);
}

/// Cells an edit leaves alone keep the code a run laid out; the run after
/// counts only the others.
#[cfg(not(target_family = "wasm"))]
#[test]
fn an_edit_keeps_the_code_laid_out_by_a_run() {
    use crate::backend::code_cache::TEST_DIR;
    use crate::ir::keep::last_build::REUSED;
    use crate::ir::opt::regroup::{Mode, TEST_MODE};
    if !crate::tests::native_on() {
        return;
    }
    let thread = std::thread::current().id();
    let dir = std::env::temp_dir().join(format!("veryl_laid_{}_{thread:?}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    TEST_DIR.set(Some(dir.clone()));
    TEST_MODE.set(Some(Mode::Wait));
    let config = native_config(false);
    let top: veryl_parser::resource_table::StrId = "Top".into();
    // `(outputs, printed, cells, cells laid out when built)`.
    let run = |code: &str, kept: bool, steps: usize| {
        output_buffer::enable();
        crate::backend::cells::cache_clear();
        let ir = crate::tests::analyze_air(code);
        let mut session = crate::ir::BuildSession::new(&ir, &config, &[top]);
        if kept {
            session.keep_plans("laid".into(), code.into());
        }
        let mut sim = Simulator::new(session.build_ir(top).unwrap(), None);
        let rt = sim.ir.dataflow.as_ref().and_then(|d| d.root_set()).unwrap();
        let laid = rt.laid_out.iter().filter(|&&l| l).count();
        let cells = rt.laid_out.len();
        let (clk, rst) = (sim.get_clock("clk").unwrap(), sim.get_reset("rst").unwrap());
        sim.step_reset(&clk, &rst);
        let mut out = Vec::new();
        for i in 0..steps {
            sim.step(&clk);
            if i % 1000 < 3 {
                sim.ensure_comb_updated();
                out.push(["o", "p", "r"].map(|v| sim.get(v).unwrap().payload_u64()));
            }
        }
        drop(sim);
        (out, output_buffer::take(), cells, laid)
    };
    let code = mixed_code(3);
    let edited = code.replacen("(k5 ^ 32'd5)", "(k5 ^ 32'd77)", 1);
    assert_ne!(code, edited);
    assert_eq!(run(&code, true, 80_000).3, 0);
    let before = REUSED.get();
    let (out, printed, cells, laid) = run(&edited, true, 80_000);
    assert!(REUSED.get() - before >= cells / 2);
    assert!(laid >= cells / 2 && laid < cells, "{laid} of {cells}");
    let expected = run(&edited, false, 80_000);
    assert_eq!((out, printed), (expected.0, expected.1));
    let (_, _, cells, laid) = run(&edited, true, 10);
    assert_eq!(laid, cells);
    TEST_MODE.set(None);
    TEST_DIR.set(None);
    std::fs::remove_dir_all(&dir).unwrap();
}

/// Enough registers for a gate over their event, fed by `d` alone.
fn gated_registers() -> String {
    let vars: String = (0..80).map(|i| format!("var r{i}: logic<16>;")).collect();
    let resets: String = (0..80).map(|i| format!("r{i} = 0;")).collect();
    let steps: String = (0..80)
        .map(|i| format!("r{i} = if r{} == 16'hffff ? 0 : d ^ {i};", (i + 79) % 80))
        .collect();
    let sums: String = (0..80)
        .map(|i| match i {
            0 => "var x0: logic<16>; assign x0 = r0;".to_string(),
            _ => format!("var x{i}: logic<16>; assign x{i} = x{} ^ r{i};", i - 1),
        })
        .collect();
    format!(
        "module Follow (
            clk: input clock, rst: input reset,
            d: input logic<16>, q: output logic<16>, o: output logic<16>,
        ) {{
            {vars}
            always_ff (clk, rst) {{ if_reset {{ {resets} }} else {{ {steps} }} }}
            assign q = r5;
            {sums}
            assign o = x79;
        }}"
    )
}

#[test]
fn a_store_of_the_testbench_only_an_event_reads_runs_its_gate() {
    use crate::testbench::{TestResult, run_native_testbench};
    let code = format!(
        r#"{}
        #[test(t)]
        module t {{
            inst clk: $tb::clock_gen;
            inst rst: $tb::reset_gen (clk);
            var d: logic<16>;
            var q: logic<16>;
            var o: logic<16>;
            inst u: Follow (clk, rst, d, q, o);
            initial {{
                d = 1;
                rst.assert();
                clk.next(5);
                d = 100;
                clk.next(1);
                $assert(q == 97);
                d = 7;
                clk.next(3);
                $assert(q == 2);
                $finish();
            }}
        }}"#,
        gated_registers()
    );
    let result = analyze_top(&code, &native_config(false), "t")
        .inspect(|ir| assert!(ir.gated))
        .map(|ir| run_native_testbench(ir, None, "t".to_string()));
    assert!(matches!(result, Ok(Ok(TestResult::Pass))), "{result:?}");
}

#[test]
fn a_register_changing_only_its_mask_runs_the_gates_reading_it() {
    let code = format!(
        "{}
        module Top (
            clk: input clock, rst: input reset,
            a: input logic<16>, q: output logic<16>, o: output logic<16>,
        ) {{
            var d: logic<16>;
            always_ff (clk, rst) {{ if_reset {{ d = 0; }} else {{ d = a; }} }}
            inst u: Follow (clk, rst, d, q, o);
        }}",
        gated_registers()
    );
    let run = |use_jit: bool| -> Vec<String> {
        let config = Config {
            use_4state: true,
            use_jit,
            ..native_config(false)
        };
        let ir = analyze(&code, &config);
        assert!(ir.gated);
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("clk").unwrap();
        let rst = sim.get_reset("rst").unwrap();
        sim.set("a", Value::new(0, 16, false));
        sim.step(&rst);
        let x = |payload| {
            Value::U64(veryl_analyzer::value::ValueU64 {
                payload,
                mask_xz: 0xffff,
                width: 16,
                signed: false,
            })
        };
        let zero = Value::new(0, 16, false);
        let ones = Value::new(0xffff, 16, false);
        let mut out = Vec::new();
        for a in [&zero, &x(0), &zero, &ones, &x(0xffff), &ones] {
            sim.set("a", a.clone());
            for _ in 0..4 {
                sim.step(&clk);
                out.push(format!("{:?}", sim.get("q").unwrap()));
            }
        }
        out
    };
    assert_eq!(run(true), run(false));
}
