use crate::ir::Config;
use crate::output_buffer;
use crate::simulator::Simulator;
use crate::tests::analyze;
use veryl_analyzer::value::Value;

fn aot_config(validate: bool) -> Config {
    Config {
        use_4state: false,
        use_jit: true,
        aot_c: true,
        aot_c_event: true,
        aot_c_async: false,
        validate,
        aot_c_min_stmts: 0,
        ..Default::default()
    }
}

#[test]
fn validated_event_keeps_the_marks_of_the_code_it_keeps() {
    // A validated fire keeps the Cranelift result, so the readers' marks must
    // come from the Cranelift code (or mark everything), never from the AOT-C
    // function whose stores were rolled back.
    if !crate::backend::aot_c::cc_available() {
        return;
    }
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
        let ir = analyze(code, &aot_config(validate));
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
fn validate_reports_an_event_that_misses_its_marks() {
    if !crate::tests::dataflow_on() || !crate::tests::aot_c_loads() {
        return;
    }
    let code = r#"
    module ValidateMissingMarks (clk: input clock, rst: input reset, o: output logic<8>) {
        var r: logic<8>;
        always_ff (clk, rst) {
            if_reset { r = 0; } else { r = r + 3; }
        }
        assign o = r ^ 8'h5a;
    }
    "#;
    // With the FF optimisation `r` is stored in comb storage, so the event
    // marks at a comb store; without it, at its log push.
    for disable_ff_opt in [false, true] {
        let config = Config {
            disable_ff_opt,
            ..aot_config(true)
        };
        let run = |drop_marks: bool| -> Option<String> {
            crate::backend::aot_c::emit::DROP_DF_MARKS.with(|d| d.set(drop_marks));
            let result = std::panic::catch_unwind(|| {
                let ir = crate::tests::analyze_top(code, &config, "ValidateMissingMarks").unwrap();
                assert!(ir.dataflow_ready());
                let mut sim = Simulator::new(ir, None);
                let clk = sim.get_clock("clk").unwrap();
                let rst = sim.get_reset("rst").unwrap();
                sim.step_reset(&clk, &rst);
                for _ in 0..4 {
                    sim.step(&clk);
                    sim.ensure_comb_updated();
                }
            });
            crate::backend::aot_c::emit::DROP_DF_MARKS.with(|d| d.set(false));
            result.err().map(|e| {
                e.downcast_ref::<&str>()
                    .map(|s| s.to_string())
                    .or_else(|| e.downcast_ref::<String>().cloned())
                    .unwrap_or_default()
            })
        };
        assert_eq!(run(false), None, "disable_ff_opt={disable_ff_opt}");
        let panic = run(true).expect("an event without its marks is reported");
        assert!(
            panic.contains("unmarked"),
            "disable_ff_opt={disable_ff_opt}: {panic}"
        );
    }
}

#[test]
fn validated_wide_select_reaches_its_readers() {
    if !crate::backend::aot_c::cc_available() {
        return;
    }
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
    assert_eq!(run(&aot_config(false)), interp, "plain");
    assert_eq!(run(&aot_config(true)), interp, "validate");
}

#[test]
fn check_reruns_the_comb_without_repeating_its_output() {
    if !crate::backend::aot_c::cc_available() {
        return;
    }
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
    let ir = analyze(code, &aot_config(false));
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
    if !crate::tests::dataflow_on() || !crate::backend::aot_c::cc_available() {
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
    let ir = analyze(code, &aot_config(false));
    assert!(ir.dataflow_ready());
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

#[test]
fn a_declined_dataflow_settle_is_reported() {
    if !crate::tests::dataflow_on() {
        return;
    }
    let listed = |name: &str| {
        crate::residency::degraded_modules().contains(&format!("dataflow_declined:{name}"))
    };
    let code = |name: &str| {
        format!("module {name} (a: input logic<8>, o: output logic<8>) {{ assign o = a + 1; }}")
    };
    let four_state = Config {
        use_4state: true,
        ..aot_config(false)
    };
    let name = "DfDeclinedFourState";
    crate::tests::analyze_top(&code(name), &four_state, name).unwrap();
    assert!(listed(name), "a 4-state module big enough for AOT-C");

    // Below the size floor no dataflow settle is expected.
    let small = Config {
        aot_c_min_stmts: usize::MAX,
        ..four_state
    };
    let name = "DfDeclinedTooSmall";
    crate::tests::analyze_top(&code(name), &small, name).unwrap();
    assert!(!listed(name), "a module below the size floor");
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

/// Two cells (`x`, and `o` reading it with other inputs) plus an unrelated
/// cell `q` that drives settles without touching the others.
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

/// Settles through `c` and `q` until the runtime picks the given mode; a
/// period's probe window runs the per-cell entry.
fn settle_until_mode(sim: &mut Simulator, coarse: bool, tick: &mut u64) {
    if !coarse {
        sim.ir.dataflow_mode.restart_period();
    }
    for _ in 0..8192 {
        if sim.ir.dataflow_mode.was_coarse.get() == coarse {
            return;
        }
        *tick += 1;
        sim.set("c", Value::new(*tick & 0x7f, 8, false));
        sim.get("q").unwrap();
    }
    panic!("the mode never became coarse={coarse}");
}

#[test]
fn leaving_the_whole_settle_entry_reruns_every_cell() {
    if !crate::tests::dataflow_on() || !crate::tests::aot_c_loads() {
        return;
    }
    let ir = analyze(TWO_CELLS, &aot_config(false));
    assert!(
        ir.dataflow
            .as_ref()
            .unwrap()
            .root_set()
            .unwrap()
            .cell
            .get()
            .unwrap()
            .coarse_func
            .is_some()
    );
    let mut sim = Simulator::new(ir, None);
    let v = |x: u64| Value::new(x, 8, false);
    sim.set("z1", v(0));
    sim.set("z2", v(0));
    sim.set("a", v(0x31));
    assert_eq!(sim.get("o").unwrap(), v(0x01));
    let mut tick = 0;
    settle_until_mode(&mut sim, true, &mut tick);
    // The whole-settle entry moves `x` past its cell's boundary shadow.
    sim.set("a", v(0x36));
    assert_eq!(sim.get("o").unwrap(), v(0x06));
    settle_until_mode(&mut sim, false, &mut tick);
    // `x` returns to the value in that shadow, so only a rerun of every cell
    // reaches `o`.
    sim.set("a", v(0x41));
    assert_eq!(sim.get("o").unwrap(), v(0x01));
}

#[test]
fn whole_settle_entry_runs_after_an_unmarked_commit() {
    if !crate::tests::dataflow_on() || !crate::tests::aot_c_loads() {
        return;
    }
    let code = r#"
    module Top (
        clk: input  clock   ,
        a  : input  logic<8>,
        c  : input  logic<8>,
        o  : output logic<8>,
        q  : output logic<8>,
    ) {
        var r: logic<8>;
        always_ff (clk) { r = a; }
        assign o = r + 1;
        assign q = c + 1;
    }
    "#;
    let ir = analyze(code, &aot_config(false));
    assert!(
        ir.dataflow
            .as_ref()
            .unwrap()
            .root_set()
            .unwrap()
            .cell
            .get()
            .unwrap()
            .coarse_func
            .is_some()
    );
    let mut sim = Simulator::new(ir, None);
    let clk = sim.get_clock("clk").unwrap();
    let v = |x: u64| Value::new(x, 8, false);
    sim.set("a", v(3));
    sim.step(&clk);
    assert_eq!(sim.get("o").unwrap(), v(4));
    let mut tick = 0;
    settle_until_mode(&mut sim, true, &mut tick);
    // Nothing combinational reads `a`: only the commit says `r` moved.
    sim.set("a", v(9));
    sim.step(&clk);
    assert_eq!(sim.get("o").unwrap(), v(10));
}

#[test]
fn idle_settles_do_not_dilute_the_mode_probe() {
    if crate::tests::dataflow_on() && crate::tests::aot_c_loads() {
        idle_settles_leave_the_mode_whole(&aot_config(false));
    }
}

#[test]
fn idle_settles_do_not_dilute_the_mode_probe_without_cc() {
    if crate::tests::dataflow_on() {
        idle_settles_leave_the_mode_whole(&Config {
            use_jit: true,
            ..Default::default()
        });
    }
}

/// Every settle that dirties a cell runs all of them, which the whole-settle
/// entry does more cheaply; the many settles between them dirty nothing and
/// cost the same in either mode.
fn idle_settles_leave_the_mode_whole(config: &Config) {
    let code = r#"
    module Top (
        a: input  logic<8>,
        u: input  logic<8>,
        o: output logic<8>,
        q: output logic<8>,
    ) {
        var x: logic<8>;
        assign x = a & 8'h0f;
        assign o = x + 1;
        assign q = a ^ 8'h55;
    }
    "#;
    let ir = analyze(code, config);
    let mut sim = Simulator::new(ir, None);
    let v = |x: u64| Value::new(x, 8, false);
    for tick in 0..4096u64 {
        if tick % 64 == 0 {
            sim.set("a", v(tick / 64));
        } else {
            sim.set("u", v(tick & 0xff));
        }
        sim.get("q").unwrap();
    }
    assert!(sim.ir.dataflow_mode.was_coarse.get());
}

#[test]
fn settles_after_a_quiet_commit_stay_in_the_mode_probe() {
    // The whole-settle entry runs after every commit, even one that changed
    // nothing a cell reads, so those settles count against it.
    if !crate::tests::dataflow_on() || !crate::tests::aot_c_loads() {
        return;
    }
    let code = r#"
    module Top (
        clk: input  clock   ,
        a  : input  logic<8>,
        o  : output logic<8>,
        q  : output logic<8>,
    ) {
        var r: logic<8>;
        always_ff (clk) { r = a; }
        var x: logic<8>;
        assign x = r & 8'h0f;
        assign o = x + 1;
        assign q = r ^ 8'h55;
    }
    "#;
    let ir = analyze(code, &aot_config(false));
    let mut sim = Simulator::new(ir, None);
    let clk = sim.get_clock("clk").unwrap();
    let v = |x: u64| Value::new(x, 8, false);
    for tick in 0..4096u64 {
        if tick % 64 == 0 {
            sim.set("a", v(tick / 64));
        }
        sim.step(&clk);
        sim.get("q").unwrap();
    }
    assert!(!sim.ir.dataflow_mode.was_coarse.get());
}

#[test]
fn whole_settle_entry_leaves_cell_boundaries_in_the_buffer() {
    // A settle with only the side-effect cells dirty runs the per-cell
    // dispatch even in whole-settle mode, so those cells must find what the
    // whole-settle entry wrote.
    if !crate::tests::dataflow_on() || !crate::tests::aot_c_loads() {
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
    let ir = analyze(code, &aot_config(false));
    assert!(ir.dataflow_ready());
    let mut sim = Simulator::new(ir, None);
    let v = |x: u64| Value::new(x, 8, false);
    sim.set("b", v(0));
    let mut tick = 0u64;
    while !sim.ir.dataflow_mode.was_coarse.get() {
        tick += 1;
        assert!(tick < 8192, "the mode never became coarse");
        sim.set("a", v(tick & 0x3f));
        sim.get("o").unwrap();
    }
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
    let mut configs = vec![Config {
        use_jit: true,
        ..Default::default()
    }];
    if crate::backend::aot_c::cc_available() {
        configs.push(aot_config(false));
    }
    for config in configs {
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
    if !crate::tests::dataflow_on() || !crate::backend::aot_c::cc_available() {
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
    let ir = analyze(code, &aot_config(true));
    assert!(ir.dataflow_ready());
    let mut sim = Simulator::new(ir, None);
    sim.set("a", Value::new(1, 8, false));
    assert_eq!(sim.get("o").unwrap().payload_u64(), 2);
    sim.set("a", Value::new(5, 8, false));
    sim.ir.dataflow_dirty.borrow_mut().fill(0);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| sim.get("o")));
    assert!(r.is_err(), "a suppressed mark must fail --backend-validate");
}

#[test]
fn an_emitter_decline_is_reported() {
    if !crate::tests::dataflow_on() || !crate::backend::aot_c::cc_available() {
        return;
    }
    let name = "DfDeclinedWideDiv";
    let code = format!(
        "module {name} (a: input logic<200>, b: input logic<200>, o: output logic<200>) {{ assign o = a / b; }}"
    );
    let ir = crate::tests::analyze_top(&code, &aot_config(false), name).unwrap();
    assert!(ir.dataflow.is_none());
    assert!(
        crate::residency::degraded_modules().contains(&format!("dataflow_declined:{name}")),
        "a module the emitter declines must be listed"
    );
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
fn without_aot_c_the_cranelift_cells_settle_the_comb() {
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
    assert!(!config.aot_c);
    let ir = analyze(code, &config);
    let df = ir
        .dataflow
        .as_ref()
        .expect("no dataflow without AOT-C")
        .root_set()
        .unwrap();
    assert!(df.jit_only && df.jit.is_some());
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
fn leaving_the_chunked_settle_reruns_every_cranelift_cell() {
    if !crate::tests::dataflow_on() {
        return;
    }
    let code = r#"
    module Top (
        clk: input  clock   ,
        a  : input  logic<8>,
        c  : input  logic<8>,
        o  : output logic<8>,
        q  : output logic<8>,
    ) {
        var r: logic<8>;
        always_ff (clk) { r = a; }
        assign o = r + 1;
        assign q = c + 1;
    }
    "#;
    let config = Config {
        use_jit: true,
        ..Default::default()
    };
    let ir = analyze(code, &config);
    assert!(ir.dataflow.as_ref().unwrap().root_set().unwrap().jit_only);
    let mut sim = Simulator::new(ir, None);
    let clk = sim.get_clock("clk").unwrap();
    let v = |x: u64| Value::new(x, 8, false);
    sim.set("a", v(3));
    sim.step(&clk);
    assert_eq!(sim.get("o").unwrap(), v(4));
    let mut tick = 0;
    settle_until_mode(&mut sim, true, &mut tick);
    // Under the chunked settle the commit marks nothing, so the cells see
    // `r` move only by rerunning all of them.
    sim.set("a", v(9));
    sim.step(&clk);
    sim.ir.dataflow_mode.restart_period();
    assert_eq!(sim.get("o").unwrap(), v(10));
}

#[test]
fn the_chunked_settle_compiles_when_first_run() {
    if !crate::tests::dataflow_on() {
        return;
    }
    let config = Config {
        use_jit: true,
        ..Default::default()
    };
    let v = |x: u64| Value::new(x, 8, false);
    let mut sim = Simulator::new(analyze(TWO_CELLS, &config), None);
    sim.set("c", v(1));
    sim.get("q").unwrap();
    assert!(sim.ir.comb_statements.built().is_none());
    // Without a `.so`, the whole-settle mode is the chunked settle.
    let mut tick = 0;
    settle_until_mode(&mut sim, true, &mut tick);
    // Code of its own may take the chunks' place there.
    let own = crate::backend::lir::events_enabled();
    assert_eq!(sim.ir.comb_statements.built().is_none(), own);
    let mut cells = Simulator::new(analyze(TWO_CELLS, &config), None);
    for x in [3, 0x55, 0x7f] {
        for s in [&mut sim, &mut cells] {
            s.set("a", v(x));
            s.set("c", v(x ^ 0x11));
        }
        for port in ["o", "q"] {
            assert_eq!(sim.get(port), cells.get(port), "{port} at {x}");
        }
    }
    assert!(cells.ir.comb_statements.built().is_none());

    // Nothing else can run the first settle here.
    let four_state = Config {
        use_4state: true,
        ..config
    };
    if crate::ir::opt::dataflow::cells_take_4state(&four_state) {
        return;
    }
    let ir = analyze(TWO_CELLS, &four_state);
    assert!(ir.comb_statements.built().is_some());
}

/// A counter under `validate`, after `tamper` has changed what the
/// interpreter runs beside it.
fn run_tampered(tamper: impl Fn(&mut crate::ir::reference::Reference)) {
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
