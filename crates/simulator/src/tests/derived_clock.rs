//! Tests for derived (gated, FF-divided, copied) clocks.
//!
//! Each test embeds a tiny Veryl design, analyzes it, runs the simulator
//! across `Config::all()`, and checks that the derived clock fires (or
//! is correctly suppressed) under the expected stimulus.

use super::*;

/// `let clk_g: '_ clock = i_clk & i_en;` — gated clock fires only while
/// `i_en` is asserted.  Counter increments only on the gated clock.
#[test]
fn gated_clock_basic() {
    let code = r#"
    module Top (
        i_clk: input  '_ clock,
        i_rst: input  '_ reset,
        i_en : input  '_ logic,
        o_cnt: output    logic<8>,
    ) {
        let clk_g: '_ clock = i_clk & i_en;
        always_ff (clk_g, i_rst) {
            if_reset {
                o_cnt = 0;
            } else {
                o_cnt += 1;
            }
        }
    }
    "#;

    for config in Config::all() {
        dbg!(&config);
        let ir = analyze(code, &config);
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("i_clk").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();

        sim.set("i_en", Value::new(0, 1, false));
        sim.step_reset(&clk, &rst);

        for _ in 0..5 {
            sim.step(&clk);
        }
        assert_eq!(
            sim.get("o_cnt").unwrap(),
            Value::new(0, 8, false),
            "counter must not advance while i_en=0",
        );

        sim.set("i_en", Value::new(1, 1, false));
        for _ in 0..7 {
            sim.step(&clk);
        }
        assert_eq!(
            sim.get("o_cnt").unwrap(),
            Value::new(7, 8, false),
            "counter must advance once per enabled clock",
        );

        sim.set("i_en", Value::new(0, 1, false));
        for _ in 0..3 {
            sim.step(&clk);
        }
        assert_eq!(
            sim.get("o_cnt").unwrap(),
            Value::new(7, 8, false),
            "counter must hold when i_en goes back to 0",
        );
    }
}

/// Two-stage gating: `clk1 = parent & en1`, `clk2 = clk1 & en2`.
#[test]
fn gated_clock_chain() {
    let code = r#"
    module Top (
        i_clk: input  '_ clock,
        i_rst: input  '_ reset,
        i_en1: input  '_ logic,
        i_en2: input  '_ logic,
        o_a  : output    logic<8>,
        o_b  : output    logic<8>,
    ) {
        let clk1: '_ clock = i_clk & i_en1;
        let clk2: '_ clock = clk1  & i_en2;
        always_ff (clk1, i_rst) {
            if_reset { o_a = 0; } else { o_a += 1; }
        }
        always_ff (clk2, i_rst) {
            if_reset { o_b = 0; } else { o_b += 1; }
        }
    }
    "#;

    for config in Config::all() {
        dbg!(&config);
        let ir = analyze(code, &config);
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("i_clk").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();

        sim.set("i_en1", Value::new(0, 1, false));
        sim.set("i_en2", Value::new(0, 1, false));
        sim.step_reset(&clk, &rst);

        sim.set("i_en1", Value::new(1, 1, false));
        sim.set("i_en2", Value::new(0, 1, false));
        for _ in 0..4 {
            sim.step(&clk);
        }
        assert_eq!(sim.get("o_a").unwrap(), Value::new(4, 8, false));
        assert_eq!(sim.get("o_b").unwrap(), Value::new(0, 8, false));

        sim.set("i_en2", Value::new(1, 1, false));
        for _ in 0..3 {
            sim.step(&clk);
        }
        assert_eq!(sim.get("o_a").unwrap(), Value::new(7, 8, false));
        assert_eq!(sim.get("o_b").unwrap(), Value::new(3, 8, false));

        sim.set("i_en1", Value::new(0, 1, false));
        for _ in 0..5 {
            sim.step(&clk);
        }
        assert_eq!(sim.get("o_a").unwrap(), Value::new(7, 8, false));
        assert_eq!(sim.get("o_b").unwrap(), Value::new(3, 8, false));
    }
}

/// Mux clock: `let clk_g = if sel { i_a } else { i_b };`.
#[test]
fn gated_clock_mux() {
    let code = r#"
    module Top (
        i_a  : input  '_ clock,
        i_b  : input  '_ clock,
        i_rst: input  '_ reset,
        i_sel: input  '_ logic,
        o_cnt: output    logic<8>,
    ) {
        let clk_g: '_ clock = (i_a & i_sel) | (i_b & (~i_sel));
        always_ff (clk_g, i_rst) {
            if_reset { o_cnt = 0; } else { o_cnt += 1; }
        }
    }
    "#;

    for config in Config::all() {
        dbg!(&config);
        let ir = analyze(code, &config);
        let mut sim = Simulator::new(ir, None);
        let a = sim.get_clock("i_a").unwrap();
        let b = sim.get_clock("i_b").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();

        sim.set("i_sel", Value::new(1, 1, false));
        sim.step_reset(&a, &rst);

        for _ in 0..3 {
            sim.step(&a);
        }
        for _ in 0..3 {
            sim.step(&b);
        }
        assert_eq!(sim.get("o_cnt").unwrap(), Value::new(3, 8, false));

        sim.set("i_sel", Value::new(0, 1, false));
        for _ in 0..3 {
            sim.step(&a);
        }
        for _ in 0..5 {
            sim.step(&b);
        }
        assert_eq!(sim.get("o_cnt").unwrap(), Value::new(8, 8, false));
    }
}

/// FF-divider derived clock written as `i_clk & toggle`: `toggle`
/// flips on every input clock posedge, so the gated clock pulses on
/// every other input cycle — equivalent to a /2 divider.  Exercises
/// the path where the derived clock's value depends on an FF output
/// (the comb must settle again after `ff_commit` for the clock to see the
/// new toggle value).
#[test]
fn ff_derived_divider() {
    let code = r#"
    module Top (
        i_clk: input  '_ clock,
        i_rst: input  '_ reset,
        o_cnt: output    logic<8>,
    ) {
        var toggle: logic;
        always_ff (i_clk, i_rst) {
            if_reset { toggle = 0; } else { toggle = ~toggle; }
        }
        let div_clk: '_ clock = i_clk & toggle;
        always_ff (div_clk, i_rst) {
            if_reset { o_cnt = 0; } else { o_cnt += 1; }
        }
    }
    "#;

    for config in Config::all() {
        dbg!(&config);
        let ir = analyze(code, &config);
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("i_clk").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();

        sim.step_reset(&clk, &rst);
        assert_eq!(sim.get("o_cnt").unwrap(), Value::new(0, 8, false));

        for _ in 0..10 {
            sim.step(&clk);
        }
        assert_eq!(
            sim.get("o_cnt").unwrap(),
            Value::new(5, 8, false),
            "FF-derived /2 clock must produce 5 ticks for 10 input clocks",
        );
    }
}

/// FF output propagated through two comb-derived clocks in series.
/// Verifies that a clock derived from another derived clock (div_a feeds
/// div_b) sees its source's settled value.
#[test]
fn ff_copy_clock() {
    let code = r#"
    module Top (
        i_clk: input  '_ clock,
        i_rst: input  '_ reset,
        o_cnt: output    logic<8>,
    ) {
        var toggle: logic;
        always_ff (i_clk, i_rst) {
            if_reset { toggle = 0; } else { toggle = ~toggle; }
        }
        let div_a: '_ clock = i_clk & toggle;
        let div_b: '_ clock = div_a & toggle;
        always_ff (div_b, i_rst) {
            if_reset { o_cnt = 0; } else { o_cnt += 1; }
        }
    }
    "#;

    for config in Config::all() {
        dbg!(&config);
        let ir = analyze(code, &config);
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("i_clk").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();

        sim.step_reset(&clk, &rst);
        for _ in 0..8 {
            sim.step(&clk);
        }
        assert_eq!(sim.get("o_cnt").unwrap(), Value::new(4, 8, false));
    }
}

/// /2 → /4 chain of FF dividers built from logic toggles + gated
/// clocks.  Exercises the fixpoint loop: `div2` rising fires
/// `always_ff (div2)` which toggles `tog_4`, after which the
/// re-settle must reflect the new value of `div4` so the second
/// always_ff fires on the same simulator step.
#[test]
fn ff_derived_divider_chain() {
    let code = r#"
    module Top (
        i_clk : input  '_ clock,
        i_rst : input  '_ reset,
        o_cnt2: output    logic<8>,
        o_cnt4: output    logic<8>,
    ) {
        var tog_2: logic;
        var tog_4: logic;
        always_ff (i_clk, i_rst) {
            if_reset { tog_2 = 0; } else { tog_2 = ~tog_2; }
        }
        let div2: '_ clock = i_clk & tog_2;
        always_ff (div2, i_rst) {
            if_reset { tog_4 = 0; o_cnt2 = 0; }
            else     { tog_4 = ~tog_4; o_cnt2 += 1; }
        }
        let div4: '_ clock = div2 & tog_4;
        always_ff (div4, i_rst) {
            if_reset { o_cnt4 = 0; } else { o_cnt4 += 1; }
        }
    }
    "#;

    for config in Config::all() {
        dbg!(&config);
        let ir = analyze(code, &config);
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("i_clk").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();

        sim.step_reset(&clk, &rst);
        for _ in 0..16 {
            sim.step(&clk);
        }
        assert_eq!(
            sim.get("o_cnt2").unwrap(),
            Value::new(8, 8, false),
            "/2 divider must fire 8 times for 16 input clocks",
        );
        assert_eq!(
            sim.get("o_cnt4").unwrap(),
            Value::new(4, 8, false),
            "/4 divider must fire 4 times for 16 input clocks",
        );
    }
}

/// Regression: a constant-driven derived clock must never fire.  We
/// use a separate `o_dummy` so the `always_ff (const_clk)` block has
/// a unique LHS (MultipleAssignment would otherwise reject a shared
/// destination).
#[test]
fn constant_derived_clock_no_edge() {
    let code = r#"
    module Top (
        i_clk  : input  '_ clock,
        i_rst  : input  '_ reset,
        o_cnt  : output    logic<8>,
        o_dummy: output    logic,
    ) {
        let const_clk: '_ clock = 1;
        always_ff (i_clk, i_rst) {
            if_reset { o_cnt = 0; } else { o_cnt += 1; }
        }
        always_ff (const_clk, i_rst) {
            if_reset { o_dummy = 0; } else { o_dummy = ~o_dummy; }
        }
    }
    "#;

    for config in Config::all() {
        dbg!(&config);
        let ir = analyze(code, &config);
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("i_clk").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();

        sim.step_reset(&clk, &rst);
        for _ in 0..5 {
            sim.step(&clk);
        }
        assert_eq!(
            sim.get("o_cnt").unwrap(),
            Value::new(5, 8, false),
            "i_clk-driven counter must advance normally",
        );
        assert_eq!(
            sim.get("o_dummy").unwrap(),
            Value::new(0, 1, false),
            "constant derived clock must not fire",
        );
    }
}

/// Repro of user-reported issue: testbench drives a DUT whose sub-module
/// produces `o_gclk = i_clk & 1` — a gated `logic` output — wired to the
/// DUT's `'_ clock` variable that clocks an `always_ff`.  The counter
/// must reach 10 after `clk.next(10)`.
#[test]
fn gated_clock_via_submodule_in_testbench() {
    let code = r#"
    module GclkCell (
        i_clk : input  logic,
        i_en  : input  logic,
        o_gclk: output logic,
    ) {
        assign o_gclk = i_clk & i_en;
    }

    module GatedCounter (
        i_clk: input  clock   ,
        i_rst: input  reset   ,
        o_cnt: output logic<8>,
    ) {
        var w_gclk: '_ clock;
        inst u_gclk: GclkCell (
            i_clk : i_clk ,
            i_en  : 1'b1  ,
            o_gclk: w_gclk,
        );
        var r_cnt: logic<8>;
        always_ff (w_gclk, i_rst) {
            if_reset { r_cnt = 0; } else { r_cnt += 1; }
        }
        assign o_cnt = r_cnt;
    }

    #[test(test_gated_clock)]
    module test_gated_clock {
        inst i_clk: $tb::clock_gen;
        inst i_rst: $tb::reset_gen(clk: i_clk);
        var o_cnt: logic<8>;
        inst dut: GatedCounter (
            i_clk: i_clk,
            i_rst: i_rst,
            o_cnt: o_cnt,
        );
        initial {
            i_rst.assert();
            i_clk.next(10);
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        dbg!(&config);
        let ir = match analyze_top(code, &config, "test_gated_clock") {
            Ok(ir) => ir,
            Err(_) => continue,
        };
        let mut sim = Simulator::new(ir, None);

        let event_map = build_event_map(&sim.ir);
        let clock_periods = build_clock_periods(&sim.ir.event_statements);
        let initial_stmts = sim
            .ir
            .event_statements
            .get(&Event::Initial)
            .expect("initial block");
        let tb_stmts = convert_initial_to_testbench(initial_stmts, &event_map, &clock_periods, 3);
        let result = run_testbench(&mut sim, &tb_stmts);
        assert_eq!(result, TestResult::Pass);
        let cnt = sim
            .get_var("dut.o_cnt")
            .or_else(|| sim.get_var("o_cnt"))
            .expect("o_cnt variable not found");
        assert_eq!(
            cnt,
            Value::new(10, 8, false),
            "gated counter must reach 10 (jit={}, 4state={})",
            config.use_jit,
            config.use_4state,
        );
    }
}

/// Repro: sub-module produces a combinational `logic` output that is
/// connected to a parent `clock`-typed variable, which is used as the
/// clock of an `always_ff`.  The parent counter must increment on each
/// input clock posedge when the enable is asserted.
#[test]
fn gated_clock_via_submodule_output() {
    let code = r#"
    module GclkCell (
        i_clk : input  logic,
        i_en  : input  logic,
        o_gclk: output logic,
    ) {
        assign o_gclk = i_clk & i_en;
    }

    module Top (
        i_clk: input  '_ clock   ,
        i_rst: input  '_ reset   ,
        o_cnt: output    logic<8>,
    ) {
        var w_gclk: '_ clock;
        inst u_gclk: GclkCell (
            i_clk : i_clk ,
            i_en  : 1'b1  ,
            o_gclk: w_gclk,
        );
        var r_cnt: logic<8>;
        always_ff (w_gclk, i_rst) {
            if_reset { r_cnt = 0; } else { r_cnt += 1; }
        }
        assign o_cnt = r_cnt;
    }
    "#;

    for config in Config::all() {
        dbg!(&config);
        let ir = analyze(code, &config);
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("i_clk").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();

        sim.step_reset(&clk, &rst);

        for _ in 0..10 {
            sim.step(&clk);
        }
        assert_eq!(
            sim.get("o_cnt").unwrap(),
            Value::new(10, 8, false),
            "counter must advance 10 times when gated clock comes from sub-module",
        );
    }
}

/// Gated clock generated deep inside nested child instances (Top →
/// Wrapper → Mem → GclkCell) must still fire its always_ff.
/// Regression: the event key of a nested internal clock could
/// numerically collide with an ancestor's input-port VarId and be
/// hijacked by the inst-boundary event remap, orphaning the gated
/// domain.
#[test]
fn nested_gated_clock_fires() {
    let code = r#"
    module GclkCell (
        i_clk : input  logic,
        i_en  : input  logic,
        o_gclk: output logic,
    ) {
        assign o_gclk = i_clk & i_en;
    }

    module Mem (
        i_clk: input  clock   ,
        i_rst: input  reset   ,
        i_en : input  logic   ,
        o_cnt: output logic<8>,
    ) {
        var w_gclk: '_ clock;
        inst u_gclk: GclkCell ( i_clk, i_en, o_gclk: w_gclk );
        var r_cnt: logic<8>;
        always_ff (w_gclk, i_rst) {
            if_reset { r_cnt = 0; } else { r_cnt += 1; }
        }
        assign o_cnt = r_cnt;
    }

    module Wrapper (
        i_clk: input  clock   ,
        i_rst: input  reset   ,
        i_en : input  logic   ,
        o_cnt: output logic<8>,
    ) {
        inst u_mem: Mem ( i_clk, i_rst, i_en, o_cnt );
    }

    module Top (
        i_clk: input  '_ clock   ,
        i_rst: input  '_ reset   ,
        i_en : input     logic   ,
        o_cnt: output    logic<8>,
    ) {
        inst u_wrap: Wrapper ( i_clk, i_rst, i_en, o_cnt );
    }
    "#;
    for config in Config::all() {
        dbg!(&config);
        let ir = analyze(code, &config);
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("i_clk").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();
        sim.set("i_en", Value::new(1, 1, false));
        sim.step_reset(&clk, &rst);
        for _ in 0..6 {
            sim.step(&clk);
        }
        assert_eq!(
            sim.get("o_cnt").unwrap(),
            Value::new(6, 8, false),
            "nested gated clock must clock its FF every enabled cycle",
        );
    }
}

/// ICG semantics: a gated-clock FF and the comb logic it reads must see
/// the SAME pre-commit cycle.  The producer FF (root clock) drives
/// `pulse`; the gated FF reads `pulse` directly AND a comb function of
/// it (`pulse && cnt == 0`).  Regression: the gated event used to fire
/// after the master commit with only a partial comb resettle, so the
/// direct read saw the new value while the comb still held the old one.
#[test]
fn gated_clock_pre_commit_consistency() {
    let code = r#"
    module Top (
        i_clk  : input  '_ clock   ,
        i_rst  : input  '_ reset   ,
        o_cnt  : output    logic<8>,
        o_marks: output    logic<8>,
    ) {
        // Producer on the root clock: pulse goes high on cycles 2..5.
        var r_tick: logic<8>;
        always_ff (i_clk, i_rst) {
            if_reset { r_tick = 0; } else { r_tick += 1; }
        }
        let w_pulse: logic = (r_tick >= 2) && (r_tick <= 5);

        let clk_g: '_ clock = i_clk & 1'b1;

        var r_cnt  : logic<8>;
        var r_marks: logic<8>;
        let w_first: logic    = w_pulse && (r_cnt == 0);
        always_ff (clk_g, i_rst) {
            if_reset {
                r_cnt   = 0;
                r_marks = 0;
            } else {
                // Consistency: w_first (comb of w_pulse) must agree with
                // a direct read of w_pulse in the same event.
                if w_first && !w_pulse {
                    r_marks = 8'hff; // inconsistent observation
                }
                if w_first && w_pulse && (r_marks != 8'hff) {
                    r_marks += 1;
                }
                if w_pulse {
                    r_cnt += 1;
                }
            }
        }
        assign o_cnt   = r_cnt;
        assign o_marks = r_marks;
    }
    "#;
    for config in Config::all() {
        dbg!(&config);
        let ir = analyze(code, &config);
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("i_clk").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();
        sim.step_reset(&clk, &rst);
        for _ in 0..10 {
            sim.step(&clk);
        }
        assert_eq!(
            sim.get("o_cnt").unwrap(),
            Value::new(4, 8, false),
            "pulse spans 4 cycles",
        );
        assert_eq!(
            sim.get("o_marks").unwrap(),
            Value::new(1, 8, false),
            "w_first must fire exactly once, in the same cycle the gated FF sees w_pulse rise",
        );
    }
}

/// Packed array-of-struct register (`sr_t<8>`) written field-wise at a runtime
/// index in an always_ff block. The `<8>` is a *packed* dimension, so the
/// analyzer flattens it and folds the element stride + field offset into the
/// dynamic-select index as an absolute bit position. `build_dynamic_bit_select`
/// used to re-apply the element stride (kind_width = struct width), corrupting
/// the bit/element under the dual-slot FF path (`--disable-ff-opt`; the native backend
/// also panicked pushing the wide write-log entry). Every element's `.sr` and
/// `.vsr` must read back its own value on every backend.
#[test]
fn packed_struct_array_dynamic_field_ff() {
    let code = r#"
    module Top (
        i_clk : input  '_ clock,
        i_rst : input  '_ reset,
        i_wen : input  '_ logic,
        i_widx: input  '_ logic<3>,
        i_ridx: input  '_ logic<3>,
        i_sr  : input  '_ logic,
        i_vsr : input  '_ logic<8>,
        o_sr  : output    logic,
        o_vsr : output    logic<8>,
    ) {
        struct sr_t {
            sr : logic,
            vsr: logic<8>,
        }
        var r_sr: sr_t<8>;
        always_ff (i_clk, i_rst) {
            if_reset {
                r_sr = '0;
            } else if i_wen {
                r_sr[i_widx].sr  = i_sr;
                r_sr[i_widx].vsr = i_vsr;
            }
        }
        assign o_sr  = r_sr[i_ridx].sr;
        assign o_vsr = r_sr[i_ridx].vsr;
    }
    "#;
    for config in Config::all() {
        let ir = analyze(code, &config);
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("i_clk").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();
        sim.set("i_wen", Value::new(0, 1, false));
        sim.set("i_sr", Value::new(0, 1, false));
        sim.set("i_vsr", Value::new(0, 8, false));
        sim.set("i_widx", Value::new(0, 3, false));
        sim.set("i_ridx", Value::new(0, 3, false));
        sim.step_reset(&clk, &rst);

        // Round-robin write a distinct (sr, vsr) into each of the 8 elements.
        for t in 0..8u64 {
            sim.set("i_wen", Value::new(1, 1, false));
            sim.set("i_widx", Value::new(t, 3, false));
            sim.set("i_sr", Value::new(t & 1, 1, false));
            sim.set("i_vsr", Value::new(0xA0 + t, 8, false));
            sim.step(&clk);
        }
        // Every element must read back its own value (no clobber across the
        // packed lanes, no cross-field corruption).
        sim.set("i_wen", Value::new(0, 1, false));
        for t in 0..8u64 {
            sim.set("i_ridx", Value::new(t, 3, false));
            assert_eq!(
                sim.get("o_sr").unwrap(),
                Value::new(t & 1, 1, false),
                "element {t} .sr, {config:?}",
            );
            assert_eq!(
                sim.get("o_vsr").unwrap(),
                Value::new(0xA0 + t, 8, false),
                "element {t} .vsr, {config:?}",
            );
        }
    }
}

/// A second-stage gate reading the first must see the first's value from
/// this edge, not the previous one: a gate evaluated from the stale value
/// never sees the rising edge, and the second domain stops.
#[test]
fn second_stage_gate_sees_the_first_stage_of_the_same_edge() {
    let code = r#"
    module Top (
        i_clk: input  '_ clock,
        i_rst: input  '_ reset,
        i_en1: input  '_ logic,
        i_en2: input  '_ logic,
        o_a  : output    logic<8>,
        o_b  : output    logic<8>,
    ) {
        let clk1: '_ clock = i_clk & i_en1;
        let clk2: '_ clock = clk1  & i_en2;
        always_ff (clk1, i_rst) {
            if_reset { o_a = 0; } else { o_a += 1; }
        }
        always_ff (clk2, i_rst) {
            if_reset { o_b = 0; } else { o_b += 1; }
        }
    }
    "#;

    for config in Config::all() {
        dbg!(&config);
        let mut sim = Simulator::new(analyze(code, &config), None);
        let clk = sim.get_clock("i_clk").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();

        sim.set("i_en1", Value::new(1, 1, false));
        sim.set("i_en2", Value::new(1, 1, false));
        sim.step_reset(&clk, &rst);
        for _ in 0..6 {
            sim.step(&clk);
        }
        assert_eq!(
            sim.get("o_a").unwrap(),
            Value::new(6, 8, false),
            "first-stage gate, {config:?}",
        );
        assert_eq!(
            sim.get("o_b").unwrap(),
            Value::new(6, 8, false),
            "second-stage gate reads the first, {config:?}",
        );

        sim.set("i_en2", Value::new(0, 1, false));
        for _ in 0..4 {
            sim.step(&clk);
        }
        assert_eq!(
            sim.get("o_a").unwrap(),
            Value::new(10, 8, false),
            "{config:?}"
        );
        assert_eq!(
            sim.get("o_b").unwrap(),
            Value::new(6, 8, false),
            "{config:?}"
        );

        sim.set("i_en1", Value::new(0, 1, false));
        sim.set("i_en2", Value::new(1, 1, false));
        for _ in 0..3 {
            sim.step(&clk);
        }
        assert_eq!(
            sim.get("o_a").unwrap(),
            Value::new(10, 8, false),
            "{config:?}"
        );
        assert_eq!(
            sim.get("o_b").unwrap(),
            Value::new(6, 8, false),
            "a closed first stage closes the second, {config:?}"
        );
    }
}

/// The hardened-cell shape: the gate is a cell two levels down, its output
/// leaves through two module output ports as plain logic, the `clock` object
/// is formed at the consumer, and it is handed down two more input ports
/// before it reaches the flop.  Nothing covered the ports.
///
/// The check is a GATED-EDGE COUNT against a shadow counter on the master
/// clock, so a gate that opens a cycle early or late fails too; `o_tot`
/// makes the run non-vacuous in both directions.
#[test]
fn gated_clock_through_module_ports_at_depth() {
    let code = r#"
    module Icg (
        i_clk : input  '_ clock,
        i_en  : input     logic,
        o_clkg: output    logic,
    ) {
        var en_lat: logic;
        let clk_n : '_ clock_negedge = i_clk;
        always_ff (clk_n) {
            en_lat = i_en;
        }
        assign o_clkg = i_clk & en_lat;
    }

    module Cg (
        i_clk : input  '_ clock,
        i_dis : input     logic,
        o_clkg: output    logic,
    ) {
        inst u_icg: Icg (
            i_clk          ,
            i_en  : !i_dis ,
            o_clkg         ,
        );
    }

    module Leaf (
        i_clk: input  '_ clock,
        i_rst: input  '_ reset,
        o_cnt: output    logic<8>,
    ) {
        always_ff (i_clk, i_rst) {
            if_reset { o_cnt = 0; } else { o_cnt += 1; }
        }
    }

    module Mid (
        i_clk: input  '_ clock,
        i_rst: input  '_ reset,
        o_cnt: output    logic<8>,
    ) {
        inst u_leaf: Leaf (
            i_clk ,
            i_rst ,
            o_cnt ,
        );
    }

    module Top (
        i_clk: input  '_ clock,
        i_rst: input  '_ reset,
        i_dis: input     logic,
        o_cnt: output    logic<8>,
        o_exp: output    logic<8>,
        o_tot: output    logic<8>,
    ) {
        var clkg_w: logic;
        inst u_cg: Cg (
            i_clk          ,
            i_dis          ,
            o_clkg: clkg_w ,
        );
        let clkg: '_ clock = clkg_w;
        inst u_mid: Mid (
            i_clk: clkg ,
            i_rst       ,
            o_cnt       ,
        );

        // Shadow model, transcribed from the latch the cell stands in for:
        // `en_lat` is `i_en` as it read while the clock was low.
        var en_ref: logic;
        let clk_n : '_ clock_negedge = i_clk;
        always_ff (clk_n) {
            en_ref = !i_dis;
        }
        always_ff (i_clk, i_rst) {
            if_reset {
                o_exp = 0;
                o_tot = 0;
            } else {
                o_tot += 1;
                if en_ref {
                    o_exp += 1;
                }
            }
        }
    }
    "#;

    for config in Config::all() {
        dbg!(&config);
        let ir = analyze(code, &config);
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("i_clk").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();

        sim.set("i_dis", Value::new(0, 1, false));
        sim.step_reset(&clk, &rst);

        for phase in 0..3 {
            sim.set("i_dis", Value::new(u64::from(phase == 1), 1, false));
            for _ in 0..5 {
                sim.step(&clk);
                assert_eq!(
                    sim.get("o_cnt").unwrap(),
                    sim.get("o_exp").unwrap(),
                    "gated edges through the ports vs the shadow model, {config:?}",
                );
            }
        }

        let gated = sim.get("o_cnt").unwrap();
        let total = sim.get("o_tot").unwrap();
        assert_eq!(total, Value::new(15, 8, false), "{config:?}");
        assert_ne!(
            gated,
            Value::new(0, 8, false),
            "gate never opened, {config:?}"
        );
        assert_ne!(gated, total, "gate never closed, {config:?}");
    }
}

#[test]
fn a_clock_chained_off_a_negedge_flop_keeps_running() {
    // The flop's rise happens inside the end-of-step fall batch.  Nothing
    // outside that batch can see it: the snapshot taken right after records
    // the new level, so a rise left unfired there is lost for good and the
    // whole downstream domain stops.
    let code = r#"
    module Top (
        i_clk: input  '_ clock,
        i_rst: input  '_ reset,
        o_cnt: output    logic<8>,
        o_hlf: output    logic,
    ) {
        let clk_n: '_ clock_negedge = i_clk;
        var half: logic;
        always_ff (clk_n, i_rst) {
            if_reset { half = 0; } else { half = !half; }
        }
        let clk_half: '_ clock = half;
        always_ff (clk_half, i_rst) {
            if_reset { o_cnt = 0; } else { o_cnt += 1; }
        }
        assign o_hlf = half;
    }
    "#;
    for config in Config::all() {
        dbg!(&config);
        let ir = analyze(code, &config);
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("i_clk").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();
        sim.step_reset(&clk, &rst);
        for step in 1..=6u64 {
            sim.step(&clk);
            assert_eq!(
                sim.get("o_hlf").unwrap().payload_u128() as u64,
                step % 2,
                "the source flop must toggle every step, {config:?}"
            );
            assert_eq!(
                sim.get("o_cnt").unwrap().payload_u128() as u64,
                step.div_ceil(2),
                "step {step}: the chained domain must advance on every rise, {config:?}"
            );
        }
    }
}

/// A gate written by the SIBLING ARMS of a `case`, off a flop that moves
/// within the step, so the value must be REBUILT before the edge decision.
#[test]
fn gated_clock_written_by_sibling_case_arms() {
    let code = r#"
    module Top (
        i_clk: input  '_ clock   ,
        i_rst: input  '_ reset   ,
        i_sel: input  '_ logic<2>,
        o_cnt: output    logic<8>,
    ) {
        var en: logic   ;
        var st: logic<2>;
        always_ff (i_clk, i_rst) {
            if_reset {
                st = 0;
            } else {
                st = i_sel;
            }
        }
        always_comb {
            en = 0;
            case st {
                2'd0   : { en = 1; }
                2'd1   : { en = 0; }
                2'd2   : { en = 1; }
                default: { en = 0; }
            }
        }
        let clk_g: '_ clock = i_clk & en;
        always_ff (clk_g, i_rst) {
            if_reset {
                o_cnt = 0;
            } else {
                o_cnt += 1;
            }
        }
    }
    "#;

    for config in Config::all() {
        dbg!(&config);
        let ir = analyze(code, &config);
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("i_clk").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();

        sim.set("i_sel", Value::new(0, 2, false));
        sim.step_reset(&clk, &rst);
        for _ in 0..4 {
            sim.step(&clk);
        }
        let opened = sim.get("o_cnt").unwrap().payload_u128();
        assert!(
            opened > 0,
            "the arm that opens the gate must let the clock through, {config:?}",
        );

        sim.set("i_sel", Value::new(1, 2, false));
        for _ in 0..2 {
            sim.step(&clk);
        }
        let settled = sim.get("o_cnt").unwrap().payload_u128();
        for _ in 0..5 {
            sim.step(&clk);
        }
        assert_eq!(
            sim.get("o_cnt").unwrap().payload_u128(),
            settled,
            "the arm that closes the gate must stop it, {config:?}",
        );
    }
}

/// The gate depends on an offset with several writers: `nxt` is assigned by
/// every arm of the `case`, and `arc` reads it.  While `st` is 1 the gate must
/// stay closed, which holds only if `arc` sees the `nxt` of the arm that ran;
/// the `nxt` left by `st == 0` would open it.
#[test]
fn derived_clock_gate_sees_the_writer_of_the_arm_that_ran() {
    let code = r#"
    module Top (
        i_clk: input  '_ clock   ,
        i_rst: input  '_ reset   ,
        i_sel: input  '_ logic<2>,
        o_cnt: output    logic<8>,
    ) {
        var en : logic   ;
        var nxt: logic<4>;
        var st : logic<2>;
        let arc: logic = nxt == 4'd3;
        always_ff (i_clk, i_rst) {
            if_reset {
                st = 0;
            } else {
                st = i_sel;
            }
        }
        always_comb {
            en  = 0;
            nxt = 0;
            case st {
                2'd0: {
                    nxt = 4'd3;
                    en  = 1;
                }
                2'd1: {
                    nxt = 4'd1;
                    if arc {
                        en = 1;
                    }
                }
                default: {
                    nxt = 4'd0;
                }
            }
        }
        let clk_g: '_ clock = i_clk & en;
        always_ff (clk_g, i_rst) {
            if_reset {
                o_cnt = 0;
            } else {
                o_cnt += 1;
            }
        }
    }
    "#;

    for config in Config::all() {
        dbg!(&config);
        let mut sim = Simulator::new(analyze(code, &config), None);
        let clk = sim.get_clock("i_clk").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();
        let cnt = |sim: &mut Simulator| sim.get("o_cnt").unwrap().payload_u128();

        sim.set("i_sel", Value::new(0, 2, false));
        sim.step_reset(&clk, &rst);
        sim.step(&clk);
        // The gate samples `st` as it was before the edge, so each step's
        // count follows the previous step's `i_sel`.
        let mut expect = cnt(&mut sim);
        let seq = [
            (0, true),
            (0, true),
            (1, true),
            (1, false),
            (1, false),
            (2, false),
            (2, false),
            (0, false),
            (0, true),
            (1, true),
            (1, false),
        ];
        for (sel, opens) in seq {
            sim.set("i_sel", Value::new(sel, 2, false));
            sim.step(&clk);
            expect += u128::from(opens);
            assert_eq!(cnt(&mut sim), expect, "i_sel={sel}, {config:?}");
        }
    }
}

#[test]
fn a_clock_net_read_as_data_stays_current() {
    // `clk_half` both clocks a domain and feeds a mux as data; the mux must
    // follow the net's level after every step.
    let code = r#"
    module Top (
        i_clk: input  '_ clock,
        i_rst: input  '_ reset,
        o_cnt: output    logic<8>,
        o_sel: output    logic<8>,
    ) {
        var half: logic;
        always_ff (i_clk, i_rst) {
            if_reset { half = 0; } else { half = !half; }
        }
        let clk_half: '_ clock = half;
        var cnt: logic<8>;
        always_ff (clk_half, i_rst) {
            if_reset { cnt = 0; } else { cnt += 1; }
        }
        assign o_cnt = cnt;
        assign o_sel = if clk_half ? cnt : 8'hff;
    }
    "#;
    for config in Config::all() {
        dbg!(&config);
        let ir = analyze(code, &config);
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("i_clk").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();
        sim.step_reset(&clk, &rst);
        for step in 1..=8u64 {
            sim.step(&clk);
            let half = step % 2;
            let cnt = sim.get("o_cnt").unwrap().payload_u128() as u64;
            assert_eq!(cnt, step.div_ceil(2), "{config:?}");
            let want = if half == 1 { cnt } else { 0xff };
            assert_eq!(
                sim.get("o_sel").unwrap().payload_u128() as u64,
                want,
                "the mux must see the clock net's new level, step {step}, {config:?}"
            );
        }
    }
}

/// Two falling-edge domains, both firing on every master fall.  Each flop
/// must sample what the posedge commit just produced, which only the settle
/// before the batch can give it.
#[test]
fn negedge_domains_sample_the_settled_comb() {
    let code = r#"
    module Top (
        i_clk: input  '_ clock,
        i_rst: input  '_ reset,
        i_en : input     logic,
        o_a  : output    logic<8>,
        o_p  : output    logic<8>,
        o_q  : output    logic<8>,
        o_b  : output    logic<8>,
        o_c  : output    logic<8>,
    ) {
        var a: logic<8>;
        always_ff (i_clk, i_rst) {
            if_reset { a = 0; } else { a += 1; }
        }
        let b: logic<8> = a * 3 + 1;
        let c: logic<8> = a ^ 8'h5a;
        let clk_p: '_ clock_negedge = i_clk;
        let clk_q: '_ clock_negedge = i_clk & i_en;
        var p: logic<8>;
        var q: logic<8>;
        always_ff (clk_p) { p = b; }
        always_ff (clk_q) { q = c; }
        assign o_a = a;
        assign o_p = p;
        assign o_q = q;
        // A second reader keeps `b` and `c` from being folded into the flops.
        assign o_b = b;
        assign o_c = c;
    }
    "#;
    for config in Config::all() {
        dbg!(&config);
        let mut sim = Simulator::new(analyze(code, &config), None);
        let clk = sim.get_clock("i_clk").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();
        sim.set("i_en", Value::new(1, 1, false));
        sim.step_reset(&clk, &rst);
        for _ in 0..6 {
            sim.step(&clk);
            let a = sim.get("o_a").unwrap().payload_u128() as u64;
            let p = sim.get("o_p").unwrap().payload_u128() as u64;
            let q = sim.get("o_q").unwrap().payload_u128() as u64;
            assert_eq!(p, (a * 3 + 1) & 0xff, "clk_p sampled a stale b, {config:?}");
            assert_eq!(q, a ^ 0x5a, "clk_q sampled a stale c, {config:?}");
        }
    }
}

/// A negedge flop reading an array at a runtime index sees the element's
/// settled value.
#[test]
fn negedge_flop_reads_a_runtime_indexed_element() {
    let code = r#"
    module Top (
        i_clk: input  '_ clock,
        i_rst: input  '_ reset,
        i_sel: input     logic<2>,
        o_a  : output    logic<8>,
        o_q  : output    logic<8>,
    ) {
        var a: logic<8>;
        always_ff (i_clk, i_rst) {
            if_reset { a = 0; } else { a += 1; }
        }
        var w: logic<8> [4];
        assign w[0] = a;
        assign w[1] = a + 1;
        assign w[2] = a + 2;
        assign w[3] = a + 3;
        let clk_n: '_ clock_negedge = i_clk;
        var q: logic<8>;
        always_ff (clk_n) { q = w[i_sel]; }
        assign o_a = a;
        assign o_q = q;
    }
    "#;
    for config in Config::all() {
        dbg!(&config);
        let mut sim = Simulator::new(analyze(code, &config), None);
        let clk = sim.get_clock("i_clk").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();
        sim.set("i_sel", Value::new(1, 2, false));
        sim.step_reset(&clk, &rst);
        for _ in 0..6 {
            sim.step(&clk);
            let a = sim.get("o_a").unwrap().payload_u128() as u64;
            let q = sim.get("o_q").unwrap().payload_u128() as u64;
            assert_eq!(
                q,
                (a + 1) & 0xff,
                "negedge flop sampled a stale w[1], {config:?}"
            );
        }
    }
}

/// The converse: the element a negedge flop reads is written at a runtime
/// index.
#[test]
fn negedge_flop_reads_a_runtime_indexed_write() {
    let code = r#"
    module Top (
        i_clk : input  '_ clock,
        i_rst : input  '_ reset,
        i_wsel: input     logic<2>,
        o_a   : output    logic<8>,
        o_q   : output    logic<8>,
    ) {
        var a: logic<8>;
        always_ff (i_clk, i_rst) {
            if_reset { a = 0; } else { a += 1; }
        }
        var v: logic<8> [4];
        always_comb {
            v[i_wsel] = a + 5;
        }
        let clk_n: '_ clock_negedge = i_clk;
        var q: logic<8>;
        always_ff (clk_n) { q = v[1]; }
        assign o_a = a;
        assign o_q = q;
    }
    "#;
    for config in Config::all() {
        dbg!(&config);
        let mut sim = Simulator::new(analyze(code, &config), None);
        let clk = sim.get_clock("i_clk").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();
        sim.set("i_wsel", Value::new(1, 2, false));
        sim.step_reset(&clk, &rst);
        for _ in 0..6 {
            sim.step(&clk);
            let a = sim.get("o_a").unwrap().payload_u128() as u64;
            let q = sim.get("o_q").unwrap().payload_u128() as u64;
            assert_eq!(
                q,
                (a + 5) & 0xff,
                "negedge flop sampled a stale v[1], {config:?}"
            );
        }
    }
}

/// A negedge flop still samples the settled comb once the design wakes up
/// after idle edges.
#[test]
fn negedge_flop_after_a_clean_comb() {
    let code = r#"
    module Top (
        i_clk: input  '_ clock,
        i_rst: input  '_ reset,
        i_run: input     logic,
        o_a  : output    logic<8>,
        o_p  : output    logic<8>,
    ) {
        var a: logic<8>;
        always_ff (i_clk, i_rst) {
            if_reset { a = 0; } else if i_run { a += 1; }
        }
        let b: logic<8> = a * 3 + 1;
        let clk_p: '_ clock_negedge = i_clk;
        var p: logic<8>;
        always_ff (clk_p) { p = b; }
        assign o_a = a;
        assign o_p = p;
    }
    "#;
    for config in Config::all() {
        dbg!(&config);
        let mut sim = Simulator::new(analyze(code, &config), None);
        let clk = sim.get_clock("i_clk").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();
        sim.set("i_run", Value::new(0, 1, false));
        sim.step_reset(&clk, &rst);
        for _ in 0..3 {
            sim.step(&clk);
        }
        for _ in 0..4 {
            sim.step(&clk);
        }
        sim.set("i_run", Value::new(1, 1, false));
        for _ in 0..4 {
            sim.step(&clk);
            let a = sim.get("o_a").unwrap().payload_u128() as u64;
            let p = sim.get("o_p").unwrap().payload_u128() as u64;
            assert_eq!(p, (a * 3 + 1) & 0xff, "{config:?}");
        }
    }
}

/// An unpacked `clock [N]` is N independent nets: each element's edge must
/// reach only the `always_ff` written on that element.
#[test]
fn clock_array_elements_are_separate_nets() {
    let code = r#"
    module Top (
        i_clk: input  '_ clock,
        i_rst: input  '_ reset,
        i_en : input  '_ logic<2>,
        o_a  : output    logic<8>,
        o_b  : output    logic<8>,
    ) {
        var clk_g: '_ clock [2];
        assign clk_g[0] = i_clk & i_en[0];
        assign clk_g[1] = i_clk & i_en[1];

        always_ff (clk_g[0], i_rst) {
            if_reset {
                o_a = 0;
            } else {
                o_a += 1;
            }
        }
        always_ff (clk_g[1], i_rst) {
            if_reset {
                o_b = 0;
            } else {
                o_b += 1;
            }
        }
    }
    "#;

    for config in Config::all() {
        dbg!(&config);
        let ir = analyze(code, &config);
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("i_clk").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();

        sim.set("i_en", Value::new(0b11, 2, false));
        sim.step_reset(&clk, &rst);

        sim.set("i_en", Value::new(0b01, 2, false));
        for _ in 0..5 {
            sim.step(&clk);
        }
        assert_eq!(sim.get("o_a").unwrap(), Value::new(5, 8, false));
        assert_eq!(
            sim.get("o_b").unwrap(),
            Value::new(0, 8, false),
            "clk_g[1] is gated off, so its counter must not follow clk_g[0]",
        );

        sim.set("i_en", Value::new(0b10, 2, false));
        for _ in 0..3 {
            sim.step(&clk);
        }
        assert_eq!(sim.get("o_a").unwrap(), Value::new(5, 8, false));
        assert_eq!(sim.get("o_b").unwrap(), Value::new(3, 8, false));
    }
}

/// The same, with each element handed to a child instance's clock port:
/// the element has to survive the port connection.
#[test]
fn clock_array_element_through_an_instance_port() {
    let code = r#"
    module Counter (
        i_clk: input  '_ clock,
        i_rst: input  '_ reset,
        o_cnt: output    logic<8>,
    ) {
        always_ff (i_clk, i_rst) {
            if_reset {
                o_cnt = 0;
            } else {
                o_cnt += 1;
            }
        }
    }

    module Top (
        i_clk: input  '_ clock,
        i_rst: input  '_ reset,
        i_en : input  '_ logic<2>,
        o_a  : output    logic<8>,
        o_b  : output    logic<8>,
    ) {
        var clk_g: '_ clock [2];
        assign clk_g[0] = i_clk & i_en[0];
        assign clk_g[1] = i_clk & i_en[1];

        inst u_a: Counter (
            i_clk: clk_g[0],
            i_rst: i_rst   ,
            o_cnt: o_a     ,
        );
        inst u_b: Counter (
            i_clk: clk_g[1],
            i_rst: i_rst   ,
            o_cnt: o_b     ,
        );
    }
    "#;

    for config in Config::all() {
        dbg!(&config);
        let ir = analyze(code, &config);
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("i_clk").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();

        sim.set("i_en", Value::new(0b11, 2, false));
        sim.step_reset(&clk, &rst);

        sim.set("i_en", Value::new(0b10, 2, false));
        for _ in 0..4 {
            sim.step(&clk);
        }
        assert_eq!(
            sim.get("o_a").unwrap(),
            Value::new(0, 8, false),
            "clk_g[0] is gated off",
        );
        assert_eq!(sim.get("o_b").unwrap(), Value::new(4, 8, false));
    }
}

/// A whole `clock [N]` handed to a child's `clock [N]` port keeps the
/// element correspondence across the boundary.
#[test]
fn clock_array_port_keeps_its_elements() {
    let code = r#"
    module Sub (
        i_clk: input  '_ clock [2],
        i_rst: input  '_ reset,
        o_a  : output    logic<8>,
        o_b  : output    logic<8>,
    ) {
        always_ff (i_clk[0], i_rst) {
            if_reset {
                o_a = 0;
            } else {
                o_a += 1;
            }
        }
        always_ff (i_clk[1], i_rst) {
            if_reset {
                o_b = 0;
            } else {
                o_b += 1;
            }
        }
    }

    module Top (
        i_clk: input  '_ clock,
        i_rst: input  '_ reset,
        i_en : input  '_ logic<2>,
        o_a  : output    logic<8>,
        o_b  : output    logic<8>,
    ) {
        var clk_g: '_ clock [2];
        assign clk_g[0] = i_clk & i_en[0];
        assign clk_g[1] = i_clk & i_en[1];

        inst u_sub: Sub (
            i_clk: clk_g,
            i_rst: i_rst,
            o_a  : o_a  ,
            o_b  : o_b  ,
        );
    }
    "#;

    for config in Config::all() {
        dbg!(&config);
        let ir = analyze(code, &config);
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("i_clk").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();

        sim.set("i_en", Value::new(0b11, 2, false));
        sim.step_reset(&clk, &rst);

        sim.set("i_en", Value::new(0b01, 2, false));
        for _ in 0..6 {
            sim.step(&clk);
        }
        assert_eq!(sim.get("o_a").unwrap(), Value::new(6, 8, false));
        assert_eq!(sim.get("o_b").unwrap(), Value::new(0, 8, false));
    }
}

/// An unpacked `reset [N]` splits the same way: asserting one element must
/// not reset the registers held by another.
#[test]
fn reset_array_elements_are_separate_nets() {
    let code = r#"
    module Top (
        i_clk: input  '_ clock,
        i_rst: input  '_ logic<2>,
        o_a  : output    logic<8>,
        o_b  : output    logic<8>,
    ) {
        var rst_n: '_ reset_async_low [2];
        assign rst_n[0] = ~i_rst[0];
        assign rst_n[1] = ~i_rst[1];

        always_ff (i_clk, rst_n[0]) {
            if_reset {
                o_a = 0;
            } else {
                o_a += 1;
            }
        }
        always_ff (i_clk, rst_n[1]) {
            if_reset {
                o_b = 0;
            } else {
                o_b += 1;
            }
        }
    }
    "#;

    for config in Config::all() {
        dbg!(&config);
        let ir = analyze(code, &config);
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("i_clk").unwrap();

        sim.set("i_rst", Value::new(0b11, 2, false));
        sim.step(&clk);
        sim.set("i_rst", Value::new(0b00, 2, false));
        for _ in 0..5 {
            sim.step(&clk);
        }
        assert_eq!(sim.get("o_a").unwrap(), Value::new(5, 8, false));
        assert_eq!(sim.get("o_b").unwrap(), Value::new(5, 8, false));

        // Only rst_n[0] asserts: the other counter keeps running.
        sim.set("i_rst", Value::new(0b01, 2, false));
        sim.step(&clk);
        assert_eq!(sim.get("o_a").unwrap(), Value::new(0, 8, false));
        assert_eq!(
            sim.get("o_b").unwrap(),
            Value::new(6, 8, false),
            "rst_n[1] stayed deasserted",
        );
    }
}

/// A PORT array of the TOP module has no parent to take its element from,
/// so every element's `always_ff` has to ride the one edge `get_clock`
/// names, or it never runs at all.
#[test]
fn top_clock_array_port_folds_onto_one_edge() {
    let code = r#"
    module Top (
        i_clk: input  '_ clock [2],
        i_rst: input  '_ reset    ,
        o_a  : output    logic<8> ,
        o_b  : output    logic<8> ,
    ) {
        always_ff (i_clk[0], i_rst) {
            if_reset { o_a = 0; } else { o_a += 1; }
        }
        always_ff (i_clk[1], i_rst) {
            if_reset { o_b = 0; } else { o_b += 1; }
        }
    }
    "#;

    for config in Config::all() {
        let ir = analyze(code, &config);
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("i_clk").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();

        sim.step_reset(&clk, &rst);
        for _ in 0..4 {
            sim.step(&clk);
        }
        // The second element is the one that silently stops.
        assert_eq!(
            sim.get("o_a").unwrap(),
            Value::new(4, 8, false),
            "{config:?}"
        );
        assert_eq!(
            sim.get("o_b").unwrap(),
            Value::new(4, 8, false),
            "{config:?}"
        );
    }
}

/// The reset side folds the same way, but `set_reset_level` names the
/// variable rather than an element, so there is no way to assert one from
/// outside and watch it.  Pin the identity instead.
#[test]
fn top_reset_array_port_leaves_no_unreachable_event() {
    let code = r#"
    module Top (
        i_clk: input  '_ clock    ,
        i_rst: input  '_ reset [2],
        o_a  : output    logic<8> ,
        o_b  : output    logic<8> ,
    ) {
        always_ff (i_clk, i_rst[0]) {
            if_reset { o_a = 0; } else { o_a += 1; }
        }
        always_ff (i_clk, i_rst[1]) {
            if_reset { o_b = 0; } else { o_b += 1; }
        }
    }
    "#;

    for config in Config::all() {
        let ir = analyze(code, &config);
        let resets: Vec<Event> = ir
            .event_statements
            .keys()
            .filter(|e| matches!(e, Event::Reset(..)))
            .cloned()
            .collect();
        let named = Simulator::new(ir, None).get_reset("i_rst").unwrap();
        // An element that lands anywhere else -- on its own index, or on an
        // id synthesized for an internal net -- is one no caller can assert.
        assert_eq!(resets, vec![named], "{config:?}");
    }
}

/// A clock passed through a `logic` wire.
#[test]
fn copied_clock_joins_the_master_event() {
    let code = r#"
    module Sub (
        i_clk: input  '_ clock  ,
        i_d  : input     logic<8>,
        o_q  : output    logic<8>,
    ) {
        always_ff (i_clk) {
            o_q = i_d;
        }
    }

    module Top (
        i_clk: input  '_ clock  ,
        o_a  : output    logic<8>,
        o_b  : output    logic<8>,
    ) {
        var c    : logic;
        assign c = i_clk;
        let c_clk: '_ clock = c;
        always_ff (i_clk) {
            o_a = o_a + 1;
        }
        inst u: Sub (
            i_clk: c_clk,
            i_d  : o_a  ,
            o_q  : o_b  ,
        );
    }
    "#;

    for config in Config::all() {
        dbg!(&config);
        let ir = analyze(code, &config);
        let mut sim = Simulator::new(ir, None);
        assert!(
            sim.ir.derived_clock_schedule.clocks.is_empty(),
            "the copied clock must not be monitored as a derived clock",
        );
        let clocks = sim
            .ir
            .event_statements
            .keys()
            .filter(|e| matches!(e, Event::Clock(..)))
            .count();
        assert_eq!(clocks, 1, "both flops must share the master's event");

        let clk = sim.get_clock("i_clk").unwrap();
        sim.set("o_a", Value::new(0, 8, false));
        for _ in 0..5 {
            sim.step(&clk);
        }
        assert_eq!(sim.get("o_a").unwrap(), Value::new(5, 8, false));
        assert_eq!(
            sim.get("o_b").unwrap(),
            Value::new(4, 8, false),
            "the copied-clock flop must sample o_a before the edge",
        );
    }
}

#[test]
fn clock_copied_through_inlined_logic_wires_joins_the_master_event() {
    // `let` wires are inlined, unlike `var` and clock ports, so the copy
    // stacks a `& 1` per link.
    let code = r#"
    module Leaf (
        i_clk: input  '_ logic   ,
        i_d  : input     logic<8>,
        o_q  : output    logic<8>,
    ) {
        let w0: logic      = i_clk;
        let w1: logic      = w0;
        let k : '_ clock   = w1;
        always_ff (k) {
            o_q = i_d;
        }
    }

    module Top (
        i_clk: input  '_ clock  ,
        o_a  : output    logic<8>,
        o_b  : output    logic<8>,
    ) {
        let l0: logic = i_clk;
        let l1: logic = l0;
        always_ff (i_clk) {
            o_a = o_a + 1;
        }
        inst u: Leaf (
            i_clk: l1 ,
            i_d  : o_a,
            o_q  : o_b,
        );
    }
    "#;

    for config in Config::all() {
        dbg!(&config);
        let ir = analyze(code, &config);
        let mut sim = Simulator::new(ir, None);
        // 4-state compiles the copies into one block before the schedule
        // reads them.
        if !config.use_4state {
            assert!(
                sim.ir.derived_clock_schedule.clocks.is_empty(),
                "the copied clock must not be monitored as a derived clock",
            );
            assert_eq!(sim.ir.derived_clock_schedule.aliases.len(), 1);
        }
        let clk = sim.get_clock("i_clk").unwrap();
        sim.set("o_a", Value::new(0, 8, false));
        for _ in 0..5 {
            sim.step(&clk);
        }
        assert_eq!(sim.get("o_a").unwrap(), Value::new(5, 8, false));
        assert_eq!(sim.get("o_b").unwrap(), Value::new(4, 8, false));
    }
}

#[test]
fn gated_clock_is_not_a_copy() {
    let code = r#"
    module Top (
        i_clk: input  '_ clock  ,
        i_en : input  '_ logic  ,
        o_cnt: output    logic<8>,
    ) {
        let clk_g: '_ clock = i_clk & i_en;
        always_ff (clk_g) {
            o_cnt = o_cnt + 1;
        }
    }
    "#;

    for config in Config::all() {
        dbg!(&config);
        let ir = analyze(code, &config);
        let sim = Simulator::new(ir, None);
        assert_eq!(sim.ir.derived_clock_schedule.clocks.len(), 1);
        assert!(sim.ir.derived_clock_schedule.aliases.is_empty());
    }
}

/// A posedge copy of a `clock_negedge` input rises when the input falls.
#[test]
fn copy_of_a_negedge_input_keeps_its_own_edge() {
    let code = r#"
    module Top (
        i_clk: input  '_ clock_negedge,
        o_a  : output    logic<8>     ,
        o_b  : output    logic<8>     ,
    ) {
        var c    : logic;
        assign c = i_clk;
        let c_clk: '_ clock = c;
        always_ff (i_clk) {
            o_a = o_a + 1;
        }
        always_ff (c_clk) {
            o_b = o_b + 1;
        }
    }
    "#;

    for config in Config::all() {
        dbg!(&config);
        let ir = analyze(code, &config);
        let sim = Simulator::new(ir, None);
        assert!(sim.ir.derived_clock_schedule.aliases.is_empty());
        assert_eq!(sim.ir.derived_clock_schedule.clocks.len(), 1);
    }
}

/// The master's event holds only statements moved from the copy, so their
/// comb-write classification must move with them.
#[test]
fn master_event_made_only_of_copied_clock_flops() {
    let code = r#"
    module Sub (
        i_clk: input  '_ clock  ,
        i_rst: input  '_ reset  ,
        o_q  : output    logic<8>,
    ) {
        var r: logic<8>;
        always_ff (i_clk, i_rst) {
            if_reset {
                r = 0;
            } else {
                r = r + 3;
            }
        }
        assign o_q = r ^ 8'h5a;
    }

    module Top (
        i_clk: input  '_ clock  ,
        i_rst: input  '_ reset  ,
        o_b  : output    logic<8>,
    ) {
        var c    : logic;
        assign c = i_clk;
        let c_clk: '_ clock = c;
        inst u: Sub (
            i_clk: c_clk,
            i_rst       ,
            o_q  : o_b  ,
        );
    }
    "#;

    for config in Config::all() {
        dbg!(&config);
        let ir = analyze(code, &config);
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("i_clk").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();
        sim.step_reset(&clk, &rst);
        for _ in 0..4 {
            sim.step(&clk);
        }
        assert_eq!(sim.get("o_b").unwrap(), Value::new(12 ^ 0x5a, 8, false));
    }
}

#[test]
fn copy_of_a_divided_clock_joins_its_event() {
    let code = r#"
    module Top (
        i_clk: input  '_ clock  ,
        i_rst: input  '_ reset  ,
        o_a  : output    logic<8>,
        o_b  : output    logic<8>,
    ) {
        var r_div: logic;
        always_ff (i_clk, i_rst) {
            if_reset {
                r_div = 0;
            } else {
                r_div = ~r_div;
            }
        }
        let div_clk: '_ clock = r_div;
        var c      : logic;
        assign c = div_clk;
        let c_clk: '_ clock = c;
        always_ff (div_clk, i_rst) {
            if_reset {
                o_a = 0;
            } else {
                o_a = o_a + 1;
            }
        }
        always_ff (c_clk, i_rst) {
            if_reset {
                o_b = 0;
            } else {
                o_b = o_a;
            }
        }
    }
    "#;

    for config in Config::all() {
        dbg!(&config);
        let ir = analyze(code, &config);
        let mut sim = Simulator::new(ir, None);
        assert_eq!(sim.ir.derived_clock_schedule.clocks.len(), 1);
        assert_eq!(sim.ir.derived_clock_schedule.aliases.len(), 1);
        let clk = sim.get_clock("i_clk").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();
        sim.step_reset(&clk, &rst);
        for _ in 0..10 {
            sim.step(&clk);
        }
        assert_eq!(sim.get("o_a").unwrap(), Value::new(5, 8, false));
        assert_eq!(
            sim.get("o_b").unwrap(),
            Value::new(4, 8, false),
            "the copy must sample o_a before the shared edge",
        );
    }
}

/// A gate enable driven by a flop leaves the comb settled between steps, so
/// the rising edge only needs the master's cone.  Its result must match the
/// full settle's; the `o_t` chain reads the counter outside the cone.
#[test]
fn gated_clock_master_cone() {
    let n = 80u64;
    let mut ports = String::new();
    let mut body = String::new();
    for i in 0..n {
        ports += &format!("        o_t{i}: output logic<8>,\n");
        let prev = if i == 0 {
            "o_cnt".to_string()
        } else {
            format!("o_t{}", i - 1)
        };
        body += &format!("        assign o_t{i} = {prev} ^ 8'd{i};\n");
    }
    let code = format!(
        r#"
    module Top (
        i_clk: input  '_ clock,
        i_rst: input  '_ reset,
        o_cnt: output    logic<8>,
{ports}    ) {{
        var en: logic;
        always_ff (i_clk, i_rst) {{
            if_reset {{ en = 0; }} else {{ en = ~en; }}
        }}
        let clk_g: '_ clock = i_clk & en;
        always_ff (clk_g, i_rst) {{
            if_reset {{ o_cnt = 0; }} else {{ o_cnt += 1; }}
        }}
{body}    }}
"#
    );
    let last = |cnt: u64| (0..n).fold(cnt, |a, i| a ^ i);

    for config in Config::all() {
        let ir = analyze(&code, &config);
        assert!(ir.master_cone.is_some(), "{config:?}");
        // A dataflow settle keeps chunk-local bytes out of storage.
        let cone_usable = ir.dataflow.is_none();
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("i_clk").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();
        sim.step_reset(&clk, &rst);
        for step in 1..=10u64 {
            sim.step(&clk);
            let cnt = step / 2;
            assert_eq!(
                sim.get("o_cnt").unwrap(),
                Value::new(cnt, 8, false),
                "{step} {config:?}"
            );
            assert_eq!(
                sim.get(&format!("o_t{}", n - 1)).unwrap(),
                Value::new(last(cnt), 8, false),
                "{step} {config:?}"
            );
        }
        assert_eq!(sim.master_cone_settles > 0, cone_usable, "{config:?}");
    }
}

/// A derived async reset going X/Z is not an assertion for either polarity.
#[test]
fn derived_async_reset_unknown_is_not_asserted() {
    for kind in ["async_low", "async_high"] {
        let code = format!(
            r#"
            module Top (clk: input clock, rin: input logic, q: output logic<4>) {{
                var r: reset_{kind};
                assign r = rin;
                always_ff (clk, r) {{
                    if_reset {{ q = 0; }} else {{ q += 1; }}
                }}
            }}
            "#
        );
        let (active, inactive) = if kind.ends_with("low") {
            ("1'b0", "1'b1")
        } else {
            ("1'b1", "1'b0")
        };
        for config in Config::all().into_iter().filter(|c| c.use_4state) {
            let mut sim = Simulator::new(analyze(&code, &config), None);
            let clk = sim.get_clock("clk").unwrap();
            for (rin, expected) in [
                (active, 0),
                (inactive, 1),
                ("1'bx", 2),
                ("1'bz", 3),
                (inactive, 4),
            ] {
                sim.set("rin", rin.parse().unwrap());
                sim.step(&clk);
                assert_eq!(
                    sim.get("q"),
                    Some(Value::new(expected, 4, false)),
                    "{kind} rin={rin} {config:?}"
                );
            }
        }
    }
}

/// The divided clocks are driven by registers alone, whatever reads the input
/// clock beside them in the same shared template.
#[test]
fn a_chain_of_divided_clocks_fires_beside_an_inverted_clock() {
    let code = r#"
    module Divider (
        i_clk: input  '_ clock,
        i_rst: input  '_ reset,
        i_x  : input  logic<8>,
        o_cnt: output logic<8>,
        o_low: output logic   ,
    ) {
        let clk_n: '_ clock = ~i_clk;
        var half : '_ logic;
        always_ff (i_clk, i_rst) {
            if_reset { half = 0; } else { half = ~half; }
        }
        let clk_half: '_ clock = half;
        var quarter : '_ logic;
        always_ff (clk_half, i_rst) {
            if_reset { quarter = 0; } else { quarter = ~quarter; }
        }
        let clk_quarter: '_ clock = quarter;
        always_ff (clk_quarter, i_rst) {
            if_reset { o_cnt = 0; } else { o_cnt += i_x; }
        }
        always_ff (clk_n, i_rst) {
            if_reset { o_low = 0; } else { o_low = ~o_low; }
        }
    }
    module Top (
        i_clk: input  '_ clock,
        i_rst: input  '_ reset,
        o_a  : output logic<8>,
        o_b  : output logic<8>,
        o_c  : output logic   ,
        o_d  : output logic   ,
    ) {
        inst a: Divider (i_clk, i_rst, i_x: 1, o_cnt: o_a, o_low: o_c);
        inst b: Divider (i_clk, i_rst, i_x: 2, o_cnt: o_b, o_low: o_d);
    }
    "#;

    let configs = Config::all().into_iter().flat_map(|config| {
        [None, Some(1)].map(|hier_templates| Config {
            hier_templates,
            ..config.clone()
        })
    });
    for config in configs {
        let ir = analyze_top(code, &config, "Top").unwrap();
        assert_eq!(
            ir.hier_shared_blocks > 0,
            config.use_jit && config.hier_templates.is_some()
        );
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("i_clk").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();
        sim.step_reset(&clk, &rst);
        for _ in 0..16 {
            sim.step(&clk);
        }
        assert_eq!(sim.get("o_a").unwrap(), Value::new(4, 8, false));
        assert_eq!(sim.get("o_b").unwrap(), Value::new(8, 8, false));
    }
}

/// Three clocks made together in many ways: one gated by the input clock, one
/// divided by a register and one divided again from that.  The first fires
/// with the input clock, so its flop takes what the others held before the
/// edge; the other two fire after it.
#[test]
fn clocks_made_together_fire_each_on_their_own() {
    let shapes = [
        "a = i_clk & en; b = half; c = quarter;",
        "{a, b, c} = {i_clk & en, half, quarter};",
        "if en { a = i_clk; b = half; c = quarter; } else { a = 0; b = half; c = quarter; }",
        "case en { 1'b1: { a = i_clk; b = half; c = quarter; } default: { a = 0; b = half; c = quarter; } }",
        "t = i_clk & en; a = t; t = half; b = t; t = quarter; c = t;",
        "v[0] = i_clk & en; v[1] = half; v[2] = quarter; a = v[0]; b = v[1]; c = v[2];",
        "v = {quarter, half, i_clk & en}; a = v[0]; b = v[1]; c = v[2];",
        "v = {quarter, half, i_clk & en} | 3'd0; a = v & 1; v = v >> 1; b = v[0]; c = v >> 1;",
        "v = {quarter, half, i_clk & en} >>> 0; a = v[0]; v = v >>> 1; b = v[0]; c = v[1];",
        "v = {i_clk & en, 2'd0} >>> 1; a = v[1]; b = v[2] | half; c = v[2] | quarter;",
        "v = {i_clk & en, 2'd0} & 2'sb10; a = i_clk & en; b = v[2] | half; c = v[2] | quarter;",
        "v = {i_clk & en, quarter, half} & '1; a = v[2]; b = v[0]; c = v[1];",
        "for i in 0..4 { m[i] = 0; } m[sel] = i_clk & en; a = m[1]; b = half; c = quarter;",
        "m[0] = half; m[1] = i_clk & en; m[2] = quarter; m[3] = 0; a = m[sel]; b = half; c = quarter;",
    ];
    for shape in shapes {
        let code = format!(
            r#"
    module Unit (
        i_clk: input  '_ clock   ,
        i_rst: input  '_ reset   ,
        o_a  : output    logic<8>,
        o_c  : output    logic<8>,
    ) {{
        var cnt    : logic<8>;
        var sel    : logic<2>;
        var en     : logic   ;
        var half   : '_ logic;
        var quarter: '_ logic;
        var a      : '_ logic;
        var b      : '_ logic;
        var c      : '_ logic;
        var t      : '_ logic;
        var v      : '_ logic<3>;
        var m      : '_ logic [4];
        let clk_n  : '_ clock = ~i_clk;
        always_ff (i_clk, i_rst) {{
            if_reset {{ cnt = 0; half = 0; }} else {{ cnt += 1; half = ~half; }}
        }}
        always_ff (clk_n, i_rst) {{
            if_reset {{ en = 0; sel = 1; }} else {{ en = cnt[2]; sel = 1; }}
        }}
        always_comb {{
            t = 0;
            v = 0;
            for i in 0..4 {{ m[i] = 0; }}
            {shape}
        }}
        let clk_a: '_ clock = a;
        let clk_b: '_ clock = b;
        let clk_c: '_ clock = c;
        always_ff (clk_a, i_rst) {{
            if_reset {{ o_a = 0; }} else {{ o_a = cnt; }}
        }}
        always_ff (clk_b, i_rst) {{
            if_reset {{ quarter = 0; }} else {{ quarter = ~quarter; }}
        }}
        always_ff (clk_c, i_rst) {{
            if_reset {{ o_c = 0; }} else {{ o_c += 1; }}
        }}
    }}
    module Top (
        i_clk: input  '_ clock   ,
        i_rst: input  '_ reset   ,
        o_a  : output    logic<8>,
        o_c  : output    logic<8>,
        o_a1 : output    logic<8>,
        o_c1 : output    logic<8>,
    ) {{
        inst x: Unit (i_clk, i_rst, o_a, o_c);
        inst y: Unit (i_clk, i_rst, o_a: o_a1, o_c: o_c1);
    }}
    "#
        );
        let configs = Config::all().into_iter().flat_map(|config| {
            [None, Some(1)].map(|hier_templates| Config {
                hier_templates,
                ..config.clone()
            })
        });
        for config in configs {
            let mut sim = Simulator::new(analyze_top(&code, &config, "Top").unwrap(), None);
            let clk = sim.get_clock("i_clk").unwrap();
            let rst = sim.get_reset("i_rst").unwrap();
            sim.step_reset(&clk, &rst);
            let (mut a, mut en) = (0, false);
            for cnt in 0..40u64 {
                sim.step(&clk);
                if en {
                    a = cnt;
                }
                en = (cnt + 1) >> 2 & 1 != 0;
                let c = (cnt + 4) / 4;
                for (port, want) in [("o_a", a), ("o_a1", a), ("o_c", c), ("o_c1", c)] {
                    let got = sim.get(port).unwrap();
                    assert_eq!(
                        got,
                        Value::new(want, 8, false),
                        "{port} {cnt} {shape} {config:?}"
                    );
                }
            }
        }
    }
}

/// A runtime index puts the whole array with the registers, the bits no
/// register drives included.
#[test]
fn a_gated_clock_kept_beside_a_register_bit_fires_with_the_input_clock() {
    let code = r#"
    module Top (
        i_clk: input  '_ clock   ,
        i_rst: input  '_ reset   ,
        o_a  : output    logic<8>,
        o_b  : output    logic   ,
    ) {
        var cnt  : logic<8>;
        var en   : logic   ;
        var m    : '_ logic<2> [4];
        let clk_n: '_ clock = ~i_clk;
        always_ff (i_clk, i_rst) {
            if_reset { cnt = 0; } else { cnt += 1; }
        }
        always_ff (clk_n, i_rst) {
            if_reset { en = 0; } else { en = cnt[2]; }
        }
        for g in 0..4 :g_m {
            assign m[g][0] = i_clk & en;
            always_ff (i_clk, i_rst) {
                if_reset { m[g][1] = 0; } else { m[g][1] = ~m[g][1]; }
            }
        }
        always_ff (i_clk, i_rst) {
            if_reset { o_b = 0; } else { o_b = m[cnt[1:0]][1]; }
        }
        let clk_a: '_ clock = m[2][0];
        always_ff (clk_a, i_rst) {
            if_reset { o_a = 0; } else { o_a = cnt; }
        }
    }
    "#;

    for config in Config::all() {
        let mut sim = Simulator::new(analyze_top(code, &config, "Top").unwrap(), None);
        let clk = sim.get_clock("i_clk").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();
        sim.step_reset(&clk, &rst);
        let (mut a, mut en) = (0, false);
        for cnt in 0..40u64 {
            sim.step(&clk);
            if en {
                a = cnt;
            }
            en = (cnt + 1) >> 2 & 1 != 0;
            assert_eq!(
                sim.get("o_a").unwrap(),
                Value::new(a, 8, false),
                "{cnt} {config:?}"
            );
        }
    }
}
