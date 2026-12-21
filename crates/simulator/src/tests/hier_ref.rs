use super::*;

// Hierarchical testbench references (`dut.u_sub.x`) into module instances.

// Signals observed only by the testbench still count as unused for the
// analyzer (the hierarchical read does not register a reference), hence
// the allow attributes.
const HIER_DUT: &str = r#"
    module Sub (
        clk: input clock,
        rst: input reset,
        din: input logic<4>,
    ) {
        #[allow(unused_variable)]
        var internal_reg: logic<4>;
        #[allow(unused_variable)]
        let internal_let: logic<4> = din + 2;

        struct Inner { x: logic<4>, y: logic<4> }
        struct Pair { hi: logic<8>, lo: Inner }
        #[allow(unused_variable)]
        var st: Pair;
        #[allow(unused_variable)]
        var arr: Pair [2];
        union U { p: logic<8>, q: logic<8> }
        #[allow(unused_variable)]
        var un: U;

        always_ff {
            if_reset {
                internal_reg = 0;
                st = Pair'{hi: 0, lo: Inner'{x: 0, y: 0}};
                arr = '{Pair'{hi: 0, lo: Inner'{x: 0, y: 0}}, Pair'{hi: 0, lo: Inner'{x: 0, y: 0}}};
                un.p = 0;
            } else {
                internal_reg = din + 1;
                st = Pair'{hi: 8'ha5, lo: Inner'{x: 4'h3, y: 4'hc}};
                arr = '{Pair'{hi: 8'h11, lo: Inner'{x: 4'h1, y: 4'h2}},
                        Pair'{hi: 8'h33, lo: Inner'{x: 4'h3, y: 4'h4}}};
                un.p = 8'h7e;
            }
        }
    }

    module Top (
        clk: input clock,
        rst: input reset,
        din: input logic<4>,
    ) {
        inst u_sub: Sub (clk, rst, din);
    }
"#;

fn hier_testbench(body: &str) -> String {
    format!(
        r#"
    {HIER_DUT}

    #[test(hier_test)]
    module hier_test {{
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);

        var din: logic<4>;

        inst dut: Top (clk, rst, din);

        initial {{
            rst.assert();
            din = 4'b0001;
            clk.next();
            {body}
            $finish();
        }}
    }}
    "#
    )
}

#[track_caller]
fn run_hier_test(code: &str) -> Vec<(Config, TestResult, Simulator)> {
    run_hier_test_named(code, "hier_test")
}

#[track_caller]
fn run_hier_test_named(code: &str, top: &str) -> Vec<(Config, TestResult, Simulator)> {
    let mut ret = vec![];
    for config in Config::all() {
        let ir = analyze_top(code, &config, top)
            .unwrap_or_else(|x| panic!("build failed for {config:?}: {x:?}"));
        let mut sim = Simulator::new(ir, None);

        let event_map = build_event_map(&sim.ir);
        let clock_periods = build_clock_periods(&sim.ir.event_statements);
        let stmts = sim.ir.event_statements.get(&Event::Initial).unwrap();
        let tb_stmts = convert_initial_to_testbench(stmts, &event_map, &clock_periods, 3);
        let result = run_testbench(&mut sim, &tb_stmts);
        ret.push((config, result, sim));
    }
    ret
}

#[test]
fn hier_ref_assert_reads_committed_ff() {
    // After clk.next() the FF holds din + 1 = 2; the reference must see the
    // committed value, exactly like an RTL reader.
    let code = hier_testbench(r#"$assert(dut.u_sub.internal_reg == 4'h2, "ff mismatch");"#);
    let results = run_hier_test(&code);
    assert!(!results.is_empty());
    for (config, result, _) in results {
        assert_eq!(result, TestResult::Pass, "config: {config:?}");
    }
}

#[test]
fn hier_ref_assert_failure_detected() {
    // A wrong expectation must fail: proves the reference reads the real
    // value rather than a constant.
    let code = hier_testbench(r#"$assert(dut.u_sub.internal_reg == 4'hf, "expected");"#);
    for (config, result, _) in run_hier_test(&code) {
        assert!(
            matches!(result, TestResult::Fail(_)),
            "config: {config:?}, result: {result:?}"
        );
    }
}

#[test]
fn hier_ref_bit_select() {
    // internal_reg == 2 -> bit 1 is set, bit 0 is clear.
    let code = hier_testbench(
        r#"
            $assert(dut.u_sub.internal_reg[1] == 1'b1, "bit1");
            $assert(dut.u_sub.internal_reg[0] == 1'b0, "bit0");
        "#,
    );
    let results = run_hier_test(&code);
    assert!(!results.is_empty());
    for (config, result, _) in results {
        assert_eq!(result, TestResult::Pass, "config: {config:?}");
    }
}

#[test]
fn hier_ref_survives_dce() {
    // internal_let is read only by the testbench; the DCE census must count
    // that read and keep the comb assign alive.
    let code = hier_testbench(r#"$assert(dut.u_sub.internal_let == 4'h3, "let mismatch");"#);
    let results = run_hier_test(&code);
    assert!(!results.is_empty());
    for (config, result, _) in results {
        assert_eq!(result, TestResult::Pass, "config: {config:?}");
    }
}

#[test]
fn hier_ref_in_display_and_expression() {
    // $display args, compound expressions, and if conditions share the
    // same conversion funnel.
    let code = hier_testbench(
        r#"
            $display("reg = %h", dut.u_sub.internal_reg);
            $assert(dut.u_sub.internal_reg + dut.u_sub.internal_let == 4'h5, "sum");
            if dut.u_sub.internal_reg == 4'h2 {
                $display("ok");
            } else {
                $assert(0 == 1, "if-cond took wrong branch");
            }
        "#,
    );
    let results = run_hier_test(&code);
    assert!(!results.is_empty());
    for (config, result, _) in results {
        assert_eq!(result, TestResult::Pass, "config: {config:?}");
    }
}

#[test]
fn hier_ref_get_var_hierarchical_path() {
    // Simulator::get_var must resolve dotted paths through instance children
    // (VarPath::from_str splits on '.'). The in-body reference keeps the
    // variable alive: get_var alone is not a DCE root.
    let code = hier_testbench(r#"$assert(dut.u_sub.internal_reg == 4'h2, "keep alive");"#);
    for (config, result, mut sim) in run_hier_test(&code) {
        assert_eq!(result, TestResult::Pass, "config: {config:?}");
        let value = sim
            .get_var("dut.u_sub.internal_reg")
            .expect("hierarchical get_var failed");
        assert_eq!(value, Value::new(2, 4, false), "config: {config:?}");
    }
}

/// `Simulator::get_var` addresses an instance in a generate block by its full
/// path, as testbench references do, and not by the instance name alone, which
/// its siblings share.
#[test]
fn get_var_through_generate_blocks() {
    let code = r#"
    module Leaf #(
        param V: u32 = 0,
    ) (
        clk: input  clock   ,
        x  : input  logic<8>,
        o  : output logic<8>,
    ) {
        // A register: the storage of a net nothing reads may be stale.
        var v: logic<8>;
        always_ff {
            v = x + V;
        }
        assign o = v;
    }
    module Mid (
        clk: input  clock       ,
        x  : input  logic<8>    ,
        o  : output logic<8> [4],
    ) {
        for i in 0..2 :g {
            for j in 0..2 :h {
                inst u: Leaf #(V: i * 2 + j) (clk, x, o: o[i * 2 + j]);
            }
        }
    }
    module Top (
        clk: input  clock       ,
        x  : input  logic<8>    ,
        o  : output logic<8> [4],
        p  : output logic<8>    ,
        q  : output logic<8>    ,
    ) {
        inst m: Mid (clk, x, o);
        if 1 == 1 :c {
            inst u: Leaf #(V: 4) (clk, x, o: p);
        }
        inst u: Leaf #(V: 5) (clk, x, o: q);
    }
    "#;
    let paths = [
        ("m.g[0].h[0].u", 0),
        ("m.g[0].h[1].u", 1),
        ("m.g[1].h[0].u", 2),
        ("m.g[1].h[1].u", 3),
        ("c.u", 4),
        ("u", 5),
    ];
    for config in Config::all() {
        let ir = analyze_top(code, &config, "Top").unwrap();
        let mut sim = Simulator::new(ir, None);
        sim.set("x", Value::new(0x10, 8, false));
        let clk = sim.get_clock("clk").unwrap();
        sim.step(&clk);
        for (path, offset) in paths {
            assert_eq!(
                sim.get_var(&format!("{path}.v")),
                Some(Value::new(0x10 + offset, 8, false)),
                "{path} config={config:?}"
            );
        }
        for path in [
            "m.u.v",
            "m.g[0].u.v",
            "m.h[0].u.v",
            "m.g[2].h[0].u.v",
            "m.g[0].h[0].v",
            "g[0].h[0].u.v",
        ] {
            assert_eq!(sim.get_var(path), None, "{path} config={config:?}");
        }
    }
}

#[test]
fn hier_ref_no_shadowing_by_nested_inst_name() {
    // A testbench-local struct variable that happens to share its name with
    // an instance nested inside the DUT must keep resolving as a plain
    // variable; only instances of the test module itself root a
    // hierarchical reference.
    let code = format!(
        r#"
    {HIER_DUT}

    #[test(hier_test)]
    module hier_test {{
        struct Cfg {{
            field: logic<4>,
        }}

        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);

        var din  : logic<4>;
        var u_sub: Cfg     ;

        inst dut: Top (clk, rst, din);

        initial {{
            rst.assert();
            din         = 4'b0001;
            u_sub.field = 4'h9;
            clk.next();
            $assert(u_sub.field == 4'h9, "local struct field");
        }}
    }}
    "#
    );
    let results = run_hier_test(&code);
    assert!(!results.is_empty());
    for (config, result, _) in results {
        assert_eq!(result, TestResult::Pass, "config: {config:?}");
    }
}

fn analyze_errors(code: &str) -> Vec<AnalyzerError> {
    symbol_table::clear();
    let metadata = Metadata::create_default("prj").unwrap();
    let parser = Parser::parse(code, &"").unwrap();
    let analyzer = Analyzer::new(&metadata);
    let mut context = Context::default();

    let mut errors = vec![];
    let mut ir = air::Ir::default();
    errors.append(&mut analyzer.analyze_pass1("prj", &parser.veryl));
    errors.append(&mut Analyzer::analyze_post_pass1());
    errors.append(&mut analyzer.analyze_pass2(&parser.veryl, &mut context, Some(&mut ir)));
    errors.append(&mut Analyzer::analyze_post_pass2(&ir));
    errors
}

#[test]
fn hier_ref_invisible_outside_test_module() {
    // A hierarchical reference in a normal module must keep reporting
    // invisible_identifier.
    let code = r#"
    module Sub (
        clk: input clock,
        o_q: output logic,
    ) {
        var internal: logic;
        always_ff (clk) { internal = 1; }
        assign o_q = internal;
    }

    module Top (
        clk: input clock,
        o_x: output logic,
    ) {
        var q: logic;
        inst u_sub: Sub (clk, o_q: q);
        assign o_x = u_sub.internal;
    }
    "#;
    let errors = analyze_errors(code);
    assert!(
        errors
            .iter()
            .any(|x| matches!(x, AnalyzerError::InvisibleIndentifier { .. })),
        "expected invisible_identifier, got: {errors:?}"
    );
}

#[test]
fn hier_ref_in_function_rejected() {
    // A function body is converted once and shared with RTL callers, so a
    // hierarchical reference inside it must be rejected even when the
    // function is first called from an initial block.
    let code = hier_testbench(r#"$assert(f() == 4'h2, "fn");"#).replace(
        "initial {",
        r#"function f () -> logic<4> {
            return dut.u_sub.internal_reg;
        }
        always_comb {
            y = f();
        }
        var y: logic<4>;
        initial {"#,
    );
    let errors = analyze_errors(&code);
    assert!(
        errors
            .iter()
            .any(|x| matches!(x, AnalyzerError::InvisibleIndentifier { .. })),
        "expected invisible_identifier, got: {errors:?}"
    );
}

#[test]
fn hier_ref_unknown_member_diagnosed() {
    let code = hier_testbench(r#"$assert(dut.u_sub.no_such_signal == 4'h2, "typo");"#);
    let errors = analyze_errors(&code);
    assert!(
        errors
            .iter()
            .any(|x| matches!(x, AnalyzerError::UnknownMember { .. })),
        "expected unknown_member, got: {errors:?}"
    );
}

#[test]
fn hier_ref_struct_member() {
    let code = hier_testbench(
        r#"
            $assert(dut.u_sub.st.hi == 8'ha5, "member");
            $assert(dut.u_sub.st.lo.x == 4'h3, "nested member");
            $assert(dut.u_sub.st.lo.y == 4'hc, "nested member y");
            $assert(dut.u_sub.st.hi[3:0] == 4'h5, "bit select on a member");
            $assert(dut.u_sub.st == 16'ha53c, "whole struct");
            $assert(dut.u_sub.arr[1].hi == 8'h33, "array element member");
            $assert(dut.u_sub.arr[0].lo.y == 4'h2, "array element nested member");
            $assert(dut.u_sub.un.q == 8'h7e, "union member");
        "#,
    );
    let results = run_hier_test(&code);
    assert!(!results.is_empty());
    for (config, result, _) in results {
        assert_eq!(result, TestResult::Pass, "config: {config:?}");
    }
}

#[test]
fn hier_ref_unknown_struct_member_names_the_struct() {
    // The owner must be the struct, not the instance that holds it.
    let code = hier_testbench(r#"$assert(dut.u_sub.st.nope == 8'h0, "typo");"#);
    let errors = analyze_errors(&code);
    assert!(
        errors.iter().any(|x| matches!(
            x,
            AnalyzerError::UnknownMember { name, member, .. }
                if name == "dut.u_sub.st" && member == "nope"
        )),
        "expected unknown_member on the struct, got: {errors:?}"
    );
}

#[test]
fn hier_ref_before_inst_declaration_works() {
    // Module items are order-free: initial blocks convert after the other
    // declarations, so a hierarchical reference above the instance
    // declaration resolves normally.
    let code = format!(
        r#"
    {HIER_DUT}

    #[test(hier_test)]
    module hier_test {{
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);

        var din: logic<4>;

        initial {{
            rst.assert();
            din = 4'b0001;
            clk.next();
            $assert(dut.u_sub.internal_reg == 4'h2, "early");
            $finish();
        }}

        inst dut: Top (clk, rst, din);
    }}
    "#
    );
    for (config, result, _) in run_hier_test(&code) {
        assert_eq!(result, TestResult::Pass, "config: {config:?}");
    }
}

#[test]
fn hier_ref_rtl_context_diagnosed() {
    // Hierarchical references are testbench-only; RTL inside a test module
    // must keep reporting invisible_identifier.
    let code = hier_testbench("").replace(
        "initial {",
        r#"var y: logic<4>;
        always_comb {
            y = dut.u_sub.internal_reg;
        }
        initial {"#,
    );
    let errors = analyze_errors(&code);
    assert!(
        errors
            .iter()
            .any(|x| matches!(x, AnalyzerError::InvisibleIndentifier { .. })),
        "expected invisible_identifier, got: {errors:?}"
    );
}

#[test]
fn hier_ref_instance_array_diagnosed() {
    let code = r#"
    module ASub {
        #[allow(unused_variable)]
        let tap: logic<4> = 4'h3;
    }

    module ATop {
        inst u_sub: ASub;
    }

    #[test(hier_test)]
    module hier_test {
        inst clk: $tb::clock_gen;
        inst arr: ATop [2];

        initial {
            clk.next();
            $assert(arr.u_sub.tap == 4'h3, "array");
            $finish();
        }
    }
    "#;
    let errors = analyze_errors(code);
    assert!(
        errors
            .iter()
            .any(|x| matches!(x, AnalyzerError::InvalidFactor { .. })),
        "expected invalid_factor, got: {errors:?}"
    );
}

// A generate-for block stores its children under a `label[index]` segment
// (e.g. `g_leaf[0]`); a testbench reference must fold that hop to reach the
// instance inside. Each iteration is given a distinct value so a wrong fold
// (or one that collapses every index to the same instance) is observable.
const GEN_HIER_DUT: &str = r#"
    module GLeaf (
        clk  : input clock    ,
        i_val: input logic<32>,
    ) {
        #[allow(unused_variable)]
        var mem: logic<32>;
        always_ff {
            mem = i_val;
        }
    }

    module GMid (
        clk: input clock,
    ) {
        for i in 0..2 :g_leaf {
            inst u_leaf: GLeaf (clk, i_val: 32'hcafe_0000 + i);
        }
    }

    module GDeepTop (
        clk: input clock,
    ) {
        inst u_mid: GMid (clk);
    }
"#;

fn gen_hier_testbench(dut_type: &str, body: &str) -> String {
    format!(
        r#"
    {GEN_HIER_DUT}

    #[test(hier_test)]
    module hier_test {{
        inst clk: $tb::clock_gen;

        inst dut: {dut_type} (clk);

        initial {{
            clk.next();
            {body}
            $finish();
        }}
    }}
    "#
    )
}

#[test]
fn hier_ref_generate_block_direct() {
    // Generate block directly under the DUT: `dut.g_leaf[0].u_leaf.mem`.
    let code = gen_hier_testbench(
        "GMid",
        r#"
            $assert(dut.g_leaf[0].u_leaf.mem == 32'hcafe_0000, "g0");
            $assert(dut.g_leaf[1].u_leaf.mem == 32'hcafe_0001, "g1");
        "#,
    );
    let results = run_hier_test(&code);
    assert!(!results.is_empty());
    for (config, result, _) in results {
        assert_eq!(result, TestResult::Pass, "config: {config:?}");
    }
}

#[test]
fn hier_ref_generate_block_through_inst() {
    // Generate block one plain-instance hop below the DUT:
    // `dut.u_mid.g_leaf[0].u_leaf.mem`. The hop must descend into the plain
    // instance's module before the generate label can be folded.
    let code = gen_hier_testbench(
        "GDeepTop",
        r#"
            $assert(dut.u_mid.g_leaf[0].u_leaf.mem == 32'hcafe_0000, "g0");
            $assert(dut.u_mid.g_leaf[1].u_leaf.mem == 32'hcafe_0001, "g1");
        "#,
    );
    let results = run_hier_test(&code);
    assert!(!results.is_empty());
    for (config, result, _) in results {
        assert_eq!(result, TestResult::Pass, "config: {config:?}");
    }
}

#[test]
fn hier_ref_generate_block_through_if_generate() {
    // An `if` generate block (`g`) has no index, but the hop must still
    // descend into it so the generate labels below its instance fold.
    // The genvar of a testbench generate block is a constant index.
    let code = format!(
        r#"
    {GEN_HIER_DUT}

    module GEmpty (
        clk: input clock,
    ) {{
        #[allow(unused_variable)]
        var mem: logic<32>;
        assign mem = 32'hdead_beef;
    }}

    module GIfTop (
        clk: input clock,
    ) {{
        for v in 0..2 :g_v {{
            if v == 0 :g {{
                inst u: GMid (clk);
            }} else {{
                inst u: GEmpty (clk);
            }}
        }}
    }}

    #[test(hier_test)]
    module hier_test {{
        inst clk: $tb::clock_gen;
        inst dut: GIfTop (clk);

        for p in 0..2 :g_p {{
            initial {{
                clk.next();
                $assert(dut.g_v[0].g.u.g_leaf[p].u_leaf.mem == 32'hcafe_0000 + p, "if");
            }}
        }}

        initial {{
            clk.next();
            $assert(dut.g_v[1].g.u.mem == 32'hdead_beef, "else");
            $finish();
        }}
    }}
    "#
    );
    let results = run_hier_test(&code);
    assert!(!results.is_empty());
    for (config, result, _) in results {
        assert_eq!(result, TestResult::Pass, "config: {config:?}");
    }
}

#[test]
fn hier_ref_generate_block_through_else_branch() {
    // Every branch of an `if` generate is addressed by the first branch's
    // label; the generate block below must fold whichever branch is live.
    let code = format!(
        r#"
    {GEN_HIER_DUT}

    module GEmpty (
        clk: input clock,
    ) {{
        #[allow(unused_variable)]
        var mem: logic<32>;
        assign mem = 32'hdead_beef;
    }}

    module GElseTop (
        clk: input clock,
    ) {{
        for v in 0..3 :g_v {{
            if v == 2 :g {{
                inst u: GEmpty (clk);
            }} else if v == 1 {{
                inst u: GMid (clk);
            }} else {{
                inst u: GMid (clk);
            }}
        }}
    }}

    #[test(hier_test)]
    module hier_test {{
        inst clk: $tb::clock_gen;
        inst dut: GElseTop (clk);

        initial {{
            clk.next();
            $assert(dut.g_v[0].g.u.g_leaf[1].u_leaf.mem == 32'hcafe_0001, "else");
            $assert(dut.g_v[1].g.u.g_leaf[1].u_leaf.mem == 32'hcafe_0001, "else if");
            $assert(dut.g_v[2].g.u.mem == 32'hdead_beef, "if");
            $finish();
        }}
    }}
    "#
    );
    let results = run_hier_test(&code);
    assert!(!results.is_empty());
    for (config, result, _) in results {
        assert_eq!(result, TestResult::Pass, "config: {config:?}");
    }
}

#[test]
fn hier_ref_below_else_branch_ignores_first_branch_symbols() {
    // The first branch declares a generate block and a scalar under the names
    // the live branch uses for an array and a vector; the references must
    // follow the live branch.
    let code = r#"
    module FirstBranch (
        clk: input clock,
    ) {
        for i in 0..2 :g_mem {
            #[allow(unused_variable)]
            var x: logic<8>;
            assign x = i;
        }
        #[allow(unused_variable)]
        var flag: logic;
        assign flag = 1;
    }

    module LiveBranch (
        clk: input clock,
    ) {
        #[allow(unused_variable)]
        var g_mem: logic<8> [2];
        assign g_mem[0] = 8'h10;
        assign g_mem[1] = 8'h11;
        #[allow(unused_variable)]
        var flag: logic<8>;
        assign flag = 8'h02;
    }

    module ElseTop (
        clk: input clock,
    ) {
        for v in 0..1 :g_v {
            if v == 1 :g {
                inst u: FirstBranch (clk);
            } else {
                inst u: LiveBranch (clk);
            }
        }
    }

    #[test(hier_test)]
    module hier_test {
        inst clk: $tb::clock_gen;
        inst dut: ElseTop (clk);

        initial {
            clk.next();
            $assert(dut.g_v[0].g.u.g_mem[1] == 8'h11, "array");
            $assert(dut.g_v[0].g.u.flag[1] == 1'b1, "vector");
            $finish();
        }
    }
    "#;
    let results = run_hier_test(code);
    assert!(!results.is_empty());
    for (config, result, _) in results {
        assert_eq!(result, TestResult::Pass, "config: {config:?}");
    }
}

#[test]
fn hier_ref_named_generate_block() {
    // A plain named block is a scope of its own, as in SystemVerilog: two
    // blocks may declare the same names, reached as `dut.g_a.x`/`dut.g_b.x`.
    let code = format!(
        r#"
    {GEN_HIER_DUT}

    module GNamedTop (
        clk: input clock,
    ) {{
        :g_a {{
            #[allow(unused_variable)]
            var x: logic<32>;
            assign x = 32'h0000_00aa;
            inst u_leaf: GLeaf (clk, i_val: 32'hcafe_00aa);
        }}
        :g_b {{
            #[allow(unused_variable)]
            var x: logic<32>;
            assign x = 32'h0000_00bb;
            inst u_leaf: GLeaf (clk, i_val: 32'hcafe_00bb);
        }}
    }}

    #[test(hier_test)]
    module hier_test {{
        inst clk: $tb::clock_gen;
        inst dut: GNamedTop (clk);

        initial {{
            clk.next();
            $assert(dut.g_a.x == 32'h0000_00aa, "a.x");
            $assert(dut.g_b.x == 32'h0000_00bb, "b.x");
            $assert(dut.g_a.u_leaf.mem == 32'hcafe_00aa, "a.mem");
            $assert(dut.g_b.u_leaf.mem == 32'hcafe_00bb, "b.mem");
            $finish();
        }}
    }}
    "#
    );
    let results = run_hier_test(&code);
    assert!(!results.is_empty());
    for (config, result, _) in results {
        assert_eq!(result, TestResult::Pass, "config: {config:?}");
    }
}

// A hierarchical read whose element index is a runtime value (a testbench
// loop variable) must evaluate the index at simulation time, not fold it to
// a compile-time constant. Each element carries a distinct value so a wrong
// fold (which collapses every read to element 0) is caught for k >= 1.
const DYN_IDX_DUT: &str = r#"
    module DLeaf (
        clk: input clock,
    ) {
        #[allow(unused_variable)]
        var mem: logic<32> [4];
        always_ff {
            mem[0] = 32'hcafe_0000;
            mem[1] = 32'hcafe_0001;
            mem[2] = 32'hcafe_0002;
            mem[3] = 32'hcafe_0003;
        }
    }

    module DGenMid (
        clk: input clock,
    ) {
        for g in 0..2 :g_leaf {
            inst u_leaf: DLeaf (clk);
        }
    }

    module DPlainMid (
        clk: input clock,
    ) {
        inst u_leaf: DLeaf (clk);
    }

    module DTop (
        clk: input clock,
    ) {
        inst u_gen  : DGenMid   (clk);
        inst u_plain: DPlainMid (clk);
    }
"#;

#[test]
fn hier_ref_dynamic_index_generate_and_plain() {
    // Covers both a generate-nested leaf and a plain leaf.
    let code = format!(
        r#"
    {DYN_IDX_DUT}

    #[test(hier_test)]
    module hier_test {{
        inst clk: $tb::clock_gen;
        inst dut: DTop (clk);

        initial {{
            clk.next();
            for k in 0..4 {{
                var vg: logic<32>;
                var vp: logic<32>;
                vg = dut.u_gen.g_leaf[0].u_leaf.mem[k];
                vp = dut.u_plain.u_leaf.mem[k];
                $assert(vg == 32'hcafe_0000 + k, "gen dynamic index");
                $assert(vp == 32'hcafe_0000 + k, "plain dynamic index");
            }}
            $finish();
        }}
    }}
    "#
    );
    let results = run_hier_test(&code);
    assert!(!results.is_empty());
    for (config, result, _) in results {
        assert_eq!(result, TestResult::Pass, "config: {config:?}");
    }
}

#[test]
fn hier_ref_dynamic_index_from_hierarchical_reference() {
    // The index is itself a hierarchical reference (`mem[dut...idx]`); the
    // reference nested in it must be resolved, not left as a placeholder.
    let dut = r#"
    module DLeaf (
        clk: input clock,
    ) {
        #[allow(unused_variable)]
        var mem: logic<32> [4];
        always_ff {
            mem[0] = 32'hcafe_0000;
            mem[1] = 32'hcafe_0001;
            mem[2] = 32'hcafe_0002;
            mem[3] = 32'hcafe_0003;
        }
    }

    module IdxTop (
        clk: input clock,
    ) {
        #[allow(unused_variable)]
        var sel: logic<2>;
        always_ff {
            sel = 2'd2;
        }
        inst u_leaf: DLeaf (clk);
    }
    "#;
    let code = format!(
        r#"
    {dut}

    #[test(hier_test)]
    module hier_test {{
        inst clk: $tb::clock_gen;
        inst dut: IdxTop (clk);

        initial {{
            clk.next();
            var v: logic<32>;
            v = dut.u_leaf.mem[dut.sel];
            $assert(v == 32'hcafe_0002, "index via hierarchical reference");
            $finish();
        }}
    }}
    "#
    );
    let results = run_hier_test(&code);
    assert!(!results.is_empty());
    for (config, result, _) in results {
        assert_eq!(result, TestResult::Pass, "config: {config:?}");
    }
}

#[test]
fn hier_ref_nested_test_module_resolves_locally() {
    // A test module instantiated inside another test module carries its own
    // initial statements; its hierarchical references must resolve against
    // its own instances, not same-named instances of the enclosing top.
    let code = r#"
    module KSub3 {
        #[allow(unused_variable)]
        let tap: logic<4> = 4'h3;
    }
    module KTop3 {
        inst u_sub: KSub3;
    }
    module KSub7 {
        #[allow(unused_variable)]
        let tap: logic<4> = 4'h7;
    }
    module KTop7 {
        inst u_sub: KSub7;
    }

    #[test(inner_t)]
    module inner_t {
        inst dut: KTop3;
        initial {
            $assert(dut.u_sub.tap == 4'h3, "inner");
        }
    }

    #[test(hier_test)]
    module hier_test {
        inst clk: $tb::clock_gen;
        inst dut: KTop7;
        initial {
            clk.next();
            $assert(dut.u_sub.tap == 4'h7, "outer");
        }
        inst sub: inner_t;
    }
    "#;
    let results = run_hier_test(code);
    assert!(!results.is_empty());
    for (config, result, _) in results {
        assert_eq!(result, TestResult::Pass, "config: {config:?}");
    }
}

#[test]
fn hier_ref_runtime_select_reads_the_indexed_element() {
    // Regression: a runtime select on a hierarchical read was evaluated
    // eagerly, folding the unknown index to 0. No error — just wrong data,
    // which let a `$assert` on the wrong element pass.
    let code = r#"
    module Sub (
        clk: input clock,
        rst: input reset,
    ) {
        #[allow(unused_variable)]
        var s: logic<4, 8>;
        #[allow(unused_variable)]
        var v: logic<8>;
        #[allow(unused_variable)]
        var k: logic<2>;
        always_ff {
            if_reset {
                for i in 0..4 {
                    s[i] = (i * 16 + 1) as 8;
                }
                v = 8'b10100100;
                k = 2;
            }
        }
    }

    module Top (
        clk: input clock,
        rst: input reset,
    ) {
        inst u_sub: Sub (clk, rst);
    }

    #[test(hier_dyn_select)]
    module hier_dyn_select {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);

        inst dut: Top (clk, rst);

        initial {
            rst.assert();
            clk.next();
            for i in 0..4 {
                $assert(dut.u_sub.s[i] == ((i * 16 + 1) as 8), "packed element");
                for b in 0..8 {
                    $assert(dut.u_sub.s[i][b] == (((i * 16 + 1) >> b) & 1) as 1, "element bit");
                }
            }
            for i in 0..8 {
                $assert(dut.u_sub.v[i] == ((8'b10100100 >> i) & 1) as 1, "bit select");
            }
            // An index that is itself a hierarchical read used to be rejected.
            $assert(dut.u_sub.s[dut.u_sub.k] == 8'h21, "index from the hierarchy");
            $finish();
        }
    }
    "#;
    for config in Config::all() {
        let ir = analyze_top(code, &config, "hier_dyn_select")
            .unwrap_or_else(|x| panic!("build failed for {config:?}: {x:?}"));
        let module_name = ir.name.to_string();
        assert_eq!(
            run_native_testbench(ir, None, module_name).unwrap(),
            TestResult::Pass,
            "config: {config:?}"
        );
    }
}

#[test]
fn hier_ref_struct_member_in_interface() {
    // An interface flattens into multi-segment variable paths, so the member
    // must resolve against `bus.pkt`, not `bus`.
    let code = r#"
    package pk {
        struct P { f: logic<8>, g: logic<8> }
    }
    interface If {
        var pkt:   pk::P;
        var valid: logic;
        modport mp { pkt: output, valid: output }
    }
    module Sub (
        clk: input clock,
        rst: input reset,
    ) {
        inst bus: If;
        always_ff {
            if_reset {
                bus.pkt.f = 8'h7a;
                bus.pkt.g = 8'ha7;
                bus.valid = 1;
            }
        }
    }
    module Top (
        clk: input clock,
        rst: input reset,
    ) {
        inst u_sub: Sub (clk, rst);
    }
    #[test(hier_if_test)]
    module hier_if_test {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);
        inst dut: Top (clk, rst);
        initial {
            rst.assert();
            clk.next();
            $assert(dut.u_sub.bus.valid == 1, "flattened member");
            $assert(dut.u_sub.bus.pkt == 16'h7aa7, "whole struct member");
            $assert(dut.u_sub.bus.pkt.f == 8'h7a, "struct member f");
            $assert(dut.u_sub.bus.pkt.g == 8'ha7, "struct member g");
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = analyze_top(code, &config, "hier_if_test")
            .unwrap_or_else(|x| panic!("build failed for {config:?}: {x:?}"));
        let module_name = ir.name.to_string();
        assert_eq!(
            run_native_testbench(ir, None, module_name).unwrap(),
            TestResult::Pass,
            "config: {config:?}"
        );
    }
}

// ---------------------------------------------------------------------------
// Hierarchical assignment (`dut.u_mem.mem[i] = ...`): the write-side twin of
// the references above.  A testbench preloads a memory inside the design and
// the design reads it back through its own port, so the value has to survive
// the clock edges that follow the preload.

const MEM_DUT: &str = r#"
    module Ram (
        clk : input  clock,
        we  : input  logic,
        addr: input  logic<2>,
        din : input  logic<32>,
        dout: output logic<32>,
    ) {
        var mem: logic<32> [4];
        always_ff {
            if we {
                mem[addr] = din;
            }
            dout = mem[addr];
        }
    }

    module MemTop (
        clk : input  clock,
        we  : input  logic,
        addr: input  logic<2>,
        din : input  logic<32>,
        dout: output logic<32>,
    ) {
        inst u_ram: Ram (clk, we, addr, din, dout);
    }
"#;

/// Preload with `body`, then read every element back through the design's own
/// port and compare against `expect(k)`.
fn mem_testbench(body: &str) -> String {
    format!(
        r#"
    {MEM_DUT}

    #[test(mem_test)]
    module mem_test {{
        inst clk: $tb::clock_gen;

        var we  : logic;
        var addr: logic<2>;
        var din : logic<32>;
        var dout: logic<32>;

        inst dut: MemTop (clk, we, addr, din, dout);

        initial {{
            we   = 0;
            din  = 0;
            addr = 0;
            {body}
            for k in 0..4 {{
                addr = k;
                clk.next();
                $assert(dout == 32'hbeef_0000 + k, "preloaded element read back");
            }}
            $finish();
        }}
    }}
    "#
    )
}

#[test]
fn hier_assign_const_index_survives_clock_edges() {
    let code = mem_testbench(
        r#"
            dut.u_ram.mem[0] = 32'hbeef_0000;
            dut.u_ram.mem[1] = 32'hbeef_0001;
            dut.u_ram.mem[2] = 32'hbeef_0002;
            dut.u_ram.mem[3] = 32'hbeef_0003;
        "#,
    );
    for (config, result, _) in run_hier_test_named(&code, "mem_test") {
        assert_eq!(result, TestResult::Pass, "config: {config:?}");
    }
}

#[test]
fn hier_assign_runtime_index() {
    // The shape every program-loading testbench uses: a loop whose induction
    // variable indexes the target memory.
    let code = mem_testbench(
        r#"
            for i in 0..4 {
                dut.u_ram.mem[i] = 32'hbeef_0000 + i;
            }
        "#,
    );
    for (config, result, _) in run_hier_test_named(&code, "mem_test") {
        assert_eq!(result, TestResult::Pass, "config: {config:?}");
    }
}

#[test]
fn hier_assign_runtime_index_byte_lanes() {
    // Byte-lane writes under a runtime index: the destination is a constant
    // bit-select of a dynamically indexed element.
    let code = mem_testbench(
        r#"
            for i in 0..4 {
                dut.u_ram.mem[i][7:0]   = 8'h00 + i;
                dut.u_ram.mem[i][15:8]  = 8'h00;
                dut.u_ram.mem[i][31:16] = 16'hbeef;
            }
        "#,
    );
    for (config, result, _) in run_hier_test_named(&code, "mem_test") {
        assert_eq!(result, TestResult::Pass, "config: {config:?}");
    }
}

#[test]
fn hier_assign_runtime_index_and_runtime_select() {
    // Both the element index and the bit-select vary at runtime.
    let code = mem_testbench(
        r#"
            for i in 0..4 {
                for b in 0..4 {
                    var lane: logic<8>;
                    lane = case b {
                        0      : 8'h00 + i,
                        1      : 8'h00,
                        2      : 8'hef,
                        default: 8'hbe,
                    };
                    dut.u_ram.mem[i][b * 8 +: 8] = lane;
                }
            }
        "#,
    );
    for (config, result, _) in run_hier_test_named(&code, "mem_test") {
        assert_eq!(result, TestResult::Pass, "config: {config:?}");
    }
}

#[test]
fn hier_assign_rhs_reads_through_the_hierarchy() {
    // The RHS of a hierarchical write is itself behind the walk that would
    // have descended into it, so its own hierarchical reads must resolve.
    let code = format!(
        r#"
    {MEM_DUT}

    module Src (
        clk: input clock,
    ) {{
        #[allow(unused_variable)]
        var word: logic<32>;
        always_ff {{
            word = 32'hbeef_0002;
        }}
    }}

    #[test(mem_test)]
    module mem_test {{
        inst clk: $tb::clock_gen;

        var we  : logic;
        var addr: logic<2>;
        var din : logic<32>;
        var dout: logic<32>;

        inst dut: MemTop (clk, we, addr, din, dout);
        inst src: Src    (clk);

        initial {{
            we   = 0;
            din  = 0;
            addr = 0;
            clk.next();
            dut.u_ram.mem[0] = src.word;
            addr = 0;
            clk.next();
            $assert(dout == 32'hbeef_0002, "rhs read through the hierarchy");
            $finish();
        }}
    }}
    "#
    );
    for (config, result, _) in run_hier_test_named(&code, "mem_test") {
        assert_eq!(result, TestResult::Pass, "config: {config:?}");
    }
}

#[test]
fn hier_assign_of_an_array_literal_is_reported() {
    // A hierarchical destination resolves to no local variable, so the
    // statement's destination list is empty. The array-literal branch indexed
    // into it without the guard its neighbours carry, so preloading a child
    // memory in one statement panicked instead of reporting.
    let code = format!(
        r#"
    {MEM_DUT}

    #[test(mem_test)]
    module mem_test {{
        inst clk: $tb::clock_gen;

        var we  : logic;
        var addr: logic<2>;
        var din : logic<32>;
        var dout: logic<32>;

        inst dut: MemTop (clk, we, addr, din, dout);

        initial {{
            we   = 0;
            din  = 0;
            addr = 0;
            dut.u_ram.mem = '{{32'd1, 32'd2, 32'd3, 32'd4}};
            $finish();
        }}
    }}
    "#
    );
    for config in Config::all() {
        let result = analyze_top(&code, &config, "mem_test");
        assert!(
            result.is_err(),
            "{config:?}: an array-literal hierarchical write must be reported"
        );
    }
}

const RMW_MEM_DUT: &str = r#"
    module RmwRam (
        clk : input  clock    ,
        we  : input  logic    ,
        addr: input  logic<2> ,
        dout: output logic<32>,
    ) {
        var mem: logic<32> [4];
        always_ff {
            if we {
                mem[addr] = mem[addr] + 1;
                mem[addr] = mem[addr] + 1;
            }
            dout = mem[addr];
        }
    }

    module RmwMemTop (
        clk : input  clock    ,
        we  : input  logic    ,
        addr: input  logic<2> ,
        dout: output logic<32>,
    ) {
        inst u_ram: RmwRam (clk, we, addr, dout);
    }
"#;

#[test]
fn hier_assign_reaches_both_slots_of_a_dual_slot_ff() {
    // An element written twice in one event keeps its array unpacked, so every
    // element carries a `next` slot alongside its current one. A hierarchical
    // write has to reach both: the edge commit copies `next` over `current`, so
    // a preload that filled only `current` is erased by the first edge and the
    // design counts up from zero instead of from the preloaded value.
    //
    // This is the only shape that exercises the two-statement expansion; a
    // packed FF takes the single-statement path the other tests here cover.
    let code = format!(
        r#"
    {RMW_MEM_DUT}

    #[test(rmw_test)]
    module rmw_test {{
        inst clk: $tb::clock_gen;

        var we  : logic;
        var addr: logic<2>;
        var dout: logic<32>;

        inst dut: RmwMemTop (clk, we, addr, dout);

        initial {{
            we   = 0;
            addr = 0;
            dut.u_ram.mem[0] = 32'd10;
            dut.u_ram.mem[1] = 32'd20;

            // `dout` is written in the same always_ff, so it shows the value as
            // of before each edge. The two writes are non-blocking and both
            // read the pre-edge value, so one edge adds one.
            we = 1;
            clk.next();
            $assert(dout == 32'd10, "element 0 kept its preloaded value");
            clk.next();
            $assert(dout == 32'd11, "and the design counted up from it");
            clk.next();
            $assert(dout == 32'd12, "and again");

            addr = 1;
            clk.next();
            clk.next();
            $assert(dout == 32'd21, "element 1 counted up from its own preload");
            $finish();
        }}
    }}
    "#
    );
    for (config, result, _) in run_hier_test_named(&code, "rmw_test") {
        assert_eq!(result, TestResult::Pass, "config: {config:?}");
    }
}

#[test]
fn hier_ref_array_slice_in_testbench_assignment() {
    let code = format!(
        r#"
    {DYN_IDX_DUT}
    #[test(hier_test)]
    module hier_test {{
        inst clk: $tb::clock_gen;
        inst dut: DTop(clk);
        initial {{
            clk.next();
            var selected: logic<32>[2];
            for k in 0..3 {{
                selected = dut.u_plain.u_leaf.mem[k+:2];
                $assert(selected[0] == 32'hcafe_0000 + k, "first element");
                $assert(selected[1] == 32'hcafe_0001 + k, "second element");
            }}
            $finish();
        }}
    }}
    "#
    );
    let results = run_hier_test(&code);
    assert!(!results.is_empty());
    for (config, result, _) in results {
        assert_eq!(result, TestResult::Pass, "{config:?}");
    }
}

/// A testbench `for` is a runtime loop, so a select built from its variable
/// reaches the hierarchical build sites as a RUNTIME select; the constant arm
/// is pinned by `storage_bounded_read_clips_to_the_variable` instead.
#[test]
fn hier_ref_runtime_select_past_the_variable() {
    // `extra` holds what only 2-state can check: `==` against an x operand
    // is x, so a 4-state run could not assert on those bits.
    let code = |extra: &str| {
        format!(
            r#"
    module Sub (
        clk: input clock,
        rst: input reset,
        din: input logic<4>,
    ) {{
        #[allow(unused_variable)]
        var wide: logic<80>;
        #[allow(unused_variable)]
        var arr : logic<32> [4];
        #[allow(unused_variable)]
        var sel : logic<2>;
        always_ff {{
            if_reset {{
                wide = 0;
                arr  = '{{0, 0, 0, 0}};
                sel  = 0;
            }} else {{
                sel  = din[1:0];
                wide = {{8'hab, 72'h0}} | {{76'h0, din}};
                arr  = '{{32'h1122_3344, 32'h5566_7788, 32'h99aa_bbcc, 32'hddee_ff00}};
            }}
        }}
    }}

    module Top (
        clk: input clock,
        rst: input reset,
        din: input logic<4>,
    ) {{
        inst u_sub: Sub (clk, rst, din);
    }}

    #[test(hier_select)]
    module hier_select {{
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);

        var din : logic<4>;
        var idx : logic<2>;
        #[allow(unused_variable)]
        var past: logic<3>;
        var g   : logic<24> [8];
        var e   : logic<24> [4];

        inst dut: Top (clk, rst, din);

        initial {{
            rst.assert();
            din = 4'b0001;
            clk.next();
            // Read out of the DUT so the index is not comptime: that is what
            // puts the select on the runtime-index build site.
            idx = dut.u_sub.sel;
            past = 0;
            for i in 0..8 {{
                g[i] = dut.u_sub.wide[24 * i+:24];
            }}
            for i in 0..4 {{
                e[i] = dut.u_sub.arr[idx][24 * i+:24];
            }}
            $assert(g[2] == 24'h0, "in range");
            // Masking the lost bits away keeps the comparison defined in
            // 4-state, where they read x.
            $assert((g[3] & 24'h0000ff) == 24'h0000ab, "overhang keeps the low bits");
            $assert((e[1] & 24'h0000ff) == 24'h000055, "element overhang keeps them too");
            {extra}
            $finish();
        }}
    }}
    "#
        )
    };

    // Compared straight out of the read: a stored copy would already have
    // dropped the x that tells a clipped read from an unbounded one.
    // A runtime index: a loop index past the variable is rejected by the
    // analyzer as out of range for every value.
    let exact = r#"for i in 4..8 {
                past = i;
                $assert(dut.u_sub.wide[24 * past+:24] == 24'h0, "wholly past");
            }
            for i in 2..4 {
                past = i;
                $assert(dut.u_sub.arr[idx][24 * past+:24] == 24'h0, "element wholly past");
            }"#;

    let mut ran = (0, 0);
    for (source, only_2state) in [(code(""), false), (code(exact), true)] {
        for config in Config::all() {
            if only_2state && config.use_4state {
                continue;
            }
            let ir = analyze_top(&source, &config, "hier_select")
                .unwrap_or_else(|x| panic!("build failed for {config:?}: {x:?}"));
            let mut sim = Simulator::new(ir, None);
            let event_map = build_event_map(&sim.ir);
            let clock_periods = build_clock_periods(&sim.ir.event_statements);
            let stmts = sim.ir.event_statements.get(&Event::Initial).unwrap();
            let tb_stmts = convert_initial_to_testbench(stmts, &event_map, &clock_periods, 3);
            assert_eq!(
                run_testbench(&mut sim, &tb_stmts),
                TestResult::Pass,
                "config: {config:?}"
            );
            if config.use_4state {
                ran.1 += 1;
            } else {
                ran.0 += 1;
            }
        }
    }
    assert!(ran.0 > 0 && ran.1 > 0, "both states must be covered");
}

#[test]
fn hier_ref_call_argument_under_short_circuit() {
    let code = hier_testbench(
        r#"$assert(!(din == 4'h0 && g(dut.u_sub.internal_reg)), "and");
           $assert(din == 4'h1 || g(dut.u_sub.internal_reg), "or");
           $assert((if din == 4'h0 ? g(dut.u_sub.internal_reg) : 1'b1), "tern");"#,
    )
    .replace(
        "initial {",
        r#"function g (a: input logic<4>) -> logic {
            return a == 4'h2;
        }
        initial {"#,
    );
    for (config, result, _) in run_hier_test(&code) {
        assert_eq!(result, TestResult::Pass, "config: {config:?}");
    }
}
