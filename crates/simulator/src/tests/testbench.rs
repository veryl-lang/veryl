use super::*;
use crate::output_buffer;

#[test]
fn testbench_counter_clock_next() {
    let code = r#"
    module Top (
        clk: input clock,
        rst: input reset,
        cnt: output logic<32>,
    ) {
        always_ff {
            if_reset { cnt = 0; }
            else { cnt += 1; }
        }
    }
    "#;

    for config in Config::all() {
        let ir = analyze(code, &config);
        let mut sim = Simulator::new(ir, None);

        let clk = sim.get_clock("clk").unwrap();
        let rst = sim.get_reset("rst").unwrap();

        let stmts = vec![
            TestbenchStatement::ResetAssert {
                reset: rst.clone(),
                clock: clk.clone(),
                duration: 3,
                high_time: 1,
                low_time: 1,
            },
            TestbenchStatement::For {
                count: 10,
                body: vec![TestbenchStatement::ClockNext {
                    clock: clk.clone(),
                    count: None,
                    high_time: 1,
                    low_time: 1,
                }],
                loop_var: None,
            },
            TestbenchStatement::Finish,
        ];

        let result = run_testbench(&mut sim, &stmts);
        assert_eq!(result, TestResult::Pass);
        assert_eq!(sim.get("cnt").unwrap(), Value::new(10, 32, false));
    }
}

#[test]
fn testbench_reset_clears_counter() {
    let code = r#"
    module Top (
        clk: input clock,
        rst: input reset,
        cnt: output logic<32>,
    ) {
        always_ff {
            if_reset { cnt = 0; }
            else { cnt += 1; }
        }
    }
    "#;

    for config in Config::all() {
        let ir = analyze(code, &config);
        let mut sim = Simulator::new(ir, None);

        let clk = sim.get_clock("clk").unwrap();
        let rst = sim.get_reset("rst").unwrap();

        let stmts = vec![
            TestbenchStatement::ResetAssert {
                reset: rst.clone(),
                clock: clk.clone(),
                duration: 5,
                high_time: 1,
                low_time: 1,
            },
            TestbenchStatement::Finish,
        ];

        let result = run_testbench(&mut sim, &stmts);
        assert_eq!(result, TestResult::Pass);
        assert_eq!(sim.get("cnt").unwrap(), Value::new(0, 32, false));
    }
}

#[test]
fn testbench_for_loop() {
    let code = r#"
    module Top (
        clk: input clock,
        rst: input reset,
        cnt: output logic<32>,
    ) {
        always_ff {
            if_reset { cnt = 0; }
            else { cnt += 1; }
        }
    }
    "#;

    for config in Config::all() {
        let ir = analyze(code, &config);
        let mut sim = Simulator::new(ir, None);

        let clk = sim.get_clock("clk").unwrap();
        let rst = sim.get_reset("rst").unwrap();

        let stmts = vec![
            TestbenchStatement::ResetAssert {
                reset: rst.clone(),
                clock: clk.clone(),
                duration: 1,
                high_time: 1,
                low_time: 1,
            },
            // Step 5 times using For loop (each iteration steps 1 clock)
            TestbenchStatement::For {
                count: 5,
                body: vec![TestbenchStatement::ClockNext {
                    clock: clk.clone(),
                    count: None,
                    high_time: 1,
                    low_time: 1,
                }],
                loop_var: None,
            },
            TestbenchStatement::Finish,
        ];

        let result = run_testbench(&mut sim, &stmts);
        assert_eq!(result, TestResult::Pass);
        assert_eq!(sim.get("cnt").unwrap(), Value::new(5, 32, false));
    }
}

#[test]
fn testbench_finish_stops_execution() {
    let code = r#"
    module Top (
        clk: input clock,
        rst: input reset,
        cnt: output logic<32>,
    ) {
        always_ff {
            if_reset { cnt = 0; }
            else { cnt += 1; }
        }
    }
    "#;

    for config in Config::all() {
        let ir = analyze(code, &config);
        let mut sim = Simulator::new(ir, None);

        let clk = sim.get_clock("clk").unwrap();
        let rst = sim.get_reset("rst").unwrap();

        let stmts = vec![
            TestbenchStatement::ResetAssert {
                reset: rst.clone(),
                clock: clk.clone(),
                duration: 1,
                high_time: 1,
                low_time: 1,
            },
            TestbenchStatement::For {
                count: 5,
                body: vec![TestbenchStatement::ClockNext {
                    clock: clk.clone(),
                    count: None,
                    high_time: 1,
                    low_time: 1,
                }],
                loop_var: None,
            },
            TestbenchStatement::Finish,
            // This should not execute
            TestbenchStatement::For {
                count: 100,
                body: vec![TestbenchStatement::ClockNext {
                    clock: clk.clone(),
                    count: None,
                    high_time: 1,
                    low_time: 1,
                }],
                loop_var: None,
            },
        ];

        let result = run_testbench(&mut sim, &stmts);
        assert_eq!(result, TestResult::Pass);
        // Counter should be 5, not 105
        assert_eq!(sim.get("cnt").unwrap(), Value::new(5, 32, false));
    }
}

#[test]
fn tb_clock_reset_analyze() {
    // Verify that $tb::clock_gen/$tb::reset_gen and method calls pass analyzer in test module
    symbol_table::clear();
    let code = r#"
    #[test(test_counter)]
    module test_counter {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);

        initial {
            rst.assert();
            clk.next(10);
            clk.next();
            $finish();
        }
    }
    "#;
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

    let errors: Vec<_> = errors
        .drain(0..)
        .filter(|x| !matches!(x, AnalyzerError::InvalidLogicalOperand { .. }))
        .collect();
    assert!(errors.is_empty(), "Expected no analyzer errors");
}

#[test]
fn tb_integration_counter() {
    let code = r#"
    module Counter (
        clk: input clock,
        rst: input reset,
        cnt: output logic<32>,
    ) {
        always_ff {
            if_reset { cnt = 0; }
            else { cnt += 1; }
        }
    }

    #[test(test_counter)]
    module test_counter {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);

        var cnt: logic<32>;

        inst dut: Counter (
            clk: clk,
            rst: rst,
            cnt: cnt,
        );

        initial {
            rst.assert();
            clk.next(10);
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = analyze_top(code, &config, "test_counter");
        let ir = match ir {
            Ok(ir) => ir,
            Err(_) => continue,
        };

        let mut sim = Simulator::new(ir, None);

        let event_map = build_event_map(&sim.ir);
        let clock_periods = build_clock_periods(&sim.ir.event_statements);

        // Get initial block statements and convert to testbench
        let initial_stmts = sim.ir.event_statements.get(&Event::Initial);
        if let Some(stmts) = initial_stmts {
            let tb_stmts = convert_initial_to_testbench(stmts, &event_map, &clock_periods, 3);
            let result = run_testbench(&mut sim, &tb_stmts);
            assert_eq!(result, TestResult::Pass);
            let cnt = sim
                .get_var("dut.cnt")
                .or_else(|| sim.get_var("cnt"))
                .expect("cnt variable not found");
            assert_eq!(cnt, Value::new(10, 32, false));
        } else {
            panic!("No initial block found");
        }
    }
}

// Regression: `clk.next(0)` ran one cycle instead of zero (the count was
// clamped with `.max(1)`); SV `repeat(0)` advances zero cycles.
#[test]
fn tb_clock_next_zero_count() {
    let code = r#"
    module Counter (
        clk: input clock,
        rst: input reset,
        cnt: output logic<32>,
    ) {
        always_ff {
            if_reset { cnt = 0; }
            else { cnt += 1; }
        }
    }

    #[test(test_counter)]
    module test_counter {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);

        var cnt: logic<32>;

        inst dut: Counter (
            clk: clk,
            rst: rst,
            cnt: cnt,
        );

        initial {
            rst.assert();
            clk.next(5);
            clk.next(0); // must add 0 cycles, not 1
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = analyze_top(code, &config, "test_counter");
        let ir = match ir {
            Ok(ir) => ir,
            Err(_) => continue,
        };

        let mut sim = Simulator::new(ir, None);

        let event_map = build_event_map(&sim.ir);
        let clock_periods = build_clock_periods(&sim.ir.event_statements);

        let initial_stmts = sim.ir.event_statements.get(&Event::Initial);
        if let Some(stmts) = initial_stmts {
            let tb_stmts = convert_initial_to_testbench(stmts, &event_map, &clock_periods, 3);
            let result = run_testbench(&mut sim, &tb_stmts);
            assert_eq!(result, TestResult::Pass);
            let cnt = sim
                .get_var("dut.cnt")
                .or_else(|| sim.get_var("cnt"))
                .expect("cnt variable not found");
            assert_eq!(
                cnt,
                Value::new(5, 32, false),
                "clk.next(0) must not advance the clock (jit={}, 4state={})",
                config.use_jit,
                config.use_4state,
            );
        } else {
            panic!("No initial block found");
        }
    }
}

// Regression: a binary-arithmetic argument to `clk.next(...)` (e.g. `DW / 2`,
// `4 + 4`) advanced zero cycles.  Testbench component-method arguments were not
// width-inferred like $display's, so the count's comptime stayed type-Unknown /
// width-0 and the simulator folded the binary to 0.  A literal, identifier, or
// const worked because their leaf node already carried a width.
#[test]
fn tb_clock_next_binary_count() {
    let code = r#"
    module Counter (
        clk: input clock,
        rst: input reset,
        cnt: output logic<32>,
    ) {
        always_ff {
            if_reset { cnt = 0; }
            else { cnt += 1; }
        }
    }

    #[test(test_counter)]
    module test_counter {
        const DW: u32 = 16;

        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);

        var cnt: logic<32>;

        inst dut: Counter (
            clk: clk,
            rst: rst,
            cnt: cnt,
        );

        initial {
            rst.assert();
            clk.next(DW / 2); // binary expr = 8; must advance 8, not 0
            clk.next(4 + 4);  // literal binary = 8; must advance 8, not 0
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = analyze_top(code, &config, "test_counter");
        let ir = match ir {
            Ok(ir) => ir,
            Err(_) => continue,
        };

        let mut sim = Simulator::new(ir, None);

        let event_map = build_event_map(&sim.ir);
        let clock_periods = build_clock_periods(&sim.ir.event_statements);

        let initial_stmts = sim.ir.event_statements.get(&Event::Initial);
        if let Some(stmts) = initial_stmts {
            let tb_stmts = convert_initial_to_testbench(stmts, &event_map, &clock_periods, 3);
            let result = run_testbench(&mut sim, &tb_stmts);
            assert_eq!(result, TestResult::Pass);
            let cnt = sim
                .get_var("dut.cnt")
                .or_else(|| sim.get_var("cnt"))
                .expect("cnt variable not found");
            assert_eq!(
                cnt,
                Value::new(16, 32, false),
                "clk.next(DW/2) then clk.next(4+4) must advance 8+8 cycles (jit={}, 4state={})",
                config.use_jit,
                config.use_4state,
            );
        } else {
            panic!("No initial block found");
        }
    }
}

// Regression companion of `tb_clock_next_binary_count`: the same width-0 fold
// affected `reset_gen.assert(...)`'s duration, where the count then clamped to 1
// (`.max(1)`) instead of its real value.  Observe the reset length through the
// simulation clock (period 2 -> 2 time units per reset cycle).
#[test]
fn tb_reset_assert_binary_duration() {
    let code = r#"
    module Counter (
        clk: input clock,
        rst: input reset,
        cnt: output logic<32>,
    ) {
        always_ff {
            if_reset { cnt = 0; }
            else { cnt += 1; }
        }
    }

    #[test(test_counter)]
    module test_counter {
        const DW: u32 = 16;

        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);

        var cnt: logic<32>;

        inst dut: Counter (
            clk: clk,
            rst: rst,
            cnt: cnt,
        );

        initial {
            rst.assert(DW / 2); // binary duration = 8 reset cycles, not 1
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = analyze_top(code, &config, "test_counter");
        let ir = match ir {
            Ok(ir) => ir,
            Err(_) => continue,
        };

        let mut sim = Simulator::new(ir, None);

        let event_map = build_event_map(&sim.ir);
        let clock_periods = build_clock_periods(&sim.ir.event_statements);

        let initial_stmts = sim.ir.event_statements.get(&Event::Initial);
        if let Some(stmts) = initial_stmts {
            let tb_stmts = convert_initial_to_testbench(stmts, &event_map, &clock_periods, 3);
            let result = run_testbench(&mut sim, &tb_stmts);
            assert_eq!(result, TestResult::Pass);
            // 8 reset cycles * (high 1 + low 1) = 16 time units.
            assert_eq!(
                sim.time, 16,
                "rst.assert(DW/2) must hold reset 8 cycles (jit={}, 4state={})",
                config.use_jit, config.use_4state,
            );
        } else {
            panic!("No initial block found");
        }
    }
}

/// Reproduce veryl-test read-only cache issue via testbench path
#[test]
fn tb_readonly_cache_fill() {
    // Dummy modules before the actual test to pollute symbol_table
    // (simulates std library files being processed first)
    let prefix = r#"
    module DummyA (clk: input clock, rst: input reset, a: input logic<32>, b: output logic<32>) {
        var x: logic<32>;
        always_ff { if_reset { x = 0; } else { x = a; } }
        assign b = x;
    }
    module DummyB (clk: input clock, rst: input reset, c: input logic<16>, d: output logic<16>) {
        var y: logic<16>;
        always_ff { if_reset { y = 0; } else { y = c + 16'd1; } }
        assign d = y;
    }
    "#;
    let code_main = r#"
    module Harness (
        clk: input clock, rst: input reset,
        o_r1: output logic<64>, o_r2: output logic<64>, o_stall: output logic,
    ) {
        var addr: logic<64>; var ren: logic; var rdata: logic<64>;
        var stall: logic; var mem_addr: logic<64>; var mem_ren: logic;
        var mem_rdata: logic<64>;
        inst dut: Cache (clk: clk, rst: rst, i_addr: addr, i_ren: ren,
            o_rdata: rdata, o_stall: stall,
            o_mem_addr: mem_addr, o_mem_ren: mem_ren, i_mem_rdata: mem_rdata);
        var mem: logic<64> [256];
        assign mem_rdata = mem[mem_addr[10:3]];
        var tc: logic<8>; var r1_val: logic<64>; var r2_val: logic<64>;
        always_ff (clk, rst) {
            if_reset { tc = 0; ren = 0; addr = 0; r1_val = 0; r2_val = 0;
                for i in 0..256 {
                    if i == 0 { mem[i] = 64'h0000_0000_0000_AAAA; }
                    else if i == 1 { mem[i] = 64'h0000_0000_0000_BBBB; }
                    else { mem[i] = 0; }
                }
            } else {
                ren = 0;
                if stall { ren = 1; }
                if !stall { tc = tc + 8'd1; }
                case tc {
                    8'd1: { addr = 64'h0; ren = 1; }
                    8'd3: { addr = 64'h0; ren = 1; }
                    8'd4: { r1_val = rdata; }
                    8'd6: { addr = 64'h8; ren = 1; }
                    8'd7: { r2_val = rdata; }
                    default: {}
                }
            }
        }
        assign o_r1 = r1_val;
        assign o_r2 = r2_val;
        assign o_stall = stall;
    }
    #[test(test_cache)]
    module test_cache {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);
        var r1: logic<64>; var r2: logic<64>;
        var stall: logic;
        inst h: Harness (clk: clk, rst: rst, o_r1: r1, o_r2: r2, o_stall: stall);
        initial {
            rst.assert();
            clk.next(20);
            $assert(r2 == 64'h0000_0000_0000_BBBB, "r2 wrong");
            $finish();
        }
    }
    "#;

    // Test with multi-file processing: Cache in one file, test in another
    // (a Cache module in one file + its testbench in another)
    let cache_file = r#"
    pub module Cache (
        clk: input clock, rst: input reset,
        i_addr: input logic<64>, i_ren: input logic,
        o_rdata: output logic<64>, o_stall: output logic,
        o_mem_addr: output logic<64>, o_mem_ren: output logic,
        i_mem_rdata: input logic<64>,
    ) {
        let tag: logic<54> = i_addr[63:10];
        let index: logic<4> = i_addr[9:6];
        let offset: logic<3> = i_addr[5:3];
        let data_idx: logic<7> = {index, offset};
        var valid: logic<16>;
        var tags: logic<54> [16];
        var data: logic<64> [128];
        let cache_hit: logic = valid[index] && tags[index] == tag;
        var state: logic<2>;
        var fill_count: logic<3>;
        var fill_index: logic<4>;
        var fill_tag: logic<54>;
        let fill_data_idx: logic<7> = {fill_index, fill_count};
        let miss: logic = i_ren && !cache_hit && state == 2'd0;
        let filling: logic = state == 2'd1;
        always_ff (clk, rst) {
            if_reset {
                state = 0; fill_count = 0; fill_index = 0; fill_tag = 0; valid = 0;
                for i in 0..16 { tags[i] = 0; }
                for i in 0..128 { data[i] = 0; }
            } else {
                case state {
                    2'd0: { if miss { fill_index = index; fill_tag = tag; fill_count = 0; state = 2'd1; } }
                    2'd1: {
                        data[fill_data_idx] = i_mem_rdata;
                        if fill_count == 3'd7 { tags[fill_index] = fill_tag; valid[fill_index] = 1; state = 2'd2; }
                        else { fill_count = fill_count + 3'd1; }
                    }
                    2'd2: { state = 0; }
                    default: { state = 0; }
                }
            }
        }
        assign o_rdata = if cache_hit ? data[data_idx] : i_mem_rdata;
        assign o_stall = filling || miss;
        assign o_mem_addr = if filling ? {fill_tag, fill_index, fill_count, 3'b000}
                          : if i_ren && !cache_hit ? {tag, index, 3'd0, 3'b000}
                          : '0;
        assign o_mem_ren = if filling ? 1'b1 : if i_ren && !cache_hit ? 1'b1 : 1'b0;
    }
    "#;
    let _ = prefix; // suppress unused warning
    for config in Config::all() {
        dbg!(&config);
        // Generate many dummy modules to shift symbol IDs (simulate std library)
        let mut std_code = String::new();
        for j in 0..50 {
            std_code.push_str(&format!(
                "pub module dummy_{j} (clk: input clock, rst: input reset, a: input logic<32>, b: output logic<32>) {{
                    var x: logic<32>;
                    always_ff (clk, rst) {{ if_reset {{ x = 0; }} else {{ x = a + 32'd{j}; }} }}
                    assign b = x;
                }}\n"));
        }
        let ir = analyze_multi_file_prj(
            &[&std_code, cache_file, code_main],
            &config,
            "test_cache",
            &["std", "prj", "prj"],
        );
        let ir = match ir {
            Ok(ir) => ir,
            Err(e) => {
                eprintln!("skip: {:?}", e);
                continue;
            }
        };

        let mut sim = Simulator::new(ir, None);
        let event_map = build_event_map(&sim.ir);
        let clock_periods = build_clock_periods(&sim.ir.event_statements);
        let initial_stmts = sim.ir.event_statements.get(&Event::Initial).unwrap();
        let tb_stmts = convert_initial_to_testbench(initial_stmts, &event_map, &clock_periods, 3);
        let result = run_testbench(&mut sim, &tb_stmts);
        assert_eq!(
            result,
            TestResult::Pass,
            "JIT={} 4state={}: testbench failed",
            config.use_jit,
            config.use_4state
        );
    }
}

#[test]
fn tb_function_inline() {
    let code = r#"
    module Counter (
        clk: input clock,
        rst: input reset,
        cnt: output logic<32>,
    ) {
        always_ff {
            if_reset { cnt = 0; }
            else { cnt += 1; }
        }
    }

    #[test(test_inline)]
    module test_inline {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);

        var cnt: logic<32>;

        inst dut: Counter (
            clk: clk,
            rst: rst,
            cnt: cnt,
        );

        function step_n(n: input logic<32>) {
            clk.next(n);
        }

        initial {
            rst.assert();
            step_n(5);
            step_n(5);
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = analyze_top(code, &config, "test_inline");
        let ir = match ir {
            Ok(ir) => ir,
            Err(_) => continue,
        };

        let mut sim = Simulator::new(ir, None);

        let event_map = build_event_map(&sim.ir);
        let clock_periods = build_clock_periods(&sim.ir.event_statements);

        let initial_stmts = sim.ir.event_statements.get(&Event::Initial);
        if let Some(stmts) = initial_stmts {
            let tb_stmts = convert_initial_to_testbench(stmts, &event_map, &clock_periods, 3);
            let result = run_testbench(&mut sim, &tb_stmts);
            assert_eq!(result, TestResult::Pass);
            let cnt = sim
                .get_var("dut.cnt")
                .or_else(|| sim.get_var("cnt"))
                .expect("cnt variable not found");
            // reset(3) + step_n(5) + step_n(5) = 10
            assert_eq!(cnt, Value::new(10, 32, false));
        } else {
            panic!("No initial block found");
        }
    }
}

#[test]
fn tb_initial_assign_comb() {
    // Test that comb variable assignment in initial block propagates
    // through a purely combinational (assign) DUT.
    let code = r#"
    module Doubler (
        clk: input clock,
        rst: input reset,
        val: input logic<8>,
        doubled: output logic<8>,
    ) {
        assign doubled = val + val;
    }

    #[test(test_comb_assign)]
    module test_comb_assign {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);

        var input_val: logic<8>;
        var output_doubled: logic<8>;

        inst dut: Doubler (
            clk: clk,
            rst: rst,
            val: input_val,
            doubled: output_doubled,
        );

        initial {
            rst.assert();
            input_val = 21;
            clk.next(1);
            $assert(output_doubled == 42, "comb assign failed");
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = analyze_top(code, &config, "test_comb_assign");
        let ir = match ir {
            Ok(ir) => ir,
            Err(_) => continue,
        };
        let module_name = ir.name.to_string();
        let result = run_native_testbench(ir, None, module_name);
        assert_eq!(
            result.unwrap(),
            TestResult::Pass,
            "tb_initial_assign_comb failed (jit={}, 4state={})",
            config.use_jit,
            config.use_4state,
        );
    }
}

#[test]
fn tb_initial_assign_ff() {
    // Test FF variable assignment in initial + clock step
    let code = r#"
    module Accumulator (
        clk: input clock,
        rst: input reset,
        val: input logic<8>,
        sum: output logic<8>,
    ) {
        always_ff {
            if_reset { sum = 0; }
            else { sum = sum + val; }
        }
    }

    #[test(test_ff_assign)]
    module test_ff_assign {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);

        var input_val: logic<8>;
        var output_sum: logic<8>;

        inst dut: Accumulator (
            clk: clk,
            rst: rst,
            val: input_val,
            sum: output_sum,
        );

        initial {
            rst.assert();
            input_val = 10;
            clk.next(3);
            $assert(output_sum == 30, "ff assign failed");
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = analyze_top(code, &config, "test_ff_assign");
        let ir = match ir {
            Ok(ir) => ir,
            Err(_) => continue,
        };
        let module_name = ir.name.to_string();
        let result = run_native_testbench(ir, None, module_name);
        assert_eq!(
            result.unwrap(),
            TestResult::Pass,
            "tb_initial_assign_ff failed (jit={}, 4state={})",
            config.use_jit,
            config.use_4state,
        );
    }
}

#[test]
fn tb_initial_assign_multiple() {
    // Test multiple variable assignments in initial block.
    // Purely combinational DUT verifies both inputs propagate correctly.
    let code = r#"
    module Adder (
        clk: input clock,
        rst: input reset,
        a: input logic<8>,
        b: input logic<8>,
        sum: output logic<8>,
    ) {
        assign sum = a + b;
    }

    #[test(test_multi_assign)]
    module test_multi_assign {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);

        var in_a: logic<8>;
        var in_b: logic<8>;
        var out_sum: logic<8>;

        inst dut: Adder (
            clk: clk,
            rst: rst,
            a: in_a,
            b: in_b,
            sum: out_sum,
        );

        initial {
            rst.assert();
            in_a = 20;
            in_b = 22;
            clk.next(1);
            $assert(out_sum == 42, "multi assign failed");
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = analyze_top(code, &config, "test_multi_assign");
        let ir = match ir {
            Ok(ir) => ir,
            Err(_) => continue,
        };
        let module_name = ir.name.to_string();
        let result = run_native_testbench(ir, None, module_name);
        assert_eq!(
            result.unwrap(),
            TestResult::Pass,
            "tb_initial_assign_multiple failed (jit={}, 4state={})",
            config.use_jit,
            config.use_4state,
        );
    }
}

#[test]
fn testbench_vcd_clock_reset_waveform() {
    let code = r#"
    module Top (
        clk: input clock,
        rst: input reset,
        cnt: output logic<32>,
    ) {
        always_ff {
            if_reset { cnt = 0; }
            else { cnt += 1; }
        }
    }
    "#;

    for config in Config::all() {
        let ir = analyze(code, &config);

        use crate::wave_dumper::{SharedVec, WaveDumper};
        let dump_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let dumper = WaveDumper::new_vcd(Box::new(SharedVec(dump_buf.clone())));
        let mut sim = Simulator::new(ir, Some(dumper));

        let clk = sim.get_clock("clk").unwrap();
        let rst = sim.get_reset("rst").unwrap();

        // Reset for 2 cycles, then clock 3 cycles
        let stmts = vec![
            TestbenchStatement::ResetAssert {
                reset: rst.clone(),
                clock: clk.clone(),
                duration: 2,
                high_time: 1,
                low_time: 1,
            },
            TestbenchStatement::For {
                count: 3,
                body: vec![TestbenchStatement::ClockNext {
                    clock: clk.clone(),
                    count: None,
                    high_time: 1,
                    low_time: 1,
                }],
                loop_var: None,
            },
        ];

        let result = run_testbench(&mut sim, &stmts);
        assert_eq!(result, TestResult::Pass);
        assert_eq!(sim.get("cnt").unwrap(), Value::new(3, 32, false));

        // Parse VCD with the vcd crate
        drop(sim);
        let dump = std::sync::Arc::try_unwrap(dump_buf)
            .unwrap()
            .into_inner()
            .unwrap();
        let mut parser = vcd::Parser::new(dump.as_slice());
        let header = parser.parse_header().unwrap();

        let clk_var = header
            .find_var(&["Top", "clk"])
            .expect("clk not found in VCD");
        let rst_var = header
            .find_var(&["Top", "rst"])
            .expect("rst not found in VCD");
        let clk_code = clk_var.code;
        let rst_code = rst_var.code;

        // Collect per-signal value changes from the VCD body
        let mut clk_values: Vec<(u64, bool)> = Vec::new();
        let mut rst_values: Vec<(u64, bool)> = Vec::new();
        let mut current_time: u64 = 0;
        for cmd in parser {
            match cmd.unwrap() {
                vcd::Command::Timestamp(t) => current_time = t,
                vcd::Command::ChangeVector(code, vec) => {
                    let bit = vec.get(0) == Some(vcd::Value::V1);
                    if code == clk_code {
                        clk_values.push((current_time, bit));
                    } else if code == rst_code {
                        rst_values.push((current_time, bit));
                    }
                }
                vcd::Command::ChangeScalar(code, val) => {
                    let bit = val == vcd::Value::V1;
                    if code == clk_code {
                        clk_values.push((current_time, bit));
                    } else if code == rst_code {
                        rst_values.push((current_time, bit));
                    }
                }
                _ => {}
            }
        }

        // Clock should toggle: 1 (posedge) -> 0 (negedge) in every cycle
        // ResetAssert: 2 cycles = 4 timestamps (posedge+negedge each)
        // ClockNext: 3 cycles = 6 timestamps
        // Total: 10 timestamps
        assert!(
            clk_values.len() >= 10,
            "expected >= 10 clock transitions, got {} (jit={}, 4state={})",
            clk_values.len(),
            config.use_jit,
            config.use_4state,
        );

        // Verify clock toggles: even indices = 1 (posedge), odd indices = 0 (negedge)
        for (i, &(_, val)) in clk_values.iter().enumerate() {
            let expected = i % 2 == 0;
            assert_eq!(
                val, expected,
                "clock value at index {i} should be {expected}, got {val} (jit={}, 4state={})",
                config.use_jit, config.use_4state,
            );
        }

        // Reset should be asserted during reset phase and deasserted after
        assert!(
            !rst_values.is_empty(),
            "expected reset signal changes in VCD (jit={}, 4state={})",
            config.use_jit,
            config.use_4state,
        );
        // `reset` resolves to the project default, active LOW, so the
        // dumped net reads 0 while asserted and 1 once released.
        assert!(
            !rst_values[0].1,
            "reset should be asserted (low) initially (jit={}, 4state={})",
            config.use_jit, config.use_4state,
        );
        assert!(
            rst_values.last().unwrap().1,
            "reset should be deasserted (high) after reset phase (jit={}, 4state={})",
            config.use_jit,
            config.use_4state,
        );
    }
}

#[test]
fn testbench_fst_clock_reset_waveform() {
    let code = r#"
    module Top (
        clk: input clock,
        rst: input reset,
        cnt: output logic<32>,
    ) {
        always_ff {
            if_reset { cnt = 0; }
            else { cnt += 1; }
        }
    }
    "#;

    for config in Config::all() {
        let ir = analyze(code, &config);

        let fst_path = format!(
            "{}/fst_test_{}_{}.fst",
            std::env::temp_dir().display(),
            config.use_jit,
            config.use_4state,
        );

        use crate::wave_dumper::WaveDumper;
        let dumper = WaveDumper::new_fst(&fst_path);
        let mut sim = Simulator::new(ir, Some(dumper));

        let clk = sim.get_clock("clk").unwrap();
        let rst = sim.get_reset("rst").unwrap();

        let stmts = vec![
            TestbenchStatement::ResetAssert {
                reset: rst.clone(),
                clock: clk.clone(),
                duration: 2,
                high_time: 1,
                low_time: 1,
            },
            TestbenchStatement::For {
                count: 3,
                body: vec![TestbenchStatement::ClockNext {
                    clock: clk.clone(),
                    count: None,
                    high_time: 1,
                    low_time: 1,
                }],
                loop_var: None,
            },
        ];

        let result = run_testbench(&mut sim, &stmts);
        assert_eq!(result, TestResult::Pass);
        assert_eq!(sim.get("cnt").unwrap(), Value::new(3, 32, false));
        drop(sim);

        // Read FST back with wellen
        let mut wave = wellen::simple::read(&fst_path).expect("failed to read FST");
        let hier = wave.hierarchy();

        // Find clk and rst variables
        let clk_var = hier
            .all_vars()
            .find(|v| hier[*v].name(hier) == "clk")
            .expect("clk not found in FST");
        let rst_var = hier
            .all_vars()
            .find(|v| hier[*v].name(hier) == "rst")
            .expect("rst not found in FST");
        let clk_ref = hier[clk_var].signal_ref();
        let rst_ref = hier[rst_var].signal_ref();

        wave.load_signals(&[clk_ref, rst_ref]);

        let time_table = wave.time_table();
        let clk_signal = wave.get_signal(clk_ref).unwrap();
        let rst_signal = wave.get_signal(rst_ref).unwrap();

        // Collect clock values at each time step
        let mut clk_values: Vec<(u64, u8)> = Vec::new();
        for (i, &t) in time_table.iter().enumerate() {
            if let Some(offset) = clk_signal.get_offset(i as u32) {
                let val = clk_signal.get_value_at(&offset, 0);
                if let wellen::SignalValueRef::BitVec(bv) = val
                    && let Some(bytes) = bv.be_bytes()
                {
                    clk_values.push((t, bytes[0]));
                }
            }
        }

        // Clock should toggle across timestamps
        assert!(
            clk_values.len() >= 10,
            "expected >= 10 clock transitions in FST, got {} (jit={}, 4state={})",
            clk_values.len(),
            config.use_jit,
            config.use_4state,
        );

        for (i, &(_, val)) in clk_values.iter().enumerate() {
            let expected: u8 = if i % 2 == 0 { 1 } else { 0 };
            assert_eq!(
                val, expected,
                "FST clock at index {i} should be {expected}, got {val} (jit={}, 4state={})",
                config.use_jit, config.use_4state,
            );
        }

        // Collect reset values
        let mut rst_values: Vec<(u64, u8)> = Vec::new();
        for (i, &t) in time_table.iter().enumerate() {
            if let Some(offset) = rst_signal.get_offset(i as u32) {
                let val = rst_signal.get_value_at(&offset, 0);
                if let wellen::SignalValueRef::BitVec(bv) = val
                    && let Some(bytes) = bv.be_bytes()
                {
                    rst_values.push((t, bytes[0]));
                }
            }
        }

        assert!(
            !rst_values.is_empty(),
            "expected reset signal changes in FST (jit={}, 4state={})",
            config.use_jit,
            config.use_4state,
        );
        // `reset` resolves to the project default, active LOW.
        assert_eq!(
            rst_values[0].1, 0,
            "reset should be asserted (low) initially in FST (jit={}, 4state={})",
            config.use_jit, config.use_4state,
        );
        assert_eq!(
            rst_values.last().unwrap().1,
            1,
            "reset should be deasserted (high) after reset phase in FST (jit={}, 4state={})",
            config.use_jit,
            config.use_4state,
        );

        std::fs::remove_file(&fst_path).ok();
    }
}

// Regression: the wave dumper emitted only element [0] of an array variable;
// every element must be dumped as its own `name[i]` signal.
#[test]
fn testbench_fst_dumps_all_array_elements() {
    let code = r#"
    module Top (
        clk: input clock,
        rst: input reset,
        o:   output logic<8>,
    ) {
        var arr: logic<8> [3];
        always_ff {
            if_reset {
                arr[0] = 8'h11;
                arr[1] = 8'h22;
                arr[2] = 8'h33;
            }
        }
        // Keep every element observable so none is eliminated.
        assign o = arr[0] ^ arr[1] ^ arr[2];
    }
    "#;

    for config in Config::all() {
        let ir = analyze(code, &config);

        let fst_path = format!(
            "{}/fst_array_{}_{}.fst",
            std::env::temp_dir().display(),
            config.use_jit,
            config.use_4state,
        );

        use crate::wave_dumper::WaveDumper;
        let dumper = WaveDumper::new_fst(&fst_path);
        let mut sim = Simulator::new(ir, Some(dumper));

        let clk = sim.get_clock("clk").unwrap();
        let rst = sim.get_reset("rst").unwrap();

        let stmts = vec![
            TestbenchStatement::ResetAssert {
                reset: rst.clone(),
                clock: clk.clone(),
                duration: 2,
                high_time: 1,
                low_time: 1,
            },
            TestbenchStatement::ClockNext {
                clock: clk.clone(),
                count: None,
                high_time: 1,
                low_time: 1,
            },
        ];
        let result = run_testbench(&mut sim, &stmts);
        assert_eq!(result, TestResult::Pass);
        drop(sim);

        let mut wave = wellen::simple::read(&fst_path).expect("failed to read FST");

        // Resolve the per-element signal refs first (immutable hierarchy
        // borrow), then load and inspect them (mutable borrow). Each array
        // element is dumped as `arr[i]`; wellen exposes the index component,
        // so match on the `[i]` suffix (robust to how the base is split).
        let expected = [0x11u8, 0x22, 0x33];
        let refs: Vec<_> = {
            let hier = wave.hierarchy();
            (0..expected.len())
                .map(|i| {
                    let suffix = format!("[{i}]");
                    let var = hier
                        .all_vars()
                        .find(|v| hier[*v].name(hier).ends_with(&suffix))
                        .unwrap_or_else(|| {
                            panic!(
                                "array element {suffix} not found in FST (jit={}, 4state={})",
                                config.use_jit, config.use_4state
                            )
                        });
                    hier[var].signal_ref()
                })
                .collect()
        };

        wave.load_signals(&refs);
        let n = wave.time_table().len();
        for (i, sref) in refs.iter().enumerate() {
            let signal = wave.get_signal(*sref).unwrap();
            // Last recorded value of this element.
            let mut last = None;
            for t in 0..n {
                if let Some(offset) = signal.get_offset(t as u32) {
                    let val = signal.get_value_at(&offset, 0);
                    if let wellen::SignalValueRef::BitVec(bv) = val
                        && let Some(bytes) = bv.be_bytes()
                    {
                        last = Some(bytes[0]);
                    }
                }
            }
            assert_eq!(
                last,
                Some(expected[i]),
                "arr[{i}] should hold {:#x} (jit={}, 4state={})",
                expected[i],
                config.use_jit,
                config.use_4state,
            );
        }

        std::fs::remove_file(&fst_path).ok();
    }
}

#[test]
fn testbench_array_input_port() {
    let code = r#"
    module Top (
        clk: input  clock,
        rst: input  reset,
        cnt: output logic<32>,
    ) {
        var arr: logic<32> [2];
        always_ff {
            if_reset {
                arr[0] = 0;
                arr[1] = 0;
            } else {
                arr[0] += 1;
                arr[1] += 2;
            }
        }

        inst u: ArraySub (
            clk,
            rst,
            i_x: arr,
            cnt,
        );
    }

    module ArraySub (
        clk: input  clock,
        rst: input  reset,
        i_x: input  logic<32> [2],
        cnt: output logic<32>,
    ) {
        assign cnt = i_x[0] + i_x[1];
    }
    "#;

    for config in Config::all() {
        let ir = analyze(code, &config);
        let mut sim = Simulator::new(ir, None);

        let clk = sim.get_clock("clk").unwrap();
        let rst = sim.get_reset("rst").unwrap();

        let stmts = vec![
            TestbenchStatement::ResetAssert {
                reset: rst.clone(),
                clock: clk.clone(),
                duration: 3,
                high_time: 1,
                low_time: 1,
            },
            TestbenchStatement::For {
                count: 5,
                body: vec![TestbenchStatement::ClockNext {
                    clock: clk.clone(),
                    count: None,
                    high_time: 1,
                    low_time: 1,
                }],
                loop_var: None,
            },
            TestbenchStatement::Finish,
        ];

        let result = run_testbench(&mut sim, &stmts);
        assert_eq!(result, TestResult::Pass);
        // After 5 cycles: arr[0]=5, arr[1]=10, cnt=15
        assert_eq!(sim.get("cnt").unwrap(), Value::new(15, 32, false));
    }
}

#[test]
fn testbench_dumps_string_text() {
    // A `string` stores a handle of its text: VCD dumps the text as a string
    // value, FST (without string values) the bytes of the text at the width
    // of its longest text.
    let code = r#"
    #[test(test_str)]
    module test_str {
        inst clk: $tb::clock_gen;
        var s: string;
        initial {
            s = "hi there";
            clk.next();
            s = "bye";
            clk.next();
            $finish();
        }
    }
    "#;

    let run = |config: &Config, dumper: crate::wave_dumper::WaveDumper| {
        let ir = analyze_top(code, config, "test_str").unwrap();
        let mut sim = Simulator::new(ir, Some(dumper));
        let event_map = build_event_map(&sim.ir);
        let clock_periods = build_clock_periods(&sim.ir.event_statements);
        let stmts = sim.ir.event_statements.get(&Event::Initial).unwrap();
        let tb_stmts = convert_initial_to_testbench(stmts, &event_map, &clock_periods, 3);
        assert_eq!(run_testbench(&mut sim, &tb_stmts), TestResult::Pass);
    };

    for config in Config::all() {
        use crate::wave_dumper::{SharedVec, WaveDumper};
        let dump_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        run(
            &config,
            WaveDumper::new_vcd(Box::new(SharedVec(dump_buf.clone()))),
        );
        let dump = std::sync::Arc::try_unwrap(dump_buf)
            .unwrap()
            .into_inner()
            .unwrap();
        let mut parser = vcd::Parser::new(dump.as_slice());
        let header = parser.parse_header().unwrap();
        let var = header
            .find_var(&["test_str", "s"])
            .expect("s not found in VCD");
        assert_eq!(var.var_type, vcd::VarType::String);
        let code = var.code;
        let texts: Vec<String> = parser
            .filter_map(|x| match x.unwrap() {
                vcd::Command::ChangeString(id, text) if id == code => Some(text),
                _ => None,
            })
            .filter(|x| !x.is_empty())
            .collect();
        assert_eq!(texts, ["hi\\x20there", "bye"], "config={config:?}");
    }

    let fst_path = format!(
        "{}/fst_string_{}.fst",
        std::env::temp_dir().display(),
        std::process::id()
    );
    run(
        &Config::default(),
        crate::wave_dumper::WaveDumper::new_fst(&fst_path),
    );
    let mut wave = wellen::simple::read(&fst_path).expect("failed to read FST");
    let sref = {
        let hier = wave.hierarchy();
        let var = hier
            .all_vars()
            .find(|v| hier[*v].name(hier) == "s")
            .expect("s not found in FST");
        hier[var].signal_ref()
    };
    wave.load_signals(&[sref]);
    let signal = wave.get_signal(sref).unwrap();
    let mut last = None;
    for t in 0..wave.time_table().len() {
        if let Some(offset) = signal.get_offset(t as u32)
            && let wellen::SignalValueRef::BitVec(bv) = signal.get_value_at(&offset, 0)
        {
            last = bv.be_bytes().map(|x| x.to_vec());
        }
    }
    assert_eq!(last, Some(b"\0\0\0\0\0bye".to_vec()));
    std::fs::remove_file(&fst_path).ok();
}

#[test]
fn testbench_vcd_comb_only_clock_reset() {
    let code = r#"
    module CombOnly (
        clk: input clock,
        rst: input reset,
        a: input logic<8>,
        b: output logic<8>,
    ) {
        assign b = a + 8'd1;
    }

    #[test(test_comb)]
    module test_comb {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);

        var b: logic<8>;

        inst dut: CombOnly (
            clk: clk,
            rst: rst,
            a: 8'd42,
            b: b,
        );

        initial {
            rst.assert();
            clk.next(3);
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = analyze_top(code, &config, "test_comb");
        let ir = match ir {
            Ok(ir) => ir,
            Err(_) => continue,
        };

        use crate::wave_dumper::{SharedVec, WaveDumper};
        let dump_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let dumper = WaveDumper::new_vcd(Box::new(SharedVec(dump_buf.clone())));
        let mut sim = Simulator::new(ir, Some(dumper));

        let event_map = build_event_map(&sim.ir);
        let clock_periods = build_clock_periods(&sim.ir.event_statements);

        let initial_stmts = sim.ir.event_statements.get(&Event::Initial);
        assert!(initial_stmts.is_some(), "No initial block found");
        let tb_stmts =
            convert_initial_to_testbench(initial_stmts.unwrap(), &event_map, &clock_periods, 3);
        let result = run_testbench(&mut sim, &tb_stmts);
        assert_eq!(result, TestResult::Pass);
        drop(sim);

        let dump = std::sync::Arc::try_unwrap(dump_buf)
            .unwrap()
            .into_inner()
            .unwrap();
        let mut parser = vcd::Parser::new(dump.as_slice());
        let header = parser.parse_header().unwrap();

        let clk_var = header.find_var(&["test_comb", "clk"]);
        let rst_var = header.find_var(&["test_comb", "rst"]);

        assert!(
            clk_var.is_some(),
            "clk not found in VCD (jit={}, 4state={})",
            config.use_jit,
            config.use_4state,
        );
        assert!(
            rst_var.is_some(),
            "rst not found in VCD (jit={}, 4state={})",
            config.use_jit,
            config.use_4state,
        );

        let clk_code = clk_var.unwrap().code;
        let rst_code = rst_var.unwrap().code;

        let mut clk_values: Vec<(u64, bool)> = Vec::new();
        let mut rst_values: Vec<(u64, bool)> = Vec::new();
        let mut current_time: u64 = 0;
        for cmd in parser {
            match cmd.unwrap() {
                vcd::Command::Timestamp(t) => current_time = t,
                vcd::Command::ChangeVector(code, vec) => {
                    let bit = vec.get(0) == Some(vcd::Value::V1);
                    if code == clk_code {
                        clk_values.push((current_time, bit));
                    } else if code == rst_code {
                        rst_values.push((current_time, bit));
                    }
                }
                vcd::Command::ChangeScalar(code, val) => {
                    let bit = val == vcd::Value::V1;
                    if code == clk_code {
                        clk_values.push((current_time, bit));
                    } else if code == rst_code {
                        rst_values.push((current_time, bit));
                    }
                }
                _ => {}
            }
        }

        // rst.assert() = 3 cycles (default duration) + clk.next(3) = 3 cycles
        // Each cycle: posedge(1) + negedge(0) = 2 transitions
        // Total clock transitions >= 12
        assert!(
            clk_values.len() >= 12,
            "expected >= 12 clock transitions for comb-only DUT, got {} (jit={}, 4state={})",
            clk_values.len(),
            config.use_jit,
            config.use_4state,
        );

        for (i, &(_, val)) in clk_values.iter().enumerate() {
            let expected = i % 2 == 0;
            assert_eq!(
                val, expected,
                "clock value at index {i} should be {expected}, got {val} (jit={}, 4state={})",
                config.use_jit, config.use_4state,
            );
        }

        assert!(
            !rst_values.is_empty(),
            "expected reset signal changes in VCD for comb-only DUT (jit={}, 4state={})",
            config.use_jit,
            config.use_4state,
        );
        // `reset` resolves to the project default, active LOW, so the
        // dumped net reads 0 while asserted and 1 once released.
        assert!(
            !rst_values[0].1,
            "reset should be asserted (low) initially (jit={}, 4state={})",
            config.use_jit, config.use_4state,
        );
        assert!(
            rst_values.last().unwrap().1,
            "reset should be deasserted (high) after reset phase (jit={}, 4state={})",
            config.use_jit,
            config.use_4state,
        );
    }
}

#[test]
fn tb_dual_clock() {
    let code = r#"
    module DualClock (
        clk_a: input  'a clock    ,
        rst_a: input  'a reset    ,
        clk_b: input  'b clock    ,
        rst_b: input  'b reset    ,
        cnt_a: output 'a logic<32>,
        cnt_b: output 'b logic<32>,
    ) {
        always_ff (clk_a, rst_a) {
            if_reset { cnt_a = 0; }
            else     { cnt_a += 1; }
        }
        always_ff (clk_b, rst_b) {
            if_reset { cnt_b = 0; }
            else     { cnt_b += 1; }
        }
    }

    #[test(test_dual_clock)]
    module test_dual_clock {
        inst clk_a: $tb::clock_gen;
        inst rst_a: $tb::reset_gen(clk: clk_a);
        inst clk_b: $tb::clock_gen;
        inst rst_b: $tb::reset_gen(clk: clk_b);

        var cnt_a: logic<32>;
        var cnt_b: logic<32>;

        inst dut: DualClock (
            clk_a, rst_a, clk_b, rst_b, cnt_a, cnt_b,
        );

        initial {
            rst_a.assert();
            rst_b.assert();
            clk_a.next(10);
            $assert(cnt_a == 32'd10);
            $assert(cnt_b == 32'd0);
            clk_b.next(5);
            $assert(cnt_a == 32'd10);
            $assert(cnt_b == 32'd5);
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = analyze_top(code, &config, "test_dual_clock");
        let ir = match ir {
            Ok(ir) => ir,
            Err(_) => continue,
        };
        let module_name = ir.name.to_string();
        let result = run_native_testbench(ir, None, module_name);
        assert_eq!(
            result.unwrap(),
            TestResult::Pass,
            "tb_dual_clock failed (jit={}, 4state={})",
            config.use_jit,
            config.use_4state,
        );
    }
}

/// A reset produced by `assign`, by a cast, or from a flop (a release
/// synchroniser) has no assertion event of its own, and must still reach
/// `if_reset` through the level test at the clock edge.
#[test]
fn tb_derived_reset_fires_if_reset() {
    let code = r#"
    module DerivedReset (
        clk    : input  clock    ,
        pad_rst: input  logic    ,
        marker : output logic<8> ,
        fanout : output logic<8> ,
    ) {
        // reset produced by a cast from data
        let async_rst: reset_async_low = (pad_rst & 1'b1) as reset_async_low;
        var m: logic<8>;
        always_ff (clk, async_rst) {
            if_reset { m = 8'hEE; } else { m = 8'h11; }
        }
        assign marker = m;

        // second hop: a reset-typed net produced from a flop
        var derived_rst: reset_async_low;
        assign derived_rst = m[0];
        var f: logic<8>;
        always_ff (clk, derived_rst) {
            if_reset { f = 8'hAA; } else { f = 8'h22; }
        }
        assign fanout = f;
    }

    #[test(test_derived_reset)]
    module test_derived_reset {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk: clk);

        var marker: logic<8>;
        var fanout: logic<8>;
        inst dut: DerivedReset (
            clk: clk, pad_rst: rst, marker: marker, fanout: fanout,
        );

        // control: the same block reset straight from the generator
        var direct: logic<8>;
        always_ff (clk, rst) {
            if_reset { direct = 8'hEE; } else { direct = 8'h11; }
        }

        initial {
            rst.assert(4);
            $assert(marker == 8'hEE);
            $assert(fanout == 8'hAA);
            $assert(direct == 8'hEE);
            clk.next(3);
            $assert(marker == 8'h11);
            $assert(fanout == 8'h22);
            $assert(direct == 8'h11);
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = analyze_top(code, &config, "test_derived_reset");
        let ir = match ir {
            Ok(ir) => ir,
            Err(_) => continue,
        };
        let module_name = ir.name.to_string();
        let result = run_native_testbench(ir, None, module_name);
        assert_eq!(
            result.unwrap(),
            TestResult::Pass,
            "tb_derived_reset_fires_if_reset failed (jit={}, 4state={})",
            config.use_jit,
            config.use_4state,
        );
    }
}

/// The generator drives a LEVEL: the net is readable as data, and a block
/// whose own reset is deasserted keeps taking clock edges through the
/// assertion window, as it does in SystemVerilog.
#[test]
fn tb_reset_is_a_level_not_an_event() {
    let code = r#"
    module Counter (
        clk: input  clock   ,
        rst: input  reset   ,
        en : input  logic   ,
        q  : output logic<8>,
    ) {
        var cnt: logic<8>;
        always_ff (clk, rst) {
            if_reset {
                cnt = 0;
            } else {
                if en {
                    cnt = cnt + 1;
                }
            }
        }
        assign q = cnt;
    }

    module OtherReset (
        clk    : input  clock   ,
        rst_src: input  logic   ,
        q      : output logic<8>,
    ) {
        let r: reset_async_low = rst_src as reset_async_low;
        var cnt: logic<8>;
        always_ff (clk, r) {
            if_reset { cnt = 0; } else { cnt = cnt + 1; }
        }
        assign q = cnt;
    }

    #[test(test_reset_level)]
    module test_reset_level {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk: clk);

        // the generator's net read as DATA on a logic port
        var q_data: logic<8>;
        inst c: Counter (clk: clk, rst: rst, en: rst, q: q_data);

        // a second reset, unrelated to the generator and driven by the tb
        var other  : logic;
        var q_other: logic<8>;
        inst u: OtherReset (clk: clk, rst_src: other, q: q_other);

        initial {
            other = 1'b0;              // hold the unrelated reset asserted
            clk.next(2);
            $assert(q_other == 8'd0);
            other = 1'b1;              // release it
            clk.next(3);
            $assert(q_other == 8'd3);

            rst.assert(4);
            // the unrelated reset stays deasserted, so its block takes the
            // clock branch on every edge of the assertion window
            $assert(q_other == 8'd7);
            $assert(q_data == 8'd0);
            clk.next(3);
            // the released generator net reads 1 as data
            $assert(q_other == 8'd10);
            $assert(q_data == 8'd3);
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = analyze_top(code, &config, "test_reset_level");
        let ir = match ir {
            Ok(ir) => ir,
            Err(_) => continue,
        };
        let module_name = ir.name.to_string();
        let result = run_native_testbench(ir, None, module_name);
        assert_eq!(
            result.unwrap(),
            TestResult::Pass,
            "tb_reset_is_a_level_not_an_event failed (jit={}, 4state={})",
            config.use_jit,
            config.use_4state,
        );
    }
}

#[test]
fn tb_const_function_with_if() {
    // A const parameter computed by a function containing if/else
    // must be correctly evaluated so that port widths are resolved.
    let code = r#"
    package pkg {
        function calc_width(kind: input u32) -> u32 {
            if kind == 0 {
                return 4;
            } else {
                return 8;
            }
        }
    }

    module Dut #(
        param KIND: u32 = 0,
        const W: u32 = pkg::calc_width(KIND),
    ) (
        clk  : input  clock   ,
        rst  : input  reset   ,
        i_val: input  logic<W>,
        o_val: output logic<W>,
    ) {
        assign o_val = i_val;
    }

    #[test(test_const_if)]
    module test_const_if {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);

        var i_val: logic<4>;
        var o_val: logic<4>;

        inst dut: Dut #(KIND: 0) (
            clk, rst, i_val, o_val,
        );

        initial {
            rst.assert();
            i_val = 4'd9;
            clk.next(1);
            $assert(o_val == 4'd9, "const if eval failed");
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = analyze_top(code, &config, "test_const_if");
        let ir = match ir {
            Ok(ir) => ir,
            Err(_) => continue,
        };
        let module_name = ir.name.to_string();
        let result = run_native_testbench(ir, None, module_name);
        assert_eq!(
            result.unwrap(),
            TestResult::Pass,
            "tb_const_function_with_if failed (jit={}, 4state={})",
            config.use_jit,
            config.use_4state,
        );
    }
}

#[test]
fn tb_assert_arith_in_initial() {
    let code = r#"
    #[test(test_foo)]
    module test_foo {
        var a: u32;
        var b: u32;
        initial {
            a = 1;
            b = a + 1;
            $assert(b == (a + 1));
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = analyze_top(code, &config, "test_foo");
        let ir = match ir {
            Ok(ir) => ir,
            Err(_) => continue,
        };
        let module_name = ir.name.to_string();
        let result = run_native_testbench(ir, None, module_name);
        assert_eq!(
            result.unwrap(),
            TestResult::Pass,
            "tb_assert_arith_in_initial failed (jit={}, 4state={})",
            config.use_jit,
            config.use_4state,
        );
    }
}

#[test]
fn tb_2d_packed_select() {
    // Selecting a row from a 2D packed type.
    // `h: logic<2, 3>` is 6 bits.  `h[0]` must select the first
    // 3-bit row (bits [2:0]), not just bit 0.
    let code = r#"
    module Test2dPacked (
        clk  : input  clock   ,
        rst  : input  reset   ,
        o_val: output logic<3>,
    ) {
        var h: logic<2, 3>;
        assign h[0][0] = 1'b1;
        assign h[0][1] = 1'b0;
        assign h[0][2] = 1'b1;
        assign h[1][0] = 1'b0;
        assign h[1][1] = 1'b1;
        assign h[1][2] = 1'b1;

        assign o_val = h[0];
    }

    #[test(test_2d)]
    module test_2d {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);
        var o_val: logic<3>;
        inst dut: Test2dPacked(clk, rst, o_val);
        initial {
            rst.assert();
            clk.next(1);
            $assert(o_val == 3'b101, "h[0] should be 101");
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = analyze_top(code, &config, "test_2d");
        let ir = match ir {
            Ok(ir) => ir,
            Err(_) => continue,
        };
        let module_name = ir.name.to_string();
        let result = run_native_testbench(ir, None, module_name);
        assert_eq!(
            result.unwrap(),
            TestResult::Pass,
            "tb_2d_packed_select failed (jit={}, 4state={})",
            config.use_jit,
            config.use_4state,
        );
    }
}

#[test]
fn tb_multi_inst_distinct_params() {
    // Regression for veryl-lang/veryl#2557.
    let code = r#"
    module Foo #(
        param length: u32 = 32,
    ) (
        i: input  logic<length>,
        o: output logic<length>,
    ) {
        assign o = i;
    }

    #[test(test_multi_inst)]
    module test_multi_inst {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);

        var i_32: logic<32>;
        var o_32: logic<32>;

        var i_5: logic<5>;
        var o_5: logic<5>;

        inst foo_5: Foo #(
            length: 5,
        ) (
            i: i_5,
            o: o_5,
        );

        inst foo_32: Foo #(
            length: 32,
        ) (
            i: i_32,
            o: o_32,
        );

        initial {
            rst.assert();
            i_32 = 'hFFFFFFFF;
            i_5 = 'b11111;
            clk.next(1);
            $assert(o_5 == 'b11111, "Incorrect for 5-bit wide module");
            $assert(o_32 == 'hFFFFFFFF, "Incorrect for 32-bit wide module");
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = analyze_top(code, &config, "test_multi_inst");
        let ir = match ir {
            Ok(ir) => ir,
            Err(_) => continue,
        };
        let module_name = ir.name.to_string();
        let result = run_native_testbench(ir, None, module_name);
        assert_eq!(
            result.unwrap(),
            TestResult::Pass,
            "tb_multi_inst_distinct_params failed (jit={}, 4state={})",
            config.use_jit,
            config.use_4state,
        );
    }
}

#[test]
fn tb_inherit_unpacked_array_param() {
    // Regression for veryl-lang/veryl#2929. Inheriting an unpacked-array
    // parameter by name (`#(XS)`) used to drop the parameter and panic the
    // simulator; distinct array overrides also aliased one cached component.
    let code = r#"
    module Top #(
        param XS: u32 [2] = '{1, 2},
    ) (
        o_sum: output logic<32>,
    ) {
        inst u_sub: Sub #(
            XS,
        ) (
            o_sum,
        );
    }

    module Sub #(
        param XS: u32 [2] = '{0, 0},
    ) (
        o_sum: output logic<32>,
    ) {
        assign o_sum = XS[0] + XS[1];
    }

    #[test(test_inherit_array_param)]
    module test_inherit_array_param {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);

        var s_default: logic<32>;
        var s_override: logic<32>;

        // Default {1, 2} inherited by name -> 3.
        inst u_default: Top (
            o_sum: s_default,
        );

        // Distinct override {10, 20} must not alias u_default -> 30.
        inst u_override: Top #(
            XS: '{10, 20},
        ) (
            o_sum: s_override,
        );

        initial {
            rst.assert();
            clk.next(1);
            $assert(s_default == 3, "inherited array param produced wrong sum");
            $assert(s_override == 30, "overridden array param aliased the default");
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = analyze_top(code, &config, "test_inherit_array_param");
        let ir = match ir {
            Ok(ir) => ir,
            Err(_) => continue,
        };
        let module_name = ir.name.to_string();
        let result = run_native_testbench(ir, None, module_name);
        assert_eq!(
            result.unwrap(),
            TestResult::Pass,
            "tb_inherit_unpacked_array_param failed (jit={}, 4state={})",
            config.use_jit,
            config.use_4state,
        );
    }
}

#[test]
fn tb_inherit_sliced_array_param() {
    // Regression for veryl-lang/veryl#2929 (generalized): a constant-indexed
    // sub-array override (`#(YS: M[1])`) must materialize the selected row, not
    // drop the parameter and panic.
    let code = r#"
    module Top #(
        param M: u32 [2, 2] = '{'{1, 2}, '{3, 4}},
    ) (
        o: output logic<32>,
    ) {
        inst u_sub: Sub #(
            YS: M[1],
        ) (
            o,
        );
    }

    module Sub #(
        param YS: u32 [2] = '{0, 0},
    ) (
        o: output logic<32>,
    ) {
        assign o = YS[0] + YS[1];
    }

    #[test(test_slice_param)]
    module test_slice_param {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);

        var s: logic<32>;

        // M[1] selects the row {3, 4} -> 7.
        inst u: Top (
            o: s,
        );

        initial {
            rst.assert();
            clk.next(1);
            $assert(s == 7, "sliced array param produced wrong sum");
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = analyze_top(code, &config, "test_slice_param");
        let ir = match ir {
            Ok(ir) => ir,
            Err(_) => continue,
        };
        let module_name = ir.name.to_string();
        let result = run_native_testbench(ir, None, module_name);
        assert_eq!(
            result.unwrap(),
            TestResult::Pass,
            "tb_inherit_sliced_array_param failed (jit={}, 4state={})",
            config.use_jit,
            config.use_4state,
        );
    }
}

#[test]
fn tb_inherit_signed_array_param_sign_extends() {
    // A sliced/inherited array parameter copies source-width element values, so
    // a narrower signed source must be sign-extended to the destination width:
    // `M[1] = {-3, -4}` (i8) into i32 must read -3 (0xFFFFFFFD), not 0x000000FD.
    let code = r#"
    module Top #(
        param M: i8 [2, 2] = '{'{1, 2}, '{-3, -4}},
    ) (
        o: output logic<32>,
    ) {
        inst u_sub: Sub #(
            YS: M[1],
        ) (
            o,
        );
    }

    module Sub #(
        param YS: i32 [2] = '{0, 0},
    ) (
        o: output logic<32>,
    ) {
        assign o = YS[0];
    }

    #[test(test_signed_slice)]
    module test_signed_slice {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);

        var s: logic<32>;

        inst u: Top (
            o: s,
        );

        initial {
            rst.assert();
            clk.next(1);
            $assert(s == 32'hFFFFFFFD, "narrow signed slice must sign-extend");
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = analyze_top(code, &config, "test_signed_slice");
        let ir = match ir {
            Ok(ir) => ir,
            Err(_) => continue,
        };
        let module_name = ir.name.to_string();
        let result = run_native_testbench(ir, None, module_name);
        assert_eq!(
            result.unwrap(),
            TestResult::Pass,
            "tb_inherit_signed_array_param_sign_extends failed (jit={}, 4state={})",
            config.use_jit,
            config.use_4state,
        );
    }
}

#[test]
fn tb_assert_continue_reports_all_failures() {
    let code = r#"
    #[test(test_ac)]
    module test_ac {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);
        initial {
            rst.assert();
            clk.next(1);
            $assert_continue(0 == 1, "first fail");
            $assert_continue(2 == 3, "second fail: got %d want %d", 2, 3);
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = analyze_top(code, &config, "test_ac");
        let ir = match ir {
            Ok(ir) => ir,
            Err(_) => continue,
        };
        let module_name = ir.name.to_string();
        let result = run_native_testbench(ir, None, module_name);
        match result.unwrap() {
            TestResult::Fail(msg) => {
                assert!(
                    msg.contains("first fail") && msg.contains("second fail: got 2 want 3"),
                    "unexpected failure message: {msg} (jit={}, 4state={})",
                    config.use_jit,
                    config.use_4state,
                );
            }
            TestResult::Pass => panic!(
                "$assert_continue failures should cause Fail (jit={}, 4state={})",
                config.use_jit, config.use_4state,
            ),
        }
    }
}

#[test]
fn tb_assert_fatal_stops_execution() {
    let code = r#"
    #[test(test_af)]
    module test_af {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);
        initial {
            rst.assert();
            clk.next(1);
            $assert(1 == 0, "fatal: expected %d got %d", 1, 0);
            $assert_continue(0 == 0, "should never reach here");
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = analyze_top(code, &config, "test_af");
        let ir = match ir {
            Ok(ir) => ir,
            Err(_) => continue,
        };
        let module_name = ir.name.to_string();
        let result = run_native_testbench(ir, None, module_name);
        match result.unwrap() {
            TestResult::Fail(msg) => {
                assert_eq!(msg, "fatal: expected 1 got 0");
            }
            TestResult::Pass => panic!(
                "fatal $assert should cause Fail (jit={}, 4state={})",
                config.use_jit, config.use_4state,
            ),
        }
    }
}

/// Runs every `initial` block of `top` as the native testbench does, and
/// keeps the simulator to look at where the run stopped.
#[track_caller]
fn run_blocks_keeping_sim(
    code: &str,
    top: &str,
    config: &Config,
    dump: bool,
) -> (TestResult, Simulator) {
    let ir = analyze_top(code, config, top)
        .unwrap_or_else(|x| panic!("build failed for {config:?}: {x:?}"));
    let dump = dump.then(|| {
        use crate::wave_dumper::{SharedVec, WaveDumper};
        let buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        WaveDumper::new_vcd(Box::new(SharedVec(buf)))
    });
    let mut sim = Simulator::new(ir, dump);
    let event_map = build_event_map(&sim.ir);
    let clock_periods = build_clock_periods(&sim.ir.event_statements);
    let mut initials: Vec<(u32, Vec<crate::ir::Statement>)> = sim
        .ir
        .event_statements
        .iter()
        .filter_map(|(event, stmts)| event.initial_index().map(|i| (i, stmts.clone())))
        .collect();
    initials.sort_by_key(|(i, _)| *i);
    let blocks: Vec<Vec<TestbenchStatement>> = initials
        .iter()
        .map(|(_, stmts)| convert_initial_to_testbench(stmts, &event_map, &clock_periods, 3))
        .collect();
    let slices: Vec<&[TestbenchStatement]> = blocks.iter().map(Vec::as_slice).collect();
    let result = crate::testbench::run_testbench_blocks(&mut sim, &slices);
    (result, sim)
}

/// `$assert` and `$finish` in the design end the run at the end of the
/// cycle they are evaluated in, whether the testbench is one process stepping
/// the clock in place or several run by the scheduler, and whether the
/// statement is in an `always_ff` with other writes, in one with none, or in
/// an `always_comb`.  Dumping a waveform, which settles the comb after each
/// edge, does not move the stop, nor does a clock run by `start` instead of
/// `next`.
#[test]
fn design_assert_and_finish_stop_at_their_cycle() {
    let template = r#"
    module Counter (
        i_clk: input  clock   ,
        i_rst: input  reset   ,
        o_cnt: output logic<8>,
    ) {
        always_ff {
            if_reset {
                o_cnt = 0;
            } else {
                o_cnt += 1;
                FF_BODY
            }
        }
        OTHER
    }

    #[test(test_stop)]
    module test_stop {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen (clk);
        var o_cnt: logic<8>;
        inst dut: Counter (i_clk: clk, i_rst: rst, o_cnt);

        initial {
            rst.assert();
            DRIVE
        }
        EXTRA_INITIAL
    }
    "#;
    // (body of the `always_ff`, another item of `Counter`, whether the run
    // fails, `o_cnt` once it stopped)
    let cases = [
        ("$assert(o_cnt != 20);", "", true, 21),
        ("if o_cnt == 20 { $finish(); }", "", false, 21),
        ("", "always_ff { if o_cnt == 20 { $finish(); } }", false, 21),
        // Guarded: before the reset `o_cnt` is X, which fails a bare
        // `$assert(o_cnt != 20)` in four-state mode.
        (
            "",
            "always_ff { if o_cnt == 20 { $assert(1 == 0); } }",
            true,
            21,
        ),
        // The comb settles lazily, at the start of the next step, so it sees
        // `o_cnt == 20` only then, and the run stops after that edge.
        (
            "",
            "always_comb { if o_cnt == 20 { $finish(); } }",
            false,
            21,
        ),
        // The run stops at the edge that finished it, and the comb's failure
        // in the state it left is still reported, whether or not a dump
        // settled the comb before the run ended.
        (
            "if o_cnt == 20 { $finish(); }",
            "always_comb { if o_cnt == 21 { $assert(1 == 0); } }",
            true,
            21,
        ),
    ];
    let drives = ["clk.next(100); $finish();", "clk.start();"];
    let extras = ["", "initial { clk.next(200); }"];
    for (ff_body, other, fails, cnt) in cases {
        for (drive, extra) in drives
            .iter()
            .flat_map(|d| extras.iter().map(move |e| (d, e)))
        {
            let code = template
                .replace("FF_BODY", ff_body)
                .replace("OTHER", other)
                .replace("DRIVE", drive)
                .replace("EXTRA_INITIAL", extra);
            for (config, dump) in Config::all()
                .into_iter()
                .flat_map(|c| [(c.clone(), false), (c, true)])
            {
                let (result, mut sim) = run_blocks_keeping_sim(&code, "test_stop", &config, dump);
                let label = format!("{ff_body} {other} {drive} {extra} dump={dump} {config:?}");
                match (&result, fails) {
                    (TestResult::Fail(msg), true) => {
                        assert_eq!(msg, "assertion failed", "{label}");
                    }
                    (TestResult::Pass, false) => {}
                    _ => panic!("unexpected {result:?}: {label}"),
                }
                assert_eq!(
                    sim.get_var("o_cnt").unwrap(),
                    Value::new(cnt, 8, false),
                    "{label}"
                );
            }
        }
    }
}

// Regression: a `for ... step <<<= 1` loop (un-unrolled in a test module,
// JIT-compiled) was lowered with an `i + step` fallback for every step op
// except Mul/LSL, so the JIT iterated 1,2,3,... instead of 1,2,4,8,16.
#[test]
fn tb_stepped_for_loop_shift_step() {
    let code = r#"
    #[test(test_step)]
    module test_step {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);

        var sum: u32;

        initial {
            rst.assert();
            sum = 0;
            // i = 1, 2, 4, 8, 16 (next is 32, not < 32) -> sum = 31
            for i in 1..32 step <<<= 1 {
                sum += i as 32;
            }
            $assert(sum == 31, "stepped for-loop with <<<= step computed wrong sum");
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = analyze_top(code, &config, "test_step");
        let ir = match ir {
            Ok(ir) => ir,
            Err(_) => continue,
        };
        let module_name = ir.name.to_string();
        let result = run_native_testbench(ir, None, module_name);
        assert_eq!(
            result.unwrap(),
            TestResult::Pass,
            "tb_stepped_for_loop_shift_step failed (jit={}, 4state={})",
            config.use_jit,
            config.use_4state,
        );
    }
}

// Regression: the WaveDrom output check compared via `payload_u64()`, so a
// >64-bit mismatch in the high bits falsely PASSED; it now compares the full
// value.
#[test]
fn wavedrom_wide_output_high_bit_mismatch_fails() {
    use crate::wavedrom::{classify_signals, parse_wavedrom, run_wavedrom_test};

    // o drives 2^64 (bit 64 set, low 64 bits all zero).
    let code = r#"
    module Top (
        clk: input  clock,
        o:   output logic<72>,
    ) {
        assign o = 72'h1_0000_0000_0000_0000;
    }
    "#;

    for config in Config::all() {
        let ir = analyze(code, &config);
        let mut sim = Simulator::new(ir, None);

        // Expect o == 0 each cycle. The actual value (2^64) differs from 0
        // only in bit 64, so a u64-truncated compare would wrongly pass.
        let json = r#"{
            signal: [
                {name: 'clk', wave: 'p..'},
                {name: 'o', wave: '===', data: ['0x0', '0x0', '0x0']}
            ]
        }"#;
        let mut scenario = parse_wavedrom(json).unwrap();
        let ports = [
            ("clk".to_string(), "input".to_string()),
            ("o".to_string(), "output".to_string()),
        ];
        classify_signals(&mut scenario, &ports);

        let clock_event = sim.get_clock("clk").unwrap();
        let mut port_widths = std::collections::HashMap::new();
        port_widths.insert("o".to_string(), 72usize);

        let result = run_wavedrom_test(&mut sim, &scenario, &clock_event, &None, 3, &port_widths);
        assert!(
            matches!(result, TestResult::Fail(_)),
            "high-bit-only mismatch must fail, not falsely pass (jit={} 4st={}): {:?}",
            config.use_jit,
            config.use_4state,
            result,
        );
    }
}

#[test]
fn tb_file_analyze() {
    // `var f: $tb::file` and its methods must pass the analyzer in a test module.
    symbol_table::clear();
    let code = r#"
    #[test(test_file)]
    module test_file {
        var f: $tb::file;
        initial {
            f.open("out.txt");
            f.write("x=%d", 8'd1);
            f.flush();
            f.close();
            f.append("out.txt");
            f.write("more");
            f.close();
            $finish();
        }
    }
    "#;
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

    let errors: Vec<_> = errors
        .drain(0..)
        .filter(|x| !matches!(x, AnalyzerError::InvalidLogicalOperand { .. }))
        .collect();
    assert!(
        errors.is_empty(),
        "Expected no analyzer errors, got: {errors:?}"
    );
}

#[test]
fn tb_file_requires_test_module() {
    // `$tb::file` is testbench-only: declaring it outside a `#[test]` module
    // must raise invalid_tb_usage.
    symbol_table::clear();
    let code = r#"
    module Plain {
        var f: $tb::file;
    }
    "#;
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

    assert!(
        errors
            .iter()
            .any(|x| matches!(x, AnalyzerError::InvalidTbUsage { .. })),
        "Expected InvalidTbUsage, got: {errors:?}"
    );
}

#[test]
fn tb_file_native() {
    // Full native-testbench path for the `$tb::file` handle: open/write/close
    // plus append + flush, checking the file's exact contents.
    let dir = std::env::temp_dir();
    let out_path = dir.join("veryl_test_tb_file_native.txt");
    let out_str = out_path.to_str().unwrap().replace('\\', "\\\\");

    let code = format!(
        r#"
    #[test(test_file)]
    module test_file {{
        var f: $tb::file;
        var path: string;
        initial {{
            path = "{0}";
            f.open(path);
            f.write("hex=%h dec=%d\n", 8'hAB, 8'd42);
            f.write("sum=%h\n", 8'h10 + 8'h1);
            f.write("plain\n");
            f.close();
            f.append("{0}");
            f.write("appended\n");
            f.flush();
            f.close();
            $finish();
        }}
    }}
    "#,
        out_str
    );

    for config in Config::all() {
        let _ = std::fs::remove_file(&out_path);
        let ir = match analyze_top(&code, &config, "test_file") {
            Ok(ir) => ir,
            Err(_) => continue,
        };
        let mut sim = Simulator::new(ir, None);
        let event_map = build_event_map(&sim.ir);
        let clock_periods = build_clock_periods(&sim.ir.event_statements);
        let initial_stmts = sim.ir.event_statements.get(&Event::Initial);
        if let Some(stmts) = initial_stmts {
            let tb_stmts = convert_initial_to_testbench(stmts, &event_map, &clock_periods, 3);
            let result = run_testbench(&mut sim, &tb_stmts);
            assert_eq!(result, TestResult::Pass);
        } else {
            panic!("No initial block found");
        }
        let content = std::fs::read_to_string(&out_path).unwrap();
        assert_eq!(content, "hex=ab dec=42\nsum=11\nplain\nappended\n");
    }
    let _ = std::fs::remove_file(&out_path);
}

#[test]
fn tb_method_arguments_read_values_nothing_else_does() {
    let out_path = std::env::temp_dir().join(format!("veryl_tb_args_{}.txt", std::process::id()));
    let out_str = out_path.to_str().unwrap().replace('\\', "\\\\");
    // `folded` has one reader in the comb logic, `unread` none, and `elems` is
    // read at a runtime index.
    let code = format!(
        r#"
    module Dut (
        a: input  logic<8>,
        y: output logic<8>,
    ) {{
        var folded: logic<8>;
        var unread: logic<8>;
        var elems : logic<8> [4];
        assign folded = a + 8'd5;
        assign unread = a + 8'd6;
        for i in 0..4 : g {{
            assign elems[i] = a + (i as 8);
        }}
        assign y = folded ^ elems[0] ^ elems[1] ^ elems[2] ^ elems[3];
    }}
    #[test(test_args)]
    module test_args {{
        inst clk: $tb::clock_gen;
        var a: logic<8>;
        var k: logic<2>;
        var y: logic<8>;
        var f: $tb::file;
        inst dut: Dut (a, y);
        initial {{
            a = 8'd3;
            k = 2'd2;
            clk.next(1);
            f.open("{0}");
            f.write("%h %h %h", dut.folded, dut.unread, dut.elems[k]);
            f.close();
            $finish();
        }}
    }}
    "#,
        out_str
    );
    for config in Config::all() {
        let _ = std::fs::remove_file(&out_path);
        let ir = analyze_top(&code, &config, "test_args").unwrap();
        let mut sim = Simulator::new(ir, None);
        let event_map = build_event_map(&sim.ir);
        let clock_periods = build_clock_periods(&sim.ir.event_statements);
        let stmts = sim.ir.event_statements[&Event::Initial].clone();
        let tb_stmts = convert_initial_to_testbench(&stmts, &event_map, &clock_periods, 3);
        assert_eq!(run_testbench(&mut sim, &tb_stmts), TestResult::Pass);
        let content = std::fs::read_to_string(&out_path).unwrap();
        assert_eq!(content, "08 09 05", "{config:?}");
    }
    let _ = std::fs::remove_file(&out_path);
}

fn run_random_tb(code: &str, top: &str) {
    let config = Config::default();
    let ir = analyze_top(code, &config, top).expect("analyze");
    let mut sim = Simulator::new(ir, None);
    let event_map = build_event_map(&sim.ir);
    let clock_periods = build_clock_periods(&sim.ir.event_statements);
    let stmts = sim
        .ir
        .event_statements
        .get(&Event::Initial)
        .cloned()
        .expect("initial block");
    let tb_stmts = convert_initial_to_testbench(&stmts, &event_map, &clock_periods, 3);
    let result = run_testbench(&mut sim, &tb_stmts);
    assert_eq!(result, TestResult::Pass);
}

#[test]
fn tb_random_bit_alias() {
    // A `bit<N>` element type reached via a `gen` type binding (N <= 64) is
    // accepted and generates N-bit values.
    let dir = std::env::temp_dir();
    let out_path = dir.join("veryl_test_tb_random_bit_alias.txt");
    let out_str = out_path.to_str().unwrap().replace('\\', "\\\\");

    let code = format!(
        r#"
    #[test(test_random_alias)]
    module test_random_alias {{
        gen my_t: type = bit<7>;
        var r: $tb::random::<my_t>;
        var f: $tb::file;
        var x: my_t;
        initial {{
            r.seed(9);
            f.open("{0}");
            x = r.get();
            f.write("%d\n", x);
            x = r.get();
            f.write("%d\n", x);
            x = r.get();
            f.write("%d\n", x);
            x = r.get_range(0, 100);
            f.write("%d\n", x);
            f.close();
            $finish();
        }}
    }}
    "#,
        out_str
    );

    let _ = std::fs::remove_file(&out_path);
    run_random_tb(&code, "test_random_alias");
    let content = std::fs::read_to_string(&out_path).unwrap();
    assert!(content.lines().next().is_some());
    for line in content.lines() {
        let v: u32 = line.trim().parse().unwrap();
        assert!(v <= 127, "bit<7> random out of range: {v}");
    }
    let _ = std::fs::remove_file(&out_path);
}

#[test]
fn tb_random_native() {
    // Full native path for `$tb::random`: an explicit seed makes the sequence
    // reproducible, `generate_range(n, n)` is exactly `n`, and a bounded range
    // stays within bounds.
    let dir = std::env::temp_dir();
    let out_path = dir.join("veryl_test_tb_random_native.txt");
    let out_str = out_path.to_str().unwrap().replace('\\', "\\\\");

    let code = format!(
        r#"
    #[test(test_random_native)]
    module test_random_native {{
        var r: $tb::random::<u8>;
        var f: $tb::file;
        var x: u8;
        initial {{
            r.seed(1234);
            f.open("{0}");
            x = r.get_range(100, 100);
            f.write("%d\n", x);
            x = r.get_range(0, 7);
            f.write("%d\n", x);
            x = r.get();
            f.write("%d\n", x);
            x = r.get();
            f.write("%d\n", x);
            f.close();
            $finish();
        }}
    }}
    "#,
        out_str
    );

    let read = || {
        let _ = std::fs::remove_file(&out_path);
        run_random_tb(&code, "test_random_native");
        std::fs::read_to_string(&out_path).unwrap()
    };

    let content1 = read();
    let content2 = read();
    // Explicit seed => reproducible sequence.
    assert_eq!(content1, content2, "same seed must reproduce the sequence");

    let lines: Vec<&str> = content1.lines().collect();
    assert_eq!(lines.len(), 4);
    // generate_range(100, 100) is exactly 100.
    assert_eq!(lines[0], "100");
    // generate_range(0, 7) stays within [0, 7].
    let v: u32 = lines[1].trim().parse().unwrap();
    assert!(v <= 7, "generate_range(0, 7) out of bounds: {v}");
    // generate() over u8 stays within [0, 255].
    for line in &lines[2..] {
        let v: u32 = line.trim().parse().unwrap();
        assert!(v <= 255);
    }
    let _ = std::fs::remove_file(&out_path);
}

fn run_queue_tb(code: &str, top: &str, config: &Config) -> TestResult {
    let ir = analyze_top(code, config, top).expect("analyze");
    let module_name = ir.name.to_string();
    run_native_testbench(ir, None, module_name).unwrap()
}

#[test]
fn tb_queue_native() {
    let code = r#"
    package pkg {
        const DEPTH: u32 = 2;
        struct pair_t {
            a: bit<4>,
            b: bit<8>,
        }
    }
    #[test(test_queue)]
    module test_queue {
        gen wide_t: type = bit<100>;
        var q: $tb::queue::<u32>;
        var b: $tb::queue::<u8, pkg::DEPTH>;
        var s: $tb::queue::<i8>;
        var w: $tb::queue::<wide_t>;
        var p: $tb::queue::<pkg::pair_t>;
        var x: u32;
        var n: i8;
        var z: wide_t;
        var v: pkg::pair_t;
        var a: u8;
        initial {
            // push/pop at both ends and peek
            $assert(q.is_empty() == 1);
            q.push_back(1);
            q.push_back(2);
            q.push_front(0);
            $assert(q.size() == 3);
            $assert(q.is_full() == 0);
            $assert(q.front() == 0);
            $assert(q.back() == 2);
            x = q.pop_front();
            $assert(x == 0);
            $assert(q.pop_back() == 2);
            q.drop_back();
            $assert(q.is_empty() == 1);

            // drop and clear
            q.push_back(3);
            q.push_back(4);
            q.drop_front();
            $assert(q.front() == 4);
            q.clear();
            $assert(q.size() == 0);

            // reading an empty queue returns 0 for a 2-state element
            q.push_back(5);
            x = q.pop_front();
            x = q.pop_front();
            $assert(x == 0);
            x = 6;
            x = q.front();
            $assert(x == 0);
            q.drop_front();
            q.drop_back();
            $assert(q.size() == 0);

            // a bounded queue drops the pushed value when full
            b.push_back(1);
            b.push_back(2);
            $assert(b.is_full() == 1);
            b.push_back(3);
            b.push_front(4);
            $assert(b.size() == 2);
            $assert(b.pop_front() == 1);
            $assert(b.pop_front() == 2);
            $assert(b.is_full() == 0);

            // the pushed value is evaluated in the element width
            a = 200;
            b.push_back(a + 100);
            $assert(b.pop_front() == 44);

            // signed, wide and struct elements
            s.push_back(-3);
            n = s.pop_front();
            $assert(n == -3);
            w.push_back(100'h8_0000_0000_0000_0000_0000_0001);
            z = w.pop_front();
            $assert(z == 100'h8_0000_0000_0000_0000_0000_0001);
            v.a = 4'ha;
            v.b = 8'hbc;
            p.push_back(v);
            v = 0;
            v = p.pop_front();
            $assert(v.a == 4'ha && v.b == 8'hbc);
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let result = run_queue_tb(code, "test_queue", &config);
        assert_eq!(
            result,
            TestResult::Pass,
            "jit={}, 4state={}",
            config.use_jit,
            config.use_4state
        );
    }
}

fn runtime_args_config(config: &Config, args: &[&str]) -> Config {
    let mut config = config.clone();
    config.runtime_args = std::sync::Arc::new(
        args.iter()
            .map(|x| crate::runtime_arg::RuntimeArg::parse(x))
            .collect(),
    );
    config
}

#[test]
fn tb_runtime_args_native() {
    let code = r#"
    #[test(test_args)]
    module test_args {
        var args: $tb::runtime_args;
        var name: string;
        var mode: string;
        var empty: string;
        var rounds: u32;
        var mask: logic<100>;
        var sval: i8;
        var neg: u8;
        initial {
            $assert(args.exists("VERBOSE") == 1);
            $assert(args.exists("QUIET") == 0);

            rounds = args.get_int("ROUNDS", 2);
            $assert(rounds == 16);
            rounds = args.get_int("MISSING", 2);
            $assert(rounds == 2);
            mask = args.get_int("MASK", 0);
            $assert(mask == 100'hf_0000_0000_0000_0000_0000_0001);
            sval = args.get_int("SMALL", 0);
            $assert(sval == -3);
            neg = args.get_int("SMALL", 0);
            $assert(neg == 8'hfd);
            $assert(args.get_int("ROUNDS", 0) + 1 == 17);

            name = args.get_string("TESTNAME", "basic_test");
            $assert(name == "random=test");
            $assert(name != "basic_test");
            mode = args.get_string("MODE", "basic_test");
            $assert(mode == "basic_test");
            $assert(args.get_string("TESTNAME", "") == "random=test");
            mode = if name == "random=test" ? "matched" : "other";
            $assert(mode == "matched");
            mode = name;
            $assert(mode == "random=test");
            empty = args.get_string("EMPTY", "x");
            $display("[%s][%12s][%-4s]", name, mode, empty);
            $finish();
        }
    }
    "#;
    let args = [
        "VERBOSE",
        "ROUNDS=1",
        "ROUNDS=0x10",
        "MASK=0xf_0000_0000_0000_0000_0000_0001",
        "SMALL=-3",
        "TESTNAME=random=test",
        "EMPTY=",
    ];

    for config in Config::all() {
        let config = runtime_args_config(&config, &args);
        output_buffer::enable();
        let result = run_queue_tb(code, "test_args", &config);
        let output = output_buffer::take();
        assert_eq!(result, TestResult::Pass, "config={config:?}");
        assert_eq!(
            output, "[random=test][ random=test][    ]\n",
            "config={config:?}"
        );
    }
}

#[test]
fn tb_runtime_args_errors() {
    let cases = [
        (
            "x = args.get_int(\"A\", 0);",
            &["A"][..],
            "was given as a flag",
        ),
        (
            "x = args.get_int(\"A\", 0);",
            &["A=abc"][..],
            "is not an integer",
        ),
        (
            "x = args.get_int(\"A\", 0);",
            &["A=256"][..],
            "does not fit 8 bits",
        ),
        (
            "x = args.get_int(\"A\", 0);",
            &["A=-129"][..],
            "does not fit 8 bits",
        ),
        (
            "s = args.get_string(\"A\", \"\");",
            &["A"][..],
            "was given as a flag",
        ),
    ];
    for (stmt, args, expected) in cases {
        let code = format!(
            r#"
            #[test(test_args)]
            module test_args {{
                var args: $tb::runtime_args;
                var x: u8;
                var s: string;
                initial {{
                    x = 0;
                    s = "";
                    {stmt}
                    $display("%d %s", x, s);
                    $finish();
                }}
            }}
            "#
        );
        let config = runtime_args_config(&Config::default(), args);
        let result = run_queue_tb(&code, "test_args", &config);
        match result {
            TestResult::Fail(msg) => assert!(msg.contains(expected), "{stmt}: {msg}"),
            x => panic!("{stmt}: expected a failure, got {x:?}"),
        }
    }
}

#[test]
fn tb_queue_shared_by_initial_blocks() {
    // A queue is shared by the `initial` blocks of a test module.
    let code = r#"
    #[test(test_queue_shared)]
    module test_queue_shared {
        inst clk: $tb::clock_gen;
        var q: $tb::queue::<u32>;

        initial {
            for i in 0..4 {
                q.push_back(i);
                clk.next();
            }
        }

        initial {
            clk.next(8);
            $assert(q.size() == 4);
            for i in 0..4 {
                $assert(q.pop_front() == i);
            }
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let result = run_queue_tb(code, "test_queue_shared", &config);
        assert_eq!(
            result,
            TestResult::Pass,
            "jit={}, 4state={}",
            config.use_jit,
            config.use_4state
        );
    }
}

#[test]
fn tb_queue_four_state() {
    // A 4-state element keeps X/Z, and reading an empty queue returns X.
    let dir = std::env::temp_dir();
    let out_path = dir.join("veryl_test_tb_queue_four_state.txt");
    let out_str = out_path.to_str().unwrap().replace('\\', "\\\\");

    let code = format!(
        r#"
    #[test(test_queue_4state)]
    module test_queue_4state {{
        gen l4_t: type = logic<4>;
        var q: $tb::queue::<l4_t>;
        var f: $tb::file;
        var y: logic<4>;
        initial {{
            f.open("{0}");
            y = q.pop_front();
            f.write("%b\n", y);
            q.push_back(4'b10xz);
            y = q.front();
            f.write("%b\n", y);
            y = q.pop_front() | 4'b0000;
            f.write("%b\n", y);
            f.close();
            $finish();
        }}
    }}
    "#,
        out_str
    );

    for config in Config::all().into_iter().filter(|c| c.use_4state) {
        let _ = std::fs::remove_file(&out_path);
        let result = run_queue_tb(&code, "test_queue_4state", &config);
        assert_eq!(result, TestResult::Pass);
        let content = std::fs::read_to_string(&out_path).unwrap();
        assert_eq!(content, "xxxx\n10xz\n10xx\n", "jit={}", config.use_jit);
    }
    let _ = std::fs::remove_file(&out_path);
}

#[test]
fn tb_file_write_without_open_is_dropped() {
    // write/flush/close on a handle that was never opened are silent no-ops
    // (no panic), matching SystemVerilog's write to an invalid descriptor.
    let code = r#"
    #[test(test_file)]
    module test_file {
        var f: $tb::file;
        initial {
            f.write("dropped %d\n", 8'd1);
            f.flush();
            f.close();
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = match analyze_top(code, &config, "test_file") {
            Ok(ir) => ir,
            Err(_) => continue,
        };
        let mut sim = Simulator::new(ir, None);
        let event_map = build_event_map(&sim.ir);
        let clock_periods = build_clock_periods(&sim.ir.event_statements);
        let initial_stmts = sim.ir.event_statements.get(&Event::Initial);
        if let Some(stmts) = initial_stmts {
            let tb_stmts = convert_initial_to_testbench(stmts, &event_map, &clock_periods, 3);
            // The run completes without panicking; the write is dropped.
            let result = run_testbench(&mut sim, &tb_stmts);
            assert_eq!(result, TestResult::Pass);
        } else {
            panic!("No initial block found");
        }
    }
}

#[test]
fn tb_file_write_keeps_comb_read_only_by_write() {
    // Regression: a value read ONLY by `f.write` must survive dead-variable DCE
    // (default ON). Before the fix, the write's arg signals were not counted as
    // reads, so `cnt`'s driver was dropped and the file recorded a stale value.
    let dir = std::env::temp_dir();
    let out_path = dir.join("veryl_test_tb_file_dce.txt");
    let out_str = out_path.to_str().unwrap().replace('\\', "\\\\");

    let code = format!(
        r#"
    module DceDut (
        clk: input clock,
        rst: input reset,
        cnt: output logic<8>,
    ) {{
        always_ff {{
            if_reset {{ cnt = 0; }}
            else {{ cnt += 1; }}
        }}
    }}

    #[test(test_dce)]
    module test_dce {{
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);
        var f: $tb::file;
        var cnt: logic<8>;
        inst dut: DceDut (clk, rst, cnt);
        // `dbg` is a `let`-bound local (DCE candidate) read ONLY by `f.write` —
        // the exact shape DCE drops if the write's args are not counted as reads.
        let dbg: logic<8> = cnt + 1;
        initial {{
            rst.assert();
            clk.next(5);
            f.open("{0}");
            f.write("%d", dbg);
            f.close();
            $finish();
        }}
    }}
    "#,
        out_str
    );

    for config in Config::all() {
        let _ = std::fs::remove_file(&out_path);
        let ir = match analyze_top(&code, &config, "test_dce") {
            Ok(ir) => ir,
            Err(_) => continue,
        };
        let mut sim = Simulator::new(ir, None);
        let event_map = build_event_map(&sim.ir);
        let clock_periods = build_clock_periods(&sim.ir.event_statements);
        let initial_stmts = sim.ir.event_statements.get(&Event::Initial);
        if let Some(stmts) = initial_stmts {
            let tb_stmts = convert_initial_to_testbench(stmts, &event_map, &clock_periods, 3);
            let result = run_testbench(&mut sim, &tb_stmts);
            assert_eq!(result, TestResult::Pass);
        } else {
            panic!("No initial block found");
        }
        // `dbg` (= cnt + 1) is read only by `f.write`; it must survive DCE.
        // cnt = 5 after 5 cycles, so dbg = 6.
        let content = std::fs::read_to_string(&out_path).unwrap();
        assert_eq!(content.trim(), "6", "config {config:?}");
    }
    let _ = std::fs::remove_file(&out_path);
}

#[test]
fn tb_file_misuse_diagnostics() {
    // `x as $tb::file` is a type error (not a cast target), and `f.open()` with
    // no filename is an arity error — both must be clean diagnostics.
    symbol_table::clear();
    let code = r#"
    #[test(test_misuse)]
    module test_misuse {
        var f: $tb::file;
        let y: bit<32> = 1 as $tb::file;
        initial {
            f.open();
            $finish();
        }
    }
    "#;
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

    assert!(
        errors
            .iter()
            .any(|e| matches!(e, AnalyzerError::MismatchType { .. })),
        "expected a type error for `as $tb::file`, got: {errors:?}"
    );
    assert!(
        errors
            .iter()
            .any(|e| matches!(e, AnalyzerError::MismatchFunctionArity { .. })),
        "expected an arity error for `f.open()`, got: {errors:?}"
    );
}

// Regression: the cond-hoist 1-bit temp was sized without the 4-state
// mask_xz section and overlapped the next comb slot.
#[test]
fn if_in_initial_cond_hoist_temp_4state() {
    let code = r#"
    module Sub (
        clk: input clock,
        rst: input reset,
        din: input logic<4>,
    ) {
        #[allow(unused_variable)]
        var internal_reg: logic<4>;
        always_ff {
            if_reset { internal_reg = 0; }
            else { internal_reg = din + 1; }
        }
    }

    module Top (
        clk: input clock,
        rst: input reset,
        din: input logic<4>,
    ) {
        inst u_sub: Sub (clk, rst, din);
    }

    #[test(cond_hoist_test)]
    module cond_hoist_test {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);

        var din: logic<4>;

        inst dut: Top (clk, rst, din);

        initial {
            rst.assert();
            din = 4'b0001;
            clk.next();
            if din == 4'h1 {
                $display("ok");
            }
            $finish();
        }
    }
    "#;
    for config in Config::all() {
        let ir = match analyze_top(code, &config, "cond_hoist_test") {
            Ok(ir) => ir,
            Err(_) => continue,
        };
        let mut sim = Simulator::new(ir, None);
        let event_map = build_event_map(&sim.ir);
        let clock_periods = build_clock_periods(&sim.ir.event_statements);
        let stmts = sim.ir.event_statements.get(&Event::Initial).unwrap();
        let tb_stmts = convert_initial_to_testbench(stmts, &event_map, &clock_periods, 3);
        let result = run_testbench(&mut sim, &tb_stmts);
        assert_eq!(result, TestResult::Pass, "config: {config:?}");
    }
}

/// The design declares `reset_sync_high` while the project's `reset_type` is
/// left at its default (async low), so the generator must drive the level the
/// DECLARATION asks for; the opposite one holds the design in reset all run.
#[test]
fn tb_reset_gen_follows_the_declared_polarity() {
    let code = r#"
    module SyncHighDut (
        clk: input  clock          ,
        rst: input  reset_sync_high,
        cnt: output logic<32>      ,
    ) {
        var c: logic<32>;
        always_ff {
            if_reset { c = 0; }
            else { c = c + 1; }
        }
        assign cnt = c;
    }
    #[test(test_rst_pol)]
    module test_rst_pol {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen ( clk );
        var cnt: logic<32>;
        inst x: SyncHighDut (clk: clk, rst: rst, cnt: cnt);
        initial {
            rst.assert(4);
            clk.next(10);
            $assert(cnt == 10, "design never left reset: testbench drove the wrong level");
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        // The default (active low) is the opposite of the declaration.
        let ir = match analyze_top(code, &config, "test_rst_pol") {
            Ok(ir) => ir,
            Err(_) => continue,
        };
        let module_name = ir.name.to_string();
        let result = run_native_testbench(ir, None, module_name);
        assert_eq!(
            result.unwrap(),
            TestResult::Pass,
            "tb_reset_gen_follows_the_declared_polarity failed (jit={}, 4state={})",
            config.use_jit,
            config.use_4state,
        );
    }
}

/// The same net seen through the polarity-agnostic `reset` type: a testbench's
/// own `always_ff` must resolve the polarity from the ports the net drives, or
/// it runs opposite to the design — counting through the assertion window and
/// then frozen at its reset value once reset is released.
#[test]
fn tb_own_block_follows_the_net_it_drives() {
    let code = r#"
    module SyncHighDut (
        clk: input  clock          ,
        rst: input  reset_sync_high,
        cnt: output logic<32>      ,
    ) {
        var c: logic<32>;
        always_ff {
            if_reset { c = 0; }
            else { c = c + 1; }
        }
        assign cnt = c;
    }
    #[test(test_tb_block)]
    module test_tb_block {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen ( clk );
        var cnt: logic<32>;
        var own: logic<32>;
        always_ff (clk, rst) {
            if_reset { own = 0; }
            else { own = own + 1; }
        }
        inst x: SyncHighDut (clk: clk, rst: rst, cnt: cnt);
        initial {
            rst.assert(4);
            $assert(own == 0, "testbench block counted through the assertion window");
            clk.next(10);
            $assert(own == 10, "testbench block stayed in reset after release");
            $assert(cnt == 10, "design never left reset");
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        // The default (active low) is the opposite of the declaration, so the
        // two resolutions disagree unless the block follows the net.
        let ir = match analyze_top(code, &config, "test_tb_block") {
            Ok(ir) => ir,
            Err(_) => continue,
        };
        let module_name = ir.name.to_string();
        let result = run_native_testbench(ir, None, module_name);
        assert_eq!(
            result.unwrap(),
            TestResult::Pass,
            "tb_own_block_follows_the_net_it_drives failed (jit={}, 4state={})",
            config.use_jit,
            config.use_4state,
        );
    }
}

/// A testbench write that DRIVES the design must still invalidate the comb:
/// classify `d` clean and the second iteration reads a stale `q`.
#[test]
fn tb_dirty_filter_settles_driving_writes() {
    let code = r#"
    module DriveDut (
        d: input  logic<32>,
        q: output logic<32>,
    ) {
        assign q = d * 3 + 1;
    }
    #[test(test_drive)]
    module test_drive {
        inst clk: $tb::clock_gen;
        var d: logic<32>;
        var q: logic<32>;
        inst x: DriveDut (d: d, q: q);
        initial {
            for i in 0..4 {
                d = i;
                $assert(q == i * 3 + 1, "stale comb: testbench write was not settled");
            }
            clk.next(1);
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = match analyze_top(code, &config, "test_drive") {
            Ok(ir) => ir,
            Err(_) => continue,
        };
        // Negative control: `d` drives the design and `$assert` is a system
        // call, so nothing in this testbench may be classified clean.
        assert_eq!(
            tb_clean_count(code, &config, "test_drive"),
            Some(0),
            "a driving testbench must have no clean statement (jit={}, 4state={})",
            config.use_jit,
            config.use_4state,
        );

        let module_name = ir.name.to_string();
        let result = run_native_testbench(ir, None, module_name);
        assert_eq!(
            result.unwrap(),
            TestResult::Pass,
            "tb_dirty_filter_settles_driving_writes failed (jit={}, 4state={})",
            config.use_jit,
            config.use_4state,
        );
    }
}

/// The other side of the same filter: a testbench that only SAMPLES the design
/// into private variables must not re-settle per statement.
#[test]
fn tb_dirty_filter_skips_private_writes() {
    let code = r#"
    module SampleDut (
        clk: input clock,
        rst: input reset,
        q  : output logic<32>,
    ) {
        var cnt: logic<32>;
        always_ff {
            if_reset { cnt = 0; }
            else { cnt += 1; }
        }
        assign q = cnt;
    }
    #[test(test_sample)]
    module test_sample {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen ( clk );
        var q: logic<32>;
        var a: logic<32>;
        var b: logic<32>;
        var c: logic<32>;
        inst x: SampleDut (clk: clk, rst: rst, q: q);
        initial {
            a = 0;
            b = 0;
            c = 0;
            rst.assert(2);
            for _i in 0..4 {
                a = q;
                b = q;
                c = q;
                $assert(a == b, "sampled copies disagree");
                $assert(b == c, "sampled copies disagree");
                clk.next(1);
            }
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = match analyze_top(code, &config, "test_sample") {
            Ok(ir) => ir,
            Err(_) => continue,
        };
        drop(ir);
        // The sampling assignments write only testbench-private variables, so
        // the filter must prove them.
        let clean_before = tb_clean_count(code, &config, "test_sample").expect("analyzes");
        // A JIT build compiles the three into one chunk, which the filter
        // proves clean from the chunk's own write set — one clean statement
        // covering the same three writes.
        let least = if config.use_jit { 1 } else { 3 };
        assert!(
            clean_before >= least,
            "the sampling writes must be proved private, got {clean_before} \
             (jit={}, 4state={})",
            config.use_jit,
            config.use_4state,
        );

        let ir = match analyze_top(code, &config, "test_sample") {
            Ok(ir) => ir,
            Err(_) => continue,
        };
        let module_name = ir.name.to_string();
        let result = run_native_testbench(ir, None, module_name);
        assert_eq!(
            result.unwrap(),
            TestResult::Pass,
            "tb_dirty_filter_skips_private_writes failed (jit={}, 4state={})",
            config.use_jit,
            config.use_4state,
        );
    }
}

#[test]
fn tb_dirty_filter_bounds_dynamic_write_to_last_element() {
    // `lm_dump` is laid out right before `w_row`, which the comb writes. A
    // dynamically indexed write reaches only up to the last element of
    // `lm_dump`, so the copy must stay clean instead of settling every time.
    let code = r#"
    #[test(test_sample)]
    module test_sample {
        inst clk: $tb::clock_gen;
        var r_line : logic<8>;
        var lm_dump: logic<128> [4, 8];
        var w_row  : logic<128> [4];
        assign w_row = '{default: '0};
        initial {
            r_line = 0;
            for k in 0..8 {
                r_line = k as 8;
                clk.next(1);
                for pe in 0..4 {
                    lm_dump[pe][k] = w_row[pe];
                }
            }
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let clean = tb_clean_count(code, &config, "test_sample").expect("analyzes");
        assert_eq!(
            clean, 3,
            "the copy into the testbench array must be proved private (jit={}, 4state={})",
            config.use_jit, config.use_4state,
        );
    }
}

/// How many testbench statements the tb settle filter proves private, or `None`
/// when the design does not analyze under `config`.
#[track_caller]
fn tb_clean_count(code: &str, config: &Config, top: &str) -> Option<usize> {
    let ir = analyze_top(code, config, top).expect("analyze");
    let sim = Simulator::new(ir, None);
    let event_map = build_event_map(&sim.ir);
    let clock_periods = build_clock_periods(&sim.ir.event_statements);
    let initial_stmts = sim
        .ir
        .event_statements
        .get(&crate::ir::Event::Initial)
        .expect("initial block");
    let tb = convert_initial_to_testbench(initial_stmts, &event_map, &clock_periods, 3);
    Some(crate::tb_dirty::TbDirtyFilter::build(&sim.ir, &tb).clean_count())
}

/// The span table behind that filter must describe an unpacked array as one
/// run, not one span per element: per-element spans are correct but make the
/// table (and the sort over it) scale with total memory depth, which only a
/// design with deep memories exposes.
#[test]
fn tb_dirty_span_table_coalesces_array_elements() {
    const ELEMS: usize = 4096;
    let code = r#"
    module MemDut (
        clk : input  clock,
        rst : input  reset,
        addr: input  logic<12>,
        q   : output logic<32>,
    ) {
        var mem: logic<32> [4096];
        var rd : logic<32>;
        always_ff {
            if_reset { rd = 0; }
            else { rd = mem[addr]; }
        }
        assign q = rd;
    }
    #[test(test_mem)]
    module test_mem {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen ( clk );
        var addr: logic<12>;
        var q   : logic<32>;
        var seen: logic<32>;
        inst x: MemDut (clk: clk, rst: rst, addr: addr, q: q);
        initial {
            addr = 0;
            seen = 0;
            rst.assert(2);
            for _i in 0..4 {
                seen = q;
                clk.next(1);
            }
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = match analyze_top(code, &config, "test_mem") {
            Ok(ir) => ir,
            Err(_) => continue,
        };
        let (ff, comb) = crate::tb_dirty::TbDirtyFilter::span_counts(&ir);
        // A coalesced table is a handful of runs; a bound near ELEMS would
        // also pass a table that only half-coalesced.
        assert!(
            ff + comb < 64,
            "array not coalesced: {ff} ff + {comb} comb spans for {ELEMS} elements \
             (jit={}, 4state={})",
            config.use_jit,
            config.use_4state,
        );
    }
}

/// The runner settles comb before every testbench statement, so a run of them
/// may only be compiled into one chunk when nothing in it writes what the
/// design reads: otherwise the statements after the write would keep reading
/// the pre-settle value.
#[test]
fn tb_chunk_does_not_outrun_the_settle() {
    let scalar = r#"
    module Dut (
        d: input  logic<32>,
        q: output logic<32>,
    ) {
        assign q = d * 3 + 1;
    }
    #[test(test_drive_then_sample)]
    module test_drive_then_sample {
        inst clk: $tb::clock_gen;
        var d: logic<32>;
        var q: logic<32>;
        var s: logic<32>;
        inst x: Dut (d: d, q: q);
        initial {
            d = 0;
            for i in 0..4 {
                d = i;
                // Reads `q`, which `d` drives — so this may not join `d`'s
                // chunk, or it would sample the previous iteration's value.
                s = q;
                $assert(s == i * 3 + 1, "sampled a stale design output");
                clk.next(1);
            }
            $finish();
        }
    }
    "#;
    // The same hazard through an array the design indexes at runtime, where
    // the write names one element rather than the whole variable.
    let array = r#"
    module ArrayDut (
        idx: input  logic<2>,
        mem: input  logic<4, 32>,
        q:   output logic<32>,
    ) {
        assign q = mem[idx];
    }
    #[test(test_drive_then_sample)]
    module test_drive_then_sample {
        inst clk: $tb::clock_gen;
        var mem: logic<4, 32>;
        var idx: logic<2>;
        var q: logic<32>;
        var s: logic<32>;
        inst x: ArrayDut (idx: idx, mem: mem, q: q);
        initial {
            mem = '0;
            idx = 1;
            for i in 0..4 {
                mem[1] = i;
                s = q;
                $assert(s == i, "sampled a stale design output");
                clk.next(1);
            }
            $finish();
        }
    }
    "#;

    for (code, config) in [scalar, array]
        .into_iter()
        .flat_map(|c| Config::all().into_iter().map(move |cfg| (c, cfg)))
    {
        let ir = match analyze_top(code, &config, "test_drive_then_sample") {
            Ok(ir) => ir,
            Err(_) => continue,
        };
        let mut sim = Simulator::new(ir, None);
        let event_map = build_event_map(&sim.ir);
        let clock_periods = build_clock_periods(&sim.ir.event_statements);
        let stmts = sim
            .ir
            .event_statements
            .get(&Event::Initial)
            .unwrap()
            .clone();
        let tb = convert_initial_to_testbench(&stmts, &event_map, &clock_periods, 3);
        assert_eq!(
            run_testbench(&mut sim, &tb),
            TestResult::Pass,
            "config={config:?}"
        );
    }
}

/// Each `initial` block of a test module keeps its own statement list and
/// runs as its own process; at one instant they run in declaration order.
#[test]
fn initial_blocks_are_separate_processes() {
    let code = r#"
    module Counter (
        i_clk: input clock,
        i_rst: input reset,
        o_cnt: output logic<8>,
    ) {
        always_ff {
            if_reset {
                o_cnt = 0;
            } else {
                o_cnt = o_cnt + 1;
            }
        }
    }

    #[test(test_two_initials)]
    module test_two_initials {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen (clk);
        var o_cnt: logic<8>;
        var seen : logic<8>;
        inst dut: Counter (i_clk: clk, i_rst: rst, o_cnt);

        initial {
            seen = 8'd7;
            rst.assert();
        }

        initial {
            $assert(seen == 8'd7, "the first block runs first");
            clk.next(8);
            $assert(o_cnt == 8'd5, "eight shared edges, three of them in reset");
            $finish();
        }
    }
    "#;
    for config in Config::all() {
        let ir = analyze_top(code, &config, "test_two_initials")
            .unwrap_or_else(|x| panic!("build failed for {config:?}: {x:?}"));
        assert!(ir.event_statements.contains_key(&Event::Initial));
        assert!(ir.event_statements.contains_key(&Event::InitialBlock(1)));
        let module_name = ir.name.to_string();
        assert_eq!(
            run_native_testbench(ir, None, module_name).unwrap(),
            TestResult::Pass,
            "config: {config:?}"
        );
    }
}

/// A block that ends at once (a nested `$readmemh` initial, say) leaves the
/// other process to take every later edge on its own, reset window included.
#[test]
fn an_early_ending_process_leaves_the_edges_to_the_survivor() {
    let code = r#"
    module Counter (
        i_clk: input clock,
        i_rst: input reset,
        o_cnt: output logic<8>,
    ) {
        always_ff {
            if_reset {
                o_cnt = 0;
            } else {
                o_cnt = o_cnt + 1;
            }
        }
    }

    #[test(test_early_end)]
    module test_early_end {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen (clk);
        var o_cnt: logic<8>;
        var seen : logic<8>;
        inst dut: Counter (i_clk: clk, i_rst: rst, o_cnt);

        initial {
            seen = 8'd7;
        }

        initial {
            rst.assert();
            clk.next(8);
            $assert(seen == 8'd7, "the first block ran");
            $assert(o_cnt == 8'd8, "eleven edges, three of them in reset: %d", o_cnt);
            $finish();
        }
    }
    "#;
    for config in Config::all() {
        let ir = analyze_top(code, &config, "test_early_end")
            .unwrap_or_else(|x| panic!("build failed for {config:?}: {x:?}"));
        let module_name = ir.name.to_string();
        assert_eq!(
            run_native_testbench(ir, None, module_name).unwrap(),
            TestResult::Pass,
            "config: {config:?}"
        );
    }
}

/// Two generators due at the same instant fire in one step: each domain
/// reads the other's pre-edge value, so a swap swaps.
#[test]
fn simultaneous_clock_edges_fire_as_one_step() {
    let code = r#"
    module Swap (
        clk_a: input 'ca clock,
        clk_b: input 'cb clock,
        rst: input '_ reset_sync_high,
        oa: output 'ca logic,
        ob: output 'cb logic,
    ) {
        var a_r: 'ca logic;
        var b_r: 'cb logic;
        unsafe (cdc) {
            always_ff (clk_a, rst) {
                if_reset {
                    a_r = 1;
                } else {
                    a_r = b_r;
                }
            }
        }
        unsafe (cdc) {
            always_ff (clk_b, rst) {
                if_reset {
                    b_r = 0;
                } else {
                    b_r = a_r;
                }
            }
        }
        assign oa = a_r;
        assign ob = b_r;
    }

    #[test(test_swap)]
    module test_swap {
        inst ga: $tb::clock_gen;
        inst gb: $tb::clock_gen;
        inst rst: $tb::reset_gen (clk: ga);
        var oa: 'ca logic;
        var ob: 'cb logic;
        inst dut: Swap (clk_a: ga, clk_b: gb, rst, oa, ob);

        initial {
            rst.assert(2);
            ga.next(1);
        }

        initial {
            gb.next(3);
            $assert(oa == 0, "a took b's pre-edge value: oa=%d", oa);
            $assert(ob == 1, "b took a's pre-edge value: ob=%d", ob);
        }
    }
    "#;
    for config in Config::all() {
        let ir = match analyze_top(code, &config, "test_swap") {
            Ok(ir) => ir,
            Err(x) => panic!("build failed for {config:?}: {x:?}"),
        };
        let module_name = ir.name.to_string();
        assert_eq!(
            run_native_testbench(ir, None, module_name).unwrap(),
            TestResult::Pass,
            "config: {config:?}"
        );
    }
}

/// Two processes waiting on one clock count the same edges, and the ones
/// released at an instant run in declaration order.
#[test]
fn processes_share_a_clock_and_run_in_order() {
    let code = r#"
    module Counter (
        i_clk: input clock,
        i_rst: input reset,
        o_cnt: output logic<8>,
    ) {
        always_ff {
            if_reset {
                o_cnt = 0;
            } else {
                o_cnt = o_cnt + 1;
            }
        }
    }

    #[test(test_shared_clock)]
    module test_shared_clock {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen (clk);
        var o_cnt: logic<8>;
        var seen : logic;
        inst dut: Counter (i_clk: clk, i_rst: rst, o_cnt);

        initial {
            seen = 0;
            rst.assert();
            clk.next(5);
            seen = 1;
        }

        initial {
            clk.next(8);
            $assert(seen == 1, "the first process ran first at this instant");
            $assert(o_cnt == 8'd5, "eight shared edges, three of them in reset: %d", o_cnt);
            $finish();
        }
    }
    "#;
    for config in Config::all() {
        let ir = match analyze_top(code, &config, "test_shared_clock") {
            Ok(ir) => ir,
            Err(x) => panic!("build failed for {config:?}: {x:?}"),
        };
        let module_name = ir.name.to_string();
        assert_eq!(
            run_native_testbench(ir, None, module_name).unwrap(),
            TestResult::Pass,
            "config: {config:?}"
        );
    }
}

/// A process resuming later than another clock's edges must see those edges
/// taken first: candidates are ordered by time, not by kind.
#[test]
fn slow_clock_process_resumes_after_the_fast_clock_edges() {
    let code = r#"
    module Counter (
        i_clk: input clock,
        i_rst: input reset,
        o_cnt: output logic<8>,
    ) {
        always_ff {
            if_reset {
                o_cnt = 0;
            } else {
                o_cnt = o_cnt + 1;
            }
        }
    }

    #[test(test_slow_fast)]
    module test_slow_fast {
        inst ga: $tb::clock_gen #(period: 10);
        inst gb: $tb::clock_gen #(period: 2);
        inst rst: $tb::reset_gen (clk: gb);
        var cnt: logic<8>;
        inst dut: Counter (i_clk: gb, i_rst: rst, o_cnt: cnt);

        initial {
            rst.assert(1);
            gb.next(4);
        }

        initial {
            ga.next(1);
            $assert(cnt == 8'd4, "four fast edges before the slow process resumed: %d", cnt);
            $finish();
        }
    }
    "#;
    for config in Config::all() {
        let ir = match analyze_top(code, &config, "test_slow_fast") {
            Ok(ir) => ir,
            Err(x) => panic!("build failed for {config:?}: {x:?}"),
        };
        let module_name = ir.name.to_string();
        assert_eq!(
            run_native_testbench(ir, None, module_name).unwrap(),
            TestResult::Pass,
            "config: {config:?}"
        );
    }
}

#[test]
fn nested_test_module_drives_its_own_clock_and_reset() {
    // Each instance runs its own `$tb` clock and reset under the same
    // instance names, and counts only its own edges.
    let code = r#"
    #[test(harness)]
    module harness #(
        param N: u32 = 3,
    ) {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);

        var cnt: logic<32>;

        always_ff (clk, rst) {
            if_reset { cnt = 0; }
            else { cnt += 1; }
        }

        initial {
            rst.assert();
            clk.next(N);
            $assert(cnt == N, "nested clock");
        }
    }

    #[test(top)]
    module top {
        inst u1: harness #(N: 5);
        inst u2: harness #(N: 7);
    }
    "#;

    for config in Config::all() {
        let ir = analyze_top(code, &config, "top").unwrap();
        let module_name = ir.name.to_string();
        let result = run_native_testbench(ir, None, module_name);
        assert_eq!(result.unwrap(), TestResult::Pass, "config: {config:?}");
    }
}

#[test]
fn twice_nested_test_modules_drive_their_own_clocks() {
    // Handle names accumulate the instance path at each boundary.
    let code = r#"
    #[test(harness)]
    module harness #(
        param N: u32 = 3,
    ) {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);

        var cnt: logic<32>;

        always_ff (clk, rst) {
            if_reset { cnt = 0; }
            else { cnt += 1; }
        }

        initial {
            rst.assert();
            clk.next(N);
            $assert(cnt == N, "innermost clock");
        }
    }

    #[test(mid)]
    module mid {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);

        var cnt: logic<32>;

        always_ff (clk, rst) {
            if_reset { cnt = 0; }
            else { cnt += 1; }
        }

        inst h: harness #(N: 5);

        initial {
            rst.assert();
            clk.next(4);
            $assert(cnt == 4, "middle clock");
        }
    }

    #[test(top)]
    module top {
        inst u1: mid;
        inst u2: mid;
    }
    "#;

    for config in Config::all() {
        let ir = analyze_top(code, &config, "top").unwrap();
        let module_name = ir.name.to_string();
        let result = run_native_testbench(ir, None, module_name);
        assert_eq!(result.unwrap(), TestResult::Pass, "config: {config:?}");
    }
}

#[test]
fn reset_assert_takes_edges_of_a_clock_never_advanced() {
    // The reset window clocks `clk` although no `clk.next()` names it.
    let code = r#"
    #[test(harness)]
    module harness {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);

        var d: logic<8>;
        var q: logic<8>;

        always_ff (clk) {
            q = d;
        }

        initial {
            d = 8'h5a;
            rst.assert(clk, 1);
            $assert(q == 8'h5a, "edge in reset");
        }
    }

    #[test(top)]
    module top {
        inst u: harness;
    }
    "#;

    for config in Config::all() {
        for top in ["harness", "top"] {
            let ir = analyze_top(code, &config, top).unwrap();
            let module_name = ir.name.to_string();
            let result = run_native_testbench(ir, None, module_name);
            assert_eq!(
                result.unwrap(),
                TestResult::Pass,
                "{top}, config: {config:?}"
            );
        }
    }
}

#[test]
fn nested_test_module_reset_starts_deasserted() {
    // Before its first assert, a nested testbench reset reads deasserted,
    // as the same module's reset does when it runs as the top.
    let code = r#"
    #[test(harness)]
    module harness {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen(clk);

        var state: logic<8>;

        always_ff (clk, rst) {
            if_reset { state = 1; }
            else { state = 2; }
        }

        initial {
            clk.next();
            $assert(state == 2, "not in reset");
        }
    }

    #[test(top)]
    module top {
        inst u: harness;
    }
    "#;

    for mut config in Config::all() {
        config.abstract_reset_active_high = false;
        for top in ["harness", "top"] {
            let ir = analyze_top(code, &config, top).unwrap();
            let module_name = ir.name.to_string();
            let result = run_native_testbench(ir, None, module_name);
            assert_eq!(
                result.unwrap(),
                TestResult::Pass,
                "{top}, config: {config:?}"
            );
        }
    }
}

const START_COUNTER: &str = r#"
    module Counter (
        i_clk: input clock,
        i_rst: input reset,
        o_cnt: output logic<8>,
    ) {
        always_ff {
            if_reset {
                o_cnt = 0;
            } else {
                o_cnt = o_cnt + 1;
            }
        }
    }
"#;

#[track_caller]
fn run_start_tb(code: &str, top: &str, config: &Config) -> TestResult {
    let code = format!("{START_COUNTER}{code}");
    let ir = analyze_top(&code, config, top)
        .unwrap_or_else(|x| panic!("build failed for {config:?}: {x:?}"));
    let module_name = ir.name.to_string();
    run_native_testbench(ir, None, module_name).unwrap()
}

/// `clk.start()` returns at once and the clock runs free: a later
/// `clk.next(N)` waits for N of its edges, whether the process waiting is
/// the one that started it or another one, and the edges are not doubled.
/// Up to the limit given to `start`, the run passes.
#[test]
fn started_clock_is_waited_on_by_next() {
    let single = r#"
    #[test(test_start)]
    module test_start {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen (clk);
        var o_cnt: logic<8>;
        inst dut: Counter (i_clk: clk, i_rst: rst, o_cnt);

        initial {
            clk.start(8);
            rst.assert();
            clk.next(5);
            $assert(o_cnt == 8'd5, "eight edges, three of them in reset: %d", o_cnt);
            $finish();
        }
    }
    "#;
    let shared = r#"
    #[test(test_start)]
    module test_start {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen (clk);
        var o_cnt: logic<8>;
        inst dut: Counter (i_clk: clk, i_rst: rst, o_cnt);

        initial {
            rst.assert();
            clk.start();
        }

        initial {
            clk.next(8);
            $assert(o_cnt == 8'd5, "eight shared edges, three of them in reset: %d", o_cnt);
            clk.next(4);
            $assert(o_cnt == 8'd9, "the clock kept running after its process ended: %d", o_cnt);
            $finish();
        }
    }
    "#;
    for code in [single, shared] {
        for config in Config::all() {
            assert_eq!(
                run_start_tb(code, "test_start", &config),
                TestResult::Pass,
                "config: {config:?}\n{code}"
            );
        }
    }
}

/// A started clock taking more edges than the limit given to `start` fails
/// the test, whether a process waits on it, it runs free after every process
/// has ended, or another process started it.
#[test]
fn started_clock_exceeding_its_limit_fails() {
    let waiting = r#"
    #[test(test_start)]
    module test_start {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen (clk);
        var o_cnt: logic<8>;
        inst dut: Counter (i_clk: clk, i_rst: rst, o_cnt);

        initial {
            clk.start(8);
            rst.assert();
            clk.next(6);
            $finish();
        }
    }
    "#;
    let free = r#"
    #[test(test_start)]
    module test_start {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen (clk);
        var o_cnt: logic<8>;
        inst dut: Counter (i_clk: clk, i_rst: rst, o_cnt);

        initial {
            rst.assert();
            clk.start(8);
        }
    }
    "#;
    let other = r#"
    #[test(test_start)]
    module test_start {
        inst clk: $tb::clock_gen;
        inst rst: $tb::reset_gen (clk);
        var o_cnt: logic<8>;
        inst dut: Counter (i_clk: clk, i_rst: rst, o_cnt);

        initial {
            clk.start(8);
        }

        initial {
            rst.assert();
            clk.next(6);
            $finish();
        }
    }
    "#;
    for code in [waiting, free, other] {
        for config in Config::all() {
            let result = run_start_tb(code, "test_start", &config);
            let TestResult::Fail(msg) = &result else {
                panic!("expected failure for {config:?}, got {result:?}\n{code}");
            };
            assert!(
                msg.contains("clock `clk` exceeded the cycle limit of 8 set by `start`"),
                "unexpected message for {config:?}: {msg}\n{code}"
            );
        }
    }
}

/// A process that started one clock and then waits on another hands the
/// started clock over to the scheduler, which keeps it running alongside.
#[test]
fn started_clock_runs_beside_a_clock_waited_on() {
    let code = r#"
    module DualCounter (
        clk_a: input  'a clock    ,
        rst_a: input  'a reset    ,
        clk_b: input  'b clock    ,
        rst_b: input  'b reset    ,
        cnt_a: output 'a logic<8> ,
        cnt_b: output 'b logic<8> ,
    ) {
        always_ff (clk_a, rst_a) {
            if_reset { cnt_a = 0; }
            else     { cnt_a += 1; }
        }
        always_ff (clk_b, rst_b) {
            if_reset { cnt_b = 0; }
            else     { cnt_b += 1; }
        }
    }

    #[test(test_start)]
    module test_start {
        inst ga: $tb::clock_gen #(period: 10);
        inst gb: $tb::clock_gen #(period: 2);
        inst ra: $tb::reset_gen (clk: ga);
        inst rb: $tb::reset_gen (clk: gb);
        var cnt_a: logic<8>;
        var cnt_b: logic<8>;
        inst dut: DualCounter (
            clk_a: ga, rst_a: ra, clk_b: gb, rst_b: rb, cnt_a, cnt_b,
        );

        initial {
            ra.assert(1);
            rb.assert(1);
            // ga runs free from t=12: edges at 12 and 22 while gb takes its
            // ten edges from 12 to 30.
            ga.start();
            gb.next(10);
            $assert(cnt_a == 8'd2, "cnt_a: %d", cnt_a);
            $assert(cnt_b == 8'd10, "cnt_b: %d", cnt_b);
            $finish();
        }
    }
    "#;
    for config in Config::all() {
        assert_eq!(
            run_start_tb(code, "test_start", &config),
            TestResult::Pass,
            "config: {config:?}"
        );
    }
}

// `&&`, `||` and `?:` must not run the function calls of the operand they skip.
#[test]
fn tb_short_circuit_skips_calls() {
    let code = r#"
    #[test(test_short_circuit)]
    module test_short_circuit {
        var cnt : u32  ;
        var flag: bbool;
        var x   : u32  ;

        function f() -> bbool {
            cnt += 1;
            return true;
        }

        initial {
            flag = false;

            cnt = 0;
            if flag && f() { x = 1; }
            $assert(cnt == 0, "&& ran its rhs: %d", cnt);

            cnt = 0;
            if !flag || f() { x = 2; }
            $assert(cnt == 0, "|| ran its rhs: %d", cnt);

            cnt = 0;
            x   = if flag ? f() : 0;
            $assert(cnt == 0, "?: ran the untaken true arm: %d", cnt);

            cnt = 0;
            x   = if !flag ? 0 : f();
            $assert(cnt == 0, "?: ran the untaken false arm: %d", cnt);

            // nested: the outer lhs is false, so the whole rhs is skipped
            cnt = 0;
            if flag && (!flag || f()) { x = 3; }
            $assert(cnt == 0, "nested ran: %d", cnt);

            // ternary inside &&
            cnt = 0;
            if flag && (if flag ? f() : f()) { x = 4; }
            $assert(cnt == 0, "ternary in && ran: %d", cnt);

            // the taken side still runs, exactly once
            cnt = 0;
            if !flag && f() { x = 5; }
            $assert(cnt == 1 && x == 5, "&& taken: cnt=%d x=%d", cnt, x);

            cnt = 0;
            if flag || f() { x = 6; }
            $assert(cnt == 1 && x == 6, "|| taken: cnt=%d x=%d", cnt, x);

            cnt = 0;
            x   = if flag ? 0 : f() as u32 + 7;
            $assert(cnt == 1 && x == 8, "?: taken: cnt=%d x=%d", cnt, x);

            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = match analyze_top(code, &config, "test_short_circuit") {
            Ok(ir) => ir,
            Err(x) => panic!("build failed for {config:?}: {x:?}"),
        };
        let module_name = ir.name.to_string();
        assert_eq!(
            run_native_testbench(ir, None, module_name).unwrap(),
            TestResult::Pass,
            "config: {config:?}"
        );
    }
}

// A call on the taken side that writes the guard must not change which side
// was taken, nor the result.
#[test]
fn tb_short_circuit_guard_is_read_once() {
    let code = r#"
    #[test(test_short_circuit)]
    module test_short_circuit {
        var flag: bbool;
        var n_yes: u32  ;
        var n_no : u32  ;
        var x    : u32  ;
        var b    : bbool;

        function yes() -> u32 {
            flag  =  false;
            n_yes += 1;
            return 1;
        }

        function no() -> u32 {
            n_no += 1;
            return 2;
        }

        function clear() -> bbool {
            flag = false;
            return true;
        }

        initial {
            flag  = true;
            n_yes = 0;
            n_no  = 0;
            x     = if flag ? yes() : no();
            $assert(x == 1 && n_yes == 1 && n_no == 0, "?: x=%d yes=%d no=%d", x, n_yes, n_no);

            flag = true;
            b    = flag && clear();
            $assert(b, "&& saw the guard its rhs cleared");

            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = match analyze_top(code, &config, "test_short_circuit") {
            Ok(ir) => ir,
            Err(x) => panic!("build failed for {config:?}: {x:?}"),
        };
        let module_name = ir.name.to_string();
        assert_eq!(
            run_native_testbench(ir, None, module_name).unwrap(),
            TestResult::Pass,
            "config: {config:?}"
        );
    }
}

// An X left operand decides neither `&&` nor `||`, so both run their right
// operand.
#[test]
fn tb_short_circuit_unknown_lhs_runs_rhs() {
    let code = r#"
    #[test(test_short_circuit)]
    module test_short_circuit {
        var c  : logic;
        var cnt: u32  ;
        var x  : logic;

        function f() -> logic {
            cnt += 1;
            return 0;
        }

        initial {
            c   = 'x;
            cnt = 0;
            x   = c && f();
            $assert(cnt == 1 && x == 0, "&& cnt=%d x=%b", cnt, x);

            cnt = 0;
            x   = c || f();
            $assert(cnt == 1, "|| cnt=%d", cnt);

            $finish();
        }
    }
    "#;

    for config in Config::all().into_iter().filter(|c| c.use_4state) {
        let ir = match analyze_top(code, &config, "test_short_circuit") {
            Ok(ir) => ir,
            Err(x) => panic!("build failed for {config:?}: {x:?}"),
        };
        let module_name = ir.name.to_string();
        assert_eq!(
            run_native_testbench(ir, None, module_name).unwrap(),
            TestResult::Pass,
            "config: {config:?}"
        );
    }
}

// Calls guarded by a short-circuit in a combinational assignment follow
// their guard as it changes.
#[test]
fn tb_short_circuit_in_comb() {
    let code = r#"
    #[test(test_short_circuit)]
    module test_short_circuit {
        inst clk: $tb::clock_gen;
        var c: logic   ;
        var a: logic<8>;
        var b: logic<8>;
        var o: logic<8>;

        function inc(v: input logic<8>) -> logic<8> {
            return v + 1;
        }

        function dec(v: input logic<8>) -> logic<8> {
            return v - 1;
        }

        assign o = if c ? inc(a) : dec(b);

        initial {
            a = 10;
            b = 20;
            c = 1;
            clk.next(1);
            $assert(o == 11, "o=%d", o);
            c = 0;
            clk.next(1);
            $assert(o == 19, "o=%d", o);
            a = 30;
            b = 40;
            clk.next(1);
            $assert(o == 39, "o=%d", o);
            c = 1;
            clk.next(1);
            $assert(o == 31, "o=%d", o);
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = match analyze_top(code, &config, "test_short_circuit") {
            Ok(ir) => ir,
            Err(x) => panic!("build failed for {config:?}: {x:?}"),
        };
        let module_name = ir.name.to_string();
        assert_eq!(
            run_native_testbench(ir, None, module_name).unwrap(),
            TestResult::Pass,
            "config: {config:?}"
        );
    }
}

#[test]
fn tb_short_circuit_skipped_local_does_not_accumulate() {
    let code = r#"
    #[test(test_short_circuit)]
    module test_short_circuit {
        var flag: bbool;
        var y   : u32  ;

        function f(x: input u32) -> u32 {
            var acc: u32;
            acc = acc + x;
            return acc;
        }

        initial {
            for i in 0..6 {
                flag = i == 5;
                y    = if flag ? f(1) : 0;
            }
            $assert(y == 1, "skipped calls left acc behind: y=%d", y);
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = match analyze_top(code, &config, "test_short_circuit") {
            Ok(ir) => ir,
            Err(x) => panic!("build failed for {config:?}: {x:?}"),
        };
        let module_name = ir.name.to_string();
        assert_eq!(
            run_native_testbench(ir, None, module_name).unwrap(),
            TestResult::Pass,
            "config: {config:?}"
        );
    }
}

#[test]
fn tb_short_circuit_skipped_partial_and_branch_locals_do_not_accumulate() {
    let code = r#"
    #[test(test_short_circuit)]
    module test_short_circuit {
        var flag: bbool;
        var y   : u8   ;
        var z   : u32  ;
        var w   : u32  ;
        var v   : u32  ;

        function part(x: input u8) -> u8 {
            var acc: u8;
            acc[3:0] = x[3:0];
            acc[7:4] = acc[7:4] + 1;
            return acc;
        }

        function one_arm(x: input u32, c: input bbool) -> u32 {
            var acc: u32;
            if c {
                acc = 0;
            }
            acc = acc + x;
            return acc;
        }

        function no_default(x: input u32, s: input logic<2>) -> u32 {
            var acc: u32;
            case s {
                2'd0: acc = 0;
                2'd1: acc = 1;
            }
            acc = acc + x;
            return acc;
        }

        function covered(x: input u8, s: input logic<2>) -> u8 {
            var t: u8;
            var r: u8;
            t[7:4] = x[3:0];
            t[3:0] = x[7:4];
            if x[0] {
                r = t;
            } else {
                r = ~t;
            }
            case s {
                2'd0   : r = r + 1;
                default: r = r - 1;
            }
            return r;
        }

        initial {
            for i in 0..6 {
                flag = i == 5;
                y    = if flag ? part(8'h01) : 0;
                z    = if flag ? one_arm(1, 0) : 0;
                w    = if flag ? no_default(1, 2'd3) : 0;
            }
            $assert(y == 8'h11, "partial write: y=%h", y);
            $assert(z == 1, "one-armed if: z=%d", z);
            $assert(w == 1, "case without default: w=%d", w);
            flag = 1;
            v    = if flag ? covered(8'h12, 2'd0) + covered(8'h35, 2'd1) : 0;
            $assert(v == 32'h131, "covered locals: v=%h", v);
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = match analyze_top(code, &config, "test_short_circuit") {
            Ok(ir) => ir,
            Err(x) => panic!("build failed for {config:?}: {x:?}"),
        };
        let module_name = ir.name.to_string();
        assert_eq!(
            run_native_testbench(ir, None, module_name).unwrap(),
            TestResult::Pass,
            "config: {config:?}"
        );
    }
}

#[test]
fn tb_short_circuit_skipped_call_leaves_no_return_value() {
    let code = r#"
    #[test(test_short_circuit)]
    module test_short_circuit {
        var flag: bbool;
        var k   : bbool;
        var y   : u32  ;
        var z   : bbool;

        function f(c: input bbool) -> u32 {
            if c {
                return 7;
            }
        }

        function g(c: input bbool) -> bbool {
            if c {
                return 1;
            }
        }

        initial {
            for i in 0..6 {
                flag = i == 5;
                k    = i != 5;
                y    = if flag ? f(k) : 0;
                z    = flag && g(k);
            }
            $assert(y == 0, "ternary: y=%d", y);
            $assert(z == 0, "logical and: z=%d", z);
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = match analyze_top(code, &config, "test_short_circuit") {
            Ok(ir) => ir,
            Err(x) => panic!("build failed for {config:?}: {x:?}"),
        };
        let module_name = ir.name.to_string();
        assert_eq!(
            run_native_testbench(ir, None, module_name).unwrap(),
            TestResult::Pass,
            "config: {config:?}"
        );
    }
}

#[test]
fn tb_short_circuit_skips_dynamic_loop() {
    let code = r#"
    #[test(test_short_circuit)]
    module test_short_circuit {
        var n: u32;
        var y: u32;

        function g(m: input u32) -> u32 {
            var s: u32;
            s = 0;
            for i in 0..m {
                s = i + 1;
            }
            return s;
        }

        // An unguarded call would run 2^32 - 1 iterations.
        initial {
            n = 32'hFFFF_FFFF;
            y = if n <: 4 ? g(n) : 0;
            $assert(y == 0, "y=%d", y);
            $finish();
        }
    }
    "#;

    for config in Config::all() {
        let ir = match analyze_top(code, &config, "test_short_circuit") {
            Ok(ir) => ir,
            Err(x) => panic!("build failed for {config:?}: {x:?}"),
        };
        let module_name = ir.name.to_string();
        assert_eq!(
            run_native_testbench(ir, None, module_name).unwrap(),
            TestResult::Pass,
            "config: {config:?}"
        );
    }
}

/// Every segment of a signal's path is a scope in the dump, so an instance in
/// a generate block is told apart from its siblings in the other blocks.
#[test]
fn wave_dump_scopes_generate_blocks() {
    let code = r#"
    interface Bus {
        var data: logic<8>;
    }
    module Sub #(
        param V: u32 = 0,
    ) (
        o: output logic<8>,
    ) {
        assign o = V as 8;
    }
    module Top (
        o: output logic<8> [4],
        p: output logic<8>    ,
        q: output logic<8>    ,
        r: output logic<16>   ,
    ) {
        for i in 0..2 :g {
            let w: logic<8> = i as 8;
            assign r[i * 8+:8] = w;
            for j in 0..2 :h {
                inst u: Sub #(V: i * 2 + j) (o: o[i * 2 + j]);
            }
        }
        if 1 == 1 :c {
            inst u: Sub #(V: 5) (o: p);
        }
        inst bus: Bus;
        inst u: Sub #(V: 6) (o: bus.data);
        assign q = bus.data;
    }
    "#;

    let expected = [
        ("Top.q", 6),
        ("Top.bus.data", 6),
        ("Top.g[1].w", 1),
        ("Top.g[0].h[0].u.o", 0),
        ("Top.g[0].h[1].u.o", 1),
        ("Top.g[1].h[0].u.o", 2),
        ("Top.g[1].h[1].u.o", 3),
        ("Top.c.u.o", 5),
        ("Top.u.o", 6),
    ];

    for fst in [false, true] {
        let path = format!(
            "{}/veryl_wave_scopes_{}.{}",
            std::env::temp_dir().display(),
            std::process::id(),
            if fst { "fst" } else { "vcd" },
        );
        use crate::wave_dumper::WaveDumper;
        let dumper = if fst {
            WaveDumper::new_fst(&path)
        } else {
            WaveDumper::new_vcd(Box::new(std::fs::File::create(&path).unwrap()))
        };
        // 4-state leaves out the passes that `--wave` turns off.
        let config = Config {
            use_4state: true,
            ..Default::default()
        };
        let mut sim = Simulator::new(analyze(code, &config), Some(dumper));
        // An FST of a single time step has no time table to read back.
        for _ in 0..2 {
            sim.step(&Event::clock(VarId::SYNTHETIC));
            sim.time += 1;
        }
        drop(sim);

        let mut wave = wellen::simple::read(&path).expect("failed to read the dump");
        let hier = wave.hierarchy();
        let scopes: Vec<String> = hier.all_scopes().map(|x| hier[x].full_name(hier)).collect();
        for scope in ["Top.g[0].h[0].u", "Top.g[1].h[1].u", "Top.c.u", "Top.bus"] {
            let n = scopes.iter().filter(|x| *x == scope).count();
            assert_eq!(n, 1, "{scope} fst={fst}: {scopes:?}");
        }
        let mut names: Vec<String> = hier.all_vars().map(|x| hier[x].full_name(hier)).collect();
        let vars: Vec<_> = expected
            .iter()
            .map(|(name, value)| {
                let var = hier
                    .all_vars()
                    .find(|x| hier[*x].full_name(hier) == *name)
                    .unwrap_or_else(|| panic!("{name} fst={fst}: {names:?}"));
                (*name, *value, hier[var].signal_ref())
            })
            .collect();
        let total = names.len();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), total, "fst={fst}: {names:?}");

        for (name, value, signal) in vars {
            wave.load_signals(&[signal]);
            let signal = wave.get_signal(signal).unwrap();
            let offset = signal.get_offset(0).unwrap();
            let got = signal.get_value_at(&offset, 0).to_bit_string();
            assert_eq!(got, Some(format!("{value:08b}")), "{name} fst={fst}");
        }
        std::fs::remove_file(&path).unwrap();
    }
}
