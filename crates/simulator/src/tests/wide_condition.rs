//! Conditions and indices wider than a word, whose bits all count.

use super::*;
use std::str::FromStr;

#[test]
fn a_wide_condition_counts_every_bit() {
    let code = r#"
    module Top (
        clk: input  clock,
        c  : input  logic<200>,
        i  : input  logic<100>,
        x  : output logic,
        y  : output logic,
        z  : output logic<8>,
        e  : output logic<8>,
        r  : output logic<32>,
    ) {
        always_comb {
            if c != 0 { x = 1; } else { x = 0; }
        }
        always_comb {
            if c { y = 1; } else { y = 0; }
        }
        assign z = if c ? 8'd1 : 8'd2;
        var m: logic<8> [4];
        var q: logic<32>;
        always_ff (clk) {
            m[i]        = 8'h5a;
            q[i * 8+:8] = 8'ha5;
        }
        assign e = m[2];
        assign r = q;
    }
    "#;
    for config in Config::all() {
        for bit in [0usize, 63, 64, 127, 128, 191, 199] {
            let ir = analyze(code, &config);
            let mut sim = Simulator::new(ir, None);
            let clk = sim.get_clock("clk").unwrap();
            let set = num_bigint::BigUint::from(1u32) << bit;
            sim.set("c", Value::new_biguint(set, 200, false));
            sim.set("i", Value::new_biguint(2u32.into(), 100, false));
            sim.step(&clk);
            for (name, want) in [("x", 1), ("y", 1), ("z", 1), ("e", 0x5a), ("r", 0xa5_0000)] {
                let got = sim.get(name).unwrap().payload_u64();
                assert_eq!(got, want, "{name}, bit {bit}, {config:?}");
            }
        }
    }
}

#[test]
fn a_wide_index_counts_every_bit() {
    for width in [64usize, 65, 100, 128, 129, 200] {
        let code = format!(
            r#"
    module Top (
        clk: input  clock,
        i  : input  logic<{width}>,
        e  : output logic<8>,
        f  : output logic<8>,
        g  : output logic<8>,
        q  : output logic<32>,
    ) {{
        var m: logic<8> [4];
        always_ff (clk) {{
            m[i]        = 8'h5a;
            q[i+:8]     = 8'ha5;
        }}
        assign e = m[2];
        assign f = m[i];
        assign g = q[i+:8];
    }}
    "#
        );
        for config in Config::all() {
            for high in [None, Some(width - 2)] {
                let ir = analyze(&code, &config);
                let mut sim = Simulator::new(ir, None);
                let clk = sim.get_clock("clk").unwrap();
                let one = num_bigint::BigUint::from(1u32);
                let far = high.map_or(num_bigint::BigUint::ZERO, |h| &one << h);
                let i: num_bigint::BigUint = far + (&one << 1usize);
                let i = if width <= 64 {
                    Value::new(i.iter_u64_digits().next().unwrap(), width, false)
                } else {
                    Value::new_biguint(i, width, false)
                };
                sim.set("i", i);
                sim.step(&clk);
                let got = ["e", "f", "g", "q"].map(|x| sim.get(x).unwrap());
                let what = format!("{width} bits, high {high:?}, {config:?}");
                if high.is_none() {
                    let got = got.map(|x| x.payload_u64());
                    assert_eq!(got, [0x5a, 0x5a, 0xa5, 0xa5 << 2], "{what}");
                } else {
                    for x in got {
                        assert!(!x.is_true(), "{what}");
                    }
                }
            }
        }
    }
}

#[test]
fn a_wide_index_with_x_reads_x_and_writes_nothing() {
    let code = r#"
    module Top (
        clk: input  clock,
        i  : input  logic<100>,
        g  : output logic<8>,
        h  : output logic<8>,
        q  : output logic<32>,
        p  : output logic<200>,
    ) {
        always_ff (clk) {
            q[i+:8] = 8'ha5;
            p[i+:8] = 8'ha5;
        }
        assign g = q[i+:8];
        assign h = p[i-:8];
    }
    "#;
    for config in Config::all().into_iter().filter(|c| c.use_4state) {
        let mut sim = Simulator::new(analyze(code, &config), None);
        let clk = sim.get_clock("clk").unwrap();
        for at in 0..25u32 {
            sim.set("i", Value::new_biguint((at * 8).into(), 100, false));
            sim.step(&clk);
        }
        let held = ["q", "p"].map(|x| sim.get(x).unwrap());
        assert!(held.iter().all(|x| !x.is_xz()), "{config:?}");
        for bit in [3usize, 70] {
            let digits = format!("x{}", "0".repeat(bit));
            let lost = Value::from_str(&format!("100'b{digits:0>100}")).unwrap();
            sim.set("i", lost);
            sim.step(&clk);
            let got = ["q", "p"].map(|x| sim.get(x).unwrap());
            assert_eq!(got, held, "bit {bit}, {config:?}");
            for x in ["g", "h"] {
                let got = sim.get(x).unwrap();
                assert_eq!(got, Value::new_x(8, false), "{x}, bit {bit}, {config:?}");
            }
        }
    }
}

#[test]
fn a_wide_assertion_condition_counts_every_bit() {
    let code = r#"
    module Dut (clk: input clock, c: input logic<200>) {
        var d: logic<200>;
        always_ff (clk) {
            d = c;
            if d != 0 {
                $assert_continue(d, "design");
            }
        }
    }

    #[test(test_wide)]
    module test_wide {
        inst clk: $tb::clock_gen;
        var c: logic<200>;
        var n: logic<2>;
        inst dut: Dut (clk, c);
        initial {
            c = 200'd1 << 150;
            n = 2;
            clk.next(3);
            $assert_continue(c, "testbench");
            if n {
            } else {
                $assert_continue(1'b0, "two bits");
            }
            if c {
            } else {
                $assert_continue(1'b0, "branch");
            }
            $finish();
        }
    }
    "#;
    for config in Config::all() {
        let ir = analyze_top(code, &config, "test_wide").unwrap();
        let result = run_native_testbench(ir, None, "test_wide".to_string()).unwrap();
        assert!(matches!(result, TestResult::Pass), "{result:?} {config:?}");
    }
}

#[test]
fn a_two_state_run_never_sees_x_inside_an_expression() {
    for width in [8usize, 64, 100, 128, 200] {
        let code = format!(
            r#"
    module Top (
        a: input  logic<{width}>,
        z: input  logic<{width}>,
        d: output logic<{width}>,
        r: output logic<{width}>,
        n: output logic<{width}>,
        e: output logic<{width}>,
        t: output logic<{width}>,
        k: output logic<{width}>,
        w: output logic,
    ) {{
        assign d = a / z - 1;
        assign r = a % z - 1;
        assign n = ~(a / z);
        assign e = {{(a / z) == 0 repeat {width}}};
        assign t = if (a / z) == 0 ? a : 0;
        assign k = a ^ {width}'bx;
        assign w = a ==? {width}'bx;
    }}
    "#
        );
        let ones: num_bigint::BigUint = (num_bigint::BigUint::from(1u32) << width) - 1u32;
        let value = |x: &num_bigint::BigUint| {
            if width <= 64 {
                Value::new(x.iter_u64_digits().next().unwrap_or(0), width, false)
            } else {
                Value::new_biguint(x.clone(), width, false)
            }
        };
        for config in Config::all().into_iter().filter(|c| !c.use_4state) {
            let mut sim = Simulator::new(analyze(&code, &config), None);
            let a: num_bigint::BigUint = 5u32.into();
            sim.set("a", value(&a));
            sim.set("z", value(&num_bigint::BigUint::ZERO));
            sim.step(&Event::clock(VarId::SYNTHETIC));
            let ones = value(&ones);
            let got = ["d", "r", "n", "e", "t", "k"].map(|x| sim.get(x).unwrap());
            let want = [&ones, &ones, &ones, &ones, &value(&a), &value(&a)].map(Clone::clone);
            assert_eq!(got, want, "{width} {config:?}");
            assert!(sim.get("w").unwrap().is_true(), "{width} {config:?}");
        }
    }
}
