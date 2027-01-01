//! Conditions wider than a bit and indices wider than a word: every bit counts.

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
                clk.next(1);
            } else {
                clk.next(1);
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
fn a_condition_wider_than_a_bit_guards_an_interpreted_body() {
    let code = r#"
    module Top (
        clk: input  clock,
        c  : input  logic<4>,
        q  : output logic<8>,
        y  : output logic<8>,
    ) {
        always_ff (clk) {
            if c {
                q = 1;
                $display("ff");
            } else {
                q = 2;
            }
        }
        always_comb {
            if c {
                y = 1;
                $display("comb");
            } else {
                y = 2;
            }
        }
    }
    "#;
    for config in Config::all() {
        for (c, want) in [(0, 2), (1, 1), (2, 1), (8, 1)] {
            let mut sim = Simulator::new(analyze(code, &config), None);
            let clk = sim.get_clock("clk").unwrap();
            sim.set("c", Value::new(c, 4, false));
            sim.step(&clk);
            for name in ["q", "y"] {
                let got = sim.get(name).unwrap().payload_u64();
                assert_eq!(got, want, "{name}, condition {c}, {config:?}");
            }
        }
    }
}

/// An index of any width selects what the same position in 32 bits does, and
/// one that loses its high bits on the way would select an element instead.
#[test]
fn a_wide_select_position_acts_as_a_narrow_one() {
    let code = |ty: &str| {
        format!(
            r#"
    module Top (
        clk: input  clock,
        i  : input  {ty},
        d  : input  logic<160>,
        a  : output logic<8>,
        b  : output logic<8>,
        c  : output logic<8>,
        e  : output logic<8>,
        f  : output logic<8>,
        g  : output logic<4>,
        h  : output logic<80>,
        wa : output logic<5, 8>,
        wb : output logic<40>,
        wc : output logic<40>,
        we : output logic<40>,
        wf : output logic<5, 8>,
        wh : output logic<2, 80>,
        k  : output logic<8>,
        wk : output logic<40>,
    ) {{
        var q: logic<5, 8>;
        var m: logic<5, 8> [2];
        var n: logic<2, 80>;
        var u: logic<8> [5];
        var v: logic<8> [5];
        assign q = d[39:0];
        assign n = d;
        always_comb {{
            m[0] = d[39:0];
            m[1] = d[79:40];
        }}
        always_comb {{
            for j in 0..5 {{
                u[j] = d[j * 8+:8];
            }}
        }}
        assign wk = {{v[4], v[3], v[2], v[1], v[0]}};
        assign k = u[i];
        assign a = q[i];
        assign b = d[i+:8];
        assign c = d[i-:8];
        assign e = d[i step 8];
        assign f = m[1][i];
        assign g = q[1][i+:4];
        assign h = n[i];
        always_ff (clk) {{
            wa[i]        = 8'h5a;
            wb[i+:8]     = 8'h5a;
            wc[i-:8]     = 8'h5a;
            we[i step 8] = 8'h5a;
            wf           = 0;
            wf[1][i+:4]  = 4'ha;
            wh[i]        = 80'h5a;
            v[i]         = 8'h5a;
        }}
    }}
    "#
        )
    };
    let run = |config: &Config, ty: &str, width: usize, positions: &[i64], far: bool| {
        let mut sim = Simulator::new(analyze(&code(ty), config), None);
        let clk = sim.get_clock("clk").unwrap();
        let one = num_bigint::BigInt::from(1);
        positions
            .iter()
            .map(|&at| {
                // Out of reach either way, but near in the low 64 bits.
                let i: num_bigint::BigInt = match at {
                    1000 if far => (&one << (width - 2)) + 1,
                    -1000 if far => 1 - (&one << (width - 1)),
                    _ => at.into(),
                };
                let i = if at < 0 { i + (&one << width) } else { i };
                let i = i.to_biguint().unwrap();
                let i = if width <= 64 {
                    Value::new(i.iter_u64_digits().next().unwrap_or(0), width, false)
                } else {
                    Value::new_biguint(i, width, false)
                };
                let d = num_bigint::BigUint::parse_bytes(
                    b"9d8c7b6a5f4e3d2c1b0a998877665544332211fe",
                    16,
                );
                sim.set("i", i);
                sim.set("d", Value::new_biguint(d.unwrap(), 160, false));
                sim.step(&clk);
                [
                    "a", "b", "c", "e", "f", "g", "h", "wa", "wb", "wc", "we", "wf", "wh", "k",
                    "wk",
                ]
                .map(|x| (at, x, sim.get(x).unwrap()))
            })
            .collect::<Vec<_>>()
    };
    let mut wrong = Vec::new();
    for config in Config::all() {
        for signed in [false, true] {
            let mut positions = vec![0, 1, 2, 4, 5, 39, 1000];
            if signed {
                positions.extend([-1, -3, -8, -1000]);
            }
            let ty = |width| format!("{}logic<{width}>", if signed { "signed " } else { "" });
            let narrow = run(&config, &ty(32), 32, &positions, false);
            for width in [64usize, 65, 100, 128, 129, 200] {
                let run = || run(&config, &ty(width), width, &positions, true);
                let Ok(wide) = std::panic::catch_unwind(std::panic::AssertUnwindSafe(run)) else {
                    wrong.push(format!("{} panics, {}", ty(width), config.use_jit));
                    continue;
                };
                for (narrow, wide) in narrow.iter().flatten().zip(wide.iter().flatten()) {
                    if narrow != wide {
                        let what = (config.use_jit, config.use_4state);
                        wrong.push(format!("{} {what:?} {narrow:?} {:?}", ty(width), wide.2));
                    }
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}\n{}", wrong.len(), wrong.join("\n"));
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
