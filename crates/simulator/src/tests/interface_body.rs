use super::*;
use crate::output_buffer;

// Logic written in an interface body runs once per interface instance.

/// Drives `x` through `steps` clock edges and compares `o` after each.
#[track_caller]
fn check(code: &str, steps: &[(u64, u64)]) {
    for config in Config::all() {
        let mut sim = Simulator::new(analyze(code, &config), None);
        let clk = sim.get_clock("clk").unwrap();
        let rst = sim.get_reset("rst").unwrap();
        sim.set("x", Value::new(0, 8, false));
        sim.step_reset(&clk, &rst);
        for (i, (x, o)) in steps.iter().enumerate() {
            sim.set("x", Value::new(*x, 8, false));
            sim.step(&clk);
            assert_eq!(
                sim.get("o").unwrap(),
                Value::new(*o, 32, false),
                "step {i} config={config:?}"
            );
        }
    }
}

/// `Top` with `items` before it and `body` in it.
fn top(items: &str, body: &str) -> String {
    format!(
        r#"{items}
    module Top (
        clk: input  clock    ,
        rst: input  reset    ,
        x  : input  logic<8> ,
        o  : output logic<32>,
    ) {{ {body} }}"#
    )
}

#[test]
fn let_assign_and_always_comb() {
    let code = top(
        r#"
        interface Bus {
            var data: logic<8>;
            var a   : logic<8>;
            var b   : logic<8>;
            let c   : logic<8> = b + 1;
            assign a = data + 1;
            always_comb {
                let t: logic<8> = a * 2;
                b = t + 3;
            }
        }"#,
        r#"
        inst bus: Bus;
        assign bus.data = x;
        assign o = {bus.data, bus.a, bus.b, bus.c};
        "#,
    );
    check(&code, &[(5, 0x05060f10), (0xff, 0xff000304)]);
}

#[test]
fn instances_are_independent() {
    let code = top(
        r#"
        interface Bus #(param K: u32 = 1,) {
            var data: logic<16>;
            let inc : logic<16> = data + K;
        }"#,
        r#"
        inst a: Bus;
        inst b: Bus #(K: 7);
        assign a.data = x;
        assign b.data = a.inc;
        assign o = {a.inc, b.inc};
        "#,
    );
    check(&code, &[(5, 0x0006_000d), (0x20, 0x0021_0028)]);
}

#[test]
fn array_of_instances() {
    let code = top(
        r#"
        interface Bus {
            var data: logic<8>;
            var flip: logic<8>;
            let inc : logic<8> = data + 1;
            always_comb {
                for i in 0..8 {
                    flip[i] = inc[7 - i];
                }
            }
        }"#,
        r#"
        inst bus: Bus [4];
        for i in 0..4 :g {
            assign bus[i].data = x + i;
        }
        assign o = {bus[3].inc, bus[2].inc, bus[1].inc, bus[0].flip};
        "#,
    );
    check(&code, &[(0, 0x04030280), (2, 0x060504c0)]);
}

#[test]
fn generate_blocks() {
    let code = top(
        r#"
        interface Bus #(param INV: bit = 0,) {
            var data: logic<8>;
            var q   : logic<8>;
            if INV :g {
                let t: logic<8> = ~data;
                assign q = t;
            } else {
                let t: logic<8> = data;
                assign q = t;
            }
            var n: logic<4> [2];
            for i in 0..2 :h {
                assign n[i] = q[i * 4+:4] + 1;
            }
        }"#,
        r#"
        for i in 0..2 :k {
            inst bus: Bus #(INV: i as 1);
            assign bus.data = x;
            assign o[i * 16+:16] = {bus.q, bus.n[1], bus.n[0]};
        }
        "#,
    );
    check(&code, &[(0x35, 0xcadb_3546)]);
}

#[test]
fn always_ff_on_interface_clock() {
    let code = top(
        r#"
        interface Bus {
            var clk : clock;
            var rst : reset;
            var data: logic<32>;
            var sum : logic<32>;
            let next: logic<32> = sum + data;
            always_ff (clk, rst) {
                if_reset {
                    sum = 0;
                } else {
                    sum = next;
                }
            }
        }"#,
        r#"
        inst bus: Bus;
        assign bus.clk  = clk;
        assign bus.rst  = rst;
        assign bus.data = x;
        assign o = bus.sum;
        "#,
    );
    check(&code, &[(5, 5), (7, 12), (1, 13)]);
}

#[test]
fn through_modports() {
    let code = top(
        r#"
        interface Bus {
            var req: logic<8>;
            var ack: logic<8>;
            let dbl: logic<8> = req * 2;
            modport master { req: output, ack: input, }
            modport slave  { dbl: input , ack: output, }
        }
        module Master (
            x  : input   logic<8>   ,
            bus: modport Bus::master,
            y  : output  logic<8>   ,
        ) {
            assign bus.req = x;
            assign y = bus.ack;
        }
        module Slave (
            bus: modport Bus::slave,
        ) {
            assign bus.ack = bus.dbl + 1;
        }"#,
        r#"
        inst bus: Bus;
        var y: logic<8>;
        inst m: Master (x, bus, y);
        inst s: Slave (bus);
        assign o = y as 32;
        "#,
    );
    check(&code, &[(5, 11), (0x10, 0x21)]);
}

#[test]
fn function_calls() {
    let code = top(
        r#"
        package Pkg {
            function half (a: input logic<8>,) -> logic<8> {
                return a >> 1;
            }
        }
        interface Bus {
            var data: logic<8>;
            var k   : logic<8>;
            function add (a: input logic<8>,) -> logic<8> {
                var t: logic<8>;
                t = a + k;
                return t;
            }
            function twice (a: input logic<8>,) -> logic<8> {
                return add(add(a));
            }
            assign k = Pkg::half(data);
            let r: logic<8> = twice(data);
        }"#,
        r#"
        inst one: Bus;
        inst bus: Bus [2];
        assign one.data    = x;
        assign bus[0].data = x + 2;
        assign bus[1].data = x + 4;
        assign o = {one.add(8'h1), one.r, bus[1].r, bus[0].r};
        "#,
    );
    check(&code, &[(8, 0x0510_1814), (0x10, 0x0920_2824)]);
}

#[test]
fn mixed_in_logic() {
    let code = top(
        r#"
        interface Base {
            var data: logic<8>;
            let inc : logic<8> = data + 1;
        }
        interface Bus {
            mixin Base;
            let inc2: logic<8> = inc + 1;
        }"#,
        r#"
        inst bus: Bus;
        assign bus.data = x;
        assign o = {bus.inc, bus.inc2} as 32;
        "#,
    );
    check(&code, &[(5, 0x0607)]);
}

#[test]
fn nested_interface() {
    let code = top(
        r#"
        interface Inner {
            var data: logic<8>;
            let inc : logic<8> = data + 1;
        }
        interface Bus {
            var data: logic<8>;
            inst a: Inner;
            inst b: Inner [2];
            assign a.data    = data;
            assign b[0].data = a.inc;
            assign b[1].data = b[0].inc;
            let r: logic<24> = {b[1].inc, b[0].inc, a.inc};
        }"#,
        r#"
        inst bus: Bus;
        assign bus.data = x;
        assign o = bus.r as 32;
        "#,
    );
    check(&code, &[(5, 0x080706)]);
}

#[test]
fn initial_block() {
    let code = r#"
    interface Bus {
        var data: logic<8>;
        initial {
            $assert(1 == EXPECT);
        }
    }
    #[test(t)]
    module Top {
        inst bus: Bus;
        assign bus.data = 1;
        initial {
            $finish();
        }
    }
    "#;
    for (expect, pass) in [("1", true), ("2", false)] {
        let code = code.replace("EXPECT", expect);
        for config in Config::all() {
            let ir = analyze(&code, &config);
            let result = run_native_testbench(ir, None, "Top".to_string()).unwrap();
            assert_eq!(
                result == TestResult::Pass,
                pass,
                "{expect} config={config:?}: {result:?}"
            );
        }
    }
}

#[test]
fn formatted_text() {
    let code = r#"
    interface Bus {
        var data: logic<8>;
        #[allow(initial_assign)]
        var s   : string;
        let t   : string = $sformatf("t%0d", data);
        initial {
            $sformat(s, "s%0d", data + 1);
        }
    }
    #[test(t)]
    module Top {
        inst bus: Bus [2];
        assign bus[0].data = 1;
        assign bus[1].data = 5;
        inst clk: $tb::clock_gen;
        initial {
            clk.next(1);
            $display("%s %s %s %s", bus[0].s, bus[1].s, bus[0].t, bus[1].t);
            $finish();
        }
    }
    "#;
    for config in Config::all() {
        let ir = analyze(code, &config);
        output_buffer::enable();
        let result = run_native_testbench(ir, None, "Top".to_string()).unwrap();
        let output = output_buffer::take();
        assert_eq!(result, TestResult::Pass, "config={config:?}");
        assert_eq!(output, "s2 s6 t1 t5\n", "config={config:?}");
    }
}
