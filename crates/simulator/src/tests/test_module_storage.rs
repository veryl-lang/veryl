use super::*;
use veryl_analyzer::attribute_table;

// The variables of a `#[test]` / `#[testbench]` module keep their storage
// current, whatever the optimizer makes of their readers: each test below
// aims at one pass that would otherwise leave the storage stale.

/// `Top` as the testbench module itself, `Top` instantiating it twice, and an
/// ordinary module between `Top` and a `#[test]` one.
fn designs(items: &str, body: &str) -> [(String, &'static [&'static str]); 3] {
    let ports = r#"
        clk: input  clock    ,
        x  : input  logic<8> ,
        o  : output logic<16>,
    "#;
    [
        (
            format!("{items} #[testbench] module Top ({ports}) {{ {body} }}"),
            &[""],
        ),
        (
            format!(
                r#"{items}
                #[testbench] module Tb ({ports}) {{ {body} }}
                #[testbench] module Top ({ports}) {{
                    var o0: logic<16>;
                    var o1: logic<16>;
                    inst t0: Tb (clk, x, o: o0);
                    inst t1: Tb (clk, x, o: o1);
                    assign o = o0 ^ o1;
                }}"#
            ),
            &["t0.", "t1."],
        ),
        (
            format!(
                r#"{items}
                #[test(t)] module Tb ({ports}) {{ {body} initial {{ $finish(); }} }}
                module Mid ({ports}) {{ inst t: Tb (clk, x, o); }}
                module Top ({ports}) {{ inst m: Mid (clk, x, o); }}"#
            ),
            &["m.t."],
        ),
    ]
}

fn configs() -> Vec<Config> {
    let mut ret = Config::all();
    // Small designs stay off AOT-C otherwise.
    for config in &mut ret {
        config.aot_c_min_stmts = 0;
    }
    for i in 0..ret.len() {
        ret.push(Config {
            hier_templates: Some(1),
            ..ret[i].clone()
        });
    }
    ret
}

/// A variable, its width, and its value for `x`.
type Expect = (&'static str, usize, fn(u64) -> u64);

/// Every `expect`ed variable after a clock edge, and again after
/// `x` changes with no edge.
#[track_caller]
fn check(items: &str, body: &str, expect: &[Expect]) {
    let mut stale = vec![];
    for (code, prefixes) in designs(items, body) {
        for config in configs() {
            // Keyed by position, which the previous design shares.
            attribute_table::clear();
            let mut sim = Simulator::new(analyze(&code, &config), None);
            let clk = sim.get_clock("clk").unwrap();
            sim.set("x", Value::new(0x35, 8, false));
            sim.step(&clk);
            for x in [0x35, 0x5a] {
                sim.set("x", Value::new(x, 8, false));
                for prefix in prefixes {
                    for (name, width, value) in expect {
                        let path = format!("{prefix}{name}");
                        let expected = Value::new(value(x), *width, false);
                        let got = sim.get_var(&path).unwrap();
                        if got != expected {
                            stale.push(format!(
                                "{path} x={x:#x}: {got:x} != {expected:x}, jit={} aot_c={} \
                                 4state={} no_ff_opt={} hier={}",
                                config.use_jit,
                                config.aot_c,
                                config.use_4state,
                                config.disable_ff_opt,
                                config.hier_templates.is_some(),
                            ));
                        }
                    }
                }
            }
        }
    }
    assert!(stale.is_empty(), "stale storage:\n{}", stale.join("\n"));
}

#[test]
fn unread_variable_is_not_dropped() {
    check(
        "",
        r#"
        #[allow(unused_variable)]
        let unread_let: logic<8> = x + 1;
        #[allow(unused_variable)]
        var unread_var: logic<8>;
        assign unread_var = x + 2;
        assign o = x as 16;
        "#,
        &[
            ("unread_let", 8, |x| (x + 1) & 0xff),
            ("unread_var", 8, |x| (x + 2) & 0xff),
        ],
    );
}

#[test]
fn single_reader_variable_is_not_fused_away() {
    check(
        "",
        r#"
        let single_let: logic<8> = x ^ 8'h0f;
        var single_var: logic<8>;
        assign single_var = x ^ 8'hf0;
        assign o = {single_let, single_var};
        "#,
        &[
            ("single_let", 8, |x| x ^ 0x0f),
            ("single_var", 8, |x| x ^ 0xf0),
        ],
    );
}

#[test]
fn packed_variable_is_not_split_into_fields() {
    check(
        "",
        r#"
        var nodes: logic<12>;
        assign nodes[3:0]  = if x[0] == 1'b1 ? x[3:0] : x[7:4];
        assign nodes[7:4]  = if x[1] == 1'b1 ? x[3:0] : x[7:4];
        assign nodes[11:8] = if x[2] == 1'b1 ? nodes[3:0] : nodes[7:4];
        assign o = {4'h0, nodes[11:8], nodes[7:4], nodes[11:8]};
        "#,
        &[("nodes", 12, |x| {
            let (lo, hi) = (x & 0xf, x >> 4);
            let a = if x & 1 != 0 { lo } else { hi };
            let b = if x & 2 != 0 { lo } else { hi };
            let c = if x & 4 != 0 { a } else { b };
            c << 8 | b << 4 | a
        })],
    );
}

#[test]
fn shared_variable_is_not_localized() {
    // Several readers, too large an expression to duplicate into them.
    check(
        "",
        r#"
        let shared_let: logic<8> = ((x * 3) ^ (x >> 2)) + ((x * 5) ^ (x >> 1)) + ((x * 7) ^ (x >> 3));
        var shared_var: logic<8>;
        assign shared_var = ((x * 9) ^ (x >> 2)) + ((x * 11) ^ (x >> 1)) + ((x * 13) ^ (x >> 3));
        assign o[7:0]  = shared_let ^ shared_var;
        assign o[15:8] = (shared_let & shared_var) + (shared_let | 8'h11) + (shared_var | 8'h22);
        "#,
        &[
            ("shared_let", 8, |x| {
                (((x * 3) ^ (x >> 2)) + ((x * 5) ^ (x >> 1)) + ((x * 7) ^ (x >> 3))) & 0xff
            }),
            ("shared_var", 8, |x| {
                (((x * 9) ^ (x >> 2)) + ((x * 11) ^ (x >> 1)) + ((x * 13) ^ (x >> 3))) & 0xff
            }),
        ],
    );
}

#[test]
fn variable_read_by_one_flop_is_not_hoisted() {
    // Moved into the `always_ff`, it would only be stored on a clock edge.
    check(
        "",
        r#"
        let next: logic<8> = x + 3;
        var r: logic<8>;
        always_ff (clk) {
            r = next;
        }
        assign o = r as 16;
        "#,
        &[("next", 8, |x| (x + 3) & 0xff)],
    );
}

#[test]
fn interface_instance_members_stay_current() {
    check(
        r#"
        interface Bus {
            var data  : logic<8>;
            var fields: logic<8>;
            #[allow(unused_variable)]
            var unread: logic<8>;
        }
        "#,
        r#"
        inst bus: Bus;
        assign bus.data = x ^ 8'h3c;
        assign bus.unread = x + 1;
        assign bus.fields[3:0] = x[7:4];
        assign bus.fields[7:4] = x[3:0];
        assign o = {bus.fields[3:0], bus.data, bus.fields[7:4]};
        "#,
        &[
            ("bus.data", 8, |x| x ^ 0x3c),
            ("bus.fields", 8, |x| (x & 0xf) << 4 | x >> 4),
            ("bus.unread", 8, |x| (x + 1) & 0xff),
        ],
    );
}

/// Only the test module itself is covered: what it instantiates is still
/// optimized.
#[test]
fn instances_in_a_test_module_are_still_optimized() {
    let code = r#"
    module Dut (
        x: input  logic<8>,
        o: output logic<8>,
    ) {
        var nodes: logic<8>;
        assign nodes[3:0] = x[7:4];
        assign nodes[7:4] = if x[0] == 1'b1 ? nodes[3:0] : x[3:0];
        assign o = {nodes[3:0], nodes[7:4]};
    }
    #[testbench]
    module Top (
        x: input  logic<8>,
        o: output logic<8>,
    ) {
        inst u: Dut (x, o);
    }
    "#;
    for config in Config::all() {
        // 4-state disables the pass.
        if config.use_4state {
            continue;
        }
        let mut sim = Simulator::new(analyze(code, &config), None);
        sim.set("x", Value::new(0x5a, 8, false));
        assert_eq!(sim.get("o").unwrap(), Value::new(0x5a, 8, false));
        assert_eq!(
            sim.get_var("u.nodes").unwrap(),
            Value::new(0, 8, false),
            "config={config:?}"
        );
    }
}
