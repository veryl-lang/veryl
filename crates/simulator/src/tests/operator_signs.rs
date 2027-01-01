//! How an operator's result extends: as signed as its operands make it, or as
//! a cast around it says.

use super::*;

#[test]
fn a_result_extends_as_its_operands_and_casts_say() {
    // The value of each for `a`, `b`, `c` and `x`, with `u` and `v` the
    // unsigned `a` and `b`.
    let cases = [
        ("$signed(a & b) + x", (0xfe, 0xfe, 0, 0), 0xfffe),
        ("$signed(u & v) + x", (0xfe, 0xfe, 0, 0), 0xfffe),
        ("$signed(a | b) * x", (0xff, 0x01, 0, 2), 0xfffe),
        ("$signed(~(a | b)) + x", (0x01, 0x01, 0, 0), 0xfffe),
        ("$signed(-u) + x", (0x01, 0x01, 0, 0), 0xffff),
        ("$signed(a >> c) + x", (0xfe, 0xfe, 0, 0), 0xfffe),
        ("$signed(u / v) + x", (0xff, 0x01, 0, 0), 0xffff),
        ("$signed(a == b) + x", (0xfe, 0xfe, 0, 0), 0xffff),
        ("$signed(&a) + x", (0xff, 0x01, 0, 0), 0xffff),
        ("$signed(a && b) + x", (0xfe, 0xfe, 0, 0), 0xffff),
        ("$signed(u | v) == x", (0xfe, 0xfe, 0, 0xfffe), 1),
        ("$signed(if c ? (a & b) : b) + x", (0, 0xfe, 0, 0), 0xfffe),
        ("(if c ? (a & b) : x) ** b", (0, 0xff, 0, 0xffff), 0xffff),
        ("(a & b) + x", (0xfe, 0xfe, 0, 0), 0xfffe),
        ("$unsigned(a & b) + x", (0xfe, 0xfe, 0, 0), 0x00fe),
        ("(a == b) + b", (0xfe, 0xfe, 0, 0), 0x00ff),
        ("(&a) + b", (0xff, 0xfe, 0, 0), 0x00ff),
    ];
    for (expr, (a, b, c, x), want) in cases {
        let code = format!(
            "module Top (
                a: input  signed logic<8>, b: input signed logic<8>, c: input logic,
                u: input  logic<8>, v: input logic<8>,
                x: input  signed logic<16>,
                o: output signed logic<16>,
            ) {{
                assign o = {expr};
            }}"
        );
        for config in Config::all() {
            let mut sim = Simulator::new(analyze(&code, &config), None);
            sim.set("a", Value::new(a, 8, true));
            sim.set("b", Value::new(b, 8, true));
            sim.set("c", Value::new(c, 1, false));
            sim.set("u", Value::new(a, 8, false));
            sim.set("v", Value::new(b, 8, false));
            sim.set("x", Value::new(x, 16, true));
            let got = sim.get("o").unwrap();
            assert_eq!(got.to_u64(), Some(want), "{expr}, {config:?}");
        }
    }
}
