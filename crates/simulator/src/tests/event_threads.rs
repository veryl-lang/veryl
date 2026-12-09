//! Clock events of one edge evaluated on threads (`VERYL_SIM_THREADS`).

use super::*;

const CODE: &str = r#"
module Unit (
    i_clk: input  '_ clock    ,
    i_rst: input  '_ reset    ,
    i_en : input  '_ logic    ,
    i_x  : input     logic<16>,
    o_q  : output    logic<16>,
    o_s  : output    logic<16>,
) {
    let clk_g: '_ clock = i_clk & i_en;
    var r: logic<16>;
    var m: logic<16> [4];
    always_ff (clk_g, i_rst) {
        if_reset {
            r = 0;
            for i in 0..4 {
                m[i] = 0;
            }
        } else {
            var t: logic<16>;
            t = r ^ i_x;
            r = t + 16'd3;
            m[t[1:0]] = t;
        }
    }
    assign o_q = r;
    assign o_s = m[0] + m[1] + m[2] + m[3];
}

module Top (
    i_clk: input  '_ clock    ,
    i_rst: input  '_ reset    ,
    i_en : input  '_ logic<3> ,
    o_sum: output    logic<16>,
) {
    var q: logic<16> [3];
    var s: logic<16> [3];
    var c: logic<16>;
    inst u0: Unit (i_clk, i_rst, i_en: i_en[0], i_x: q[2], o_q: q[0], o_s: s[0]);
    inst u1: Unit (i_clk, i_rst, i_en: i_en[1], i_x: q[0], o_q: q[1], o_s: s[1]);
    inst u2: Unit (i_clk, i_rst, i_en: i_en[2], i_x: q[1] ^ c, o_q: q[2], o_s: s[2]);
    always_ff (i_clk, i_rst) {
        if_reset {
            c = 0;
        } else {
            c = c + q[0] + s[1];
            if c == 16'hffff {
                $display("c saturated");
            }
        }
    }
    assign o_sum = q[0] + q[1] + q[2] + s[0] + s[1] + s[2] + c;
}
"#;

fn run(threads: usize) -> (Vec<u64>, u64) {
    let config = Config {
        use_jit: true,
        aot_c: true,
        aot_c_event: true,
        aot_c_async: false,
        aot_c_min_stmts: 0,
        ..Default::default()
    };
    let ir = analyze(CODE, &config);
    let mut sim = Simulator::new(ir, None);
    if threads > 1 {
        sim.use_event_threads(threads);
    }
    let clk = sim.get_clock("i_clk").unwrap();
    let rst = sim.get_reset("i_rst").unwrap();
    sim.set("i_en", Value::new(0b111, 3, false));
    sim.step_reset(&clk, &rst);
    let mut out = Vec::new();
    for k in 0..64u64 {
        // Every enable pattern, so the edges fire different sets of clocks.
        sim.set("i_en", Value::new((k * 5 + k / 8) & 7, 3, false));
        sim.step(&clk);
        sim.ensure_comb_updated();
        out.push(sim.get("o_sum").unwrap().payload_u64());
    }
    (out, sim.event_thread_fires())
}

/// The gated clocks of one edge, each driving an instance that reads the
/// others' state, give the same values whether they run in order or on
/// threads, beside a master clock event that prints and so stays in order.
#[test]
fn threaded_events_match_serial() {
    if !crate::tests::aot_c_loads() {
        return;
    }
    let (serial, _) = run(1);
    let (threaded, fires) = run(4);
    assert_eq!(serial, threaded);
    assert!(fires > 0, "no edge ran its events on threads");
}
