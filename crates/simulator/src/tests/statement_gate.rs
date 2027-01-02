//! Gates over event statements that wait for what they read to change.

use super::*;

const CODE: &str = r#"
module Unit (
    i_clk: input  '_ clock    ,
    i_rst: input  '_ reset    ,
    i_gck: input  '_ logic    ,
    i_clr: input     logic    ,
    i_en : input     logic    ,
    i_sel: input     logic<2> ,
    i_x  : input     logic<16>,
    o_y  : output    logic<16>,
) {
    let clk_g: '_ clock     = i_clk & i_gck;
    let d    :    logic<16> = i_x * 16'd3 + 16'd1;
    let e    :    logic<16> = i_x ^ 16'h5a5a;
    var bare : logic<16>;
    var held : logic<16>;
    var part : logic<16>;
    var arm  : logic<16>;
    var twice: logic<16>;
    always_ff (clk_g) {
        bare = d - e;
    }
    always_ff (clk_g, i_rst) {
        if_reset {
            held  = 0;
            part  = 7;
            arm   = 0;
            twice = 0;
        } else {
            if i_clr {
                held = 16'hffff;
            } else if i_en {
                held = d;
            }
            if i_en {
                part = {d[7:0], e[15:8]};
            }
            case i_sel {
                2'd0   : arm = d & e;
                2'd1   : arm = 1;
                default: {}
            }
            twice = 0;
            if i_en {
                twice = e;
            }
        }
    }
    assign o_y = bare ^ (held + 16'd1) ^ (part + 16'd2) ^ (arm + 16'd3) ^ (twice + 16'd4);
}

module Top (
    i_clk: input  '_ clock    ,
    i_rst: input  '_ reset    ,
    i_gck: input  '_ logic<3> ,
    o_l  : output    logic<16>,
    o_x  : output    logic<16>,
    o_y0 : output    logic<16>,
    o_y1 : output    logic<16>,
    o_y2 : output    logic<16>,
) {
    var l: logic<16>;
    var x: logic<16>;
    always_ff (i_clk, i_rst) {
        if_reset {
            l = 16'hace1;
            x = 16'h1234;
        } else {
            l = {l[14:0], l[15] ^ l[13] ^ l[12] ^ l[10]};
            if l[15:13] == 0 {
                x = x * 16'h6d2b + l;
            }
        }
    }
    assign o_l = l;
    assign o_x = x;
    inst u0: Unit (i_clk, i_rst, i_gck: i_gck[0], i_clr: l[1:0] == 0, i_en: l[2], i_sel: l[9:8], i_x: x, o_y: o_y0);
    inst u1: Unit (i_clk, i_rst, i_gck: i_gck[1], i_clr: l[4:3] == 0, i_en: l[5], i_sel: l[9:8], i_x: x, o_y: o_y1);
    inst u2: Unit (i_clk, i_rst, i_gck: i_gck[2], i_clr: l[7:6] == 0, i_en: l[0], i_sel: l[9:8], i_x: x, o_y: o_y2);
}
"#;

#[derive(Clone, Copy)]
struct Unit {
    bare: u16,
    held: u16,
    part: u16,
    arm: u16,
    twice: u16,
}

impl Unit {
    const RESET: Unit = Unit {
        bare: 0,
        held: 0,
        part: 7,
        arm: 0,
        twice: 0,
    };

    fn step(&mut self, l: u16, i: usize, x: u16) {
        let clr = l >> [0, 3, 6][i] & 3 == 0;
        let en = l >> [2, 5, 0][i] & 1 != 0;
        let d = x.wrapping_mul(3).wrapping_add(1);
        let e = x ^ 0x5a5a;
        self.bare = d.wrapping_sub(e);
        if clr {
            self.held = 0xffff;
        } else if en {
            self.held = d;
        }
        if en {
            self.part = d << 8 | e >> 8;
        }
        match l >> 8 & 3 {
            0 => self.arm = d & e,
            1 => self.arm = 1,
            _ => {}
        }
        self.twice = if en { e } else { 0 };
    }

    fn y(&self) -> u16 {
        self.bare
            ^ self.held.wrapping_add(1)
            ^ self.part.wrapping_add(2)
            ^ self.arm.wrapping_add(3)
            ^ self.twice.wrapping_add(4)
    }
}

/// Runs against the model, and returns how many edges ran on threads and
/// after how many steps some gate rested.
fn run(config: &Config, threads: usize) -> (u64, u32) {
    let mut sim = Simulator::new(analyze_top(CODE, config, "Top").unwrap(), None);
    if threads > 1 {
        sim.use_event_threads(threads);
    }
    let clk = sim.get_clock("i_clk").unwrap();
    let rst = sim.get_reset("i_rst").unwrap();
    let mut units = [Unit::RESET; 3];
    let mut rested = 0;
    let read = |sim: &mut Simulator, name: &str| sim.get(name).unwrap().payload_u64() as u16;
    // Writing an input has every cell run, so it is not done at every step.
    for (round, gck) in [7u64, 5, 7, 3, 6, 7, 1, 7].into_iter().enumerate() {
        // The gated clocks reset the units while they run.
        sim.set("i_gck", Value::new(7, 3, false));
        sim.step_reset(&clk, &rst);
        sim.step(&clk);
        let (l, x) = (0xace1, 0x1234);
        for (i, u) in units.iter_mut().enumerate() {
            *u = Unit::RESET;
            u.step(l, i, x);
        }
        sim.set("i_gck", Value::new(gck, 3, false));
        for k in 0..200 {
            let (l, x) = (read(&mut sim, "o_l"), read(&mut sim, "o_x"));
            sim.step(&clk);
            for (i, u) in units.iter_mut().enumerate() {
                if gck >> i & 1 != 0 {
                    u.step(l, i, x);
                }
                let got = read(&mut sim, &format!("o_y{i}"));
                let at = format!("unit {i} round {round} step {k} threads {threads}");
                assert_eq!(got, u.y(), "{at} {config:?}");
            }
            #[cfg(not(target_family = "wasm"))]
            {
                rested += (sim.ir.idle_gates() != 0) as u32;
            }
        }
    }
    (sim.event_thread_fires(), rested)
}

/// Registers take what is computed for them whatever held them back in the
/// meantime: a condition, a gated clock, a constant stored over them or a
/// reset.
#[test]
fn updates_wait_for_the_cells_that_compute_them() {
    let mut rested = 0;
    for config in Config::all() {
        rested += run(&config, 1).1;
    }
    // Few enough gates that the instances share a word of them.
    let shared = Config {
        use_jit: true,
        hier_templates: Some(1),
        ..Default::default()
    };
    rested += run(&shared, 1).1;
    if crate::backend::lir::enabled() {
        assert!(rested > 0, "no gate ever rested");
    }
}

/// On threads, a gate its condition kept from running stays open though the
/// thread ran another event with gates in the same word.
#[test]
fn updates_held_back_on_threads_come_later() {
    if !crate::backend::lir::enabled() {
        return;
    }
    let config = Config {
        use_jit: true,
        ..Default::default()
    };
    let (fires, _) = run(&config, 2);
    assert!(fires > 0, "no edge ran its events on threads");
}

/// Units whose statements reach each other in the ways a gate has to follow,
/// with everything that changes made in the design: writing an input opens
/// every gate.
const SHAPES: &str = r#"
module Shapes (
    i_clk: input  clock    ,
    i_rst: input  reset    ,
    i_l  : input  logic<16>,
    i_x  : input  logic<16>,
    o_y  : output logic<16>,
    o_z  : output logic<16>,
) {
    function mix (
        a: input logic<16>,
        b: input logic<16>,
    ) -> logic<16> {
        var t: logic<16>;
        t = a ^ {b[7:0], b[15:8]};
        return t + 16'd7;
    }
    let slow : logic<16> = i_x * 16'd5 + 16'd3;
    let other: logic<16> = mix(i_x, slow);
    var modes: logic<2> ;
    var arms : logic<16>;
    var nest : logic<16>;
    var func : logic<16>;
    var chain: logic<16>;
    var count: logic<16>;
    var word : logic<16>;
    var both : logic<16>;
    var mem  : logic<16> [4];
    var swap0: logic<16>;
    var swap1: logic<16>;
    assign word[3:0] = slow[7:4];
    always_ff {
        if_reset {
            modes = 0;
        } else if i_l[15:13] == 1 {
            modes = i_l[1:0];
        }
    }
    // The arms store to one register, which either has to restore.
    always_ff {
        if_reset {
            arms = 0;
        } else {
            case modes {
                2'd0   : arms = slow;
                2'd1   : arms = other;
                2'd2   : arms = 16'd9;
                default: {}
            }
        }
    }
    always_ff {
        if_reset {
            nest = 0;
        } else {
            if modes[0] {
                if slow[4] {
                    nest = other + 16'd1;
                } else {
                    nest = slow;
                }
            } else if i_l[9:6] == 0 {
                nest = nest + 16'd1;
            }
        }
    }
    always_ff {
        if_reset {
            func = 0;
        } else {
            if modes != 3 {
                func = mix(slow, other);
            }
        }
    }
    always_ff {
        if_reset {
            chain = 0;
            count = 0;
        } else {
            chain = arms ^ slow;
            if i_l[4:2] == 0 {
                count = count + 16'd1;
            }
            if i_l[12:10] == 0 {
                count = 0;
            }
        }
    }
    always_ff {
        if_reset {
            word[15:4] = 0;
        } else {
            word[15:4] = {i_l[15:12] == 0, 11'd0} ^ word[15:4];
        }
    }
    always_ff {
        if_reset {
            both = 0;
        } else {
            both = word + 16'd1;
        }
    }
    always_ff {
        if_reset {
            for i in 0..4 {
                mem[i] = 0;
            }
        } else {
            for i in 0..4 {
                if modes == i {
                    mem[i] = mem[i] ^ slow;
                }
            }
        }
    }
    always_ff {
        if_reset {
            swap0 = 1;
            swap1 = 2;
        } else {
            if modes[1] {
                swap0 = swap1 + slow;
                swap1 = swap0;
            }
        }
    }
    assign o_y = arms ^ (nest + 16'd1) ^ (func + 16'd2) ^ (chain + 16'd3) ^ (count + 16'd4);
    assign o_z = word ^ (both + 16'd11) ^ (mem[0] + 16'd5) ^ (mem[1] + 16'd6) ^ (mem[2] + 16'd7) ^ (mem[3] + 16'd8) ^ (swap0 + 16'd9) ^ (swap1 + 16'd10);
}

module Top (
    i_clk: input  clock    ,
    i_rst: input  reset    ,
    o_y0 : output logic<16>,
    o_y1 : output logic<16>,
    o_y2 : output logic<16>,
    o_z0 : output logic<16>,
    o_z1 : output logic<16>,
    o_z2 : output logic<16>,
) {
    var l: logic<16>;
    var x: logic<16>;
    always_ff {
        if_reset {
            l = 16'hace1;
            x = 16'h1234;
        } else {
            l = {l[14:0], l[15] ^ l[13] ^ l[12] ^ l[10]};
            if l[12:10] == 0 {
                x = x * 16'h6d2b + l;
            }
        }
    }
    inst u0: Shapes (i_clk, i_rst, i_l: l, i_x: x, o_y: o_y0, o_z: o_z0);
    inst u1: Shapes (i_clk, i_rst, i_l: {l[7:0], l[15:8]}, i_x: x, o_y: o_y1, o_z: o_z1);
    inst u2: Shapes (i_clk, i_rst, i_l: l ^ 16'h2222, i_x: 16'd77, o_y: o_y2, o_z: o_z2);
}
"#;

/// The outputs after each step, and how many of them left a gate at rest.
fn trace(config: &Config, threads: usize) -> (Vec<[Value; 6]>, u32) {
    let mut sim = Simulator::new(analyze_top(SHAPES, config, "Top").unwrap(), None);
    if threads > 1 {
        sim.use_event_threads(threads);
    }
    let clk = sim.get_clock("i_clk").unwrap();
    let rst = sim.get_reset("i_rst").unwrap();
    let mut rested = 0;
    let mut out = Vec::new();
    for _ in 0..2 {
        sim.step_reset(&clk, &rst);
        for _ in 0..1500 {
            sim.step(&clk);
            let ports = ["o_y0", "o_y1", "o_y2", "o_z0", "o_z1", "o_z2"];
            out.push(ports.map(|p| sim.get(p).unwrap()));
            #[cfg(not(target_family = "wasm"))]
            {
                rested += (sim.ir.idle_gates() != 0) as u32;
            }
        }
    }
    (out, rested)
}

/// Every way of running the design agrees with the interpreter, with the
/// units laid out and with one shared body for all of them.
#[test]
fn gated_statements_do_what_ungated_ones_would() {
    for use_4state in [false, true] {
        let plain = Config {
            use_4state,
            ..Default::default()
        };
        let native = Config {
            use_jit: true,
            ..plain.clone()
        };
        let shared = Config {
            hier_templates: Some(1),
            ..native.clone()
        };
        let want = trace(&plain, 1).0;
        for (config, threads) in [(&native, 1), (&shared, 1), (&native, 2), (&shared, 2)] {
            #[cfg(not(target_family = "wasm"))]
            let before = crate::backend::shared_events::BUILT.get();
            let (got, rested) = trace(config, threads);
            for (step, (w, g)) in want.iter().zip(&got).enumerate() {
                assert_eq!(w, g, "step {step} threads {threads} {config:?}");
            }
            #[cfg(not(target_family = "wasm"))]
            if crate::tests::native_on() {
                assert!(rested > 0, "no gate ever rested: {config:?}");
                let built = crate::backend::shared_events::BUILT.get() > before;
                assert_eq!(built, config.hier_templates.is_some(), "{config:?}");
            }
        }
    }
}

const BITS: &str = r#"
module Bit #(
    param I: u32 = 0,
) (
    i_clk : input  clock   ,
    i_rst : input  reset   ,
    i_x   : input  logic   ,
    i_wide: input  logic<4>,
    o_y   : output logic   ,
) {
    always_ff {
        if_reset {
            o_y = I as 1;
        } else if i_wide[I % 4] {
            o_y = i_x;
        }
    }
}

module Top (
    i_clk: input  clock     ,
    i_rst: input  reset     ,
    o_l  : output logic<16> ,
    o_p  : output logic<100>,
    o_q  : output logic<100>,
    o_r  : output logic<12> ,
    o_s  : output logic<100>,
) {
    var l: logic<16> ;
    var x: logic<100>;
    var n: logic<8>  ;
    always_ff {
        if_reset {
            l = 16'hace1;
            x = 1;
            n = 0;
        } else {
            l = {l[14:0], l[15] ^ l[13] ^ l[12] ^ l[10]};
            n += 1;
            if n[2:0] == 5 {
                x[n[6:3] * 6+:6] = l[5:0];
            }
        }
    }
    // Each stage takes the one before, every pair of bits in its own block.
    var p: logic<100>;
    for i in 0..50: g_pair {
        always_ff {
            if_reset {
                p[i * 2+:2] = i as 2;
            } else if x[i * 2] {
                p[i * 2+:2] = {x[i * 2 + 1], ~p[(i * 2 + 2) % 100]};
            }
        }
    }
    // The whole at once or fields of it, two of which share a bit.
    var q: logic<100>;
    always_ff {
        if_reset {
            q = 0;
        } else if l[7:3] == 0 {
            q = x + 3;
        } else {
            if x[4] {
                q[2:0] = x[7:5];
            }
            if l[2] {
                q[70:61] = l[15:6];
            }
            if !x[40] {
                q[99:70] = x[99:70];
            }
        }
    }
    var s: logic<100>;
    always_ff {
        if_reset {
            s = 0;
        } else {
            if x[4] {
                s[2:0] = x[7:5];
            }
            if l[7:4] == 3 {
                s[l[3:0]] = x[30];
            }
        }
    }
    var r: logic<12>;
    for i in 0..12: g_bit {
        inst u: Bit #(I: i) (i_clk, i_rst, i_x: x[i * 7], i_wide: x[60:57], o_y: r[i]);
    }
    assign o_l = l;
    assign o_p = p;
    assign o_q = q;
    assign o_r = r;
    assign o_s = s;
}
"#;

#[test]
fn stores_to_other_bits_of_a_register_do_not_meet() {
    const ALL: u128 = (1 << 100) - 1;
    for config in Config::all() {
        let mut sim = Simulator::new(analyze_top(BITS, &config, "Top").unwrap(), None);
        let clk = sim.get_clock("i_clk").unwrap();
        let rst = sim.get_reset("i_rst").unwrap();
        sim.step(&rst);
        let bits = |v: u128, at: u32, n: u32| v >> at & ((1 << n) - 1);
        let (mut l, mut x, mut n) = (0xace1u16, 1u128, 0u8);
        let mut p = (0..50).fold(0u128, |p, i| p | (i & 3) << (2 * i));
        let (mut q, mut r, mut s) = (0u128, 0xaaau16, 0u128);
        let put = |v: &mut u128, at: u32, n: u32, to: u128| {
            *v = *v & !(((1 << n) - 1) << at) | to << at;
        };
        for cycle in 0..600 {
            sim.step(&clk);
            let (l0, x0, p0) = (l, x, p);
            l = l0 << 1 | (l0 >> 15 ^ l0 >> 13 ^ l0 >> 12 ^ l0 >> 10) & 1;
            if n & 7 == 5 {
                put(&mut x, (n >> 3 & 15) as u32 * 6, 6, l0 as u128 & 63);
            }
            n = n.wrapping_add(1);
            for i in 0..50 {
                if bits(x0, 2 * i, 1) != 0 {
                    let low = bits(p0, (2 * i + 2) % 100, 1) ^ 1;
                    put(&mut p, 2 * i, 2, bits(x0, 2 * i + 1, 1) << 1 | low);
                }
            }
            if l0 >> 3 & 31 == 0 {
                q = (x0 + 3) & ALL;
            } else {
                if bits(x0, 4, 1) != 0 {
                    put(&mut q, 0, 3, bits(x0, 5, 3));
                }
                if l0 >> 2 & 1 != 0 {
                    put(&mut q, 61, 10, l0 as u128 >> 6);
                }
                if bits(x0, 40, 1) == 0 {
                    put(&mut q, 70, 30, bits(x0, 70, 30));
                }
            }
            if bits(x0, 4, 1) != 0 {
                put(&mut s, 0, 3, bits(x0, 5, 3));
            }
            if l0 >> 4 & 15 == 3 {
                put(&mut s, (l0 & 15) as u32, 1, bits(x0, 30, 1));
            }
            for i in 0..12 {
                if bits(x0, 57 + i % 4, 1) != 0 {
                    r = r & !(1 << i) | (bits(x0, 7 * i, 1) as u16) << i;
                }
            }
            let mut want = |n: &str, v: u128, w: usize| {
                let v = Value::new_biguint(v.into(), w, false);
                assert_eq!(sim.get(n).unwrap(), v, "{n} in cycle {cycle} {config:?}");
            };
            want("o_p", p, 100);
            want("o_q", q, 100);
            want("o_r", r as u128, 12);
            want("o_s", s, 100);
        }
    }
}

/// Clocks divided, gated and held by registers, a reset of the design's own,
/// and values an event stores for itself: a register read before the event
/// stores it, and one a branch stores and what follows reads.
const CLOCKS: &str = r#"
module Unit (
    i_clk: input  '_ clock    ,
    i_rst: input  '_ reset    ,
    i_l  : input     logic<16>,
    i_en : input  '_ logic    ,
    o_y  : output    logic<48>,
) {
    function pick (
        a: input logic<16>,
        b: input logic<16>,
    ) -> logic<16> {
        var t: logic<16>;
        var u: logic<33>;
        t = {a[13:1], a[14:12]};
        u = a + a;
        if b[15] {
            u = {b[15:2], 19'h4f5bd};
        }
        if t[0] {
            t = 16'h1;
            if a[3:0] <: 4'hc {
                t = a[12:4];
            }
        } else {
            u = u ^ t;
        }
        return t + u[20:5];
    }
    var a    :    logic<16>;
    var count: '_ logic<2> ;
    var warm : '_ logic    ;
    var turn :    logic<16>;
    var div  :    logic<16>;
    var gat  :    logic<16>;
    var sum  :    logic<16>;
    var word :    logic<16>;
    var old  :    logic<16>;
    var next :    logic<16>;
    var far  :    logic<16>;
    var got  :    logic<16>;
    var both :    logic<16>;
    always_ff (i_clk, i_rst) {
        if_reset {
            a    = 5;
            turn = 9;
        } else {
            if i_l[6:0] == 77 {
                a = a * 16'd5 + 16'd7;
            }
            if i_l[4:0] == 15 {
                turn = {turn[3:0], turn[15:4]} ^ i_l;
            }
        }
    }
    always_ff (i_clk, i_rst) {
        if_reset {
            count = 0;
            warm  = 1;
        } else {
            count = count + 1;
            warm  = i_l[4:0] != 9;
        }
    }
    let clk_d: '_ clock = count[1];
    let clk_g: '_ clock = i_clk & i_en;
    let rst_d: '_ reset = i_rst & warm;
    always_ff (clk_d, rst_d) {
        if_reset {
            div = 0;
        } else {
            div = a ^ 16'h55;
        }
    }
    always_ff (clk_g, rst_d) {
        if_reset {
            gat = 1;
        } else if a[3] {
            gat = a + 1;
        } else {
            gat = 16'h77;
        }
    }
    assign word[7:0] = a[15:8];
    always_ff (clk_g) {
        if a[2] {
            word[15:8] = a[7:0];
        }
    }
    always_ff (i_clk) {
        sum = word ^ gat;
    }
    always_ff (i_clk) {
        far = old - 16'd3;
        old = next ^ 16'h0ff0;
        next = a + 16'd9;
    }
    always_ff (i_clk) {
        got[turn[3:0]] = 1;
        got            = pick(a - 16'hb229, turn);
        got[9:1]       = a[12:5];
    }
    always_ff (i_clk) {
        if turn[1] {
            both      = pick(a, turn);
            both[3:0] = pick(turn, a) >> 2;
        }
    }
    assign o_y = {div ^ got, gat + far + both, sum ^ old};
}

module Top (
    i_clk: input  '_ clock    ,
    i_rst: input  '_ reset    ,
    o_y0 : output    logic<48>,
    o_y1 : output    logic<48>,
) {
    var l: logic<16>;
    var g: '_ logic ;
    always_ff (i_clk, i_rst) {
        if_reset {
            l = 1;
            g = 0;
        } else {
            l = {l[14:0], l[15] ^ l[13] ^ l[12] ^ l[10]};
            g = l[3:0] == 2;
        }
    }
    inst u0: Unit (i_clk, i_rst, i_l: l, i_en: g, o_y: o_y0);
    inst u1: Unit (i_clk, i_rst, i_l: l ^ 16'd21, i_en: g, o_y: o_y1);
}
"#;

/// Nothing but the design opens a gate here: no step sets an input.
#[test]
fn gates_follow_clocks_and_resets_of_the_design() {
    for use_4state in [false, true] {
        let plain = Config {
            use_4state,
            ..Default::default()
        };
        let native = Config {
            use_jit: true,
            ..plain.clone()
        };
        let shared = Config {
            hier_templates: Some(1),
            ..native.clone()
        };
        let trace = |config: &Config, threads: usize| {
            let mut sim = Simulator::new(analyze_top(CLOCKS, config, "Top").unwrap(), None);
            if threads > 1 {
                sim.use_event_threads(threads);
            }
            let clk = sim.get_clock("i_clk").unwrap();
            let rst = sim.get_reset("i_rst").unwrap();
            sim.step_reset(&clk, &rst);
            let steps = (0..4000).map(|_| {
                sim.step(&clk);
                ["o_y0", "o_y1"].map(|p| sim.get(p).unwrap())
            });
            steps.collect::<Vec<_>>()
        };
        let want = trace(&plain, 1);
        for (config, threads) in [(&native, 1), (&shared, 1), (&native, 2)] {
            for (step, (w, g)) in want.iter().zip(trace(config, threads)).enumerate() {
                assert_eq!(*w, g, "step {step} threads {threads} {config:?}");
            }
        }
    }
}
