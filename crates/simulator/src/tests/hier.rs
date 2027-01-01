//! Hierarchy templates: a cell instantiated several times is scheduled once
//! and its instances run shared code.  Random cells are wired so that the
//! instance graph has cycles the statement graph does not; the result must
//! match the build without templates.

use super::*;

const IN: usize = 4;
const OUT: usize = 3;
const CELLS: usize = 4;
const TOP_IN: usize = 3;

/// `(op, lhs, rhs)`; operands index the inputs, then earlier temps.
type Term = (usize, usize, usize);

struct Cell {
    /// A second term writes the upper half from its own statement.
    temps: Vec<(Term, Option<Term>)>,
    /// Temp each output reads.
    outs: Vec<usize>,
}

impl Cell {
    fn operand(&self, k: usize) -> String {
        if k < IN {
            format!("a{k}")
        } else {
            format!("t{}", k - IN)
        }
    }

    /// Inputs each output depends on, as bit masks.
    fn deps(&self) -> Vec<u32> {
        let mut of: Vec<u32> = (0..IN).map(|k| 1 << k).collect();
        for &((_, l, r), hi) in &self.temps {
            let mut d = of[l] | of[r];
            if let Some((_, l2, r2)) = hi {
                d |= of[l2] | of[r2];
            }
            of.push(d);
        }
        self.outs.iter().map(|&t| of[IN + t]).collect()
    }
}

enum Source {
    Top(usize),
    Cell(usize, usize),
}

struct Design {
    cell: Cell,
    /// Per cell, per input.
    wiring: Vec<Vec<Source>>,
}

fn generate(seed: u64) -> Design {
    let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let mut temps = Vec::new();
    for k in 0..6 + rng.below(6) {
        let term = (rng.below(4), rng.below(IN + k), rng.below(IN + k));
        let hi = rng
            .chance(30)
            .then(|| (rng.below(4), rng.below(IN + k), rng.below(IN + k)));
        temps.push((term, hi));
    }
    let outs = (0..OUT).map(|_| rng.below(temps.len())).collect();
    let cell = Cell { temps, outs };
    let deps = cell.deps();
    // Port graph: node `c * (IN + OUT) + p`, inputs first.
    let node = |c: usize, p: usize| c * (IN + OUT) + p;
    let mut succ: Vec<Vec<usize>> = vec![Vec::new(); CELLS * (IN + OUT)];
    for c in 0..CELLS {
        for (j, &d) in deps.iter().enumerate() {
            for i in 0..IN {
                if d & (1 << i) != 0 {
                    succ[node(c, i)].push(node(c, IN + j));
                }
            }
        }
    }
    let reaches = |succ: &Vec<Vec<usize>>, from: usize, to: usize| {
        let mut stack = vec![from];
        let mut seen = vec![false; succ.len()];
        while let Some(n) = stack.pop() {
            if n == to {
                return true;
            }
            if !std::mem::replace(&mut seen[n], true) {
                stack.extend(succ[n].iter().copied());
            }
        }
        false
    };
    let mut wiring: Vec<Vec<Source>> = (0..CELLS).map(|_| Vec::new()).collect();
    let mut slots: Vec<(usize, usize)> = (0..CELLS)
        .flat_map(|c| (0..IN).map(move |i| (c, i)))
        .collect();
    rng.shuffle(&mut slots);
    let mut chosen: Vec<Vec<Option<Source>>> = (0..CELLS)
        .map(|_| (0..IN).map(|_| None).collect())
        .collect();
    for (c, i) in slots {
        let mut src = Source::Top(rng.below(TOP_IN));
        if rng.chance(75) {
            for _ in 0..8 {
                let (k, j) = (rng.below(CELLS), rng.below(OUT));
                if !reaches(&succ, node(c, i), node(k, IN + j)) {
                    succ[node(k, IN + j)].push(node(c, i));
                    src = Source::Cell(k, j);
                    break;
                }
            }
        }
        chosen[c][i] = Some(src);
    }
    for (c, ins) in chosen.into_iter().enumerate() {
        wiring[c] = ins.into_iter().map(|s| s.unwrap()).collect();
    }
    Design { cell, wiring }
}

fn emit(d: &Design) -> String {
    let ops = ["+", "^", "&", "|"];
    let mut s = String::from("module Cell (\n    clk: input clock,\n    rst: input reset,\n");
    for i in 0..IN {
        s += &format!("    a{i}: input logic<8>,\n");
    }
    for j in 0..OUT {
        s += &format!("    y{j}: output logic<8>,\n");
    }
    s += "    r: output logic<8>,\n    z: output logic<8>,\n) {\n";
    for (k, &((op, l, r), hi)) in d.cell.temps.iter().enumerate() {
        s += &format!("    var t{k}: logic<8>;\n");
        match hi {
            None => {
                s += &format!(
                    "    assign t{k} = {} {} {};\n",
                    d.cell.operand(l),
                    ops[op],
                    d.cell.operand(r)
                );
            }
            Some((op2, l2, r2)) => {
                s += &format!(
                    "    assign t{k}[3:0] = {}[3:0] {} {}[3:0];\n",
                    d.cell.operand(l),
                    ops[op],
                    d.cell.operand(r)
                );
                s += &format!(
                    "    assign t{k}[7:4] = {}[7:4] {} {}[7:4];\n",
                    d.cell.operand(l2),
                    ops[op2],
                    d.cell.operand(r2)
                );
            }
        }
    }
    for (j, &t) in d.cell.outs.iter().enumerate() {
        s += &format!("    assign y{j} = t{t};\n");
    }
    // A version chain: `v` reads the first value of `u`.
    s += "    var u: logic<8>;\n    var v: logic<8>;\n    always_comb {\n        u = a0 + 8'd1;\n        v = u;\n        u = u ^ a1;\n    }\n    assign z = u + v;\n";
    s += "    var q: logic<8>;\n    always_ff {\n        if_reset { q = 0; }\n        else { q = q + y0; }\n    }\n    assign r = q;\n}\n";
    s += "module Top (\n    clk: input clock,\n    rst: input reset,\n";
    for i in 0..TOP_IN {
        s += &format!("    i{i}: input logic<8>,\n");
    }
    for c in 0..CELLS {
        for j in 0..OUT {
            s += &format!("    o{c}_{j}: output logic<8>,\n");
        }
        s += &format!("    r{c}: output logic<8>,\n    z{c}: output logic<8>,\n");
    }
    s += ") {\n";
    for c in 0..CELLS {
        for j in 0..OUT {
            s += &format!("    var w{c}_{j}: logic<8>;\n    assign o{c}_{j} = w{c}_{j};\n");
        }
    }
    for (c, ins) in d.wiring.iter().enumerate() {
        s += &format!("    inst c{c}: Cell (\n        clk,\n        rst,\n");
        for (i, src) in ins.iter().enumerate() {
            let text = match src {
                Source::Top(k) => format!("i{k}"),
                Source::Cell(k, j) => format!("w{k}_{j}"),
            };
            s += &format!("        a{i}: {text},\n");
        }
        for j in 0..OUT {
            s += &format!("        y{j}: w{c}_{j},\n");
        }
        s += &format!("        r: r{c},\n        z: z{c},\n    );\n");
    }
    s += "}\n";
    s
}

fn outputs(sim: &mut Simulator) -> Vec<Value> {
    let mut v = Vec::new();
    for c in 0..CELLS {
        for j in 0..OUT {
            v.push(sim.get(&format!("o{c}_{j}")).unwrap());
        }
        v.push(sim.get(&format!("r{c}")).unwrap());
        v.push(sim.get(&format!("z{c}")).unwrap());
    }
    v
}

fn check_seeds(seeds: std::ops::Range<u64>, use_4state: bool) {
    let flat = Config {
        use_jit: true,
        use_4state,
        ..Default::default()
    };
    check_seeds_with(seeds, flat);
}

fn check_seeds_with(seeds: std::ops::Range<u64>, flat: Config) {
    let mut engaged = 0;
    let n = seeds.end - seeds.start;
    for seed in seeds {
        let code = emit(&generate(seed));
        let hier = Config {
            hier_templates: Some(1),
            ..flat.clone()
        };
        let a = analyze_top(&code, &flat, "Top").unwrap();
        let b = match analyze_top(&code, &hier, "Top") {
            Ok(ir) => ir,
            Err(e) => panic!("seed {seed}: {e:?}\n{code}"),
        };
        assert_eq!(b.required_comb_passes, 1, "seed {seed}\n{code}");
        if b.hier_shared_blocks > 0 {
            engaged += 1;
            // A root of class calls must still land as compiled cells.
            if flat.use_jit && crate::tests::native_on() {
                let root = b.dataflow.as_ref().and_then(|d| d.root.as_ref());
                assert!(root.is_some(), "seed {seed}: no root cells\n{code}");
                assert!(!b.hier_runs.is_empty(), "seed {seed}: no runs\n{code}");
            }
        }
        let mut sa = Simulator::new(a, None);
        let mut sb = Simulator::new(b, None);
        let mut rng = Rng(seed + 1);
        for sim in [&mut sa, &mut sb] {
            let clk = sim.get_clock("clk").unwrap();
            let rst = sim.get_reset("rst").unwrap();
            sim.step_reset(&clk, &rst);
        }
        for step in 0..4 {
            let inputs: Vec<u64> = (0..TOP_IN).map(|_| rng.next() & 0xff).collect();
            for sim in [&mut sa, &mut sb] {
                for (k, &x) in inputs.iter().enumerate() {
                    sim.set(&format!("i{k}"), Value::new(x, 8, false));
                }
                let clk = sim.get_clock("clk").unwrap();
                sim.step(&clk);
            }
            assert_eq!(
                outputs(&mut sa),
                outputs(&mut sb),
                "seed {seed} step {step} inputs {inputs:x?}\n{code}"
            );
        }
    }
    assert!(
        engaged * 2 > n,
        "templates engaged in only {engaged} of {n} seeds"
    );
}

#[test]
fn hier_templates_match_flat_2state() {
    check_seeds(0..48, false);
}

/// The cells of a template may be cut along any grouping of its units.
#[cfg(not(target_family = "wasm"))]
#[test]
fn any_grouping_of_a_template_matches_flat() {
    use crate::ir::opt::regroup::{Mode, TEST_MODE};
    for seed in 0..4 {
        TEST_MODE.set(Some(Mode::Random(seed)));
        check_seeds(0..12, seed % 2 == 1);
    }
    TEST_MODE.set(None);
}

/// Instances independent of each other run a class together, and that changes
/// no value.
#[cfg(not(target_family = "wasm"))]
#[test]
fn independent_instances_run_together() {
    use crate::ir::run::hier::BATCHED;
    if !crate::backend::lir::enabled() {
        return;
    }
    let before = BATCHED.get();
    check_seeds(0..8, false);
    assert!(BATCHED.get() > before);
}

/// A cell driving one bit of a word of registers stores into the word
/// without logging, so its class still goes on threads.
#[cfg(not(target_family = "wasm"))]
#[test]
fn a_cell_driving_a_bit_of_a_register_word_runs_on_threads() {
    use crate::ir::run::hier::{BATCHED, POOLED};
    use crate::sim_threads::{Pool, TEST_POOL};
    if !crate::backend::lir::enabled() {
        return;
    }
    const N: usize = 6;
    let mut code = String::from(
        "module Cell (
    clk: input clock,
    rst: input reset,
    a: input logic<8>,
    y: output logic<8>,
    z: output logic<16>,
) {
    var v: logic<9>;
    assign v[0] = ^a;
    for j in 0..8: g {
        always_ff {
            if_reset { v[j + 1] = 0; }
            else { v[j + 1] = v[j] ^ a[j]; }
        }
    }
    assign y = v[8:1];
    assign z = {v[7:0], a & v[8:1]};
}
module Top (
    clk: input clock,
    rst: input reset,
    i: input logic<8>,
",
    );
    for c in 0..N {
        code += &format!("    y{c}: output logic<8>,\n    z{c}: output logic<16>,\n");
    }
    code += ") {\n";
    for c in 0..N {
        code += &format!("    inst c{c}: Cell (clk, rst, a: i + 8'd{c}, y: y{c}, z: z{c});\n");
    }
    code += "}\n";
    let flat = Config {
        use_jit: true,
        ..Default::default()
    };
    let hier = Config {
        hier_templates: Some(1),
        ..flat.clone()
    };
    let run = |config: &Config| {
        let mut sim = Simulator::new(analyze_top(&code, config, "Top").unwrap(), None);
        assert_eq!(
            sim.ir.hier_shared_blocks > 0,
            config.hier_templates.is_some()
        );
        let clk = sim.get_clock("clk").unwrap();
        let rst = sim.get_reset("rst").unwrap();
        sim.step_reset(&clk, &rst);
        let mut seen = Vec::new();
        for x in [3u64, 3, 0x81, 0xff, 0, 7] {
            sim.set("i", Value::new(x, 8, false));
            sim.step(&clk);
            for c in 0..N {
                seen.push(sim.get(&format!("y{c}")).unwrap());
                seen.push(sim.get(&format!("z{c}")).unwrap());
            }
        }
        seen
    };
    let expected = run(&flat);
    let before = BATCHED.get();
    assert_eq!(run(&hier), expected);
    assert!(BATCHED.get() > before);
    let Some(pool) = Pool::start(3) else {
        return;
    };
    TEST_POOL.set(Some(pool));
    let before = POOLED.get();
    assert_eq!(run(&hier), expected);
    TEST_POOL.set(None);
    assert!(POOLED.get() > before);
}

/// A cell that does not compile is interpreted for each instance, and the
/// cells around it still run as code.
#[cfg(not(target_family = "wasm"))]
#[test]
fn a_template_cell_that_does_not_compile_is_interpreted() {
    if !crate::backend::lir::enabled() {
        return;
    }
    const N: usize = 3;
    let mut code = String::from(
        "module DivCell (
    clk: input clock,
    rst: input reset,
    a: input logic<200>,
    y: output logic<200>,
    z: output logic<200>,
) {
    var r: logic<200>;
    var d: logic<200>;
    always_ff {
        if_reset { r = 1; } else { r += a; }
    }
    assign d = (r + a) / (a | 1);
    assign y = d ^ r;
    assign z = d + a;
}
module DivTop (
    clk: input clock,
    rst: input reset,
    i: input logic<200>,
",
    );
    for c in 0..N {
        code += &format!("    y{c}: output logic<200>,\n    z{c}: output logic<200>,\n");
    }
    code += ") {\n";
    for c in 0..N {
        code += &format!("    inst c{c}: DivCell (clk, rst, a: i + 200'd{c}, y: y{c}, z: z{c});\n");
    }
    code += "}\n";
    let run = |hier_templates: Option<usize>| {
        let config = Config {
            use_jit: true,
            hier_templates,
            ..Default::default()
        };
        let mut sim = Simulator::new(analyze_top(&code, &config, "DivTop").unwrap(), None);
        if hier_templates.is_some() {
            let space = sim.ir.dataflow.as_ref().expect("cells");
            let of = &space.templates[0].jit;
            assert_eq!(of.interp.len(), 1);
            assert!(of.loops.is_empty());
        }
        let clk = sim.get_clock("clk").unwrap();
        let rst = sim.get_reset("rst").unwrap();
        sim.step_reset(&clk, &rst);
        let mut seen = Vec::new();
        for x in [3u64, 3, 0, 0x1234_5678_9abc, 7, 7, 1] {
            sim.set("i", Value::new(x, 200, false));
            sim.step(&clk);
            for c in 0..N {
                seen.push(sim.get(&format!("y{c}")).unwrap());
                seen.push(sim.get(&format!("z{c}")).unwrap());
            }
        }
        seen
    };
    assert_eq!(run(Some(1)), run(None));
}

/// Only data orders the calls of different instances: the block `c1`
/// reads shares `w` with the statement `c2` drives, so keeping the two in the
/// order of the list would close a loop and put both into one cell.
#[cfg(not(target_family = "wasm"))]
#[test]
fn calls_of_apart_instances_stay_in_cells_of_their_own() {
    if !crate::backend::lir::enabled() {
        return;
    }
    let code = r#"
    module Cell (
        clk: input  clock   ,
        rst: input  reset   ,
        a  : input  logic<8>,
        y  : output logic<8>,
    ) {
        var r: logic<8>;
        always_ff {
            if_reset { r = 1; } else { r += a; }
        }
        assign y = r ^ a;
    }
    module Top (
        clk: input  clock    ,
        rst: input  reset    ,
        i  : input  logic<8> ,
        o  : output logic<24>,
    ) {
        var y0: logic<8> ;
        var y1: logic<8> ;
        var y2: logic<8> ;
        var y3: logic<8> ;
        var y4: logic<8> ;
        var w : logic<16>;
        inst c0: Cell (clk, rst, a: i, y: y0);
        var p : logic<8> ;
        always_comb {
            if i[0] {
                w[7:0] = y0 + 1;
                p      = y0;
            } else {
                w[7:0] = y0;
                p      = 3;
            }
        }
        inst c1: Cell (clk, rst, a: p, y: y1);
        inst c3: Cell (clk, rst, a: i + 3, y: y3);
        inst c4: Cell (clk, rst, a: y3, y: y4);
        inst c2: Cell (clk, rst, a: y4, y: y2);
        assign w[15:8] = y2 + 1;
        assign o = {w, y1};
    }
    "#;
    let run = |hier_templates: Option<usize>| {
        let config = Config {
            use_jit: true,
            hier_templates,
            ..Default::default()
        };
        let mut sim = Simulator::new(analyze_top(code, &config, "Top").unwrap(), None);
        if hier_templates.is_some() {
            let root = sim.ir.dataflow.as_ref().and_then(|d| d.root.as_ref());
            assert!(root.expect("cells").jit.interp.is_empty());
        }
        let clk = sim.get_clock("clk").unwrap();
        let rst = sim.get_reset("rst").unwrap();
        sim.step_reset(&clk, &rst);
        [3u64, 3, 0, 0x81, 0xff, 7].map(|x| {
            sim.set("i", Value::new(x, 8, false));
            sim.step(&clk);
            sim.get("o").unwrap()
        })
    };
    assert_eq!(run(Some(1)), run(None));
}

#[test]
fn hier_templates_match_flat_4state() {
    check_seeds(48..80, true);
}

#[test]
fn templates_no_marks_can_lead_match_flat() {
    crate::ir::opt::dataflow::DECLINE.set(true);
    check_seeds(80..128, false);
    crate::ir::opt::dataflow::DECLINE.set(false);
}

/// The instances of a template call one shared body of the native backend.
#[cfg(not(target_family = "wasm"))]
#[test]
fn hier_templates_match_flat_native_events() {
    use crate::backend::shared_events::BUILT;
    if !crate::backend::lir::enabled() {
        return;
    }
    for (seeds, use_4state) in [(152..176, false), (176..188, true)] {
        let flat = Config {
            use_jit: true,
            use_4state,
            ..Default::default()
        };
        let before = BUILT.get();
        check_seeds_with(seeds.clone(), flat.clone());
        check_nested(seeds.start + 200..seeds.start + 206, flat);
        assert!(BUILT.get() > before, "no event called a shared body");
    }
}

/// A shared event body storing a wide value into comb storage marks its
/// readers when only bytes past the first one change.
#[cfg(not(target_family = "wasm"))]
#[test]
fn a_shared_event_body_marks_a_wide_store_changing_its_upper_bytes() {
    use crate::backend::shared_events::BUILT;
    if !crate::tests::native_on() {
        return;
    }
    let code = r#"
    module Sub (
        clk: input  clock     ,
        rst: input  reset     ,
        a  : input  logic<8>  ,
        q  : output logic<64> ,
        y  : output logic<8>  ,
    ) {
        var r: logic<64>;
        always_ff {
            if_reset { r = 0; } else { r = r + {a, 56'd0}; }
        }
        assign q = r;
        assign y = q[63:56] ^ a;
    }
    module Top (
        clk: input  clock   ,
        rst: input  reset   ,
        a  : input  logic<8>,
        y0 : output logic<8>,
        y1 : output logic<8>,
        y2 : output logic<8>,
        y3 : output logic<8>,
        z  : output logic<8>,
    ) {
        var q0: logic<64>;
        var q1: logic<64>;
        var q2: logic<64>;
        var q3: logic<64>;
        inst u0: Sub (clk, rst, a, q: q0, y: y0);
        inst u1: Sub (clk, rst, a, q: q1, y: y1);
        inst u2: Sub (clk, rst, a, q: q2, y: y2);
        inst u3: Sub (clk, rst, a, q: q3, y: y3);
        assign z = q0[63:56] + q1[63:56] + q2[63:56] + q3[63:56];
    }
    "#;
    let flat = Config {
        use_jit: true,
        ..Default::default()
    };
    let hier = Config {
        hier_templates: Some(1),
        ..flat.clone()
    };
    let before = BUILT.get();
    let mut sims: Vec<Simulator> = [&flat, &hier]
        .into_iter()
        .map(|c| Simulator::new(analyze_top(code, c, "Top").unwrap(), None))
        .collect();
    assert!(BUILT.get() > before, "no event called a shared body");
    let ports = ["y0", "y1", "y2", "y3", "z"];
    for sim in sims.iter_mut() {
        let clk = sim.get_clock("clk").unwrap();
        let rst = sim.get_reset("rst").unwrap();
        sim.step_reset(&clk, &rst);
    }
    for (step, a) in [1u64, 2, 3, 4, 5].into_iter().enumerate() {
        let mut got = Vec::new();
        for sim in sims.iter_mut() {
            sim.set("a", Value::new(a, 8, false));
            let clk = sim.get_clock("clk").unwrap();
            sim.step(&clk);
            got.push(ports.map(|p| sim.get(p).unwrap()));
        }
        assert_eq!(got[0], got[1], "step {step}");
    }
}

/// Tests building in parallel share one conversion of a template instead of
/// each converting it.
#[test]
fn parallel_tests_share_one_template_conversion() {
    let config = Config {
        use_jit: true,
        dut_reuse: true,
        hier_templates: Some(1),
        ..Default::default()
    };
    let top: veryl_parser::resource_table::StrId = "Top".into();
    let mut checked = false;
    for seed in 0..8 {
        let code = emit(&generate(seed));
        let air_ir = analyze_air(&code);
        let session = crate::ir::BuildSession::new(&air_ir, &config, &[top]);
        let resources = veryl_parser::resource_table::export_tables();
        let texts = veryl_parser::text_table::export_tables();
        let engaged: Vec<bool> = std::thread::scope(|s| {
            let workers: Vec<_> = (0..2)
                .map(|_| {
                    let (resources, texts, session) = (&resources, &texts, &session);
                    std::thread::Builder::new()
                        .stack_size(crate::IR_WALK_STACK_BYTES)
                        .spawn_scoped(s, move || {
                            veryl_parser::resource_table::import_tables(resources);
                            veryl_parser::text_table::import_tables(texts);
                            crate::ir::convert::reuse::HIER_CLAIM_STALL
                                .with(|d| d.set(std::time::Duration::from_millis(200)));
                            session.build_ir(top).unwrap().hier_shared_blocks > 0
                        })
                        .unwrap()
                })
                .collect();
            workers.into_iter().map(|w| w.join().unwrap()).collect()
        });
        if !engaged.iter().all(|&e| e) {
            continue;
        }
        assert_eq!(session.hier_conversions(), 1, "seed {seed}\n{code}");
        checked = true;
        break;
    }
    assert!(checked, "no seed built a template");
}

/// A template's async reset, derived inside the parent, asserts with the
/// edge the parent takes, not one settle later through the port copy.
#[test]
fn hier_template_async_reset_from_parent_net() {
    let code = r#"
    module Sub (
        clk  : input  clock          ,
        rst_l: input  reset_async_low,
        q    : output logic          ,
    ) {
        var r: logic;
        always_ff (clk, rst_l) {
            if_reset { r = 1'b0; } else { r = 1'b1; }
        }
        assign q = r;
    }
    module SubH (
        clk  : input  clock           ,
        rst_h: input  reset_async_high,
        q    : output logic           ,
    ) {
        var r: logic;
        always_ff (clk, rst_h) {
            if_reset { r = 1'b0; } else { r = 1'b1; }
        }
        assign q = r;
    }
    module Top (
        clk : input  clock,
        trig: input  logic,
        q0  : output logic,
        q1  : output logic,
        q2  : output logic,
    ) {
        var f: logic;
        always_ff (clk) { f = trig; }
        let n    : logic               = ~f;
        let rst_a: '_ reset_async_low  = n;
        let rst_b: '_ reset_async_low  = n;
        inst u0: Sub (clk, rst_l: rst_a, q: q0);
        inst u1: Sub (clk, rst_l: rst_b, q: q1);
        let rst_h: '_ reset_async_high = ~rst_a;
        inst u2: SubH (clk, rst_h, q: q2);
    }
    "#;
    for hier in [None, Some(1)] {
        let config = Config {
            hier_templates: hier,
            ..Default::default()
        };
        let ir = analyze_top(code, &config, "Top").unwrap();
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("clk").unwrap();
        sim.set("trig", Value::new(0, 1, false));
        for _ in 0..4 {
            sim.step(&clk);
        }
        sim.set("trig", Value::new(1, 1, false));
        sim.step(&clk);
        for q in ["q0", "q1", "q2"] {
            assert_eq!(sim.get(q).unwrap(), Value::new(0, 1, false), "{q} {hier:?}");
        }
    }
}

/// A gated clock inside a template: the master's cone raises it outside the
/// template's cells, which must still bring it back down at the low phase
/// although the enable, a flop the cells read, no longer changes.
#[test]
fn hier_template_gated_clock_with_master_cone() {
    let mut fill = String::new();
    for i in 0..40 {
        let prev = if i == 0 {
            "q".to_string()
        } else {
            format!("t{}", i - 1)
        };
        fill += &format!("        var t{i}: logic<8>;\n        assign t{i} = {prev} ^ 8'd{i};\n");
    }
    let code = format!(
        r#"
    module Cell (
        clk: input  '_ clock,
        rst: input  '_ reset,
        o  : output logic<8>,
    ) {{
        var en: logic;
        always_ff (clk, rst) {{
            if_reset {{ en = 0; }} else {{ en = 1; }}
        }}
        let gclk: '_ clock = clk & en;
        var q: logic<8>;
        always_ff (gclk, rst) {{
            if_reset {{ q = 0; }} else {{ q += 1; }}
        }}
{fill}        assign o = t39;
    }}
    module Top (
        clk: input  '_ clock,
        rst: input  '_ reset,
        o0 : output logic<8>,
        o1 : output logic<8>,
    ) {{
        inst c0: Cell (clk, rst, o: o0);
        inst c1: Cell (clk, rst, o: o1);
    }}
"#
    );
    let run = |hier: Option<usize>| {
        let config = Config {
            use_jit: true,
            hier_templates: hier,
            ..Default::default()
        };
        let ir = analyze_top(&code, &config, "Top").unwrap();
        let cells = ir.hier_shared_blocks;
        // The root's dataflow cells take the cone's place: the clock marks
        // its readers.
        let root_cells = ir.dataflow.as_ref().is_some_and(|d| d.root_set().is_some());
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("clk").unwrap();
        let rst = sim.get_reset("rst").unwrap();
        sim.step_reset(&clk, &rst);
        let mut seen = Vec::new();
        for _ in 0..12 {
            sim.step(&clk);
            seen.push((sim.get("o0").unwrap(), sim.get("o1").unwrap()));
        }
        (seen, cells, sim.master_cone_settles > 0 || root_cells)
    };
    let (flat, _, _) = run(None);
    let (hier, cells, partial) = run(Some(1));
    assert!(
        cells > 0 && partial,
        "cells {cells} partial settle {partial}"
    );
    assert_eq!(flat, hier);
}

/// A template's comb reads its flops: every commit that changes one must
/// rerun the cells reading it, though nothing compares the flops.
#[test]
fn hier_template_cells_follow_their_flops() {
    let code = r#"
    module Acc (
        clk: input  clock   ,
        rst: input  reset   ,
        a  : input  logic<8>,
        o  : output logic<8>,
    ) {
        var r: logic<8>;
        var s: logic<8>;
        always_ff (clk, rst) {
            if_reset { r = 0; s = 1; } else { r += a; s = s + r; }
        }
        let x: logic<8> = r ^ 8'h5a;
        let y: logic<8> = x + s;
        assign o = y ^ {r[3:0], s[7:4]};
    }
    module Top (
        clk: input  clock   ,
        rst: input  reset   ,
        a  : input  logic<8>,
        o0 : output logic<8>,
        o1 : output logic<8>,
    ) {
        let b: logic<8> = a + 8'd3;
        inst u0: Acc (clk, rst, a, o: o0);
        inst u1: Acc (clk, rst, a: b, o: o1);
    }
    "#;
    let run = |hier: Option<usize>| {
        let config = Config {
            use_jit: true,
            hier_templates: hier,
            ..Default::default()
        };
        let ir = analyze_top(code, &config, "Top").unwrap();
        let cells = ir.hier_shared_blocks;
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("clk").unwrap();
        let rst = sim.get_reset("rst").unwrap();
        sim.step_reset(&clk, &rst);
        let mut seen = Vec::new();
        for i in 0..24u64 {
            // Inputs that hold still for a few cycles leave the flops as the
            // only thing changing.
            sim.set("a", Value::new(i / 4, 8, false));
            sim.step(&clk);
            seen.push((sim.get("o0").unwrap(), sim.get("o1").unwrap()));
        }
        (seen, cells)
    };
    let (flat, _) = run(None);
    let (hier, cells) = run(Some(1));
    assert!(cells > 0, "no template engaged");
    assert_eq!(flat, hier);
}

/// A template whose levels do not settle falls back, and the top then builds
/// exactly as it would without templates.
#[test]
fn a_fallen_back_template_builds_as_flat() {
    let n = 70;
    let mut code = String::from(
        "module Sub (a: input logic<8>, x: output logic<8>) { assign x = a + 8'd1; }\n\
         module Top (i: input logic<8>, o: output logic<8>) {\n",
    );
    for k in 0..=n {
        code.push_str(&format!("    var w{k}: logic<8>;\n"));
    }
    code.push_str("    assign w0 = i;\n");
    for k in 0..n {
        code.push_str(&format!("    inst s{k}: Sub (a: w{k}, x: w{});\n", k + 1));
    }
    code.push_str(&format!("    assign o = w{n};\n}}\n"));
    let top: veryl_parser::resource_table::StrId = "Top".into();
    let air_ir = analyze_air(&code);
    let build = |hier| {
        let config = Config {
            hier_templates: hier,
            ..Default::default()
        };
        crate::ir::BuildSession::new(&air_ir, &config, &[top])
            .build_ir(top)
            .unwrap()
    };
    let (flat, hier) = (build(None), build(Some(1)));
    assert_eq!(hier.hier_shared_blocks, 0, "the template did not fall back");
    assert_eq!(hier.comb_statements.len(), flat.comb_statements.len());
    assert_eq!(hier.comb_values.len(), flat.comb_values.len());
    assert_eq!(hier.ff_values.len(), flat.ff_values.len());
    let mut sim = Simulator::new(hier, None);
    sim.set("i", Value::new(5, 8, false));
    assert_eq!(sim.get("o").unwrap(), Value::new(75, 8, false));
}

/// `[test] shared_modules` makes exactly the named modules templates, however
/// small they are.
#[test]
fn a_named_module_becomes_a_template() {
    let code = r#"
    module Inc (a: input logic<8>, x: output logic<8>) { assign x = a + 8'd1; }
    module Dec (a: input logic<8>, x: output logic<8>) { assign x = a - 8'd1; }
    module Top (i: input logic<8>, o: output logic<8>, p: output logic<8>) {
        var w: logic<8>;
        var v: logic<8>;
        inst i0: Inc (a: i, x: w);
        inst i1: Inc (a: w, x: o);
        inst d0: Dec (a: i, x: v);
        inst d1: Dec (a: v, x: p);
    }
    "#;
    let top: veryl_parser::resource_table::StrId = "Top".into();
    let air_ir = analyze_air(code);
    let build = |named: &[&str]| {
        let config = Config {
            use_jit: true,
            shared_modules: named.iter().map(|s| s.to_string()).collect(),
            ..Default::default()
        };
        crate::ir::BuildSession::new(&air_ir, &config, &[top])
            .build_ir(top)
            .unwrap()
    };
    assert_eq!(build(&[]).hier_shared_blocks, 0);
    let inc = build(&["Inc"]);
    let both = build(&["Inc", "Dec"]);
    assert!(inc.hier_shared_blocks > 0);
    assert!(both.hier_shared_blocks > inc.hier_shared_blocks);
    let mut sim = Simulator::new(both, None);
    sim.set("i", Value::new(5, 8, false));
    assert_eq!(sim.get("o").unwrap(), Value::new(7, 8, false));
    assert_eq!(sim.get("p").unwrap(), Value::new(3, 8, false));
}

/// Builds `code` without templates and with `named` shared, steps both
/// through `inputs` on `a`, and returns the second build's session counters
/// `(conversions, matched)` once every port in `ports` agreed.
fn compare_named(
    code: &str,
    flat: Config,
    named: &[&str],
    ports: &[&str],
    inputs: &[u64],
) -> (usize, usize) {
    let top: veryl_parser::resource_table::StrId = "Top".into();
    let air_ir = analyze_air(code);
    let shared = Config {
        shared_modules: named.iter().map(|s| s.to_string()).collect(),
        ..flat.clone()
    };
    let session = crate::ir::BuildSession::new(&air_ir, &shared, &[top]);
    let mut sims = [
        Simulator::new(
            crate::ir::BuildSession::new(&air_ir, &flat, &[top])
                .build_ir(top)
                .unwrap(),
            None,
        ),
        Simulator::new(session.build_ir(top).unwrap(), None),
    ];
    for sim in sims.iter_mut() {
        let clk = sim.get_clock("clk").unwrap();
        let rst = sim.get_reset("rst").unwrap();
        sim.step_reset(&clk, &rst);
    }
    for (step, &a) in inputs.iter().enumerate() {
        let mut got = Vec::new();
        for sim in sims.iter_mut() {
            sim.set("a", Value::new(a, 8, false));
            let clk = sim.get_clock("clk").unwrap();
            sim.step(&clk);
            got.push(
                ports
                    .iter()
                    .map(|p| sim.get(p).unwrap())
                    .collect::<Vec<_>>(),
            );
        }
        assert_eq!(got[0], got[1], "step {step}");
    }
    (session.hier_conversions(), session.hier_matched())
}

/// A template whose hazard block sits on a false cycle orders in one pass by
/// splitting only that block, like the flat build.
#[test]
fn a_template_splits_its_block_on_a_false_cycle() {
    let code = r#"
    module Rf (
        clk : input  clock       ,
        rst : input  reset       ,
        i_wa: input  logic<2>    ,
        i_wd: input  logic<8>    ,
        i_ra: input  logic<2> [2],
        o_rd: output logic<8> [2],
    ) {
        var mem: logic<8> [4];
        always_ff {
            if_reset {
                mem = '{default: 0};
            } else {
                mem[i_wa] = i_wd;
            }
        }
        for r in 0..2 :g {
            assign o_rd[r] = mem[i_ra[r]];
        }
    }
    module Lane (
        clk: input  clock   ,
        rst: input  reset   ,
        a  : input  logic<8>,
        q  : output logic<8>,
    ) {
        var sel: logic<3> [2];
        var c  : logic<2> [2];
        var x  : logic<8> [2];
        var o  : logic<8> [2];
        var p  : logic<8> [2];
        var ra : logic<2> [2];
        var rd : logic<8> [2];
        assign sel = '{a[4:2], a[7:5]};
        assign c   = '{a[1:0], a[3:2]};
        assign x   = '{a, ~a};
        assign q   = o[0] ^ o[1] ^ p[0] ^ p[1];

        always_comb {
            for l in 0..2 {
                var k: logic<3>;
                k     = sel[l];
                ra[l] = k[1:0];
                o[l]  = if k[2] ? rd[l] : 8'd0;
            }
        }
        inst u: Rf (
            clk         ,
            rst         ,
            i_wa: a[1:0],
            i_wd: a     ,
            i_ra: ra    ,
            o_rd: rd    ,
        );
        always_comb {
            for l in 0..2 {
                var t: logic<8>;
                case c[l] {
                    2'd3   : t = x[l];
                    default: {}
                }
                case c[l] {
                    2'd3   : p[l] = t;
                    2'd2   : p[l] = 8'h01;
                    default: p[l] = 8'h00;
                }
            }
        }
    }
    module Top (
        clk: input  clock   ,
        rst: input  reset   ,
        a  : input  logic<8>,
        q0 : output logic<8>,
        q1 : output logic<8>,
    ) {
        var na: logic<8>;
        assign na = ~a;
        inst l0: Lane (clk, rst, a, q: q0);
        inst l1: Lane (clk, rst, a: na, q: q1);
    }
    "#;
    let flat = Config {
        use_jit: true,
        ..Default::default()
    };
    let inputs = [0x5f, 0xa7, 0x3c, 0xff, 0x81, 0x24, 0xdb, 0x66];
    let (conversions, _) = compare_named(code, flat, &["Lane"], &["q0", "q1"], &inputs);
    assert!(conversions > 0, "not a template");
}

/// Specializations of a named module that differ only in a parameter read as
/// a value, here through a child of their own, run one template.
#[test]
fn specializations_differing_in_a_value_parameter_share_a_template() {
    let code = r#"
    module Hit #(param P: u32 = 0) (a: input logic<8>, x: output logic) {
        assign x = a[1:0] == P;
    }
    module Port #(param P: u32 = 0) (
        clk: input  clock   ,
        rst: input  reset   ,
        a  : input  logic<8>,
        q  : output logic<8>,
    ) {
        var hit: logic;
        var r  : logic<8>;
        inst u_hit: Hit #(P) (a, x: hit);
        always_ff {
            if_reset { r = 0; } else if hit { r = r + a; }
        }
        assign q = r;
    }
    module Top (
        clk: input  clock     ,
        rst: input  reset     ,
        a  : input  logic<8>  ,
        q  : output logic<8>[4],
    ) {
        for i in 0..4 :g {
            inst u: Port #(P: i) (clk, rst, a, q: q[i]);
        }
    }
    "#;
    let inputs = [0, 1, 2, 3, 5, 6, 7, 9];
    let jit = Config {
        use_jit: true,
        ..Default::default()
    };
    assert_eq!(compare_named(code, jit, &["Port"], &["q"], &inputs), (1, 3));
}

/// A parameter that shapes the code keeps each specialization to itself,
/// with the same results.
#[test]
fn specializations_differing_in_shape_convert_flat() {
    let code = r#"
    module Port #(param P: u32 = 0) (
        clk: input  clock   ,
        rst: input  reset   ,
        a  : input  logic<8>,
        q  : output logic<8>,
    ) {
        var r: logic<8>;
        if P == 0 :g {
            always_ff { if_reset { r = 0; } else { r = r + a; } }
        } else {
            always_ff { if_reset { r = 0; } else { r = r ^ a; } }
        }
        assign q = r;
    }
    module Top (
        clk: input  clock     ,
        rst: input  reset     ,
        a  : input  logic<8>  ,
        q  : output logic<8>[4],
    ) {
        for i in 0..4 :g {
            inst u: Port #(P: i % 2) (clk, rst, a, q: q[i]);
        }
    }
    "#;
    let jit = Config {
        use_jit: true,
        ..Default::default()
    };
    let (_, matched) = compare_named(code, jit, &["Port"], &["q"], &[1, 2, 3, 4]);
    assert_eq!(matched, 0);
}

/// Two templates each have an instance at the same relative offset: their
/// class runs and partitions must not be taken for each other.
#[test]
fn two_templates_keep_their_own_runs() {
    let code = r#"
    module Inc (a: input logic<8>, x: output logic<8>) { assign x = a + 8'd1; }
    module Mix (a: input logic<8>, b: input logic<8>, x: output logic<8>, y: output logic<8>) {
        var t: logic<8>;
        assign t = a ^ b;
        assign x = t + 8'd3;
        assign y = t & a;
    }
    module Top (i: input logic<8>, j: input logic<8>, o: output logic<8>, p: output logic<8>, q: output logic<8>) {
        var w: logic<8>;
        var v: logic<8>;
        var u: logic<8>;
        inst i0: Inc (a: i, x: w);
        inst i1: Inc (a: w, x: o);
        inst m0: Mix (a: i, b: j, x: v, y: u);
        inst m1: Mix (a: v, b: u, x: p, y: q);
    }
    "#;
    let top: veryl_parser::resource_table::StrId = "Top".into();
    let air_ir = analyze_air(code);
    let base = Config {
        use_jit: true,
        ..Default::default()
    };
    let build = |named: &[&str]| {
        let config = Config {
            shared_modules: named.iter().map(|s| s.to_string()).collect(),
            ..base.clone()
        };
        crate::ir::BuildSession::new(&air_ir, &config, &[top])
            .build_ir(top)
            .unwrap()
    };
    let shared = build(&["Inc", "Mix"]);
    assert!(shared.hier_shared_blocks > 0);
    let mut flat = Simulator::new(build(&[]), None);
    let mut sim = Simulator::new(shared, None);
    let mut rng = Rng(7);
    for step in 0..16 {
        let (i, j) = (rng.next() & 0xff, rng.next() & 0xff);
        for s in [&mut flat, &mut sim] {
            s.set("i", Value::new(i, 8, false));
            s.set("j", Value::new(j, 8, false));
            s.step(&Event::clock(VarId::SYNTHETIC));
        }
        for name in ["o", "p", "q"] {
            assert_eq!(sim.get(name), flat.get(name), "{name} step {step} {base:?}");
        }
    }
}

/// A named module instantiated under a generate loop and an `if` generate,
/// inside an instance with overridden parameters, still becomes a template.
#[test]
fn a_named_template_under_generate_and_a_param_override() {
    let code = r#"
    module Sub (a: input logic<8>, x: output logic<8>) { assign x = a + 8'd1; }
    module Empty (a: input logic<8>, x: output logic<8>) { assign x = a; }
    module Mid #(param P: u32 = 0) (i: input logic<8>, o: output logic<8>) {
        var w: logic<8> [3];
        assign w[0] = i;
        for k in 0..2 :g {
            if P == 0 :h {
                inst s: Sub (a: w[k], x: w[k + 1]);
            } else {
                inst e: Empty (a: w[k], x: w[k + 1]);
            }
        }
        assign o = w[2];
    }
    module Top (i: input logic<8>, o: output logic<8>) {
        inst u: Mid #(P: 0) (i, o);
    }
    "#;
    let top: veryl_parser::resource_table::StrId = "Top".into();
    let air_ir = analyze_air(code);
    let config = Config {
        use_jit: true,
        shared_modules: vec!["Sub".to_string()],
        ..Default::default()
    };
    let ir = crate::ir::BuildSession::new(&air_ir, &config, &[top])
        .build_ir(top)
        .unwrap();
    assert!(ir.hier_shared_blocks > 0, "not a template");
}

/// One specialization several tops instantiate is not a group of them.
#[test]
fn a_specialization_reached_from_several_tops_is_one() {
    let code = r#"
    module Sub (a: input logic<8>, x: output logic<8>) { assign x = a + 8'd1; }
    module TopA (i: input logic<8>, o: output logic<8>) {
        var w: logic<8>;
        inst s0: Sub (a: i, x: w);
        inst s1: Sub (a: w, x: o);
    }
    module TopB (i: input logic<8>, o: output logic<8>) {
        var w: logic<8>;
        inst s0: Sub (a: i, x: w);
        inst s1: Sub (a: w, x: o);
    }
    "#;
    let air_ir = analyze_air(code);
    let tops: Vec<veryl_parser::resource_table::StrId> = vec!["TopA".into(), "TopB".into()];
    let set = crate::ir::hier::template_set(&air_ir, &tops, None, &["Sub".to_string()]);
    assert_eq!(set.templates.len(), 1);
    assert!(set.groups.is_empty() && set.lifted.is_empty());
}

const GROUPS: usize = 2;

/// `generate`'s design as a module `Group`, instantiated `GROUPS` times
/// under a new `Top`: the first group reads the top inputs, each later one
/// the previous group's outputs.
fn emit_nested(d: &Design) -> String {
    let mut s = emit(d).replace("module Top (", "module Group (");
    s += "module Top (\n    clk: input clock,\n    rst: input reset,\n";
    for i in 0..TOP_IN {
        s += &format!("    i{i}: input logic<8>,\n");
    }
    for g in 0..GROUPS {
        for c in 0..CELLS {
            for j in 0..OUT {
                s += &format!("    g{g}_o{c}_{j}: output logic<8>,\n");
            }
            s += &format!("    g{g}_r{c}: output logic<8>,\n    g{g}_z{c}: output logic<8>,\n");
        }
    }
    s += ") {\n";
    for g in 0..GROUPS {
        s += &format!("    inst g{g}: Group (\n        clk,\n        rst,\n");
        for i in 0..TOP_IN {
            let src = if g == 0 {
                format!("i{i}")
            } else {
                format!("g{}_o{i}_0", g - 1)
            };
            s += &format!("        i{i}: {src},\n");
        }
        for c in 0..CELLS {
            for j in 0..OUT {
                s += &format!("        o{c}_{j}: g{g}_o{c}_{j},\n");
            }
            s += &format!("        r{c}: g{g}_r{c},\n        z{c}: g{g}_z{c},\n");
        }
        s += "    );\n";
    }
    s += "}\n";
    s
}

fn nested_outputs(sim: &mut Simulator) -> Vec<Value> {
    let mut v = Vec::new();
    for g in 0..GROUPS {
        for c in 0..CELLS {
            for j in 0..OUT {
                v.push(sim.get(&format!("g{g}_o{c}_{j}")).unwrap());
            }
            v.push(sim.get(&format!("g{g}_r{c}")).unwrap());
            v.push(sim.get(&format!("g{g}_z{c}")).unwrap());
        }
    }
    v
}

/// Templates nested in a template: `Cell` inside `Group`, both shared.
fn check_nested(seeds: std::ops::Range<u64>, flat: Config) {
    let mut nested = 0;
    let n = seeds.end - seeds.start;
    for seed in seeds {
        let code = emit_nested(&generate(seed));
        let hier = Config {
            shared_modules: vec!["Group".to_string(), "Cell".to_string()],
            ..flat.clone()
        };
        let a = analyze_top(&code, &flat, "Top").unwrap();
        let b = match analyze_top(&code, &hier, "Top") {
            Ok(ir) => ir,
            Err(e) => panic!("seed {seed}: {e:?}\n{code}"),
        };
        assert_eq!(b.required_comb_passes, 1, "seed {seed}\n{code}");
        let templates: crate::HashSet<u64> = b
            .hier_runs
            .iter()
            .flatten()
            .map(|r| r.cells.fingerprint)
            .collect();
        if templates.len() >= 2 {
            nested += 1;
        }
        let mut sa = Simulator::new(a, None);
        let mut sb = Simulator::new(b, None);
        let mut rng = Rng(seed + 1);
        for sim in [&mut sa, &mut sb] {
            let clk = sim.get_clock("clk").unwrap();
            let rst = sim.get_reset("rst").unwrap();
            sim.step_reset(&clk, &rst);
        }
        for step in 0..4 {
            let inputs: Vec<u64> = (0..TOP_IN).map(|_| rng.next() & 0xff).collect();
            for sim in [&mut sa, &mut sb] {
                for (k, &x) in inputs.iter().enumerate() {
                    sim.set(&format!("i{k}"), Value::new(x, 8, false));
                }
                let clk = sim.get_clock("clk").unwrap();
                sim.step(&clk);
            }
            assert_eq!(
                nested_outputs(&mut sa),
                nested_outputs(&mut sb),
                "seed {seed} step {step} inputs {inputs:x?}\n{code}"
            );
        }
    }
    if crate::tests::dataflow_on() {
        assert!(
            nested * 2 > n,
            "nested templates ran their cells in only {nested} of {n} seeds"
        );
    }
}

#[test]
fn nested_templates_match_flat_2state() {
    check_nested(
        200..232,
        Config {
            use_jit: true,
            ..Default::default()
        },
    );
}

#[test]
fn nested_templates_match_flat_4state() {
    check_nested(
        232..248,
        Config {
            use_jit: true,
            use_4state: true,
            ..Default::default()
        },
    );
}

/// A named module instantiating itself is shared at its outermost level only:
/// a nested specialization of the group being converted would wait on that
/// conversion.
#[test]
fn a_named_module_instantiating_itself_builds() {
    let code = r#"
    module Tree #(param N: u32 = 4) (i: input logic<8>, o: output logic<8>) {
        if N == 1 :g {
            assign o = i + 8'd1;
        } else {
            var a: logic<8>;
            inst l: Tree #(N: N / 2) (i, o: a);
            inst r: Tree #(N: N / 2) (i: a, o);
        }
    }
    module Top (i: input logic<8>, o: output logic<8>, p: output logic<8>) {
        var w: logic<8>;
        inst t0: Tree (i, o: w);
        inst t1: Tree (i: w, o);
        assign p = w;
    }
    "#;
    let top: veryl_parser::resource_table::StrId = "Top".into();
    // Leaked so that a hung build does not hold the test at the join.
    let air_ir: &'static air::Ir = Box::leak(Box::new(analyze_air(code)));
    let config: &'static Config = Box::leak(Box::new(Config {
        use_jit: true,
        shared_modules: vec!["Tree".to_string()],
        ..Default::default()
    }));
    let resources = veryl_parser::resource_table::export_tables();
    let texts = veryl_parser::text_table::export_tables();
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::Builder::new()
        .stack_size(crate::IR_WALK_STACK_BYTES)
        .spawn(move || {
            veryl_parser::resource_table::import_tables(&resources);
            veryl_parser::text_table::import_tables(&texts);
            let ir = crate::ir::BuildSession::new(air_ir, config, &[top])
                .build_ir(top)
                .unwrap();
            let mut sim = Simulator::new(ir, None);
            sim.set("i", Value::new(5, 8, false));
            let _ = tx.send((sim.get("o").unwrap(), sim.get("p").unwrap()));
        })
        .unwrap();
    let got = rx
        .recv_timeout(std::time::Duration::from_secs(60))
        .expect("the build hung");
    assert_eq!(got, (Value::new(13, 8, false), Value::new(9, 8, false)));
}

/// Specializations of a named module with a gated clock below them run as
/// they do without templates.
#[test]
fn specializations_with_a_gated_clock_inside_match_flat() {
    let code = r#"
    module Gate (
        clk: input  '_ clock,
        rst: input  '_ reset,
        en : input  logic   ,
        a  : input  logic<8>,
        q  : output logic<8>,
    ) {
        let gclk: '_ clock = clk & en;
        var r: logic<8>;
        always_ff (gclk, rst) {
            if_reset { r = 0; } else { r = r + a; }
        }
        assign q = r;
    }
    module Port #(param P: u32 = 0) (
        clk: input  '_ clock  ,
        rst: input  '_ reset  ,
        a  : input  logic<8>,
        q  : output logic<8>,
    ) {
        var en: logic;
        always_ff (clk, rst) {
            if_reset { en = 0; } else { en = a[1:0] == P; }
        }
        inst u_gate: Gate (clk, rst, en, a, q);
    }
    module Top (
        clk: input  '_ clock     ,
        rst: input  '_ reset     ,
        a  : input  logic<8>   ,
        q  : output logic<8>[4],
    ) {
        for i in 0..4 :g {
            inst u: Port #(P: i) (clk, rst, a, q: q[i]);
        }
    }
    "#;
    let inputs = [0, 1, 2, 3, 5, 6, 7, 9, 10, 4, 3, 2];
    let jit = Config {
        use_jit: true,
        ..Default::default()
    };
    compare_named(code, jit, &["Port"], &["q"], &inputs);
}

/// An async reset derived in the top reaches a template nested in another
/// with the edge the top takes, through both template boundaries.
#[test]
fn nested_template_async_reset_from_parent_net() {
    let code = r#"
    module Sub (
        clk  : input  clock          ,
        rst_l: input  reset_async_low,
        q    : output logic          ,
    ) {
        var r: logic;
        always_ff (clk, rst_l) {
            if_reset { r = 1'b0; } else { r = 1'b1; }
        }
        assign q = r;
    }
    module Mid (
        clk  : input  clock          ,
        rst_l: input  reset_async_low,
        q0   : output logic          ,
        q1   : output logic          ,
    ) {
        inst s0: Sub (clk, rst_l, q: q0);
        inst s1: Sub (clk, rst_l, q: q1);
    }
    module Top (
        clk : input  clock,
        trig: input  logic,
        q   : output logic<4>,
    ) {
        var f: logic;
        always_ff (clk) { f = trig; }
        let n    : logic              = ~f;
        let rst_a: '_ reset_async_low = n;
        inst m0: Mid (clk, rst_l: rst_a, q0: q[0], q1: q[1]);
        inst m1: Mid (clk, rst_l: rst_a, q0: q[2], q1: q[3]);
    }
    "#;
    for named in [vec![], vec!["Mid", "Sub"]] {
        let config = Config {
            shared_modules: named.iter().map(|s| s.to_string()).collect(),
            ..Default::default()
        };
        let ir = analyze_top(code, &config, "Top").unwrap();
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("clk").unwrap();
        sim.set("trig", Value::new(0, 1, false));
        for _ in 0..4 {
            sim.step(&clk);
        }
        assert_eq!(
            sim.get("q").unwrap(),
            Value::new(0xf, 4, false),
            "{named:?}"
        );
        sim.set("trig", Value::new(1, 1, false));
        sim.step(&clk);
        assert_eq!(sim.get("q").unwrap(), Value::new(0, 4, false), "{named:?}");
    }
}

/// A session starts from the plan of an earlier one with templates in it, and
/// finds all of its code; one that named a module in vain is not kept.
#[cfg(not(target_family = "wasm"))]
#[test]
fn a_kept_plan_holds_templates() {
    use crate::backend::code_cache::{TEST_DIR, USES};
    use crate::ir::opt::regroup::{Mode, TEST_MODE};
    if !crate::tests::native_on() {
        return;
    }
    let thread = std::thread::current().id();
    let dir = std::env::temp_dir().join(format!("veryl_hier_{}_{thread:?}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    TEST_DIR.set(Some(dir.clone()));
    let top: veryl_parser::resource_table::StrId = "Top".into();
    let run = |ir| {
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("clk").unwrap();
        let rst = sim.get_reset("rst").unwrap();
        sim.step_reset(&clk, &rst);
        let mut rng = Rng(5);
        let mut seen = Vec::new();
        for _ in 0..6 {
            for k in 0..TOP_IN {
                sim.set(&format!("i{k}"), Value::new(rng.next() & 0xff, 8, false));
            }
            sim.step(&clk);
            seen.push(outputs(&mut sim));
        }
        seen
    };
    let (mut shared, mut regrouped) = (0, 0);
    // Designs no other test builds: the cells one has made at the moment are
    // shared, and a plan without its own is not kept.
    for seed in 1000..1012 {
        let code = emit(&generate(seed));
        let air_ir = analyze_air(&code);
        let build = |config: &Config| {
            crate::backend::cells::cache_clear();
            let mut session = crate::ir::BuildSession::new(&air_ir, config, &[top]);
            session.keep_plans(String::new(), format!("seed {seed}"));
            let built = session.build_ir(top).unwrap();
            (built, session.kept_plans_used())
        };
        let config = Config {
            use_jit: true,
            hier_templates: Some(1),
            ..Default::default()
        };
        let (first, used) = build(&config);
        assert_eq!(used, 0, "seed {seed}");
        let blocks = first.hier_shared_blocks;
        shared += (blocks > 0) as usize;
        let expected = run(first);
        let saved = USES.get().1;
        let (second, used) = build(&config);
        assert_eq!(used, 1, "seed {seed}");
        assert_eq!(second.hier_shared_blocks, blocks, "seed {seed}");
        assert_eq!(run(second), expected, "seed {seed}\n{code}");
        assert_eq!(USES.get().1, saved, "seed {seed}: compiled again\n{code}");
        // The cells a run asked for are used without planning the rest anew.
        let cells = |ir: &Ir| {
            ir.hier_runs
                .iter()
                .flatten()
                .map(|r| r.cells.clone())
                .next()
        };
        TEST_MODE.set(Some(Mode::Shuffle(seed)));
        let (other, _) = build(&config);
        TEST_MODE.set(None);
        if let Some(old) = cells(&other)
            && let Some(regroup) = &old.source.regroup
            && let Some(better) = regroup.better(&[], None)
        {
            better.save();
            for _ in 0..2 {
                let (ir, used) = build(&config);
                assert_eq!(used, 1, "seed {seed}");
                let now = cells(&ir).unwrap().source.regroup.clone().unwrap();
                assert_eq!(now.cell, better.cell, "seed {seed}");
                assert_eq!(run(ir), expected, "seed {seed} regrouped\n{code}");
            }
            regrouped += (better.cell != regroup.cell) as usize;
        }
        let in_vain = Config {
            hier_templates: None,
            shared_modules: vec!["Nowhere".to_string()],
            ..config
        };
        for _ in 0..2 {
            assert_eq!(build(&in_vain).1, 0, "seed {seed}");
        }
    }
    TEST_DIR.set(None);
    std::fs::remove_dir_all(&dir).unwrap();
    assert!(shared > 6, "templates in only {shared} designs");
    assert!(regrouped > 3, "other cells in only {regrouped} designs");
}

/// Builds of a design edited over and over follow the choices of the one
/// before, and simulate as a build from nothing does.
#[cfg(not(target_family = "wasm"))]
#[test]
fn an_edited_design_follows_its_last_build() {
    use crate::backend::code_cache::TEST_DIR;
    use crate::ir::comb::ordered::TAKEN;
    use crate::ir::keep::last_build::{FOLLOWED, REUSED};
    use crate::ir::opt::regroup::{Mode, TEST_MODE};
    if !crate::tests::native_on() {
        return;
    }
    let thread = std::thread::current().id();
    let dir = std::env::temp_dir().join(format!("veryl_edit_{}_{thread:?}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    TEST_DIR.set(Some(dir.clone()));
    let top: veryl_parser::resource_table::StrId = "Top".into();
    let run = |ir| {
        let mut sim = Simulator::new(ir, None);
        let clk = sim.get_clock("clk").unwrap();
        let rst = sim.get_reset("rst").unwrap();
        sim.step_reset(&clk, &rst);
        let mut rng = Rng(5);
        let mut seen = Vec::new();
        for _ in 0..6 {
            for k in 0..TOP_IN {
                sim.set(&format!("i{k}"), Value::new(rng.next() & 0xff, 8, false));
            }
            sim.step(&clk);
            seen.push(outputs(&mut sim));
        }
        seen
    };
    let mut taken = [0; 2];
    for seed in 2000..2010 {
        let mut rng = Rng(seed | 1);
        let mut design = generate(seed);
        let mut added: Vec<String> = Vec::new();
        let mut counted = String::from("y0");
        // The wiring has no loop as long as an output depends on no more.
        let most = design.cell.deps();
        for step in 0..10 {
            if step > 0 {
                let n = design.cell.temps.len();
                match rng.below(8) {
                    0 => design.cell.temps[rng.below(n)].0.0 = rng.below(4),
                    1 => {
                        let mut operand = || rng.below(IN + n);
                        let (l, r) = (operand(), operand());
                        design.cell.temps.push(((rng.below(4), l, r), None));
                    }
                    2 => drop(added.pop()),
                    // Orders the instances another way.
                    6 | 7 => {
                        let (k, j) = (rng.below(n), rng.below(OUT));
                        let temp = design.cell.temps[k].0;
                        let out = design.cell.outs[j];
                        for _ in 0..8 {
                            design.cell.temps[k].0.1 = rng.below(IN + k);
                            design.cell.outs[j] = rng.below(n);
                            let now = design.cell.deps();
                            if now.iter().zip(&most).all(|(a, b)| a & !b == 0) {
                                break;
                            }
                            design.cell.temps[k].0 = temp;
                            design.cell.outs[j] = out;
                        }
                    }
                    // Only a register reads it, which so far may have had no
                    // place of its own.
                    3 | 4 => counted = format!("t{}", rng.below(n)),
                    // A register, and a reader of it ahead of the others.
                    _ => added.push(format!("a{}", rng.below(IN))),
                }
            }
            let mut code = emit(&design);
            code = code.replacen("q = q + y0;", &format!("q = q + {counted};"), 1);
            for (k, a) in added.iter().enumerate() {
                let new = format!(
                    "    var e{k}: logic<8>;\n    always_ff {{\n        if_reset {{ e{k} = 0; }}\n        else {{ e{k} = e{k} + {a}; }}\n    }}\n    var u: logic<8>;\n"
                );
                code = code.replacen("    var u: logic<8>;\n", &new, 1);
                code = code.replacen(
                    "u = a0 + 8'd1;",
                    &format!("u = a0 + 8'd1;\n        u = u ^ e{k};"),
                    1,
                );
            }
            let ir = analyze_air(&code);
            for (flat, hier_templates) in [Some(1), None].into_iter().enumerate() {
                let config = Config {
                    use_jit: true,
                    hier_templates,
                    ..Default::default()
                };
                let before = TAKEN.get();
                let build = |kept: bool, mode: Option<Mode>| {
                    crate::backend::cells::cache_clear();
                    TEST_MODE.set(mode);
                    let mut session = crate::ir::BuildSession::new(&ir, &config, &[top]);
                    if kept {
                        session.keep_plans(format!("{seed}"), code.clone());
                    }
                    let built = session.build_ir(top).unwrap();
                    TEST_MODE.set(None);
                    run(built)
                };
                let expected = build(false, None);
                // Every other step starts from cells a run might have chosen.
                let mode = (step % 2 == 0).then_some(Mode::Shuffle(seed + step));
                assert_eq!(
                    build(true, mode),
                    expected,
                    "seed {seed} step {step}\n{code}"
                );
                taken[flat] += TAKEN.get() - before;
            }
        }
    }
    TEST_DIR.set(None);
    std::fs::remove_dir_all(&dir).unwrap();
    let (storage, cells) = FOLLOWED.get();
    assert!(storage > 1000, "only {storage} variables stayed");
    assert!(cells > 1000, "only {cells} units kept their cells");
    assert!(taken.iter().all(|&n| n > 10), "only {taken:?} orders taken");
    assert!(REUSED.get() > 300, "only {} functions reused", REUSED.get());
    let patched = crate::ir::comb::ordered::PATCHED.get();
    assert!(patched > 10, "only {patched} orders patched");
    let templates = crate::ir::comb::ordered::TEMPLATES.get();
    assert!(templates > 10, "only {templates} orders of templates taken");
}

/// An edit in a template that ties one instance to another needs another
/// order, though the logic around the instances is the same.
#[cfg(not(target_family = "wasm"))]
#[test]
fn a_template_reading_more_is_ordered_anew() {
    use crate::backend::code_cache::TEST_DIR;
    use crate::ir::comb::ordered::TAKEN;
    if !crate::tests::native_on() {
        return;
    }
    let dir = std::env::temp_dir().join(format!("veryl_reorder_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    TEST_DIR.set(Some(dir.clone()));
    let top: veryl_parser::resource_table::StrId = "Top".into();
    let config = Config {
        use_jit: true,
        hier_templates: Some(1),
        ..Default::default()
    };
    let before = TAKEN.get();
    // `(what y is, what is added to q, o after one clock, orders taken)`.
    let steps = [
        ("q", "a", 2, 0),
        ("q", "a + 8'd1", 3, 1),
        ("q + a", "a", 24, 1),
        ("a + q", "a", 24, 2),
    ];
    for (y, add, o, taken) in steps {
        let code = format!(
            "module Cell (clk: input clock, rst: input reset, a: input logic<8>, y: output logic<8>) {{
                var q: logic<8>;
                var p: logic<8>;
                always_ff {{ if_reset {{ q = 1; }} else {{ q = q + {add}; }} }}
                assign p = {y};
                assign y = p;
            }}
            module Top (clk: input clock, rst: input reset, i: input logic<8>, o: output logic<8>) {{
                var w: logic<8>;
                inst c0: Cell (clk, rst, a: w, y: o);
                inst c1: Cell (clk, rst, a: i, y: w);
            }}"
        );
        let ir = analyze_air(&code);
        crate::backend::cells::cache_clear();
        let mut session = crate::ir::BuildSession::new(&ir, &config, &[top]);
        session.keep_plans("reorder".into(), code.clone());
        let mut sim = Simulator::new(session.build_ir(top).unwrap(), None);
        assert_eq!(session.hier_conversions(), 1);
        let (clk, rst) = (sim.get_clock("clk").unwrap(), sim.get_reset("rst").unwrap());
        sim.step_reset(&clk, &rst);
        sim.set("i", Value::new(7, 8, false));
        sim.step(&clk);
        assert_eq!(sim.get("o"), Some(Value::new(o, 8, false)), "{y}, {add}");
        assert_eq!(TAKEN.get() - before, taken, "{y}, {add}");
    }
    TEST_DIR.set(None);
    std::fs::remove_dir_all(&dir).unwrap();
}

/// A template's cell that an edit leaves alone may gain a reader, which its
/// code of the last build knows nothing of.
#[cfg(not(target_family = "wasm"))]
#[test]
fn a_template_cell_marks_a_reader_an_edit_added() {
    use crate::backend::code_cache::TEST_DIR;
    use crate::ir::keep::last_build::REUSED;
    if !crate::tests::native_on() {
        return;
    }
    let dir = std::env::temp_dir().join(format!("veryl_reader_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    TEST_DIR.set(Some(dir.clone()));
    let top: veryl_parser::resource_table::StrId = "Top".into();
    let config = Config {
        use_jit: true,
        hier_templates: Some(1),
        ..Default::default()
    };
    let mut reused = Vec::new();
    // Whether `z` reads `p`, and its values.
    for (k, reads) in [("b", false), ("(b ^ p)", true)] {
        let many = |f: &dyn Fn(usize) -> String| (0..12).map(f).collect::<String>();
        let code = format!(
            "module Cell (clk: input clock, rst: input reset, a: input logic<32>, b: input logic<32>, y: output logic<32>, z: output logic<32>) {{
                var p: logic<32>;
                {}
                assign p = a * a;
                always_comb {{ y = p; {} }}
                always_comb {{ z = {k}; {} }}
            }}
            module Top (clk: input clock, rst: input reset, a: input logic<32>, b: input logic<32>, y0: output logic<32>, z0: output logic<32>, y1: output logic<32>, z1: output logic<32>) {{
                inst c0: Cell (clk, rst, a, b, y: y0, z: z0);
                inst c1: Cell (clk, rst, a: b, b: b, y: y1, z: z1);
                {}
            }}",
            many(&|i| format!("var ra{i}: logic<32>; var rb{i}: logic<32>; always_ff {{ if_reset {{ ra{i} = {i}; rb{i} = {i}; }} else {{ ra{i} = ra{i}; rb{i} = rb{i}; }} }}\n")),
            many(&|i| format!("if ra{i} == 32'd77 {{ y = y * ra{i} + p; }} ")),
            many(&|i| format!("if rb{i} == 32'd77 {{ z = z * rb{i} + b; }} ")),
            // Nothing happens here, so that few cells run in a settle.
            (0..40).map(|i| format!("var y_{i}: logic<32>; var z_{i}: logic<32>; inst idle_{i}: Cell (clk, rst, a: b, b: b, y: y_{i}, z: z_{i});\n")).collect::<String>(),
        );
        let ir = analyze_air(&code);
        crate::backend::cells::cache_clear();
        let before = REUSED.get();
        let mut session = crate::ir::BuildSession::new(&ir, &config, &[top]);
        session.keep_plans("reader".into(), code.clone());
        let mut sim = Simulator::new(session.build_ir(top).unwrap(), None);
        assert_eq!(session.hier_conversions(), 1);
        reused.push(REUSED.get() - before);
        let (clk, rst) = (sim.get_clock("clk").unwrap(), sim.get_reset("rst").unwrap());
        sim.step_reset(&clk, &rst);
        sim.set("b", Value::new(9, 32, false));
        // The first settles run every cell.
        for a in 0..200u64 {
            // No clock, whose registers would run the reader too.
            sim.set("a", Value::new(a, 32, false));
            sim.ensure_comb_updated();
            let z = if reads { 9 ^ (a * a) } else { 9 };
            assert_eq!(sim.get("y0"), Some(Value::new(a * a, 32, false)), "{k}");
            assert_eq!(sim.get("z0"), Some(Value::new(z, 32, false)), "{k}, {a}");
        }
    }
    assert!(reused[1] > 0);
    TEST_DIR.set(None);
    std::fs::remove_dir_all(&dir).unwrap();
}

/// Each edit brings a reader of `w`, or moves the writer of one, that the
/// order of the last build has no place for.
#[test]
fn an_edit_leaves_every_reader_its_value() {
    use crate::backend::code_cache::TEST_DIR;
    use crate::output_buffer;
    if !crate::tests::native_on() {
        return;
    }
    let sub = |body: &str| {
        let ports = "clk: input clock, rst: input reset, a: input logic<8>, b: input logic<8>, \
                     y: output logic<8>, z: output logic<8>, q: output logic<8>";
        format!(
            "module Sub ({ports}) {{ {body} }}
            module Top ({ports}) {{ inst s: Sub (clk, rst, a, b, y, z, q); }}"
        )
    };
    let reg = |w: &str, next: &str| {
        sub(&format!(
            "{w} assign z = a & b;
            always_ff {{ if_reset {{ q = 0; }} else {{ {next} }} }}"
        ))
    };
    let folded = "var w: logic<8>; assign w = a + b; assign y = w ^ 8'h55;";
    let shown = |w: &str| {
        let w = format!(
            "var w: logic<8>; assign w = {w}; assign y = a ^ 8'h55;
            always_comb {{ if a[0] {{ $display(\"%h\", w); }} }}"
        );
        reg(&w, "q = q + a;")
    };
    let step = |k: usize, from: &str| {
        format!("always_comb {{ c{k} = {from} * b; if {from}[1] {{ c{k} = {from} + a; }} }}")
    };
    let chain = |w: &str| {
        let steps: String = (1..4).map(|k| step(k, &format!("c{}", k - 1))).collect();
        let w = format!(
            "var c0: logic<8>; var c1: logic<8>; var c2: logic<8>; var c3: logic<8>;
            var w: logic<8>; assign w = {w}; assign y = c3 ^ c2 ^ c1;
            always_comb {{ if a[0] {{ $display(\"%h\", w); }} }}
            {}{steps}",
            step(0, "a")
        );
        reg(&w, "q = q + w;")
    };
    let field = "var w: logic<80>; assign w[7:0] = a + b; assign w[71:8] = 64'd0;
        assign w[79:72] = w[7:0] ^ 8'h0f; assign y = w[79:72];";
    let edits = [
        [
            reg(folded, "q = q + a;"),
            reg(folded, "q = q + a; $display(\"%h\", w);"),
        ],
        [shown("a + b"), shown("a - b")],
        [chain("a + b"), chain("c3 + b")],
        [reg(field, "q = a;"), reg(field, "q = w[7:0];")],
        [reg(field, "q = a;"), reg(field, "q = w[79:72];")],
    ];
    let thread = std::thread::current().id();
    let dir = std::env::temp_dir().join(format!("veryl_reader_{}_{thread:?}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    TEST_DIR.set(Some(dir.clone()));
    let top: veryl_parser::resource_table::StrId = "Top".into();
    for (n, codes) in edits.iter().enumerate() {
        for (code, use_4state) in codes.iter().flat_map(|c| [(c, false), (c, true)]) {
            let ir = analyze_air(code);
            let config = Config {
                use_jit: true,
                use_4state,
                ..Default::default()
            };
            let run = |kept: bool| {
                crate::backend::cells::cache_clear();
                let mut session = crate::ir::BuildSession::new(&ir, &config, &[top]);
                if kept {
                    session.keep_plans(format!("reader{n}"), code.clone());
                }
                let mut sim = Simulator::new(session.build_ir(top).unwrap(), None);
                output_buffer::enable();
                let clk = sim.get_clock("clk").unwrap();
                let rst = sim.get_reset("rst").unwrap();
                sim.step_reset(&clk, &rst);
                let mut rng = Rng(77);
                let mut seen = Vec::new();
                for _ in 0..12 {
                    for p in ["a", "b"] {
                        sim.set(p, Value::new((rng.next() >> 3) & 0xff, 8, false));
                    }
                    sim.step(&clk);
                    seen.extend(["y", "z", "q"].map(|o| format!("{:?}", sim.get(o))));
                }
                (seen, output_buffer::take())
            };
            let fresh = run(false);
            assert_eq!(run(true), fresh, "edit {n}, 4-state {use_4state}: {code}");
        }
    }
    TEST_DIR.set(None);
    std::fs::remove_dir_all(&dir).unwrap();
}
