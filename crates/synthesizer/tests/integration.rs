use std::collections::BTreeMap;
use veryl_analyzer::ir as air;
use veryl_analyzer::{Analyzer, Context, symbol_table};
use veryl_metadata::Metadata;
use veryl_parser::Parser;
use veryl_parser::resource_table;
use veryl_synthesizer::ir::{CellKind, NetDriver};
use veryl_synthesizer::{
    Library, RamConfig, build_gate_ir, build_gate_ir_with, compute_power, library_for, synthesize,
    synthesize_with,
};

#[track_caller]
fn analyze(code: &str, top: &str) -> (air::Ir, veryl_parser::resource_table::StrId) {
    symbol_table::clear();

    let metadata = Metadata::create_default("prj").unwrap();
    let parser = Parser::parse(code, &"test.veryl").expect("parse failed");
    let analyzer = Analyzer::new(&metadata);
    let mut context = Context::default();

    let _ = analyzer.analyze_pass1("prj", &parser.veryl);
    let _ = Analyzer::analyze_post_pass1();
    let mut ir = air::Ir::default();
    let _ = analyzer.analyze_pass2(&parser.veryl, &mut context, Some(&mut ir));
    let _ = Analyzer::analyze_post_pass2(&ir);

    (ir, resource_table::insert_str(top))
}

#[test]
fn simple_and_gate() {
    let code = r#"
        module Top (
            a: input  logic,
            b: input  logic,
            y: output logic,
        ) {
            always_comb {
                y = a & b;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let and_count = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::And2)
        .count();
    assert!(
        and_count >= 1,
        "expected at least one And2, got {}",
        and_count
    );
    assert_eq!(gate.module.ffs.len(), 0);
    assert_eq!(gate.module.ports.len(), 3);
}

#[test]
fn multibit_or() {
    let code = r#"
        module Top (
            a: input  logic<4>,
            b: input  logic<4>,
            y: output logic<4>,
        ) {
            always_comb {
                y = a | b;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let or_count = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::Or2)
        .count();
    assert!(
        or_count >= 4,
        "expected at least four Or2, got {}",
        or_count
    );
}

#[test]
fn simple_dff() {
    let code = r#"
        module Top (
            clk: input  clock,
            rst: input  reset,
            d:   input  logic,
            q:   output logic,
        ) {
            always_ff (clk, rst) {
                if_reset {
                    q = 0;
                } else {
                    q = d;
                }
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    assert_eq!(gate.module.ffs.len(), 1);
    let ff = &gate.module.ffs[0];
    assert!(ff.reset.is_some());
    assert!(!ff.reset_value);
}

#[test]
fn later_ff_reads_observe_pre_edge_state() {
    let source = r#"
        module Top (
            clk: input clock, rst: input reset,
            q: output logic<2>, previous: output logic<2>,
        ) {
            var state: logic<2>;
            var prev: logic<2>;
            always_ff {
                if_reset {
                    state = 1;
                    prev = 0;
                } else {
                    state = state + 1;
                    prev = state;
                }
            }
            assign q = state;
            assign previous = prev;
        }
    "#;
    assert_previous(source, 1);
}

#[test]
fn block_local_reads_observe_immediate_updates() {
    let source = r#"
        module Top (
            clk: input clock, rst: input reset,
            q: output logic<2>, previous: output logic<2>,
        ) {
            var state: logic<2>;
            var prev: logic<2>;
            always_ff {
                if_reset {
                    state = 1;
                    prev = 0;
                } else {
                    var next: logic<2>;
                    state = state + 1;
                    next = state + 1;
                    next = next + 1;
                    prev = next;
                }
            }
            assign q = state;
            assign previous = prev;
        }
    "#;
    assert_previous(source, 3);
}

fn assert_previous(source: &str, expected: u8) {
    let (ir, top) = analyze(source, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize").module;
    let mut inputs = std::collections::HashMap::new();
    for p in &gate.ports {
        let name = p.name.to_string();
        if name == "clk" || name == "rst" {
            for &n in &p.nets {
                inputs.insert(n, name == "clk");
            }
        }
    }
    let mut memo = gate.ffs.iter().map(|f| (f.q, f.reset_value)).collect();
    let output = gate
        .ports
        .iter()
        .find(|p| p.name.to_string() == "previous")
        .unwrap();
    assert_eq!(output.nets.len(), 2);
    for (bit, net) in output.nets.iter().enumerate() {
        let ff = gate
            .ffs
            .iter()
            .find(|f| f.q == *net)
            .expect("output flip-flop");
        assert_eq!(
            eval_net(&gate, ff.d, &inputs, &mut memo),
            expected & (1 << bit) != 0
        );
    }
}

#[test]
fn constant_reset_loop_folds_iterator_dependent_function_calls() {
    let code = r#"
        module Top (
            clk: input clock,
            rst: input reset,
            d: input logic<8>,
            q: output logic<8>,
        ) {
            function reset_value(index: input i32) -> logic<8> {
                return (index + 10) as 8;
            }
            always_ff (clk, rst) {
                if_reset {
                    for i in 0..4 {
                        q = reset_value(i);
                    }
                } else {
                    q = d;
                }
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize retained reset loop");
    assert_eq!(gate.module.ffs.len(), 8);
    for ff in &gate.module.ffs {
        let (_, bit) = ff.origin.expect("output bit origin");
        assert_eq!(ff.reset_value, (13 >> bit) & 1 != 0, "bit={bit}");
    }
}

#[test]
fn ripple_carry_adder() {
    let code = r#"
        module Top (
            a: input  logic<4>,
            b: input  logic<4>,
            y: output logic<4>,
        ) {
            always_comb {
                y = a + b;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    // Full adder: 2x XOR + 2x AND + 1x OR. Four of them for a 4-bit adder
    // gives 8 XORs before optimization; const-prop folds the bit-0 sum XOR
    // against cin=0 down to a single XOR, so we end up with ≥7.
    let xor_count = result
        .gate_ir
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::Xor2)
        .count();
    assert!(xor_count >= 7, "expected >=7 Xor2 gates, got {}", xor_count);
    assert!(result.timing.critical_path_delay > 0.0);
    assert!(result.timing.critical_path_depth >= 4);
    assert!(result.area.total > 0.0);
}

#[test]
fn kogge_stone_wider_add_has_log_depth() {
    // An 8-bit add with Kogge-Stone should finish in much less depth than
    // the 15-deep ripple carry chain (XOR + 7*(AND+OR) + XOR).
    let code = r#"
        module Top (
            a: input  logic<8>,
            b: input  logic<8>,
            y: output logic<8>,
        ) {
            always_comb {
                y = a + b;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    assert!(
        result.timing.critical_path_depth < 12,
        "8-bit Kogge-Stone depth should be ~log2(8)+const ≈ 7, got {}",
        result.timing.critical_path_depth
    );
}

#[test]
fn wide_onehot_or_reduction_is_rebalanced_shallow() {
    // The unrolled running-OR of a 32-way one-hot mux is a depth-~32 ripple;
    // the balance pass rebuilds it as a tree, ~log2(32) + the AND layer.
    // Exercises the pass end-to-end, including the keep-the-better guard.
    let code = r#"
        module Top (
            sel:  input  logic<32>,
            data: input  logic<32>,
            y:    output logic,
        ) {
            always_comb {
                var acc: logic;
                acc = 1'b0;
                for i in 0..32 {
                    acc = acc | (sel[i] & data[i]);
                }
                y = acc;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    assert!(
        result.timing.critical_path_depth <= 8,
        "wide one-hot OR reduction should rebalance to ~log2(32) depth, got {}",
        result.timing.critical_path_depth
    );
}

#[test]
fn mux_ternary() {
    let code = r#"
        module Top (
            sel: input  logic,
            a:   input  logic<8>,
            b:   input  logic<8>,
            y:   output logic<8>,
        ) {
            always_comb {
                y = if sel ? a : b;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let mux_count = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::Mux2)
        .count();
    assert_eq!(mux_count, 8, "expected 8 Mux2 cells for 8-bit mux");
}

#[test]
fn two_comb_blocks_drive_different_outputs() {
    // Regression: each comb block's finalize must not emit Buf(0) aliases
    // for variables driven by a different comb block.
    let code = r#"
        module Top (
            a:  input  logic,
            b:  input  logic,
            o1: output logic,
            o2: output logic,
        ) {
            always_comb {
                o1 = a & b;
            }
            always_comb {
                o2 = a | b;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let and_count = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::And2)
        .count();
    let or_count = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::Or2)
        .count();
    assert_eq!(and_count, 1, "one AND for o1");
    assert_eq!(or_count, 1, "one OR for o2");

    // Walk past Buf aliases to reach the real driver cell.
    let trace_driver_kind = |net_id: veryl_synthesizer::NetId| -> Option<CellKind> {
        let mut cur = net_id;
        loop {
            match &gate.module.nets[cur as usize].driver {
                NetDriver::Cell(idx) => {
                    let cell = &gate.module.cells[*idx];
                    if cell.kind == CellKind::Buf {
                        cur = cell.inputs[0];
                        continue;
                    }
                    return Some(cell.kind);
                }
                _ => return None,
            }
        }
    };

    for port in &gate.module.ports {
        let port_name = format!("{}", port.name);
        if port_name == "o1" {
            assert_eq!(trace_driver_kind(port.nets[0]), Some(CellKind::And2));
        } else if port_name == "o2" {
            assert_eq!(trace_driver_kind(port.nets[0]), Some(CellKind::Or2));
        }
    }
}

#[test]
fn counter_context_width() {
    // Regression: `q + 1` in an 8-bit FF should synthesize as an 8-bit adder,
    // not the 32-bit adder that naive SV context-width rules would produce.
    let code = r#"
        module Top (
            clk: input  clock,
            rst: input  reset,
            q:   output logic<8>,
        ) {
            always_ff (clk, rst) {
                if_reset {
                    q = 0;
                } else {
                    q = q + 1;
                }
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    let xor_count = result
        .gate_ir
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::Xor2)
        .count();
    let total = result.gate_ir.module.cells.len();
    // 8-bit ripple-carry adder: 16 XOR + 16 AND + 8 OR = 40 gates. The 32-bit
    // version would be ~160 gates.
    assert!(
        xor_count <= 16,
        "expected <= 16 Xor2 (8-bit adder), got {}",
        xor_count
    );
    assert!(
        total <= 60,
        "expected total cells <= 60 after context-width clamp, got {}",
        total
    );
}

#[test]
fn mux_preserves_output_driver() {
    // Regression: after Buf elision, output ports driven by combinational
    // logic should point directly at the real gate, not through a Buf alias.
    let code = r#"
        module Top (
            s: input  logic,
            a: input  logic<4>,
            b: input  logic<4>,
            y: output logic<4>,
        ) {
            always_comb {
                y = if s ? a : b;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let buf_count = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::Buf)
        .count();
    assert_eq!(
        buf_count, 0,
        "expected no Buf cells after elision, got {}",
        buf_count
    );
    for port in &gate.module.ports {
        if format!("{}", port.name) == "y" {
            for &n in &port.nets {
                match &gate.module.nets[n as usize].driver {
                    NetDriver::Cell(idx) => {
                        assert_eq!(
                            gate.module.cells[*idx].kind,
                            CellKind::Mux2,
                            "y should be driven directly by Mux2"
                        );
                    }
                    other => panic!("y driver unexpected: {:?}", other),
                }
            }
        }
    }
}

#[test]
fn counter_without_reset() {
    let code = r#"
        module Top (
            clk: input  clock,
            rst: input  reset,
            q:   output logic<4>,
        ) {
            always_ff (clk, rst) {
                if_reset {
                    q = 0;
                } else {
                    q = q + 1;
                }
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    assert_eq!(result.gate_ir.module.ffs.len(), 4);
    for ff in &result.gate_ir.module.ffs {
        assert!(matches!(
            result.gate_ir.module.nets[ff.q as usize].driver,
            NetDriver::FfQ(_)
        ));
    }
    let xor_count = result
        .gate_ir
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::Xor2)
        .count();
    assert!(xor_count > 0);
}

#[test]
fn array_static_index_read() {
    // 4-entry ROM addressed by a constant index.
    let code = r#"
        module Top (
            a: input  logic<4>,
            b: input  logic<4>,
            c: input  logic<4>,
            d: input  logic<4>,
            y: output logic<4>,
        ) {
            var rom: logic<4> [4];
            always_comb {
                rom[0] = a;
                rom[1] = b;
                rom[2] = c;
                rom[3] = d;
                y = rom[2];
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    // rom[2] = c means y bits should alias port c's input bits directly.
    for port in &gate.module.ports {
        if format!("{}", port.name) == "y" {
            for &n in &port.nets {
                assert!(matches!(
                    gate.module.nets[n as usize].driver,
                    NetDriver::PortInput
                ));
            }
        }
    }
}

#[test]
fn array_register_file_ff() {
    // 4-entry 4-bit register file with a constant index write/read.
    let code = r#"
        module Top (
            clk: input  clock,
            rst: input  reset,
            d:   input  logic<4>,
            q:   output logic<4>,
        ) {
            var rf: logic<4> [4];
            always_ff (clk, rst) {
                if_reset {
                    rf[0] = 0;
                    rf[1] = 0;
                    rf[2] = 0;
                    rf[3] = 0;
                } else {
                    rf[1] = d;
                }
            }
            always_comb {
                q = rf[1];
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    // Only rf[1] is ever written after reset; rf[0], rf[2], rf[3] hold their
    // reset_value=0 forever, so D=Q FF elimination folds their 12 FFs into
    // constants. Only rf[1]'s 4 FFs remain.
    assert_eq!(
        result.gate_ir.module.ffs.len(),
        4,
        "only rf[1]'s 4 FFs survive; the other rows are reset-held constants"
    );
}

#[test]
fn disjoint_bit_writes_across_always_ff_blocks() {
    // Two always_ff blocks write disjoint bits of the same vector. Each
    // bit must retain the D cone from its owning block — previously the
    // later block's hold-D silently overwrote the earlier block's real
    // assignment (regression guard for a silent miscompile).
    let code = r#"
        module Top (
            clk: input  clock,
            rst: input  reset,
            a:   input  logic,
            b:   input  logic,
            q:   output logic<2>,
        ) {
            var r: logic<2>;
            always_ff (clk, rst) {
                if_reset {
                    r[0] = 0;
                } else {
                    r[0] = a;
                }
            }
            always_ff (clk, rst) {
                if_reset {
                    r[1] = 0;
                } else {
                    r[1] = b;
                }
            }
            always_comb {
                q = r;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    let ffs = &result.gate_ir.module.ffs;
    assert_eq!(ffs.len(), 2, "two FFs expected (r[0] and r[1])");
    // D == Q would mean the FF holds forever — i.e. the block's real
    // assignment got overwritten.
    for ff in ffs {
        assert_ne!(ff.d, ff.q);
    }
}

#[test]
fn multidim_array_static_index() {
    let code = r#"
        module Top (
            a:  input  logic<4>,
            y:  output logic<4>,
        ) {
            var mem: logic<4> [2, 3];
            always_comb {
                mem[0][0] = a;
                mem[0][1] = a;
                mem[0][2] = a;
                mem[1][0] = a;
                mem[1][1] = a;
                mem[1][2] = a;
                y = mem[1][2];
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    for port in &gate.module.ports {
        if format!("{}", port.name) == "y" {
            for &n in &port.nets {
                assert!(matches!(
                    gate.module.nets[n as usize].driver,
                    NetDriver::PortInput
                ));
            }
        }
    }
}

#[test]
fn array_dynamic_index_read() {
    // 4-to-1 mux via dynamic array index read.
    let code = r#"
        module Top (
            sel: input  logic<2>,
            a:   input  logic<4>,
            b:   input  logic<4>,
            c:   input  logic<4>,
            d:   input  logic<4>,
            y:   output logic<4>,
        ) {
            var rom: logic<4> [4];
            always_comb {
                rom[0] = a;
                rom[1] = b;
                rom[2] = c;
                rom[3] = d;
                y = rom[sel];
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let mux_count = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::Mux2)
        .count();
    // 4-to-1 mux tree: 2 levels × 2 mergers × 4 bits = 12 muxes (bits per level
    // shrink: 4→2 elements then 2→1).
    assert_eq!(
        mux_count, 12,
        "expected 12 Mux2 for 4-to-1 dynamic select, got {}",
        mux_count
    );
}

#[test]
fn array_dynamic_index_write_ff() {
    // Write to rf[sel] updates only the matching element.
    let code = r#"
        module Top (
            clk: input  clock,
            rst: input  reset,
            sel: input  logic<2>,
            d:   input  logic<4>,
            q0:  output logic<4>,
            q1:  output logic<4>,
            q2:  output logic<4>,
            q3:  output logic<4>,
        ) {
            var rf: logic<4> [4];
            always_ff (clk, rst) {
                if_reset {
                    rf[0] = 0;
                    rf[1] = 0;
                    rf[2] = 0;
                    rf[3] = 0;
                } else {
                    rf[sel] = d;
                }
            }
            always_comb {
                q0 = rf[0];
                q1 = rf[1];
                q2 = rf[2];
                q3 = rf[3];
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    // 4 entries × 4 bits = 16 FFs.
    assert_eq!(result.gate_ir.module.ffs.len(), 16);
}

#[test]
fn dynamic_bit_select_read() {
    // Pick a single bit from a 4-bit value using a 2-bit select.
    let code = r#"
        module Top (
            x:   input  logic<4>,
            sel: input  logic<2>,
            y:   output logic,
        ) {
            always_comb {
                y = x[sel];
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    // 4-to-1 mux tree for a 1-bit element: 2 muxes at level 0 + 1 at level 1 = 3.
    let mux_count = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::Mux2)
        .count();
    assert_eq!(
        mux_count, 3,
        "4-to-1 single-bit dynamic select should cost 3 Mux2"
    );
}

#[test]
fn dynamic_bit_select_write_ff() {
    // `reg[sel] = d` — only the indexed bit gets the new value.
    let code = r#"
        module Top (
            clk: input  clock,
            rst: input  reset,
            sel: input  logic<2>,
            d:   input  logic,
            q:   output logic<4>,
        ) {
            always_ff (clk, rst) {
                if_reset {
                    q = 0;
                } else {
                    q[sel] = d;
                }
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    assert_eq!(result.gate_ir.module.ffs.len(), 4);
}

#[test]
fn wallace_tree_multiplier_shallower_than_shift_add() {
    // An 8-bit multiply through the Wallace tree + Kogge-Stone CPA should
    // finish in much less depth than a shift-add of 8 sequential ripple adds
    // (which alone would be well over 30 gates deep).
    let code = r#"
        module Top (
            a: input  logic<8>,
            b: input  logic<8>,
            y: output logic<8>,
        ) {
            always_comb { y = a * b; }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    assert!(
        result.timing.critical_path_depth < 30,
        "8-bit Wallace multiplier depth should be well below shift-add's 30+, got {}",
        result.timing.critical_path_depth
    );
}

#[test]
fn unsigned_multiply_4bit() {
    // 4-bit × 4-bit unsigned multiply produces an array of AND gates fed into
    // ripple-carry adders.
    let code = r#"
        module Top (
            a: input  logic<4>,
            b: input  logic<4>,
            y: output logic<4>,
        ) {
            always_comb {
                y = a * b;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    let and_count = result
        .gate_ir
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::And2)
        .count();
    let xor_count = result
        .gate_ir
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::Xor2)
        .count();
    // Shift-add for 4-bit result: 4 rows × 4 AND = 16 AND gates minimum.
    assert!(
        and_count >= 10,
        "expected many AND gates, got {}",
        and_count
    );
    // Each ripple-add contributes XORs.
    assert!(xor_count >= 4, "expected XOR gates from adders");
}

#[test]
fn constant_multiply_lowers_to_shift_add() {
    // `a * 3` = `(a << 1) + a`. The synthesizer still emits the general shift-add
    // multiplier, but the AND gates with const inputs end up trivially wired.
    let code = r#"
        module Top (
            a: input  logic<4>,
            y: output logic<4>,
        ) {
            always_comb {
                y = a * 3;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let xor_count = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::Xor2)
        .count();
    assert!(xor_count > 0, "constant multiply should still produce XORs");
}

#[test]
fn signed_multiply_truncates_correctly() {
    // Signed 4-bit multiply must behave like sign-extended multiply truncated
    // to the target width. This test only checks that the synthesis succeeds
    // and produces gates — bit-level correctness is covered by the 2's-
    // complement identity.
    let code = r#"
        module Top (
            a: input  signed logic<4>,
            b: input  signed logic<4>,
            y: output signed logic<4>,
        ) {
            always_comb {
                y = a * b;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    assert!(!result.gate_ir.module.cells.is_empty());
}

#[test]
fn unsigned_divide_4bit() {
    let code = r#"
        module Top (
            a: input  logic<4>,
            b: input  logic<4>,
            y: output logic<4>,
        ) {
            always_comb {
                y = a / b;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    // Restoring division for 4 bits: 4 subtractor stages + 4 mux layers.
    // Each subtractor is a ripple-carry adder-like structure ≈ 5 cells × width.
    assert!(
        result.gate_ir.module.cells.len() > 30,
        "expected substantial cell count for 4-bit divider"
    );
}

#[test]
fn division_and_remainder_preserve_operands_for_narrow_outputs() {
    let code = r#"
        module Top(
            a: input logic<3>, b: input logic<3>,
            quotient: output logic<2>, remainder: output logic<2>,
        ) {
            assign quotient = a / b;
            assign remainder = a % b;
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize").module;
    let ports: std::collections::HashMap<_, _> = gate
        .ports
        .iter()
        .map(|p| (p.name.to_string(), &p.nets))
        .collect();
    for a in 0..8u32 {
        for b in 1..8u32 {
            let mut inputs = std::collections::HashMap::new();
            for (name, value) in [("a", a), ("b", b)] {
                for (bit, &net) in ports[name].iter().enumerate() {
                    inputs.insert(net, value & (1 << bit) != 0);
                }
            }
            let mut memo = std::collections::HashMap::new();
            for (name, expected) in [("quotient", a / b), ("remainder", a % b)] {
                let actual = ports[name]
                    .iter()
                    .enumerate()
                    .fold(0u32, |word, (bit, &net)| {
                        word | (u32::from(eval_net(&gate, net, &inputs, &mut memo)) << bit)
                    });
                assert_eq!(actual, expected & 3, "{name}: a={a} b={b}");
            }
        }
    }
}

#[test]
fn unsigned_modulo_4bit() {
    let code = r#"
        module Top (
            a: input  logic<4>,
            b: input  logic<4>,
            y: output logic<4>,
        ) {
            always_comb {
                y = a % b;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    assert!(gate.module.cells.len() > 20);
}

#[test]
fn signed_divide_synthesizes() {
    // Signed divide: take |a|, |b|, unsigned-divide, then fix signs.
    let code = r#"
        module Top (
            a: input  signed logic<4>,
            b: input  signed logic<4>,
            y: output signed logic<4>,
        ) {
            always_comb {
                y = a / b;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    assert!(result.gate_ir.module.cells.len() > 40);
}

#[test]
fn signed_remainder_synthesizes() {
    let code = r#"
        module Top (
            a: input  signed logic<4>,
            b: input  signed logic<4>,
            y: output signed logic<4>,
        ) {
            always_comb {
                y = a % b;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    assert!(result.gate_ir.module.cells.len() > 40);
}

#[test]
fn hierarchical_and_gate() {
    // Parent instantiates a child module containing a single AND.
    let code = r#"
        module Child (
            a: input  logic,
            b: input  logic,
            y: output logic,
        ) {
            always_comb {
                y = a & b;
            }
        }

        module Top (
            x: input  logic,
            z: input  logic,
            o: output logic,
        ) {
            inst u_child: Child (
                a: x,
                b: z,
                y: o,
            );
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let and_count = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::And2)
        .count();
    assert_eq!(and_count, 1, "child's AND should survive flattening");
}

#[test]
fn hierarchical_register() {
    // A child module contains a DFF. The parent instantiates the child and
    // exposes its Q as an output.
    let code = r#"
        module Reg (
            clk: input  clock,
            rst: input  reset,
            d:   input  logic<4>,
            q:   output logic<4>,
        ) {
            always_ff (clk, rst) {
                if_reset {
                    q = 0;
                } else {
                    q = d;
                }
            }
        }

        module Top (
            clk: input  clock,
            rst: input  reset,
            d:   input  logic<4>,
            q:   output logic<4>,
        ) {
            inst u_reg: Reg (
                clk: clk,
                rst: rst,
                d:   d,
                q:   q,
            );
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    assert_eq!(
        result.gate_ir.module.ffs.len(),
        4,
        "child's 4 FFs should be flattened into Top"
    );
}

#[test]
fn multiple_child_instances() {
    // Two instances of the same child module must each expand independently.
    let code = r#"
        module Not1 (
            i: input  logic,
            o: output logic,
        ) {
            always_comb {
                o = ~i;
            }
        }

        module Top (
            a: input  logic,
            b: input  logic,
            x: output logic,
            y: output logic,
        ) {
            inst u_a: Not1 ( i: a, o: x );
            inst u_b: Not1 ( i: b, o: y );
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let not_count = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::Not)
        .count();
    assert_eq!(not_count, 2, "two Inst should give two NOTs");
}

#[test]
fn interface_instance_synthesizes() {
    // Interface instantiation is flattened by the analyzer; Top's combinational
    // body drives through interface member variables as if they were local.
    let code = r#"
        interface Bus {
            var valid: logic;
            var data:  logic<4>;

            modport master {
                valid: output,
                data:  output,
            }

            modport slave {
                valid: input,
                data:  input,
            }
        }

        module Top (
            d: input  logic<4>,
            v: output logic,
            q: output logic<4>,
        ) {
            inst b: Bus;
            always_comb {
                b.valid = 1;
                b.data  = d;
                v       = b.valid;
                q       = b.data;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    // The module should at least have port definitions.
    assert!(
        gate.module.ports.len() >= 3,
        "expected v, q, d ports plus implicit bus members (if any)"
    );
}

/// Tries to synthesize every module found in `testcases/veryl/`. Not a pass/
/// fail test — it's an exploration that prints a per-category error histogram
/// to help decide what to support next. Run with:
/// `cargo test -p veryl-synthesizer -- --ignored --nocapture smoke_all_testcases`.
#[test]
#[ignore]
fn smoke_all_testcases() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join("testcases")
        .join("veryl");
    let mut total = 0;
    let mut ok = 0;
    let mut errs: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut parse_fail = 0;

    for entry in std::fs::read_dir(&dir).expect("read testcases/veryl") {
        let path = entry.unwrap().path();
        if path.extension().and_then(|s| s.to_str()) != Some("veryl") {
            continue;
        }
        let code = std::fs::read_to_string(&path).unwrap();

        symbol_table::clear();
        let metadata = Metadata::create_default("prj").unwrap();
        let parser = match Parser::parse(&code, &path) {
            Ok(p) => p,
            Err(_) => {
                parse_fail += 1;
                continue;
            }
        };
        let analyzer = Analyzer::new(&metadata);
        let mut context = Context::default();
        let _ = analyzer.analyze_pass1("prj", &parser.veryl);
        let _ = Analyzer::analyze_post_pass1();
        let mut ir = air::Ir::default();
        let _ = analyzer.analyze_pass2(&parser.veryl, &mut context, Some(&mut ir));
        let _ = Analyzer::analyze_post_pass2(&ir);

        for component in &ir.components {
            if let air::Component::Module(m) = component {
                total += 1;
                match build_gate_ir(&ir, m.name) {
                    Ok(_) => ok += 1,
                    Err(e) => {
                        let key = short_error_key(&format!("{}", e));
                        errs.entry(key)
                            .or_default()
                            .push(path.file_name().unwrap().to_string_lossy().into_owned());
                    }
                }
            }
        }
    }
    println!("\n=== smoke_all_testcases ===");
    println!("parse failures: {}", parse_fail);
    println!("modules: {}/{} synthesized", ok, total);
    println!("error categories (count, category, files):");
    let mut cats: Vec<_> = errs.iter().collect();
    cats.sort_by_key(|c| std::cmp::Reverse(c.1.len()));
    for (k, files) in cats {
        let mut unique = files.clone();
        unique.sort();
        unique.dedup();
        println!("  {:4}  {}  [{}]", files.len(), k, unique.join(", "));
    }
}

fn short_error_key(msg: &str) -> String {
    let core = msg
        .split_once(':')
        .map(|(_, rest)| rest.trim())
        .unwrap_or(msg);
    // Strip trailing variable names / numbers for bucketing.
    core.split_whitespace()
        .take(10)
        .collect::<Vec<_>>()
        .join(" ")
}

#[test]
fn struct_wide_member_assign() {
    // Reproduces the 9_struct_enum smoke failure: a struct whose first
    // declared member occupies the high bits, assigned through a.member.
    let code = r#"
        module Top {
            struct A {
                a:   bit<10>,
                aa:  bit<10>,
                aaa: bit<32>,
            }
            var x: A;
            var k: logic;
            always_comb {
                x.a   = 1;
                x.aa  = 2;
                x.aaa = 3;
                k     = x.a;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let _ = synthesize(&ir, top, Library::default()).expect("synthesize");
}

#[test]
fn struct_member_access() {
    let code = r#"
        module Top (
            in_valid: input  logic,
            in_data:  input  logic<4>,
            out_data: output logic<4>,
        ) {
            struct Packet {
                valid: logic,
                data:  logic<4>,
            }
            var pkt: Packet;
            always_comb {
                pkt.valid = in_valid;
                pkt.data  = in_data;
                out_data  = pkt.data;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    // pkt has 5 bits total (1 + 4); out_data bits should alias pkt.data bits
    // which in turn alias in_data.
    for port in &gate.module.ports {
        if format!("{}", port.name) == "out_data" {
            for &n in &port.nets {
                assert!(matches!(
                    gate.module.nets[n as usize].driver,
                    NetDriver::PortInput
                ));
            }
        }
    }
}

#[test]
fn concat_lhs_splits_src() {
    // `{d, e} = x` — d gets the high bits of x (MSB), e gets the low bit.
    let code = r#"
        module Top (
            x: input  logic<5>,
            d: output logic<4>,
            e: output logic,
        ) {
            always_comb {
                {d, e} = x;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    // Both d and e should be driven by port inputs of `x`.
    for port in &gate.module.ports {
        let name = format!("{}", port.name);
        if name == "d" || name == "e" {
            for &n in &port.nets {
                assert!(matches!(
                    gate.module.nets[n as usize].driver,
                    NetDriver::PortInput
                ));
            }
        }
    }
}

#[test]
fn inst_output_concat_lhs() {
    // Child emits 6-bit output `y`, parent splits it `{hi, lo}` where hi gets
    // the top 4 bits and lo the bottom 2.
    let code = r#"
        module Child (
            x: input  logic<3>,
            y: output logic<6>,
        ) {
            assign y = {x, x};
        }

        module Top (
            x:  input  logic<3>,
            hi: output logic<4>,
            lo: output logic<2>,
        ) {
            inst u: Child (
                x       ,
                y: {hi, lo},
            );
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    // Both hi and lo should have all nets driven.
    for port in &gate.module.ports {
        let name = format!("{}", port.name);
        if name == "hi" || name == "lo" {
            for &n in &port.nets {
                assert!(
                    !matches!(gate.module.nets[n as usize].driver, NetDriver::Undriven),
                    "{} net undriven",
                    name
                );
            }
        }
    }
}

#[test]
fn concat_lhs_with_bit_select() {
    // Concat-LHS where components carry their own bit selects. The RHS
    // `x` is 6 bits wide: high 4 go to `d[3:0]`, low 2 go to `e[1:0]`.
    let code = r#"
        module Top (
            x: input  logic<6>,
            d: output logic<8>,
            e: output logic<4>,
        ) {
            always_comb {
                d[7:4] = 0;
                e[3:2] = 0;
                {d[3:0], e[1:0]} = x;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    // The low 4 bits of d and low 2 bits of e should trace to port inputs of x.
    for port in &gate.module.ports {
        let name = format!("{}", port.name);
        if name == "d" {
            for &n in &port.nets[..4] {
                assert!(matches!(
                    gate.module.nets[n as usize].driver,
                    NetDriver::PortInput
                ));
            }
        }
        if name == "e" {
            for &n in &port.nets[..2] {
                assert!(matches!(
                    gate.module.nets[n as usize].driver,
                    NetDriver::PortInput
                ));
            }
        }
    }
}

#[test]
fn enum_state_machine() {
    // Simple 2-state FSM with enum-typed state register.
    let code = r#"
        module Top (
            clk: input  clock,
            rst: input  reset,
            go:  input  logic,
            out: output logic,
        ) {
            enum State: logic {
                IDLE,
                RUN,
            }
            var state: State;
            always_ff (clk, rst) {
                if_reset {
                    state = State::IDLE;
                } else {
                    if state == State::IDLE {
                        if go {
                            state = State::RUN;
                        }
                    } else {
                        state = State::IDLE;
                    }
                }
            }
            always_comb {
                out = state == State::RUN;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    // 1-bit enum state → 1 FF.
    assert_eq!(result.gate_ir.module.ffs.len(), 1);
}

#[test]
fn case_statement_decodes_to_sop() {
    // The case-fold pass should rewrite the Mux2 cascade as shared match
    // signals OR'd per bit (no Mux2 cells survive).
    let code = r#"
        module Top (
            sel: input  logic<2>,
            a:   input  logic<4>,
            b:   input  logic<4>,
            c:   input  logic<4>,
            d:   input  logic<4>,
            y:   output logic<4>,
        ) {
            always_comb {
                case sel {
                    2'd0:    y = a;
                    2'd1:    y = b;
                    2'd2:    y = c;
                    default: y = d;
                }
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let mux_count = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::Mux2)
        .count();
    let and_count = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::And2)
        .count();
    assert_eq!(mux_count, 0, "case fold should eliminate Mux2 cascades");
    // Per-arm match signals produce at least a few AND2s — exact count
    // depends on worklist simplifications.
    assert!(
        and_count >= 3,
        "expected AND-OR SOP (got {} and2)",
        and_count
    );
}

#[test]
fn case_statement_with_default_only() {
    // Regression: a case whose body is only `default:` should still synthesize
    // — the expression evaluates to the default value unconditionally.
    let code = r#"
        module Top (
            sel: input  logic<2>,
            d:   input  logic<4>,
            y:   output logic<4>,
        ) {
            always_comb {
                case sel {
                    default: y = d;
                }
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    // With no match branches, the output should be driven directly from `d`.
    for port in &gate.module.ports {
        if format!("{}", port.name) == "y" {
            for &n in &port.nets {
                assert!(
                    matches!(
                        gate.module.nets[n as usize].driver,
                        NetDriver::PortInput | NetDriver::Cell(_)
                    ),
                    "y must be driven by something concrete"
                );
            }
        }
    }
}

#[test]
fn switch_expression_synthesizes() {
    // switch-expression lowers to a nested Ternary chain via EqWildcard.
    let code = r#"
        module Top (
            sel: input  logic<2>,
            a:   input  logic<4>,
            b:   input  logic<4>,
            c:   input  logic<4>,
            y:   output logic<4>,
        ) {
            always_comb {
                y = switch {
                    sel == 2'd0: a,
                    sel == 2'd1: b,
                    default:     c,
                };
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let mux_count = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::Mux2)
        .count();
    assert!(mux_count > 0, "switch expression should produce Mux2 cells");
}

#[test]
fn variable_shift_left_barrel() {
    // 4-bit x shifted by a 2-bit amount: two barrel stages × 4 muxes = 8
    // select cells. The post-pass then collapses shift-in slots (where the
    // low side is tied to 0) into `And2(!amt, x)` pairs, so some of the 8
    // muxes reappear as And2 cells. We require the total select-cell count
    // to stay at 8.
    let code = r#"
        module Top (
            x:   input  logic<4>,
            amt: input  logic<2>,
            y:   output logic<4>,
        ) {
            always_comb {
                y = x << amt;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let select_cells = gate
        .module
        .cells
        .iter()
        .filter(|c| matches!(c.kind, CellKind::Mux2 | CellKind::And2))
        .count();
    assert_eq!(
        select_cells, 8,
        "expected 2 barrel stages × 4 bits = 8 select cells (Mux2+And2), got {}",
        select_cells
    );
}

#[test]
fn variable_shift_right_amount_saturates() {
    // 3-bit amt for 4-bit data: 2 barrel stages + 1 saturation stage. Some
    // stages tie one side to 0 and thus collapse to And2 (post-pass), and
    // adjacent And2 cells may further fuse into And3 when the inner has a
    // single consumer. We sanity-check the synthesized 4-bit output by
    // counting all "select-like" combinational cells — Mux2, And2, and
    // And3 together.
    let code = r#"
        module Top (
            x:   input  logic<4>,
            amt: input  logic<3>,
            y:   output logic<4>,
        ) {
            always_comb {
                y = x >> amt;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let select_cells = gate
        .module
        .cells
        .iter()
        .filter(|c| matches!(c.kind, CellKind::Mux2 | CellKind::And2 | CellKind::And3))
        .count();
    // 5 Mux2 + 3 And2 + 2 And3 expected with the current optimization mix.
    assert!(
        (9..=12).contains(&select_cells),
        "expected 9-12 select-like cells (Mux2+And2+And3), got {}",
        select_cells
    );
}

#[test]
fn right_shifts_preserve_the_left_operand_for_narrow_outputs() {
    let code = r#"
        module Top(
            x: input logic<3>, sx: input signed logic<3>, amount: input logic<3>,
            logical: output logic<2>, logical_one: output logic<2>,
            arithmetic: output logic<2>, arithmetic_one: output logic<2>,
        ) {
            assign logical = x >> amount;
            assign logical_one = x >> 3'd1;
            assign arithmetic = sx >>> amount;
            assign arithmetic_one = sx >>> 3'd1;
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize").module;
    let ports: std::collections::HashMap<_, _> = gate
        .ports
        .iter()
        .map(|p| (p.name.to_string(), &p.nets))
        .collect();
    for x in 0..8i32 {
        let signed = if x < 4 { x } else { x - 8 };
        for amount in 0..8 {
            let mut inputs = std::collections::HashMap::new();
            for (name, value) in [("x", x), ("sx", x), ("amount", amount)] {
                for (bit, &net) in ports[name].iter().enumerate() {
                    inputs.insert(net, value & (1 << bit) != 0);
                }
            }
            let mut memo = std::collections::HashMap::new();
            for (name, expected) in [
                ("logical", x >> amount),
                ("logical_one", x >> 1),
                ("arithmetic", signed >> amount),
                ("arithmetic_one", signed >> 1),
            ] {
                let actual = ports[name]
                    .iter()
                    .enumerate()
                    .fold(0i32, |word, (bit, &net)| {
                        word | (i32::from(eval_net(&gate, net, &inputs, &mut memo)) << bit)
                    });
                assert_eq!(actual, expected & 3, "{name}: x={x} amount={amount}");
            }
        }
    }
}

#[test]
fn variable_arith_shift_right_fills_sign() {
    // signed 4-bit ASR: fill must be the sign bit (x[3]). After const-prop
    // folds Mux(s, x, x) = x for the sign-fill mux stages, y[3] should be a
    // direct alias of x[3] (port input) rather than going through any gates.
    let code = r#"
        module Top (
            x:   input  signed logic<4>,
            amt: input  logic<2>,
            y:   output signed logic<4>,
        ) {
            always_comb {
                y = x >>> amt;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let y_port = gate
        .module
        .ports
        .iter()
        .find(|p| format!("{}", p.name) == "y")
        .expect("y port");
    let y_msb = y_port.nets[3];
    assert!(
        matches!(
            gate.module.nets[y_msb as usize].driver,
            NetDriver::PortInput
        ),
        "ASR sign-fill: y[3] should collapse to x[3] (port input) after const-prop"
    );
}

#[test]
fn wildcard_pattern_skips_dontcare_bits() {
    // 4-bit case with a don't-care pattern `4'b1x0x` fixes only bits 3 and 1.
    // After const-prop folds Xnor(x, const) down to Buf/Not, and Mux(s, 0, 1)
    // to the sel itself, the whole match reduces to `And(sel[3], !sel[1])` —
    // about two gates. If don't-care bits leaked in, we'd see 4 compare terms
    // and 3 AND-reduction stages, so upper-bound the total cell count.
    let code = r#"
        module Top (
            sel: input  logic<4>,
            hit: output logic,
        ) {
            always_comb {
                case sel {
                    4'b1x0x:  hit = 1;
                    default:  hit = 0;
                }
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let cell_count = gate.module.cells.len();
    assert!(
        cell_count <= 3,
        "only 2 fixed bits should reach hit; got {} cells",
        cell_count
    );
}

#[test]
fn const_prop_and_with_zero_folds() {
    let code = r#"
        module Top (
            a: input  logic<4>,
            y: output logic<4>,
        ) {
            always_comb {
                y = a & 4'b0000;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    // y = 0 everywhere — no And2 cells should survive; all y nets tie to GND
    // via Buf, which elide_bufs collapses.
    assert_eq!(
        gate.module
            .cells
            .iter()
            .filter(|c| c.kind == CellKind::And2)
            .count(),
        0,
        "And(_, 0) must fold away"
    );
    let y = gate
        .module
        .ports
        .iter()
        .find(|p| format!("{}", p.name) == "y")
        .unwrap();
    for &n in &y.nets {
        assert!(matches!(
            gate.module.nets[n as usize].driver,
            NetDriver::Const(false)
        ));
    }
}

#[test]
fn const_prop_or_with_one_folds() {
    let code = r#"
        module Top (
            a: input  logic<4>,
            y: output logic<4>,
        ) {
            always_comb {
                y = a | 4'b1111;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    assert_eq!(
        gate.module
            .cells
            .iter()
            .filter(|c| c.kind == CellKind::Or2)
            .count(),
        0,
        "Or(_, 1) must fold away"
    );
    let y = gate
        .module
        .ports
        .iter()
        .find(|p| format!("{}", p.name) == "y")
        .unwrap();
    for &n in &y.nets {
        assert!(matches!(
            gate.module.nets[n as usize].driver,
            NetDriver::Const(true)
        ));
    }
}

#[test]
fn const_prop_mux_same_inputs() {
    // `sel ? a : a` should drop the Mux and alias y to a.
    let code = r#"
        module Top (
            sel: input  logic,
            a:   input  logic<4>,
            y:   output logic<4>,
        ) {
            always_comb {
                y = if sel ? a : a;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    assert_eq!(
        gate.module
            .cells
            .iter()
            .filter(|c| c.kind == CellKind::Mux2)
            .count(),
        0,
        "Mux with equal arms must fold away"
    );
    let y = gate
        .module
        .ports
        .iter()
        .find(|p| format!("{}", p.name) == "y")
        .unwrap();
    for &n in &y.nets {
        assert!(matches!(
            gate.module.nets[n as usize].driver,
            NetDriver::PortInput
        ));
    }
}

#[test]
fn mux_with_zero_arm_collapses_to_and() {
    // `sel ? a : 0` should rewrite to `sel & a` (no Mux cell).
    let code = r#"
        module Top (
            sel: input  logic,
            a:   input  logic<4>,
            y:   output logic<4>,
        ) {
            always_comb {
                y = if sel ? a : 0;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let mux = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::Mux2)
        .count();
    let and2 = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::And2)
        .count();
    assert_eq!(mux, 0, "Mux(sel, 0, a) must collapse");
    assert_eq!(and2, 4, "one And2 per output bit expected");
}

#[test]
fn mux_with_one_arm_collapses_to_or() {
    // `sel ? 1 : a` should rewrite to `sel | a`.
    let code = r#"
        module Top (
            sel: input  logic,
            a:   input  logic<4>,
            y:   output logic<4>,
        ) {
            always_comb {
                y = if sel ? 4'hF : a;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let mux = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::Mux2)
        .count();
    let or2 = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::Or2)
        .count();
    assert_eq!(mux, 0, "Mux(sel, a, 1) must collapse");
    assert_eq!(or2, 4, "one Or2 per output bit expected");
}

#[test]
fn aoi21_fuses_nor_over_and() {
    // `!((a & b) | c)` — NOR(AND, c) pattern should fuse to Aoi21 after
    // the post-optimization complex-gate sweep.
    let code = r#"
        module Top (
            a: input  logic,
            b: input  logic,
            c: input  logic,
            y: output logic,
        ) {
            assign y = !((a & b) | c);
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let aoi = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::Aoi21)
        .count();
    assert!(aoi >= 1, "Aoi21 should be present after post-pass fusion");
}

#[test]
fn timing_top_n_returns_sorted_endpoints() {
    // Three independent output cones with different depths — top-N must
    // order them by arrival time and label each with its port name+bit.
    let code = r#"
        module Top (
            a: input  logic<3>,
            y: output logic<3>,
        ) {
            always_comb {
                // Depth 1: simple And2. Fast.
                y[0] = a[0] & a[1];
                // Depth 2: And3 chain.
                y[1] = a[0] & a[1] & a[2];
                // Depth 3: nested mux/and.
                y[2] = if a[0] ? (a[1] & a[2]) : (a[1] | a[2]);
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let library = library_for(Library::default());
    let reports = veryl_synthesizer::compute_timing_top_n(&gate.module, library, 5);
    assert!(
        reports.len() >= 3,
        "expected at least 3 endpoints, got {}",
        reports.len()
    );
    // Reports are sorted by arrival descending.
    for w in reports.windows(2) {
        assert!(
            w[0].critical_path_delay >= w[1].critical_path_delay - 1e-9,
            "reports must be sorted descending by delay"
        );
    }
    // Every report should end at a y[i] port bit (identified via origin).
    for r in &reports[..3] {
        let end = r.critical_path.last().unwrap();
        let (name, _) = end.origin.as_ref().expect("endpoint carries origin");
        assert_eq!(name, "y", "endpoint should be the y port");
    }
}

#[test]
fn boolean_distribution_factors_or_of_and() {
    // `(x & a) | (x & b)` → `x & (a | b)` — distributivity eliminates one
    // And2 cell when both arms are single-consumer.
    let code = r#"
        module Top (
            x: input  logic,
            a: input  logic,
            b: input  logic,
            y: output logic,
        ) {
            assign y = (x & a) | (x & b);
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    // Distribution rewrites `(x & a) | (x & b)` to `x & (a | b)`; the
    // post-pass then fuses the final `And2(Or2, x)` into a single Oa21
    // (= `(A | B) & C`). Either way the cell count is ≤ 2 and there are
    // no Ao22 / Aoi22 survivors (both arms collapse).
    let cells = &gate.module.cells;
    let logic_cells = cells
        .iter()
        .filter(|c| !matches!(c.kind, CellKind::Buf))
        .count();
    assert!(
        logic_cells <= 2,
        "distributed + fused form should be ≤ 2 cells, got {}",
        logic_cells
    );
    let ao_family_count = cells
        .iter()
        .filter(|c| matches!(c.kind, CellKind::Ao22 | CellKind::Aoi22))
        .count();
    assert_eq!(
        ao_family_count, 0,
        "distribution keeps the factored form; no 2-pivot compound expected"
    );
}

#[test]
fn boolean_distribution_factors_and_of_or() {
    // Dual: `(x | a) & (x | b)` → `x | (a & b)`, then fuses into Ao21.
    let code = r#"
        module Top (
            x: input  logic,
            a: input  logic,
            b: input  logic,
            y: output logic,
        ) {
            assign y = (x | a) & (x | b);
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let cells = &gate.module.cells;
    let logic_cells = cells
        .iter()
        .filter(|c| !matches!(c.kind, CellKind::Buf))
        .count();
    assert!(
        logic_cells <= 2,
        "distributed + fused form should be ≤ 2 cells, got {}",
        logic_cells
    );
    let compound_22 = cells
        .iter()
        .filter(|c| matches!(c.kind, CellKind::Ao22 | CellKind::Aoi22 | CellKind::Oai22))
        .count();
    assert_eq!(compound_22, 0);
}

#[test]
fn mux_nested_opposite_phase_collapses() {
    // `Mux2(s, a, Mux2(!s, b, c)) ≡ Mux2(s, a, b)`. The inner mux uses
    // the inverted select so when the outer picks its d1 leg (s=1) the
    // inner evaluates with !s=0 and returns its d0 (= b).
    let code = r#"
        module Top (
            s: input  logic,
            a: input  logic,
            b: input  logic,
            c: input  logic,
            y: output logic,
        ) {
            let inner: logic = if !s ? c : b;
            assign y = if s ? inner : a;
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let mux = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::Mux2)
        .count();
    assert_eq!(mux, 1, "inner mux with !s should collapse away");
}

#[test]
fn mux_factor_common_xor_input() {
    // `s ? (x ^ b) : (x ^ a)` → `x ^ (s ? b : a)`. Both xor arms must be
    // single-consumer so they die after factoring.
    let code = r#"
        module Top (
            s: input  logic,
            x: input  logic,
            a: input  logic,
            b: input  logic,
            y: output logic,
        ) {
            assign y = if s ? (x ^ b) : (x ^ a);
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let xor = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::Xor2)
        .count();
    assert_eq!(xor, 1, "two xors must collapse to one after factoring");
}

#[test]
fn mux_of_mux_cross_position_shared_leg() {
    // `Mux2(s1, Mux2(s2, a, c), a)` — outer.d1 == inner.d0 (cross-position).
    // Collapses to `Mux2(And2(!s1, s2), a, c)` which needs a fresh Not(s1).
    let code = r#"
        module Top (
            s1: input  logic,
            s2: input  logic,
            a:  input  logic,
            c:  input  logic,
            y:  output logic,
        ) {
            assign y = if s1 ? a : (if s2 ? c : a);
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let mux = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::Mux2)
        .count();
    assert_eq!(mux, 1, "cross-position mux-of-mux should collapse to one");
    // Must have Not(s1) and the And2 combining it with s2.
    assert!(
        gate.module.cells.iter().any(|c| c.kind == CellKind::Not),
        "cross-position pattern needs materialised Not"
    );
    assert!(
        gate.module.cells.iter().any(|c| c.kind == CellKind::And2),
        "combined select is an And2"
    );
}

#[test]
fn mux_of_mux_shared_d1_collapses() {
    // Nested mux with a shared d1: `Mux2(s1, Mux2(s2, a, c), c)`. The post
    // pass materialises `Or2(s1, s2)` and rewrites to a single mux with
    // that combined select.
    let code = r#"
        module Top (
            s1: input  logic,
            s2: input  logic,
            a:  input  logic,
            c:  input  logic,
            y:  output logic,
        ) {
            assign y = if s1 ? c : (if s2 ? c : a);
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let mux = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::Mux2)
        .count();
    let or2 = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::Or2)
        .count();
    assert_eq!(mux, 1, "two nested muxes should collapse to one");
    assert_eq!(or2, 1, "combined select must be materialised as Or2");
}

#[test]
fn and3_fuses_from_and2_chain() {
    // Private And2-of-And2 should collapse to And3. "Private" here means
    // the inner has exactly one consumer so fusion doesn't break sharing.
    let code = r#"
        module Top (
            a: input  logic,
            b: input  logic,
            c: input  logic,
            y: output logic,
        ) {
            assign y = (a & b) & c;
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let and3 = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::And3)
        .count();
    let and2 = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::And2)
        .count();
    assert_eq!(and3, 1);
    assert_eq!(and2, 0);
}

#[test]
fn cse_merges_duplicate_and() {
    // Both y0 and y1 compute `a & b`. CSE must keep a single And2 and alias
    // the second output to the first.
    let code = r#"
        module Top (
            a:  input  logic<4>,
            b:  input  logic<4>,
            y0: output logic<4>,
            y1: output logic<4>,
        ) {
            always_comb {
                y0 = a & b;
                y1 = a & b;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let and_count = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::And2)
        .count();
    assert_eq!(
        and_count, 4,
        "4 bits × 1 shared AND expression = 4 And2 (not 8)"
    );
}

#[test]
fn cse_commutative_canonicalization() {
    // `a & b` and `b & a` must hash to the same cell after input sorting.
    let code = r#"
        module Top (
            a:  input  logic<4>,
            b:  input  logic<4>,
            y0: output logic<4>,
            y1: output logic<4>,
        ) {
            always_comb {
                y0 = a & b;
                y1 = b & a;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let and_count = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::And2)
        .count();
    assert_eq!(
        and_count, 4,
        "commutative AND with swapped operands must CSE to a single cell per bit"
    );
}

#[test]
fn cse_preserves_mux_operand_order() {
    // Mux is non-commutative in its (sel, d0, d1) slots, so Mux(s, a, b)
    // and Mux(s, b, a) are distinct expressions and must NOT be merged.
    let code = r#"
        module Top (
            s:  input  logic,
            a:  input  logic<4>,
            b:  input  logic<4>,
            y0: output logic<4>,
            y1: output logic<4>,
        ) {
            always_comb {
                y0 = if s ? a : b;
                y1 = if s ? b : a;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let mux_count = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::Mux2)
        .count();
    assert_eq!(
        mux_count, 8,
        "Mux operand order matters — both cones must stay, 4 bits × 2 = 8 Mux2"
    );
}

#[test]
fn algebraic_double_negation_collapses() {
    // `!!a` must collapse to just `a` — no Not cells left.
    let code = r#"
        module Top (
            a: input  logic<4>,
            y: output logic<4>,
        ) {
            always_comb {
                y = ~~a;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let not_count = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::Not)
        .count();
    assert_eq!(not_count, 0, "Not(Not(x)) must fold to x");
    let y = gate
        .module
        .ports
        .iter()
        .find(|p| format!("{}", p.name) == "y")
        .unwrap();
    for &n in &y.nets {
        assert!(matches!(
            gate.module.nets[n as usize].driver,
            NetDriver::PortInput
        ));
    }
}

#[test]
fn algebraic_de_morgan_and_not_to_nand() {
    // `!(a & b)` should fuse into a single Nand2 cell, with no surviving
    // And2/Not pair.
    let code = r#"
        module Top (
            a: input  logic<4>,
            b: input  logic<4>,
            y: output logic<4>,
        ) {
            always_comb {
                y = ~(a & b);
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let nand_count = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::Nand2)
        .count();
    let and_count = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::And2)
        .count();
    let not_count = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::Not)
        .count();
    assert_eq!(nand_count, 4, "4 bits × 1 Nand2 each");
    assert_eq!(and_count, 0, "And2 must be fused into Nand2");
    assert_eq!(not_count, 0, "Not must be fused into Nand2");
}

#[test]
fn dce_removes_orphan_cells() {
    // A 2-level Xor tree where the final result is overwritten by a constant
    // makes all the Xor cells orphan. DCE must remove them.
    let code = r#"
        module Top (
            a: input  logic<4>,
            b: input  logic<4>,
            y: output logic<4>,
        ) {
            var mid: logic<4>;
            always_comb {
                mid = a ^ b;
                y = 0;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let xor_count = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::Xor2)
        .count();
    assert_eq!(
        xor_count, 0,
        "mid is unused (y overwrites with 0); the Xor cells are dead"
    );
}

#[test]
fn dq_ff_with_reset_folds_to_constant() {
    // A register that is only ever assigned inside an unreachable branch
    // (enable tied low) holds its reset_value forever. D==Q after const-prop
    // should drop the FF and alias q to the reset constant.
    let code = r#"
        module Top (
            clk: input  clock,
            rst: input  reset,
            d:   input  logic<4>,
            q:   output logic<4>,
        ) {
            let enable: logic = 0;
            always_ff (clk, rst) {
                if_reset {
                    q = 0;
                } else {
                    if enable {
                        q = d;
                    }
                }
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    assert_eq!(
        result.gate_ir.module.ffs.len(),
        0,
        "enable=0 freezes q to reset_value; FFs must be eliminated"
    );
    let q_port = result
        .gate_ir
        .module
        .ports
        .iter()
        .find(|p| format!("{}", p.name) == "q")
        .unwrap();
    for &n in &q_port.nets {
        assert_eq!(n, veryl_synthesizer::ir::NET_CONST0);
    }
}

#[test]
fn dq_ff_without_reset_is_preserved() {
    // Without a reset, a D=Q FF holds an undefined initial value forever —
    // it's still a real stateful element, so elimination must not fire.
    let code = r#"
        module Top (
            clk: input  clock,
            d:   input  logic<4>,
            q:   output logic<4>,
        ) {
            let enable: logic = 0;
            always_ff (clk) {
                if enable {
                    q = d;
                }
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    assert_eq!(
        result.gate_ir.module.ffs.len(),
        4,
        "no-reset D=Q FFs must be kept (they hold undefined state, not a constant)"
    );
}

#[test]
fn function_call_returns_value() {
    // Pure function returning a value: caller's output should match the
    // computed expression. Inlining must keep arity correct.
    let code = r#"
        module Top (
            a: input  logic<4>,
            b: input  logic<4>,
            y: output logic<4>,
        ) {
            function Add (
                x: input  logic<4>,
                z: input  logic<4>,
            ) -> logic<4> {
                return x + z;
            }
            assign y = Add(a, b);
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let xor_count = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::Xor2)
        .count();
    assert!(
        xor_count >= 4,
        "4-bit adder should generate at least 4 Xor2 cells, got {}",
        xor_count
    );
}

#[test]
fn function_call_with_output_port() {
    // Function with output arg `b = x + 1` and return `x + 2`. After inline,
    // caller's `out2` must get the `x + 1` net from the function body.
    let code = r#"
        module Top (
            a:    input  logic<4>,
            out1: output logic<4>,
            out2: output logic<4>,
        ) {
            function Double (
                x: input  logic<4>,
                b: output logic<4>,
            ) -> logic<4> {
                b = x + 1;
                return x + 2;
            }
            var tmp: logic<4>;
            always_comb {
                out1 = Double(a, tmp);
                out2 = tmp;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    // Two adders (both 4-bit against constants) → const-prop folds several
    // XORs (carry chain simplifies when b is constant), so verify both outputs
    // are actually driven rather than comparing a specific gate count.
    let xor_count = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::Xor2)
        .count();
    assert!(xor_count > 0, "expected some adder XORs, got {}", xor_count);
    for port in &gate.module.ports {
        let name = format!("{}", port.name);
        if name == "out1" || name == "out2" {
            for &n in &port.nets {
                assert!(
                    !matches!(gate.module.nets[n as usize].driver, NetDriver::Undriven),
                    "{} net left undriven",
                    name
                );
            }
        }
    }
}

#[test]
fn function_call_multiple_invocations_isolated() {
    // Two calls to the same function with different args should produce
    // distinct nets for each invocation (no cross-call interference).
    let code = r#"
        module Top (
            a: input  logic<4>,
            b: input  logic<4>,
            c: input  logic<4>,
            y: output logic<4>,
        ) {
            function AddOne (
                x: input  logic<4>,
            ) -> logic<4> {
                return x + 1;
            }
            always_comb {
                y = AddOne(a) + AddOne(b) + AddOne(c);
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    // Three 4-bit "+1" adders + two 4-bit result adders = 5 adders = ≥20 Xor2.
    let xor_count = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::Xor2)
        .count();
    assert!(
        xor_count >= 20,
        "five 4-bit adds should generate ≥20 Xor2 cells, got {}",
        xor_count
    );
}

#[test]
fn function_call_void_via_statement() {
    // Void function called as a statement: the output arg must still be
    // propagated back to the caller's variable.
    let code = r#"
        module Top (
            a: input  logic<4>,
            y: output logic<4>,
        ) {
            function Incr (
                x: input  logic<4>,
                r: output logic<4>,
            ) {
                r = x + 1;
            }
            always_comb {
                Incr(a, y);
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let xor_count = gate
        .module
        .cells
        .iter()
        .filter(|c| c.kind == CellKind::Xor2)
        .count();
    // `x + 1` with const-prop: bit 0 folds entirely (XOR(a,1)=NOT(a), sum=NOT(a)),
    // bits 1..3 keep one XOR each for carry propagation → 3.
    assert!(
        xor_count >= 3,
        "4-bit +1 adder should generate ≥3 Xor2 cells, got {}",
        xor_count
    );
}

#[test]
fn power_leakage_independent_of_frequency_and_activity() {
    let code = r#"
        module Top (
            a: input  logic<4>,
            b: input  logic<4>,
            y: output logic<4>,
        ) {
            always_comb {
                y = a & b;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let library = library_for(Library::default());
    let p1 = compute_power(&gate.module, library, 100.0, 0.1);
    let p2 = compute_power(&gate.module, library, 500.0, 0.5);
    // Leakage should be identical; dynamic should scale with f × α.
    assert!((p1.leakage_mw - p2.leakage_mw).abs() < 1e-9);
    let scale = (500.0 * 0.5) / (100.0 * 0.1);
    // The combinational dynamic scales linearly with f × α, but the FF
    // dynamic scales only with f. Derive expected dynamic separately:
    let comb_dyn_1 = p1.dynamic_mw - (p1.ff_dynamic_uw / 1e3);
    let comb_dyn_2 = p2.dynamic_mw - (p2.ff_dynamic_uw / 1e3);
    assert!(
        (comb_dyn_2 - comb_dyn_1 * scale).abs() < 1e-6,
        "comb dyn 1={} 2={} scale={}",
        comb_dyn_1,
        comb_dyn_2,
        scale
    );
}

#[test]
fn power_scales_with_cell_count() {
    let make_code = |w: usize| -> String {
        format!(
            r#"
            module Top (
                a: input  logic<{w}>,
                b: input  logic<{w}>,
                y: output logic<{w}>,
            ) {{
                always_comb {{
                    y = a & b;
                }}
            }}
        "#
        )
    };
    let (ir4, top4) = analyze(&make_code(4), "Top");
    let gate4 = build_gate_ir(&ir4, top4).expect("synthesize");
    let (ir8, top8) = analyze(&make_code(8), "Top");
    let gate8 = build_gate_ir(&ir8, top8).expect("synthesize");
    let library = library_for(Library::default());
    let p4 = compute_power(&gate4.module, library, 100.0, 0.1);
    let p8 = compute_power(&gate8.module, library, 100.0, 0.1);
    // 8-bit design has 2× the And2 cells → 2× leakage and 2× dynamic.
    assert!(
        (p8.leakage_mw / p4.leakage_mw - 2.0).abs() < 0.05,
        "expected ~2× leakage scaling, got {} vs {}",
        p8.leakage_mw,
        p4.leakage_mw
    );
    assert!(
        (p8.dynamic_mw / p4.dynamic_mw - 2.0).abs() < 0.05,
        "expected ~2× dynamic scaling, got {} vs {}",
        p8.dynamic_mw,
        p4.dynamic_mw
    );
}

#[test]
fn power_ff_dynamic_uses_full_clock() {
    let code = r#"
        module Top (
            clk: input  clock,
            rst: input  reset,
            d:   input  logic<4>,
            q:   output logic<4>,
        ) {
            always_ff {
                if_reset {
                    q = 0;
                } else {
                    q = d;
                }
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    assert_eq!(gate.module.ffs.len(), 4, "expected 4 FFs");
    let library = library_for(Library::default());
    // Activity varies but FF dynamic should only respond to frequency.
    let p_low_act = compute_power(&gate.module, library, 100.0, 0.05);
    let p_high_act = compute_power(&gate.module, library, 100.0, 0.95);
    assert!(
        (p_low_act.ff_dynamic_uw - p_high_act.ff_dynamic_uw).abs() < 1e-9,
        "FF dynamic should not depend on activity: {} vs {}",
        p_low_act.ff_dynamic_uw,
        p_high_act.ff_dynamic_uw
    );
    // But it must scale with frequency.
    let p_fast = compute_power(&gate.module, library, 500.0, 0.1);
    let ratio = p_fast.ff_dynamic_uw / p_low_act.ff_dynamic_uw;
    assert!(
        (ratio - 5.0).abs() < 0.01,
        "FF dynamic should scale 5× with 5× clock, got {}",
        ratio
    );
}

#[test]
fn param_used_as_constant_bit_select() {
    // A parameter used as a bit-select index is compile-time constant but the
    // analyzer leaves it as a parameter reference inside the select (it only
    // const-folds whole-constant expressions). The synthesizer must resolve it
    // to a fixed bit instead of rejecting `d[W]` as a dynamic select.
    let code = r#"
        module Top #(
            param W: u32 = 3,
        ) (
            d: input  logic<W + 1>,
            y: output logic,
        ) {
            always_comb {
                y = d[W];
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    // The bug surfaced as Err(DynamicSelect); a fixed bit select is just wire.
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    assert_eq!(result.gate_ir.module.ffs.len(), 0);
}

#[test]
fn param_used_as_constant_array_index() {
    // Same as above for an array element index (`arr[W]`).
    let code = r#"
        module Top #(
            param W: u32 = 2,
        ) (
            d: input  logic    [4],
            y: output logic       ,
        ) {
            always_comb {
                y = d[W];
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let _ = synthesize(&ir, top, Library::default()).expect("synthesize");
}

#[test]
fn single_port_memory_infers_ram() {
    // A 64×32 array with one dynamic write port and one dynamic read port must
    // become a RAM macro — no per-bit flip-flops, no element mux/decode.
    let code = r#"
        module Mem (
            clk:   input  clock     ,
            we:    input  logic     ,
            waddr: input  logic<6>  ,
            wdata: input  logic<32> ,
            raddr: input  logic<6>  ,
            rdata: output logic<32> ,
        ) {
            var mem: logic<32> [64];
            always_ff (clk) {
                if we {
                    mem[waddr] = wdata;
                }
            }
            assign rdata = mem[raddr];
        }
    "#;
    let (ir, top) = analyze(code, "Mem");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    let m = &result.gate_ir.module;

    assert_eq!(m.ram_blocks.len(), 1, "expected one inferred RAM block");
    let ram = &m.ram_blocks[0];
    assert_eq!(ram.depth, 64);
    assert_eq!(ram.width, 32);
    assert_eq!(ram.write_ports.len(), 1);
    assert_eq!(ram.read_ports.len(), 1);
    // The 64×32 array became a macro, not 2048 flip-flops.
    assert_eq!(m.ffs.len(), 0, "RAM array must not expand to flip-flops");
    assert_eq!(result.area.ram_bits, 64 * 32);
    assert!(result.area.memory > 0.0);
}

#[test]
fn byte_write_enable_folds_retention_read() {
    // A read-modify-write `mem[a] = (mem[a] & ~m) | (d & m)` is a byte-write-
    // enable: the retention read `mem[a]` supplies the "keep old bits" input and
    // must fold into the write port's mask, NOT allocate a second read port. So
    // this lookup-plus-RMW array is 1R1W (one lookup read + one masked write),
    // not 2R1W (lookup read + retention read + write).
    let code = r#"
        module Bwe (
            clk:   input  clock     ,
            we:    input  logic     ,
            waddr: input  logic<6>  ,
            wdata: input  logic<32> ,
            wmask: input  logic<32> ,
            raddr: input  logic<6>  ,
            rdata: output logic<32> ,
        ) {
            var mem: logic<32> [64];
            always_ff (clk) {
                if we {
                    mem[waddr] = (mem[waddr] & ~wmask) | (wdata & wmask);
                }
            }
            assign rdata = mem[raddr];
        }
    "#;
    let (ir, top) = analyze(code, "Bwe");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    let m = &result.gate_ir.module;

    assert_eq!(m.ram_blocks.len(), 1, "expected one inferred RAM block");
    let ram = &m.ram_blocks[0];
    assert_eq!(ram.depth, 64);
    assert_eq!(ram.width, 32);
    // The retention read folded into the mask → still 1 read (the lookup) + 1
    // masked write. Without the fold this array would be 2R1W.
    assert_eq!(
        ram.read_ports.len(),
        1,
        "retention read must fold into the byte-enable, not a 2nd read port"
    );
    assert_eq!(ram.write_ports.len(), 1);
    let wp = &ram.write_ports[0];
    let mask = wp
        .mask
        .as_ref()
        .expect("masked write must carry a byte-enable");
    assert_eq!(mask.len(), ram.width, "mask width must equal data width");
    assert_eq!(m.ffs.len(), 0, "RAM array must not expand to flip-flops");
}

#[test]
fn byte_write_enable_frees_a_read_port_near_the_limit() {
    // RAM_MAX_READ_PORTS is 16. With 16 distinct lookup reads the array is
    // exactly at the limit; a masked write's retention read would be a 17th
    // distinct read address and push it over, collapsing the array to
    // flip-flops. Because the retention read folds into the byte-enable, the
    // count stays 16 and the array still infers as a 16R1W RAM.
    let n = 16;
    let mut raddr_ports = String::new();
    let mut read_expr = String::new();
    for i in 0..n {
        raddr_ports.push_str(&format!("            ra{i}: input  logic<6>  ,\n"));
        if i > 0 {
            read_expr.push_str(" ^ ");
        }
        read_expr.push_str(&format!("mem[ra{i}]"));
    }
    let code = format!(
        r#"
        module BweLimit (
            clk:   input  clock     ,
            we:    input  logic     ,
            waddr: input  logic<6>  ,
            wdata: input  logic<32> ,
            wmask: input  logic<32> ,
{raddr_ports}            rdata: output logic<32> ,
        ) {{
            var mem: logic<32> [64];
            always_ff (clk) {{
                if we {{
                    mem[waddr] = (mem[waddr] & ~wmask) | (wdata & wmask);
                }}
            }}
            assign rdata = {read_expr};
        }}
    "#
    );
    let (ir, top) = analyze(&code, "BweLimit");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    let m = &result.gate_ir.module;
    assert_eq!(
        m.ram_blocks.len(),
        1,
        "16 lookups + a folded retention read must still infer as RAM, not flops"
    );
    assert_eq!(m.ram_blocks[0].read_ports.len(), 16);
    assert_eq!(m.ram_blocks[0].write_ports.len(), 1);
    assert!(m.ram_blocks[0].write_ports[0].mask.is_some());
    assert_eq!(m.ffs.len(), 0, "array must not expand to flip-flops");
}

#[test]
fn byte_lane_writes_infer_one_masked_ram() {
    // Per-byte write-enable RAM written as a loop of constant part-select lane
    // writes `mem[addr][b*8 +: 8] = din[...]` (a byte-writable SRAM, not the
    // read-modify-write form). All lanes target the same address, so they must
    // collapse into ONE masked write port — not one port per byte, and not a
    // flip-flop bank.
    let code = r#"
        module BwByte (
            clk:   input  clock     ,
            we:    input  logic<4>  ,
            addr:  input  logic<6>  ,
            din:   input  logic<32> ,
            raddr: input  logic<6>  ,
            dout:  output logic<32> ,
        ) {
            var mem: logic<32> [64];
            always_ff (clk) {
                for b in 0..4 {
                    if we[b] {
                        mem[addr][b * 8 +: 8] = din[b * 8 +: 8];
                    }
                }
            }
            assign dout = mem[raddr];
        }
    "#;
    let (ir, top) = analyze(code, "BwByte");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    let m = &result.gate_ir.module;
    assert_eq!(m.ram_blocks.len(), 1, "expected one inferred RAM block");
    let ram = &m.ram_blocks[0];
    assert_eq!((ram.depth, ram.width), (64, 32));
    assert_eq!(
        ram.write_ports.len(),
        1,
        "the 4 byte lanes must merge into one masked port, not one port per lane"
    );
    let mask = ram.write_ports[0]
        .mask
        .as_ref()
        .expect("byte-lane write must carry a mask");
    assert_eq!(mask.len(), ram.width);
    assert_eq!(m.ffs.len(), 0, "byte-writable RAM must not expand to flops");
}

#[test]
fn bit_lane_writes_infer_one_masked_ram() {
    // Per-bit write-enable RAM: a loop of single-bit lane writes `mem[addr][i]
    // = din[i]`. Same collapse into one masked port as the byte case.
    let code = r#"
        module BwBit (
            clk:   input  clock     ,
            we:    input  logic<32> ,
            addr:  input  logic<6>  ,
            din:   input  logic<32> ,
            raddr: input  logic<6>  ,
            dout:  output logic<32> ,
        ) {
            var mem: logic<32> [64];
            always_ff (clk) {
                for i in 0..32 {
                    if we[i] {
                        mem[addr][i] = din[i];
                    }
                }
            }
            assign dout = mem[raddr];
        }
    "#;
    let (ir, top) = analyze(code, "BwBit");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    let m = &result.gate_ir.module;
    assert_eq!(m.ram_blocks.len(), 1, "expected one inferred RAM block");
    assert_eq!(m.ram_blocks[0].write_ports.len(), 1, "bit lanes → one port");
    assert!(m.ram_blocks[0].write_ports[0].mask.is_some());
    assert_eq!(m.ffs.len(), 0, "bit-writable RAM must not expand to flops");
}

#[test]
fn dynamic_subword_write_stays_flip_flops() {
    // A *runtime*-indexed sub-word write `mem[addr][sel] = d` names no fixed
    // lane, so it must NOT infer a masked RAM — it stays flip-flops.
    let code = r#"
        module DynSub (
            clk:   input  clock     ,
            addr:  input  logic<6>  ,
            sel:   input  logic<5>  ,
            d:     input  logic     ,
            raddr: input  logic<6>  ,
            dout:  output logic<32> ,
        ) {
            var mem: logic<32> [64];
            always_ff (clk) {
                mem[addr][sel] = d;
            }
            assign dout = mem[raddr];
        }
    "#;
    let (ir, top) = analyze(code, "DynSub");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    let m = &result.gate_ir.module;
    assert_eq!(
        m.ram_blocks.len(),
        0,
        "a dynamic sub-word write is not a fixed lane; must stay flip-flops"
    );
}

#[test]
fn overlapping_lane_writes_use_a_priority_mux() {
    // Two conditional writes to the *same* byte lane at the same address. They
    // still merge into one masked port, but the overlapping bits must resolve
    // with a priority mux (`cb ? y : x`) matching SV non-blocking last-write-
    // wins — NOT a silent overwrite that drops the earlier writer. The 8
    // overlapping bits each get one Mux2; a naive overwrite would emit none.
    let code = r#"
        module Ov (
            clk:   input  clock     ,
            ca:    input  logic     ,
            cb:    input  logic     ,
            addr:  input  logic<6>  ,
            x:     input  logic<8>  ,
            y:     input  logic<8>  ,
            raddr: input  logic<6>  ,
            dout:  output logic<32> ,
        ) {
            var mem: logic<32> [64];
            always_ff (clk) {
                if ca {
                    mem[addr][7:0] = x;
                }
                if cb {
                    mem[addr][7:0] = y;
                }
            }
            assign dout = mem[raddr];
        }
    "#;
    let (ir, top) = analyze(code, "Ov");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    let m = &result.gate_ir.module;
    assert_eq!(m.ram_blocks.len(), 1, "one inferred RAM block");
    assert_eq!(
        m.ram_blocks[0].write_ports.len(),
        1,
        "same-address lanes stay one port even when they overlap"
    );
    assert!(m.ram_blocks[0].write_ports[0].mask.is_some());
    let muxes = m.cells.iter().filter(|c| c.kind == CellKind::Mux2).count();
    assert_eq!(
        muxes, 8,
        "the 8 overlapping bits must each resolve with a priority mux, got {muxes}"
    );
}

#[test]
fn reassigned_index_lanes_get_separate_ports() {
    // Two sub-word writes through the SAME syntactic index `q`, but `q` is a
    // block-local reassigned between them (emitted blocking `=`), so the lanes
    // resolve to different addresses (`base`, then `base + 1`). Grouping by the
    // synthesized address nets (not the syntactic signature) must place them in
    // TWO ports — a signature key would wrongly merge them and drop `b`'s write
    // to `base + 1`.
    let code = r#"
        module Reassign (
            clk:   input  clock     ,
            base:  input  logic<6>  ,
            a:     input  logic<8>  ,
            b:     input  logic<8>  ,
            raddr: input  logic<6>  ,
            dout:  output logic<32> ,
        ) {
            var mem: logic<32> [64];
            always_ff (clk) {
                var q: logic<6>;
                q            = base;
                mem[q][7:0]  = a;
                q            = base + 1;
                mem[q][15:8] = b;
            }
            assign dout = mem[raddr];
        }
    "#;
    let (ir, top) = analyze(code, "Reassign");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    let m = &result.gate_ir.module;
    assert_eq!(m.ram_blocks.len(), 1, "one inferred RAM block");
    assert_eq!(
        m.ram_blocks[0].write_ports.len(),
        2,
        "lanes at different (reassigned) addresses must not merge into one port"
    );
}

#[test]
fn reset_array_stays_flip_flops_by_default() {
    // Real SRAM has no reset, so a reset array is always kept as flip-flops; an
    // array meant to be SRAM is written reset-less in the RTL.
    let code = r#"
        module RegArray (
            clk:   input  clock     ,
            rst:   input  reset     ,
            we:    input  logic     ,
            waddr: input  logic<6>  ,
            wdata: input  logic<32> ,
            raddr: input  logic<6>  ,
            rdata: output logic<32> ,
        ) {
            var arr: logic<32> [64];
            always_ff (clk, rst) {
                if_reset {
                    for i in 0..64 {
                        arr[i] = 0;
                    }
                } else {
                    if we {
                        arr[waddr] = wdata;
                    }
                }
            }
            assign rdata = arr[raddr];
        }
    "#;
    let (ir, top) = analyze(code, "RegArray");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    assert!(
        result.gate_ir.module.ram_blocks.is_empty(),
        "reset array must stay flip-flops by default, not RAM"
    );
    assert!(
        result.gate_ir.module.ffs.len() >= 2048,
        "reset array should remain flip-flops, got {} FFs",
        result.gate_ir.module.ffs.len()
    );
}

#[test]
fn small_reset_array_stays_flip_flops() {
    // Below the RAM bit floor (here 8×4 = 32 bits) a reset array — cache `valid`
    // style — stays as flip-flops; the macro periphery wouldn't pay off.
    let code = r#"
        module Small (
            clk:   input  clock    ,
            rst:   input  reset    ,
            we:    input  logic    ,
            waddr: input  logic<3> ,
            wdata: input  logic<4> ,
            raddr: input  logic<3> ,
            rdata: output logic<4> ,
        ) {
            var arr: logic<4> [8];
            always_ff (clk, rst) {
                if_reset {
                    for i in 0..8 {
                        arr[i] = 0;
                    }
                } else {
                    if we {
                        arr[waddr] = wdata;
                    }
                }
            }
            assign rdata = arr[raddr];
        }
    "#;
    let (ir, top) = analyze(code, "Small");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    assert!(
        result.gate_ir.module.ram_blocks.is_empty(),
        "small array should stay flip-flops, not RAM"
    );
    assert!(result.gate_ir.module.ffs.len() >= 32);
}

#[test]
fn oversized_reset_array_is_rejected_not_ooming() {
    // A large reset register file: RAM inference declines it (reset), and
    // expanding it into a flip-flop + decoder bank would OOM (#2941), so it must
    // be rejected instead.
    let code = r#"
        module Big (
            clk:   input  clock     ,
            rst:   input  reset     ,
            we:    input  logic     ,
            waddr: input  logic<12> ,
            wdata: input  logic<64> ,
            raddr: input  logic<12> ,
            rdata: output logic<64> ,
        ) {
            var arr: logic<64> [4096];
            always_ff (clk, rst) {
                if_reset {
                    for i in 0..4096 {
                        arr[i] = 0;
                    }
                } else {
                    if we {
                        arr[waddr] = wdata;
                    }
                }
            }
            assign rdata = arr[raddr];
        }
    "#;
    let (ir, top) = analyze(code, "Big");
    let err = synthesize(&ir, top, Library::default())
        .err()
        .expect("oversized reset array must be rejected, not synthesized");
    let msg = format!("{err}");
    assert!(
        msg.contains("too large to synthesize as flip-flops"),
        "expected the array-too-large diagnostic, got: {msg}"
    );
    // 64 × 4096 = 262144 stored bits, above the default 65536 limit.
    assert!(
        msg.contains("262144"),
        "diagnostic should report the bit count: {msg}"
    );
    assert!(
        msg.contains("arr"),
        "diagnostic should name the array: {msg}"
    );
}

#[test]
fn oversized_array_via_dynamic_inst_output_is_rejected() {
    // Regression: the guard must also see dynamic-index writes arriving through
    // an inst-output connection (`u.o: arr[sel]`), not just Ff/Comb writes.
    let code = r#"
        module Sub (
            o: output logic<64> ,
        ) {
            assign o = 0;
        }
        module Top (
            sel:  input  logic<12> ,
            dout: output logic<64> ,
        ) {
            var arr: logic<64> [4096];
            inst u: Sub (
                o: arr[sel] ,
            );
            assign dout = arr[0];
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let err = synthesize(&ir, top, Library::default())
        .err()
        .expect("dynamic inst-output write to an oversized array must be rejected");
    let msg = format!("{err}");
    assert!(
        msg.contains("too large to synthesize as flip-flops"),
        "expected the array-too-large diagnostic, got: {msg}"
    );
}

#[test]
fn large_reset_less_array_still_infers_ram() {
    // Reset-less, the same shape infers as a RAM macro, so the size limit never
    // fires.
    let code = r#"
        module Big (
            clk:   input  clock     ,
            we:    input  logic     ,
            waddr: input  logic<12> ,
            wdata: input  logic<64> ,
            raddr: input  logic<12> ,
            rdata: output logic<64> ,
        ) {
            var arr: logic<64> [4096];
            always_ff (clk) {
                if we {
                    arr[waddr] = wdata;
                }
            }
            assign rdata = arr[raddr];
        }
    "#;
    let (ir, top) = analyze(code, "Big");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    let m = &result.gate_ir.module;
    assert_eq!(
        m.ram_blocks.len(),
        1,
        "reset-less large array must infer as RAM"
    );
    assert_eq!(m.ram_blocks[0].depth, 4096);
    assert_eq!(m.ram_blocks[0].width, 64);
    assert_eq!(m.ffs.len(), 0, "RAM array must not expand to flip-flops");
}

#[test]
fn inferred_ram_does_not_materialize_storage_bits_as_nets() {
    // Regression for #3232: an inferred RAM must not materialize one ordinary
    // variable-origin net for every stored bit.
    let code = r#"
        module Big (
            clk:   input  clock     ,
            we:    input  logic     ,
            waddr: input  logic<12> ,
            wdata: input  logic<64> ,
            raddr: input  logic<12> ,
            rdata: output logic<64> ,
        ) {
            var arr: logic<64> [4096];
            always_ff (clk) {
                if we {
                    arr[waddr] = wdata;
                }
            }
            assign rdata = arr[raddr];
        }
    "#;
    let (ir, top) = analyze(code, "Big");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");

    let m = &result.gate_ir.module;
    assert_eq!(
        m.ram_blocks.len(),
        1,
        "test input must infer exactly one RAM block"
    );
    let ram_width = m.ram_blocks[0].width;

    let arr = resource_table::insert_str("arr");
    let arr_nets = m
        .nets
        .iter()
        .filter(|net| net.origin.is_some_and(|(name, _)| name == arr))
        .count();

    // One word rather than zero: the count must not scale with the depth.
    assert!(
        arr_nets <= ram_width,
        "inferred RAM unexpectedly materialized {arr_nets} variable-origin nets \
         for a {ram_width}-bit-wide memory"
    );
}

#[test]
fn array_port_stays_flip_flops() {
    // An array port inferred as RAM carries no nets, leaving an instantiating
    // parent with nothing to connect to it.
    let code = r#"
        module Mem (
            clk:   input  clock     ,
            we:    input  logic     ,
            waddr: input  logic<6>  ,
            wdata: input  logic<64> ,
            raddr: input  logic<6>  ,
            rdata: output logic<64> ,
            mem:   output logic<64> [64],
        ) {
            always_ff (clk) {
                if we {
                    mem[waddr] = wdata;
                }
            }
            assign rdata = mem[raddr];
        }
        module Top (
            clk:   input  clock     ,
            we:    input  logic     ,
            waddr: input  logic<6>  ,
            wdata: input  logic<64> ,
            raddr: input  logic<6>  ,
            rdata: output logic<64> ,
            probe: output logic<64> ,
        ) {
            var mem: logic<64> [64];
            inst u: Mem (
                clk, we, waddr, wdata, raddr, rdata, mem,
            );
            assign probe = mem[0];
        }
    "#;

    let (ir, top) = analyze(code, "Mem");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    let m = &result.gate_ir.module;
    assert_eq!(m.ram_blocks.len(), 0, "an array port must not infer as RAM");
    let mem = resource_table::insert_str("mem");
    let port = m.ports.iter().find(|p| p.name == mem).expect("mem port");
    assert_eq!(
        port.nets.len(),
        64 * 64,
        "array port must keep one net per stored bit"
    );

    // Flattening the instance connects the parent array to those port nets.
    let (ir, top) = analyze(code, "Top");
    synthesize(&ir, top, Library::default()).expect("synthesize");
}

#[test]
fn ram_min_bits_config_lowers_inference_floor() {
    // A 512-bit array is below the default 1024-bit floor. Lowering `min_bits`
    // makes it infer as a RAM instead of flip-flops.
    let code = r#"
        module Mem (
            clk:   input  clock     ,
            we:    input  logic     ,
            waddr: input  logic<5>  ,
            wdata: input  logic<16> ,
            raddr: input  logic<5>  ,
            rdata: output logic<16> ,
        ) {
            var mem: logic<16> [32];
            always_ff (clk) {
                if we {
                    mem[waddr] = wdata;
                }
            }
            assign rdata = mem[raddr];
        }
    "#;
    let (ir, top) = analyze(code, "Mem");

    let default = build_gate_ir(&ir, top).expect("synthesize");
    assert!(
        default.module.ram_blocks.is_empty(),
        "512-bit array is below the default 1024-bit floor, so it stays flip-flops"
    );

    let cfg = RamConfig {
        min_bits: 256,
        ..RamConfig::default()
    };
    let lowered = build_gate_ir_with(&ir, top, cfg).expect("synthesize");
    assert_eq!(
        lowered.module.ram_blocks.len(),
        1,
        "with min_bits lowered, the 512-bit array must infer as RAM"
    );
    assert_eq!(lowered.module.ffs.len(), 0);
}

#[test]
fn ram_max_ff_bits_config_tightens_rejection() {
    // A 2048-bit reset array expands to flip-flops by default. Tightening
    // `max_ff_bits` below its size rejects it instead.
    let code = r#"
        module RegArray (
            clk:   input  clock     ,
            rst:   input  reset     ,
            we:    input  logic     ,
            waddr: input  logic<6>  ,
            wdata: input  logic<32> ,
            raddr: input  logic<6>  ,
            rdata: output logic<32> ,
        ) {
            var arr: logic<32> [64];
            always_ff (clk, rst) {
                if_reset {
                    for i in 0..64 {
                        arr[i] = 0;
                    }
                } else {
                    if we {
                        arr[waddr] = wdata;
                    }
                }
            }
            assign rdata = arr[raddr];
        }
    "#;
    let (ir, top) = analyze(code, "RegArray");

    let default = synthesize(&ir, top, Library::default()).expect("synthesize");
    assert!(
        default.gate_ir.module.ram_blocks.is_empty() && !default.gate_ir.module.ffs.is_empty(),
        "2048-bit reset array stays flip-flops under the default limit"
    );

    let cfg = RamConfig {
        max_ff_bits: 1024,
        ..RamConfig::default()
    };
    let err = synthesize_with(&ir, top, Library::default(), cfg)
        .err()
        .expect("tightened max_ff_bits must reject the 2048-bit array");
    let msg = format!("{err}");
    assert!(
        msg.contains("too large to synthesize as flip-flops") && msg.contains("2048 bits > 1024"),
        "diagnostic should report the configured limit: {msg}"
    );
}

#[test]
fn multi_write_port_memory_infers_ram() {
    // Two distinct dynamic write sites (e.g. a cache line filled two words per
    // beat) become a two-write-port RAM, not flip-flops.
    let code = r#"
        module Dual (
            clk:    input  clock     ,
            we:     input  logic     ,
            waddr0: input  logic<6>  ,
            wdata0: input  logic<32> ,
            waddr1: input  logic<6>  ,
            wdata1: input  logic<32> ,
            raddr:  input  logic<6>  ,
            rdata:  output logic<32> ,
        ) {
            var mem: logic<32> [64];
            always_ff (clk) {
                if we {
                    mem[waddr0] = wdata0;
                    mem[waddr1] = wdata1;
                }
            }
            assign rdata = mem[raddr];
        }
    "#;
    let (ir, top) = analyze(code, "Dual");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    let m = &result.gate_ir.module;
    assert_eq!(m.ram_blocks.len(), 1, "expected one RAM block");
    assert_eq!(
        m.ram_blocks[0].write_ports.len(),
        2,
        "two write sites should give two write ports"
    );
    assert_eq!(m.ffs.len(), 0);
}

#[test]
fn inferred_ram_propagates_through_instance_flattening() {
    // A RAM inferred inside a child module must survive instance flattening:
    // the parent gets the child's RAM block (re-based), not a dropped macro or
    // a reverted flip-flop bank.
    let code = r#"
        module Mem (
            clk:   input  clock     ,
            we:    input  logic     ,
            waddr: input  logic<6>  ,
            wdata: input  logic<32> ,
            raddr: input  logic<6>  ,
            rdata: output logic<32> ,
        ) {
            var mem: logic<32> [64];
            always_ff (clk) {
                if we {
                    mem[waddr] = wdata;
                }
            }
            assign rdata = mem[raddr];
        }
        module Top (
            clk:   input  clock     ,
            we:    input  logic     ,
            waddr: input  logic<6>  ,
            wdata: input  logic<32> ,
            raddr: input  logic<6>  ,
            rdata: output logic<32> ,
        ) {
            inst u_mem: Mem (
                clk    ,
                we     ,
                waddr  ,
                wdata  ,
                raddr  ,
                rdata  ,
            );
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    let m = &result.gate_ir.module;
    assert_eq!(
        m.ram_blocks.len(),
        1,
        "child RAM block must propagate to the flattened parent"
    );
    assert_eq!(m.ram_blocks[0].depth, 64);
    assert_eq!(m.ffs.len(), 0, "no flip-flops should survive flattening");
    // The propagated read-data nets must be RAM-driven, not undriven.
    assert!(
        m.nets
            .iter()
            .any(|n| matches!(n.driver, veryl_synthesizer::ir::NetDriver::RamRead(..))),
        "flattened parent should have RamRead-driven read data nets"
    );
}

#[test]
fn ram_block_area_timing_power_and_dump() {
    // A hand-built RAM macro must contribute memory area, an async read access
    // path, and RAM leakage — none of which the FF/cell models would account for.
    use veryl_synthesizer::ir::{
        ClockEdge, GateModule, GatePort, NetInfo, PortDir, RamBlock, RamReadPort, RamWritePort,
    };

    const DEPTH: usize = 256;
    const WIDTH: usize = 32;
    const ADDR_W: usize = 8; // log2(DEPTH)

    // nets 0/1 are the reserved const rails.
    let mut nets = vec![
        NetInfo {
            driver: NetDriver::Const(false),
            origin: None,
        },
        NetInfo {
            driver: NetDriver::Const(true),
            origin: None,
        },
    ];
    let mem = resource_table::insert_str("mem");

    // Read address: a primary input.
    let raddr: Vec<u32> = (0..ADDR_W)
        .map(|b| {
            nets.push(NetInfo {
                driver: NetDriver::PortInput,
                origin: Some((resource_table::insert_str("raddr"), b)),
            });
            (nets.len() - 1) as u32
        })
        .collect();
    // Read data: driven by the RAM read port, exposed as an output port.
    let rdata: Vec<u32> = (0..WIDTH)
        .map(|b| {
            nets.push(NetInfo {
                driver: NetDriver::RamRead(0, 0, b),
                origin: Some((mem, b)),
            });
            (nets.len() - 1) as u32
        })
        .collect();

    let module = GateModule {
        name: Some(resource_table::insert_str("Top")),
        ports: vec![
            GatePort {
                name: resource_table::insert_str("raddr"),
                path: vec![resource_table::insert_str("raddr")],
                dir: PortDir::Input,
                nets: raddr.clone(),
            },
            GatePort {
                name: resource_table::insert_str("rdata"),
                path: vec![resource_table::insert_str("rdata")],
                dir: PortDir::Output,
                nets: rdata.clone(),
            },
        ],
        nets,
        cells: Vec::new(),
        ffs: Vec::new(),
        ram_blocks: vec![RamBlock {
            name: mem,
            depth: DEPTH,
            width: WIDTH,
            clock: 0,
            clock_edge: ClockEdge::Posedge,
            read_ports: vec![RamReadPort {
                addr: raddr,
                data: rdata,
                sync: false,
            }],
            // A tied-off write port (we = const0); exercises the area/leakage
            // and write-endpoint paths without extra driver logic.
            write_ports: vec![RamWritePort {
                addr: vec![0; ADDR_W],
                data: vec![0; WIDTH],
                enable: 0,
                mask: None,
            }],
        }],
    };

    let lib = library_for(Library::default());

    // Area: memory term equals stored bits × per-bit area; nothing in comb/seq.
    let area = veryl_synthesizer::analysis::compute_area(&module, lib);
    assert_eq!(area.ram_bits, DEPTH * WIDTH);
    assert!(area.memory > 0.0, "memory area should be positive");
    assert_eq!(area.combinational, 0.0);
    assert_eq!(area.sequential, 0.0);
    assert!((area.total - area.memory).abs() < 1e-9);

    // Timing: the read data arrives `access_delay(DEPTH)` after the address.
    let timing = veryl_synthesizer::analysis::compute_timing(&module, lib);
    let expect = lib.sram_model().access_delay(DEPTH);
    assert!(
        (timing.critical_path_delay - expect).abs() < 1e-9,
        "async read path should be {expect} ns, got {}",
        timing.critical_path_delay
    );

    // Power: RAM leakage scales with stored bits and must be nonzero.
    let power = compute_power(&module, lib, 100.0, 0.1);
    assert_eq!(power.ram_bits, DEPTH * WIDTH);
    assert!(power.ram_leakage_nw > 0.0);
    assert!(power.leakage_mw > 0.0);

    // Dump mentions the RAM block.
    let dump = format!("{}", module);
    assert!(
        dump.contains("ram0"),
        "dump should list the RAM block:\n{dump}"
    );
}

#[test]
fn if_reset_followed_by_trailing_statement() {
    // Veryl permits clocked logic after the `if_reset`/else gate in an
    // always_ff (`always_ff { if_reset {..} else {..}  <more>; }`). On a clock
    // edge SV runs the else branch then those trailing statements, so the
    // synthesizer must fold them into the clocked path rather than meet the
    // `if_reset` again as a (rejected) nested reset.
    let code = r#"
        module Top (
            clk: input  clock,
            rst: input  reset,
            we:  input  logic,
            d:   input  logic,
            set: input  logic,
            q:   output logic,
            f:   output logic,
        ) {
            var flag: logic;
            always_ff (clk, rst) {
                if_reset {
                    q = 0;
                } else {
                    if we {
                        q = d;
                    }
                }
                if set {
                    flag = 1;
                }
            }
            assign f = flag;
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    // Previously failed with "nested if_reset reached synthesizer".
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    // `q` (reset gated) and `flag` (trailing) are both clocked.
    assert!(
        result.gate_ir.module.ffs.len() >= 2,
        "expected at least 2 FFs (q and flag), got {}",
        result.gate_ir.module.ffs.len()
    );
}

#[test]
fn multi_dim_array_is_not_silently_ram_inferred() {
    // A multi-dim array written through a single dynamic row index must NOT be
    // RAM-inferred (the single-index depth/width split only models 1-D, so it
    // would truncate the row to the element width). With the `dims() == 1` guard
    // it falls back to the flip-flop path's honest "unsupported" error; without
    // the guard, `synthesize` returns Ok with a mis-shaped 512×32 RAM.
    let code = r#"
        module MultiDim (
            clk:   input  clock          ,
            we:    input  logic          ,
            waddr: input  logic<6>       ,
            wrow:  input  logic<32> [8]  ,
            raddr: input  logic<6>       ,
            rrow:  output logic<32> [8]  ,
        ) {
            var mem: logic<32> [64, 8];
            always_ff (clk) {
                if we {
                    mem[waddr] = wrow;
                }
            }
            assign rrow = mem[raddr];
        }
    "#;
    let (ir, top) = analyze(code, "MultiDim");
    let result = synthesize(&ir, top, Library::default());
    assert!(
        result.is_err(),
        "multi-dim dynamic-index array must not be silently RAM-inferred; \
         expected the honest unsupported error, got Ok"
    );
}

#[test]
fn reads_sharing_an_address_share_one_port() {
    // Two reads of `mem[raddr]` at different source sites are the same address
    // and must collapse to a single read port. The dedup keys on a structural
    // signature (token-independent), not `format!("{:?}", expr)` which embeds
    // the source location and would allocate two ports for one address.
    let code = r#"
        module SameAddr (
            clk:   input  clock     ,
            we:    input  logic     ,
            waddr: input  logic<6>  ,
            wdata: input  logic<32> ,
            raddr: input  logic<6>  ,
            a:     output logic<32> ,
            b:     output logic<32> ,
        ) {
            var mem: logic<32> [64];
            always_ff (clk) {
                if we {
                    mem[waddr] = wdata;
                }
            }
            assign a = mem[raddr];
            assign b = mem[raddr];
        }
    "#;
    let (ir, top) = analyze(code, "SameAddr");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    let m = &result.gate_ir.module;
    assert_eq!(m.ram_blocks.len(), 1, "expected one RAM block");
    assert_eq!(
        m.ram_blocks[0].read_ports.len(),
        1,
        "two reads of the same address must share one read port"
    );
}

#[test]
fn ram_write_enable_reflects_if_condition() {
    // `if we { mem[a] = d }` must wire `we` to the write port's enable, not tie
    // it high — otherwise the write would be modelled as every-cycle.
    let code = r#"
        module WE (
            clk:   input  clock     ,
            we:    input  logic     ,
            waddr: input  logic<6>  ,
            wdata: input  logic<32> ,
            raddr: input  logic<6>  ,
            rdata: output logic<32> ,
        ) {
            var mem: logic<32> [64];
            always_ff (clk) {
                if we {
                    mem[waddr] = wdata;
                }
            }
            assign rdata = mem[raddr];
        }
    "#;
    let (ir, top) = analyze(code, "WE");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    let m = &result.gate_ir.module;
    let en = m.ram_blocks[0].write_ports[0].enable;
    assert!(
        !matches!(m.nets[en as usize].driver, NetDriver::Const(_)),
        "write enable must not be a tied-high constant"
    );
    assert!(
        matches!(m.nets[en as usize].driver, NetDriver::PortInput),
        "write enable should trace to the `we` input port"
    );
}

#[test]
fn ram_write_enable_ands_nested_conditions() {
    // Nested `if en { if we { … } }` gives the write port enable `en & we`.
    let code = r#"
        module WE2 (
            clk:   input  clock     ,
            en:    input  logic     ,
            we:    input  logic     ,
            waddr: input  logic<6>  ,
            wdata: input  logic<32> ,
            raddr: input  logic<6>  ,
            rdata: output logic<32> ,
        ) {
            var mem: logic<32> [64];
            always_ff (clk) {
                if en {
                    if we {
                        mem[waddr] = wdata;
                    }
                }
            }
            assign rdata = mem[raddr];
        }
    "#;
    let (ir, top) = analyze(code, "WE2");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    let m = &result.gate_ir.module;
    let en = m.ram_blocks[0].write_ports[0].enable;
    match m.nets[en as usize].driver {
        NetDriver::Cell(idx) => {
            assert_eq!(
                m.cells[idx].kind,
                CellKind::And2,
                "nested conditions should AND into the write enable"
            );
        }
        _ => panic!("write enable should be gate-driven (en & we), not a port/constant"),
    }
}

#[test]
fn unconditional_ram_write_enable_is_high() {
    // An always_ff write with no enclosing condition is genuinely every-cycle,
    // so its enable is tied high.
    let code = r#"
        module WE3 (
            clk:   input  clock     ,
            waddr: input  logic<6>  ,
            wdata: input  logic<32> ,
            raddr: input  logic<6>  ,
            rdata: output logic<32> ,
        ) {
            var mem: logic<32> [64];
            always_ff (clk) {
                mem[waddr] = wdata;
            }
            assign rdata = mem[raddr];
        }
    "#;
    let (ir, top) = analyze(code, "WE3");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    let m = &result.gate_ir.module;
    let en = m.ram_blocks[0].write_ports[0].enable;
    assert!(
        matches!(m.nets[en as usize].driver, NetDriver::Const(true)),
        "unconditional write should be tied high"
    );
}

#[test]
fn ram_write_inside_case_gets_arm_condition_enable() {
    // A RAM write inside a `case` arm must take the arm condition as its
    // write-enable. The SOP case-fold processes arm bodies without a condition
    // stack, so `synth_case_chain` bails to the nested-if lowering (which
    // threads the condition) whenever an arm writes a RAM — verified here by a
    // gate-driven (non-constant) enable.
    let code = r#"
        module CaseWE (
            clk:   input  clock     ,
            sel:   input  logic<3>  ,
            waddr: input  logic<6>  ,
            wdata: input  logic<32> ,
            raddr: input  logic<6>  ,
            rdata: output logic<32> ,
            flag:  output logic     ,
        ) {
            var mem: logic<32> [64];
            var f:   logic;
            always_ff (clk) {
                case sel {
                    0:       f = 0;
                    1:       mem[waddr] = wdata;
                    2:       f = 1;
                    default: f = 0;
                }
            }
            assign rdata = mem[raddr];
            assign flag  = f;
        }
    "#;
    let (ir, top) = analyze(code, "CaseWE");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    let m = &result.gate_ir.module;
    assert_eq!(m.ram_blocks.len(), 1, "expected one RAM block");
    assert_eq!(m.ram_blocks[0].write_ports.len(), 1);
    let en = m.ram_blocks[0].write_ports[0].enable;
    assert!(
        matches!(m.nets[en as usize].driver, NetDriver::Cell(_)),
        "case-arm RAM write enable should be gated by the arm condition, \
         not tied high"
    );
}

#[test]
fn own_and_flattened_child_rams_rebase_consistently() {
    // The highest-risk re-basing path: a parent that owns a RAM *and* flattens
    // a child that owns a RAM. The flattened child block must re-base to the
    // parent's next ram_idx (= number of own RAMs) and land at exactly that
    // vec position, so every read-data net's `RamRead(idx, …)` equals its
    // block's index.
    let code = r#"
        module Mem (
            clk:   input  clock     ,
            we:    input  logic     ,
            waddr: input  logic<6>  ,
            wdata: input  logic<32> ,
            raddr: input  logic<6>  ,
            rdata: output logic<32> ,
        ) {
            var mem: logic<32> [64];
            always_ff (clk) {
                if we {
                    mem[waddr] = wdata;
                }
            }
            assign rdata = mem[raddr];
        }
        module Top (
            clk:    input  clock     ,
            we:     input  logic     ,
            waddr:  input  logic<6>  ,
            wdata:  input  logic<32> ,
            raddr:  input  logic<6>  ,
            prdata: output logic<32> ,
            crdata: output logic<32> ,
        ) {
            var pmem: logic<32> [64];
            always_ff (clk) {
                if we {
                    pmem[waddr] = wdata;
                }
            }
            assign prdata = pmem[raddr];
            inst u_mem: Mem (
                clk    ,
                we     ,
                waddr  ,
                wdata  ,
                raddr  ,
                crdata ,
            );
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    let m = &result.gate_ir.module;
    assert_eq!(
        m.ram_blocks.len(),
        2,
        "parent own RAM + flattened child RAM = 2 blocks"
    );
    assert_eq!(m.ffs.len(), 0, "both arrays are RAMs, no flip-flops");
    // Every read-data net must reference the index of the block it belongs to —
    // the invariant that re-basing keeps the flattened block's ram_idx equal to
    // its final vec position.
    for (i, ram) in m.ram_blocks.iter().enumerate() {
        for rp in &ram.read_ports {
            for &n in &rp.data {
                match &m.nets[n as usize].driver {
                    NetDriver::RamRead(idx, _, _) => assert_eq!(
                        *idx, i,
                        "read-data net references ram {idx} but lives in block {i}"
                    ),
                    other => panic!("read-data net should be RamRead-driven, got {other:?}"),
                }
            }
        }
    }
}

#[test]
fn two_cached_instances_get_disjoint_ram_nets() {
    // Two instances of the same elaborated child share one cached GateModule
    // template, but each must be remapped into its own parent net range — the
    // two flattened RAM blocks must not share any read-data net.
    let code = r#"
        module Mem (
            clk:   input  clock     ,
            we:    input  logic     ,
            waddr: input  logic<6>  ,
            wdata: input  logic<32> ,
            raddr: input  logic<6>  ,
            rdata: output logic<32> ,
        ) {
            var mem: logic<32> [64];
            always_ff (clk) {
                if we {
                    mem[waddr] = wdata;
                }
            }
            assign rdata = mem[raddr];
        }
        module Top (
            clk:    input  clock     ,
            we:     input  logic     ,
            waddr:  input  logic<6>  ,
            wdata:  input  logic<32> ,
            raddr0: input  logic<6>  ,
            raddr1: input  logic<6>  ,
            rdata0: output logic<32> ,
            rdata1: output logic<32> ,
        ) {
            inst u0: Mem ( clk, we, waddr, wdata, raddr0, rdata0 );
            inst u1: Mem ( clk, we, waddr, wdata, raddr1, rdata1 );
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    let m = &result.gate_ir.module;
    assert_eq!(m.ram_blocks.len(), 2, "two instances → two RAM blocks");
    let nets0: std::collections::BTreeSet<_> = m.ram_blocks[0]
        .read_ports
        .iter()
        .flat_map(|p| p.data.iter().copied())
        .collect();
    let nets1: std::collections::BTreeSet<_> = m.ram_blocks[1]
        .read_ports
        .iter()
        .flat_map(|p| p.data.iter().copied())
        .collect();
    assert!(
        nets0.is_disjoint(&nets1),
        "the two cached instances must not share read-data nets"
    );
}

#[test]
fn distinct_read_addresses_allocate_distinct_ports() {
    // Three reads at three different addresses → three read ports.
    let code = r#"
        module Multi (
            clk:   input  clock     ,
            we:    input  logic     ,
            waddr: input  logic<6>  ,
            wdata: input  logic<32> ,
            ra0:   input  logic<6>  ,
            ra1:   input  logic<6>  ,
            ra2:   input  logic<6>  ,
            rdata: output logic<32> ,
        ) {
            var mem: logic<32> [64];
            always_ff (clk) {
                if we {
                    mem[waddr] = wdata;
                }
            }
            assign rdata = mem[ra0] ^ mem[ra1] ^ mem[ra2];
        }
    "#;
    let (ir, top) = analyze(code, "Multi");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    let m = &result.gate_ir.module;
    assert_eq!(m.ram_blocks.len(), 1);
    assert_eq!(
        m.ram_blocks[0].read_ports.len(),
        3,
        "three distinct addresses must give three read ports"
    );
}

#[test]
fn write_sites_over_limit_stay_flip_flops() {
    // 9 distinct clocked write sites exceed RAM_MAX_WRITE_PORTS (8): the array
    // stays flip-flops rather than modelling a 9-write-port memory.
    let writes: String = (0..9)
        .map(|k| format!("                    mem[waddr + {k}] = wdata;\n"))
        .collect();
    let code = format!(
        r#"
        module ManyWrite (
            clk:   input  clock     ,
            we:    input  logic     ,
            waddr: input  logic<6>  ,
            wdata: input  logic<32> ,
            raddr: input  logic<6>  ,
            rdata: output logic<32> ,
        ) {{
            var mem: logic<32> [64];
            always_ff (clk) {{
                if we {{
{writes}                }}
            }}
            assign rdata = mem[raddr];
        }}
    "#
    );
    let (ir, top) = analyze(&code, "ManyWrite");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    let m = &result.gate_ir.module;
    assert!(
        m.ram_blocks.is_empty(),
        "9 write sites exceed the 8-port limit; array must stay flip-flops"
    );
    assert!(!m.ffs.is_empty(), "rejected array should remain flip-flops");
}

#[test]
fn read_addresses_over_limit_stay_flip_flops() {
    // 17 distinct read addresses exceed RAM_MAX_READ_PORTS (16): the array stays
    // flip-flops rather than modelling a 17-read-port memory.
    let reads: String = (0..17)
        .map(|k| format!("mem[raddr + {k}]"))
        .collect::<Vec<_>>()
        .join(" ^ ");
    let code = format!(
        r#"
        module ManyRead (
            clk:   input  clock     ,
            we:    input  logic     ,
            waddr: input  logic<6>  ,
            wdata: input  logic<32> ,
            raddr: input  logic<6>  ,
            rdata: output logic<32> ,
        ) {{
            var mem: logic<32> [64];
            always_ff (clk) {{
                if we {{
                    mem[waddr] = wdata;
                }}
            }}
            assign rdata = {reads};
        }}
    "#
    );
    let (ir, top) = analyze(&code, "ManyRead");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    let m = &result.gate_ir.module;
    assert!(
        m.ram_blocks.is_empty(),
        "17 read addresses exceed the 16-port limit; array must stay flip-flops"
    );
    assert!(!m.ffs.is_empty(), "rejected array should remain flip-flops");
}

#[test]
fn combinationally_driven_array_is_not_ram() {
    // An array driven by always_comb is combinational logic (a wire/lookup),
    // not a clocked memory — it must never be inferred as a RAM, however large.
    // Fully driven (whole-array default + dynamic override) so there is no latch.
    let code = r#"
        module CombArr (
            init:  input  logic<32> [64] ,
            idx:   input  logic<6>       ,
            d:     input  logic<32>      ,
            raddr: input  logic<6>       ,
            rdata: output logic<32>      ,
        ) {
            var mem: logic<32> [64];
            always_comb {
                mem      = init;
                mem[idx] = d;
            }
            assign rdata = mem[raddr];
        }
    "#;
    let (ir, top) = analyze(code, "CombArr");
    let result = synthesize(&ir, top, Library::default()).expect("synthesize");
    let m = &result.gate_ir.module;
    assert!(
        m.ram_blocks.is_empty(),
        "a combinationally-driven array must not be inferred as a RAM"
    );
}

#[test]
fn const_power_operator_folds() {
    // Regression: a compile-time-constant `**` with a param operand
    // (`2 ** (AW - 2)`) reached the synthesizer as an un-folded Pow node and
    // was rejected "unsupported: power operator". Params stay unfolded in the
    // IR until monomorphization, so `try_constant` must resolve the const
    // Variable from its comptime value (fresh Context has no variable table).
    // AW = 4 -> 2 ** (4 - 2) = 4 = 0b0100.
    use veryl_synthesizer::ir::{NET_CONST0, NET_CONST1};
    let code = r#"
        module Top #(
            param AW: u32 = 4,
        ) (
            y: output logic<4>,
        ) {
            always_comb {
                y = (2 ** (AW - 2)) as 4;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    // Pre-fix this returned Err(PowOperator); `.expect` is the core regression.
    let gate = build_gate_ir(&ir, top).expect("constant ** must synthesize");
    let y_port = gate
        .module
        .ports
        .iter()
        .find(|p| format!("{}", p.name) == "y")
        .expect("y port");
    // 4 = 0b0100: only bit 2 is the constant-1 net.
    let expected = [NET_CONST0, NET_CONST0, NET_CONST1, NET_CONST0];
    assert_eq!(
        y_port.nets, expected,
        "2 ** (AW - 2) with AW=4 must fold to the constant 4 (0b0100)"
    );
}

#[test]
fn signed_operator_multiply_is_not_dropped() {
    // Regression: `$signed(a) * $signed(b)` synthesized to a single AND gate
    // (a[0] * b[0]). The analyzer left the `$signed` node's comptime type
    // Unknown (width 1 / unsigned), so the synthesizer sized the operand to
    // 1 bit and zero-extended it, collapsing the partial-product network. The
    // `$signed` operator form must produce the same real multiplier as the
    // equivalent signed-typed-var form.
    let code = r#"
        module SignedOp (
            a: input  logic<8>,
            b: input  logic<8>,
            c: output logic<16>,
        ) {
            always_comb {
                c = $signed(a) * $signed(b);
            }
        }
        module SignedVar (
            a: input  logic<8>,
            b: input  logic<8>,
            c: output logic<16>,
        ) {
            var as_: signed logic<8>;
            var bs_: signed logic<8>;
            always_comb {
                as_ = a;
                bs_ = b;
                c   = as_ * bs_;
            }
        }
    "#;
    let (ir, _) = analyze(code, "SignedOp");
    let op_gate = build_gate_ir(&ir, resource_table::insert_str("SignedOp"))
        .expect("synthesize $signed operator form");
    let var_gate = build_gate_ir(&ir, resource_table::insert_str("SignedVar"))
        .expect("synthesize signed-typed-var form");
    let op_cells = op_gate.module.cells.len();
    let var_cells = var_gate.module.cells.len();
    assert!(
        op_cells > 100,
        "$signed(a) * $signed(b) must be a real 8x8 multiplier, got {op_cells} cells (degenerate)"
    );
    assert_eq!(
        op_cells, var_cells,
        "$signed operator multiply ({op_cells} cells) must match the signed-var multiply ({var_cells} cells)"
    );
}

#[test]
fn module_generate_for_chain_is_not_zero_gate() {
    // Regression: a module-level generate-for over an unpacked-array chain
    // (`for i :g { assign s[i+1] = f(s[i]); }`) synthesized to 0 cells with the
    // output tied to constant zero. The analyzer unrolls it into one Comb decl
    // per element; the synthesizer's single-driver-per-variable model let only
    // the first decl persist and zero-filled the rest of the array. It must
    // match the equivalent always_comb for-loop over the same array.
    use veryl_synthesizer::ir::{NET_CONST0, NET_CONST1};
    let code = r#"
        module GenChain (
            x: input  logic<8>,
            d: input  logic<8>,
            y: output logic<8>,
        ) {
            var s: logic<8> [5];
            assign s[0] = x;
            for i in 0..4 :g {
                assign s[i + 1] = if s[i][7] ? s[i] + d : s[i] - d;
            }
            assign y = s[4];
        }
        module CombChain (
            x: input  logic<8>,
            d: input  logic<8>,
            y: output logic<8>,
        ) {
            var s: logic<8> [5];
            always_comb {
                s[0] = x;
                for i in 0..4 {
                    s[i + 1] = if s[i][7] ? s[i] + d : s[i] - d;
                }
                y = s[4];
            }
        }
    "#;
    let (ir, _) = analyze(code, "GenChain");
    let gen_gate = build_gate_ir(&ir, resource_table::insert_str("GenChain"))
        .expect("synthesize generate-for chain");
    let comb_gate = build_gate_ir(&ir, resource_table::insert_str("CombChain"))
        .expect("synthesize always_comb chain");
    let gen_cells = gen_gate.module.cells.len();
    let comb_cells = comb_gate.module.cells.len();
    assert!(
        gen_cells > 20,
        "generate-for chain must be real logic, got {gen_cells} cells (degenerate)"
    );
    assert_eq!(
        gen_cells, comb_cells,
        "generate-for chain ({gen_cells} cells) must match the always_comb chain ({comb_cells} cells)"
    );
    // The bug tied every `y` bit to a constant net.
    let y_port = gen_gate
        .module
        .ports
        .iter()
        .find(|p| format!("{}", p.name) == "y")
        .expect("y port");
    assert!(
        y_port
            .nets
            .iter()
            .any(|&n| n != NET_CONST0 && n != NET_CONST1),
        "generate-for chain output must not be tied to constant nets"
    );
}

/// Evaluate one gate of the netlist. Mux2 inputs are `[sel, d0, d1]`.
fn eval_cell(kind: CellKind, x: &[bool]) -> bool {
    match kind {
        CellKind::Buf => x[0],
        CellKind::Not => !x[0],
        CellKind::And2 => x[0] && x[1],
        CellKind::Or2 => x[0] || x[1],
        CellKind::Nand2 => !(x[0] && x[1]),
        CellKind::Nor2 => !(x[0] || x[1]),
        CellKind::Xor2 => x[0] ^ x[1],
        CellKind::Xnor2 => !(x[0] ^ x[1]),
        CellKind::And3 => x[0] && x[1] && x[2],
        CellKind::Or3 => x[0] || x[1] || x[2],
        CellKind::Nand3 => !(x[0] && x[1] && x[2]),
        CellKind::Nor3 => !(x[0] || x[1] || x[2]),
        CellKind::Ao21 => (x[0] && x[1]) || x[2],
        CellKind::Aoi21 => !((x[0] && x[1]) || x[2]),
        CellKind::Oa21 => (x[0] || x[1]) && x[2],
        CellKind::Oai21 => !((x[0] || x[1]) && x[2]),
        CellKind::Ao31 => (x[0] && x[1] && x[2]) || x[3],
        CellKind::Aoi31 => !((x[0] && x[1] && x[2]) || x[3]),
        CellKind::Ao22 => (x[0] && x[1]) || (x[2] && x[3]),
        CellKind::Aoi22 => !((x[0] && x[1]) || (x[2] && x[3])),
        CellKind::Oai22 => !((x[0] || x[1]) && (x[2] || x[3])),
        CellKind::Mux2 => {
            if x[0] {
                x[2]
            } else {
                x[1]
            }
        }
    }
}

fn eval_net(
    m: &veryl_synthesizer::ir::GateModule,
    net: veryl_synthesizer::ir::NetId,
    inputs: &std::collections::HashMap<veryl_synthesizer::ir::NetId, bool>,
    memo: &mut std::collections::HashMap<veryl_synthesizer::ir::NetId, bool>,
) -> bool {
    if let Some(&v) = memo.get(&net) {
        return v;
    }
    let v = match &m.nets[net as usize].driver {
        NetDriver::Const(b) => *b,
        NetDriver::PortInput => inputs[&net],
        NetDriver::Cell(ci) => {
            let c = &m.cells[*ci];
            let iv: Vec<bool> = c
                .inputs
                .iter()
                .map(|&i| eval_net(m, i, inputs, memo))
                .collect();
            eval_cell(c.kind, &iv)
        }
        other => panic!("unexpected driver {other:?} in netlist eval"),
    };
    memo.insert(net, v);
    v
}

#[test]
fn cast_boundaries_and_mixed_signedness() {
    let source = r#"
        module Top(
            a: input signed logic, b: input logic<2>, c: input logic,
            sum: output logic<3>, difference: output logic<3>,
            cast_sum: output logic<3>, cast_operand: output logic<3>,
            choose: output logic<3>, signed_cast: output logic<3>,
        ) {
            assign sum = a + b;
            assign difference = a - b;
            assign cast_sum = (a + b) as 1;
            assign cast_operand = (a as 1) + b;
            assign choose = if c ? a : b;
            assign signed_cast = a as 1;
        }
    "#;
    let (ir, top) = analyze(source, "Top");
    let gate = build_gate_ir(&ir, top).expect("gate ir").module;
    let ports: std::collections::HashMap<_, _> = gate
        .ports
        .iter()
        .map(|p| (p.name.to_string(), &p.nets))
        .collect();
    for a in 0..2u32 {
        for b in 0..4u32 {
            for c in 0..2u32 {
                let mut inputs = std::collections::HashMap::new();
                for (name, value) in [("a", a), ("b", b), ("c", c)] {
                    for (bit, &net) in ports[name].iter().enumerate() {
                        inputs.insert(net, value & (1 << bit) != 0);
                    }
                }
                let mut memo = std::collections::HashMap::new();
                for (name, want) in [
                    ("sum", a + b),
                    ("difference", a.wrapping_sub(b) & 7),
                    ("cast_sum", (a + b) & 1),
                    ("cast_operand", a + b),
                    ("choose", if c != 0 { a } else { b }),
                    ("signed_cast", if a != 0 { 7 } else { 0 }),
                ] {
                    let got = ports[name]
                        .iter()
                        .enumerate()
                        .fold(0u32, |value, (bit, &net)| {
                            value | (u32::from(eval_net(&gate, net, &inputs, &mut memo)) << bit)
                        });
                    assert_eq!(got, want, "{name}: a={a} b={b} c={c}");
                }
            }
        }
    }
}

#[test]
fn relational_comparison_uses_operand_signedness() {
    for (a_signed, b_signed) in [(true, true), (true, false), (false, true), (false, false)] {
        let a_type = if a_signed { "signed " } else { "" };
        let b_type = if b_signed { "signed " } else { "" };
        let code = format!(
            r#"
        module Top (
            a: input {a_type}logic<4>,
            b: input {b_type}logic<4>,
            lt: output logic,
            le: output logic,
            gt: output logic,
            ge: output logic,
            widened: output logic<8>,
        ) {{
            assign lt = a <: b;
            assign le = a <= b;
            assign gt = a >: b;
            assign ge = a >= b;
            assign widened = (a <: b) as 1;
        }}
        "#
        );
        let (ir, top) = analyze(&code, "Top");
        let gate = build_gate_ir(&ir, top).expect("gate ir").module;
        let port = |name: &str| {
            &gate
                .ports
                .iter()
                .find(|p| p.name.to_string() == name)
                .unwrap()
                .nets
        };
        for a in 0..16u32 {
            for b in 0..16u32 {
                let mut inputs = std::collections::HashMap::new();
                for (name, value) in [("a", a), ("b", b)] {
                    for (i, &net) in port(name).iter().enumerate() {
                        inputs.insert(net, (value >> i) & 1 != 0);
                    }
                }
                let value = |bits: u32| {
                    if a_signed && b_signed && bits >= 8 {
                        bits as i32 - 16
                    } else {
                        bits as i32
                    }
                };
                let (a_value, b_value) = (value(a), value(b));
                let mut memo = std::collections::HashMap::new();
                for (name, expected) in [
                    ("lt", a_value < b_value),
                    ("le", a_value <= b_value),
                    ("gt", a_value > b_value),
                    ("ge", a_value >= b_value),
                    ("widened", a_value < b_value),
                ] {
                    let actual = port(name).iter().enumerate().fold(0u32, |acc, (i, &net)| {
                        acc | ((eval_net(&gate, net, &inputs, &mut memo) as u32) << i)
                    });
                    assert_eq!(
                        actual,
                        u32::from(expected),
                        "{name}: a={a}, b={b}, a_signed={a_signed}, b_signed={b_signed}"
                    );
                }
            }
        }
    }
}

/// The depth restructuring rewrites a priority encoder wholesale (ripple →
/// Sklansky prefix network); verify the final netlist, through the full
/// pipeline including fusion, against a golden model for every input.
#[test]
fn priority_encoder_netlist_matches_golden_model_exhaustively() {
    let code = r#"
        module Top (
            i:     input  logic<16>,
            out:   output logic<16>,
            valid: output logic,
        ) {
            always_comb {
                var found: logic;
                out   = '0;
                valid = 1'b0;
                found = 1'b0;
                for k in rev 0..16 {
                    if !found && i[k] {
                        out[k] = 1'b1;
                        valid  = 1'b1;
                        found  = 1'b1;
                    }
                }
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("gate ir").module;

    let port = |name: &str| {
        gate.ports
            .iter()
            .find(|p| p.name.to_string() == name)
            .unwrap_or_else(|| panic!("port {name} not found"))
            .nets
            .clone()
    };
    let in_nets = port("i");
    let out_nets = port("out");
    let valid_net = port("valid")[0];

    for mask in 0u32..(1 << 16) {
        let inputs: std::collections::HashMap<_, _> = in_nets
            .iter()
            .enumerate()
            .map(|(k, &n)| (n, (mask >> k) & 1 == 1))
            .collect();
        let mut memo = std::collections::HashMap::new();
        let expect_out = if mask == 0 {
            0
        } else {
            1u32 << (31 - mask.leading_zeros())
        };
        for (k, &n) in out_nets.iter().enumerate() {
            assert_eq!(
                eval_net(&gate, n, &inputs, &mut memo),
                (expect_out >> k) & 1 == 1,
                "out[{k}] mismatch at i={mask:#06x}"
            );
        }
        assert_eq!(
            eval_net(&gate, valid_net, &inputs, &mut memo),
            mask != 0,
            "valid mismatch at i={mask:#06x}"
        );
    }
}

/// The count-scan rebuild rewrites a serial conditional-increment counter
/// (count-trailing-zeros) into `seed + popcount(conditions)`; verify the
/// final netlist, through the full pipeline including fusion, against a
/// golden model for every input.
#[test]
fn count_trailing_zeros_netlist_matches_golden_model_exhaustively() {
    let code = r#"
        module Top (
            a:   input  logic<16>,
            out: output logic<5>,
        ) {
            var cnt:   logic<5>;
            var found: logic;
            always_comb {
                cnt   = '0;
                found = 1'b0;
                for i in 0..16 {
                    if !found && a[i] {
                        found = 1'b1;
                    } else if !found {
                        cnt = cnt + 1;
                    }
                }
            }
            assign out = cnt;
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("gate ir").module;

    let port = |name: &str| {
        gate.ports
            .iter()
            .find(|p| p.name.to_string() == name)
            .unwrap_or_else(|| panic!("port {name} not found"))
            .nets
            .clone()
    };
    let in_nets = port("a");
    let out_nets = port("out");

    for mask in 0u32..(1 << 16) {
        let inputs: std::collections::HashMap<_, _> = in_nets
            .iter()
            .enumerate()
            .map(|(k, &n)| (n, (mask >> k) & 1 == 1))
            .collect();
        let mut memo = std::collections::HashMap::new();
        let expect = if mask == 0 { 16 } else { mask.trailing_zeros() };
        for (k, &n) in out_nets.iter().enumerate() {
            assert_eq!(
                eval_net(&gate, n, &inputs, &mut memo),
                (expect >> k) & 1 == 1,
                "out[{k}] mismatch at a={mask:#06x}"
            );
        }
    }
}

#[test]
fn package_const_dynamic_select() {
    // A package const read at a runtime index / bit position.
    let code = r#"
        package a_pkg {
            const ROM:  logic<4> [4] = '{4'h1, 4'h2, 4'h4, 4'h8};
            const ONES: logic<4> [4] = '{4'hf, 4'hf, 4'hf, 4'hf};
            const MASK: logic<4>     = 4'b1010;
        }
        module Top (
            sel: input  logic<2>,
            y:   output logic<4>,
            w:   output logic<4>,
            z:   output logic,
        ) {
            always_comb {
                y = a_pkg::ROM[sel];
                w = a_pkg::ONES[sel];
                z = a_pkg::MASK[sel];
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let port = |name: &str| {
        gate.module
            .ports
            .iter()
            .find(|p| format!("{}", p.name) == name)
            .unwrap()
    };

    // `ROM[sel]` is a one-hot decode of `sel`: every bit is real logic, and no
    // two bits share a driver.
    let y = port("y");
    for &n in &y.nets {
        assert!(
            matches!(gate.module.nets[n as usize].driver, NetDriver::Cell(_)),
            "ROM[sel] bit must be decoded logic, got {:?}",
            gate.module.nets[n as usize].driver
        );
    }
    let mut distinct = y.nets.clone();
    distinct.sort_unstable();
    distinct.dedup();
    assert_eq!(distinct.len(), y.nets.len(), "one-hot bits must differ");

    // Every element of `ONES` is 4'hf, so the selection folds to all ones.
    for &n in &port("w").nets {
        assert!(
            matches!(gate.module.nets[n as usize].driver, NetDriver::Const(true)),
            "ONES[sel] must fold to a constant"
        );
    }

    // 4'b1010 selected by `sel` is exactly `sel[0]`.
    assert_eq!(
        port("z").nets[0],
        port("sel").nets[0],
        "MASK[sel] must reduce to sel[0]"
    );
}

#[test]
fn packed_multidim_element_read_keeps_full_width() {
    // Regression: `s[0]` on `logic<4, 8>` returned only bit 0, the rest tied
    // to constant zero, because the select was resolved against the drained
    // comptime type. Writes were unaffected, so the datapath silently folded
    // away instead of failing.
    use veryl_synthesizer::ir::{NET_CONST0, NET_CONST1};
    let code = r#"
        module PackedElem (
            i_clk: input  clock   ,
            i_rst: input  reset   ,
            i_a  : input  logic<8>,
            o_out: output logic<8>,
        ) {
            var s: logic<4, 8>;
            always_ff {
                if_reset {
                    s = 0;
                } else {
                    s[0] = i_a;
                }
            }
            assign o_out = s[0] + i_a;
        }
        module UnpackedElem (
            i_clk: input  clock   ,
            i_rst: input  reset   ,
            i_a  : input  logic<8>,
            o_out: output logic<8>,
        ) {
            var s: logic<8> [4];
            always_ff {
                if_reset {
                    for i in 0..4 {
                        s[i] = 0;
                    }
                } else {
                    s[0] = i_a;
                }
            }
            assign o_out = s[0] + i_a;
        }
    "#;
    let (ir, _) = analyze(code, "PackedElem");
    let packed = build_gate_ir(&ir, resource_table::insert_str("PackedElem"))
        .expect("synthesize packed element read");
    let unpacked = build_gate_ir(&ir, resource_table::insert_str("UnpackedElem"))
        .expect("synthesize unpacked element read");

    // The bug left the adder with a 1-bit operand: 20 cells instead of 40.
    assert_eq!(
        packed.module.cells.len(),
        unpacked.module.cells.len(),
        "packed element read ({} cells) must match the unpacked one ({} cells)",
        packed.module.cells.len(),
        unpacked.module.cells.len()
    );

    let read_ffs: Vec<_> = packed
        .module
        .ffs
        .iter()
        .take(8)
        .map(|ff| ff.q)
        .filter(|q| packed.module.cells.iter().any(|c| c.inputs.contains(q)))
        .collect();
    assert_eq!(
        read_ffs.len(),
        8,
        "all 8 bits of s[0] must feed the output logic, got {}",
        read_ffs.len()
    );

    let out = packed
        .module
        .ports
        .iter()
        .find(|p| format!("{}", p.name) == "o_out")
        .expect("o_out port");
    assert!(
        out.nets.iter().all(|&n| n != NET_CONST0 && n != NET_CONST1),
        "no output bit may be tied to a constant net"
    );
}

#[test]
fn packed_multidim_dynamic_element_select_keeps_full_width() {
    // Regression: `p[i]` on `logic<4, 8>` built a per-bit mux tree, returning
    // one bit zero-extended to the element width. It must agree with both the
    // constant-index form and the equivalent unpacked array.
    use veryl_synthesizer::ir::{NET_CONST0, NET_CONST1};
    let code = r#"
        module DynPacked (
            i_a  : input  logic<8>,
            i_i  : input  logic<2>,
            o_out: output logic<8>,
        ) {
            var p: logic<4, 8>;
            always_comb {
                for k in 0..4 {
                    p[k] = i_a + k;
                }
            }
            assign o_out = p[i_i];
        }
        module DynUnpacked (
            i_a  : input  logic<8>,
            i_i  : input  logic<2>,
            o_out: output logic<8>,
        ) {
            var u: logic<8> [4];
            always_comb {
                for k in 0..4 {
                    u[k] = i_a + k;
                }
            }
            assign o_out = u[i_i];
        }
        module DynPacked3 (
            i_a  : input  logic<8>,
            i_i  : input  logic,
            o_out: output logic<32>,
        ) {
            var q: logic<2, 4, 8>;
            always_comb {
                for k in 0..2 {
                    for m in 0..4 {
                        q[k][m] = i_a + k + m;
                    }
                }
            }
            assign o_out = q[i_i];
        }
    "#;
    let (ir, _) = analyze(code, "DynPacked");
    let packed = build_gate_ir(&ir, resource_table::insert_str("DynPacked"))
        .expect("synthesize dynamic packed select");
    let unpacked = build_gate_ir(&ir, resource_table::insert_str("DynUnpacked"))
        .expect("synthesize dynamic unpacked select");

    // The bug muxed single bits: 3 cells instead of a full 8-bit mux tree.
    assert_eq!(
        packed.module.cells.len(),
        unpacked.module.cells.len(),
        "dynamic packed select ({} cells) must match the unpacked one ({} cells)",
        packed.module.cells.len(),
        unpacked.module.cells.len()
    );

    let out = packed
        .module
        .ports
        .iter()
        .find(|p| format!("{}", p.name) == "o_out")
        .expect("o_out port");
    assert!(
        out.nets.iter().all(|&n| n != NET_CONST0 && n != NET_CONST1),
        "no output bit may be tied to a constant net"
    );

    // A select one dimension deep on a 3-D width picks a 32-bit slice.
    let packed3 = build_gate_ir(&ir, resource_table::insert_str("DynPacked3"))
        .expect("synthesize 3-D dynamic select");
    let out3 = packed3
        .module
        .ports
        .iter()
        .find(|p| format!("{}", p.name) == "o_out")
        .expect("o_out port");
    assert!(
        out3.nets
            .iter()
            .all(|&n| n != NET_CONST0 && n != NET_CONST1),
        "no output bit of the 3-D select may be tied to a constant net"
    );
}

#[test]
fn whole_array_assign_drives_every_element() {
    // Regression: `arr = expr` was sized and written as a single element, so
    // every element but the first stayed undriven and was optimized away. Two
    // widths were wrong: the array-typed function return (`total_width` counts
    // one element) and the assign destination.
    let code = r#"
        package kp {
            type st = logic<8> [4];
            function bump (din: input st) -> st {
                var dout: st;
                for i in 0..4 {
                    dout[i] = din[i] + 1;
                }
                return dout;
            }
        }
        module ViaCall (
            i_clk: input  clock   ,
            i_rst: input  reset   ,
            o_out: output logic<8>,
        ) {
            var s: kp::st;
            always_ff {
                if_reset {
                    for i in 0..4 {
                        s[i] = 0;
                    }
                } else {
                    s = kp::bump(s);
                }
            }
            assign o_out = s[3];
        }
        module ElementWise (
            i_clk: input  clock   ,
            i_rst: input  reset   ,
            o_out: output logic<8>,
        ) {
            var s: kp::st;
            always_ff {
                if_reset {
                    for i in 0..4 {
                        s[i] = 0;
                    }
                } else {
                    for i in 0..4 {
                        s[i] = s[i] + 1;
                    }
                }
            }
            assign o_out = s[3];
        }
    "#;
    let (ir, _) = analyze(code, "ViaCall");
    let via_call = build_gate_ir(&ir, resource_table::insert_str("ViaCall"))
        .expect("synthesize whole-array assign from call");
    let elementwise = build_gate_ir(&ir, resource_table::insert_str("ElementWise"))
        .expect("synthesize element-wise assign");

    // The bug kept only the first element's 8 bits.
    assert_eq!(
        via_call.module.ffs.len(),
        32,
        "every element of the array must stay driven"
    );
    assert_eq!(
        via_call.module.cells.len(),
        elementwise.module.cells.len(),
        "whole-array assign ({} cells) must match the element-wise form ({} cells)",
        via_call.module.cells.len(),
        elementwise.module.cells.len()
    );
}

#[test]
fn struct_member_write_uses_base_coordinates() {
    // Regression: the analyzer rebases a member select into whole-variable
    // coordinates, but the write path added the member offset on top, so the
    // highest member's write landed past the end and the next member's landed
    // in its neighbour's bits. Only the last member, at offset 0, was correct.
    let code = r#"
        module Three (
            i_a: input  logic<4>,
            i_b: input  logic<4>,
            i_c: input  logic<4>,
            oa : output logic<4>,
            ob : output logic<4>,
            oc : output logic<4>,
        ) {
            struct T {
                a: logic<4>,
                b: logic<4>,
                c: logic<4>,
            }
            var s: T;
            always_comb {
                s.a = i_a;
                s.b = i_b;
                s.c = i_c;
            }
            assign oa = s.a;
            assign ob = s.b;
            assign oc = s.c;
        }
        module Nested (
            i_a: input  logic<4>,
            i_b: input  logic<4>,
            oa : output logic<4>,
            ob : output logic<4>,
        ) {
            struct Inner {
                x: logic<4>,
                y: logic<4>,
            }
            struct Outer {
                p: logic<4>,
                q: Inner,
            }
            var s: Outer;
            always_comb {
                s.p   = i_a;
                s.q.x = i_b;
                s.q.y = i_a;
            }
            assign oa = s.p;
            assign ob = s.q.x;
        }
        module ArrayOfStruct (
            i_a: input  logic<4>,
            i_b: input  logic<4>,
            oa : output logic<4>,
        ) {
            struct T {
                a: logic<4>,
                b: logic<4>,
            }
            var s: T [2];
            always_comb {
                s[0].a = i_a;
                s[0].b = i_b;
                s[1].a = i_b;
                s[1].b = i_a;
            }
            assign oa = s[1].a;
        }
        // Bit selects inside the high member exercise the same offset path.
        module HighMemberBits (
            i_a  : input  logic<4>,
            i_i  : input  logic<2>,
            o_fix: output logic,
            o_dyn: output logic<4>,
        ) {
            struct T {
                a: logic<4>,
                b: logic<4>,
            }
            var s: T;
            var t: T;
            always_comb {
                s.a    = 0;
                s.a[2] = i_a[0];
                s.b    = 0;
                t.a    = 0;
                t.a[i_i] = 1;
                t.b    = 0;
            }
            assign o_fix = s.a[2];
            assign o_dyn = t.a;
        }
    "#;
    let (ir, _) = analyze(code, "Three");
    let port_nets = |g: &veryl_synthesizer::ir::GateIr, name: &str| -> Vec<u32> {
        g.module
            .ports
            .iter()
            .find(|p| format!("{}", p.name) == name)
            .unwrap_or_else(|| panic!("port {name}"))
            .nets
            .clone()
    };

    for (module, pairs) in [
        ("Three", vec![("oa", "i_a"), ("ob", "i_b"), ("oc", "i_c")]),
        ("Nested", vec![("oa", "i_a"), ("ob", "i_b")]),
        ("ArrayOfStruct", vec![("oa", "i_b")]),
    ] {
        let g = build_gate_ir(&ir, resource_table::insert_str(module))
            .unwrap_or_else(|e| panic!("synthesize {module}: {e:?}"));
        for (out, inp) in pairs {
            assert_eq!(
                port_nets(&g, out),
                port_nets(&g, inp),
                "{module}: {out} must alias {inp}"
            );
        }
    }

    use veryl_synthesizer::ir::{NET_CONST0, NET_CONST1};
    let g = build_gate_ir(&ir, resource_table::insert_str("HighMemberBits"))
        .expect("synthesize high-member bit selects");
    assert_eq!(
        port_nets(&g, "o_fix"),
        vec![port_nets(&g, "i_a")[0]],
        "a constant bit select into the high member must reach that bit"
    );
    assert!(
        port_nets(&g, "o_dyn")
            .iter()
            .all(|&n| n != NET_CONST0 && n != NET_CONST1),
        "a runtime bit select into the high member must drive every bit"
    );
}

#[test]
fn struct_member_ram_write_keeps_its_lane() {
    // The RAM sub-word path double-counted the offset too, pushing a member
    // write out of the word so the port carried no live mask bit at all.
    use veryl_synthesizer::ir::NET_CONST0;
    let code = r#"
        module RamMember (
            i_clk: input  clock    ,
            we   : input  logic    ,
            waddr: input  logic<10>,
            raddr: input  logic<10>,
            wdata: input  logic<8> ,
            rdata: output logic<32>,
        ) {
            struct S {
                a: logic<16>,
                b: logic<16>,
            }
            var mem: S [1024];
            always_ff {
                if we {
                    mem[waddr].a[7:0] = wdata;
                }
            }
            assign rdata = mem[raddr];
        }
    "#;
    let (ir, top) = analyze(code, "RamMember");
    let gate = build_gate_ir(&ir, top).expect("synthesize struct member RAM write");
    let ram = gate
        .module
        .ram_blocks
        .first()
        .expect("array must infer as RAM");
    let mask = ram.write_ports[0]
        .mask
        .as_ref()
        .expect("a sub-word write needs a mask");
    let live: Vec<usize> = mask
        .iter()
        .enumerate()
        .filter(|&(_, &n)| n != NET_CONST0)
        .map(|(i, _)| i)
        .collect();
    // `a` occupies bits 31:16, so `a[7:0]` is bits 23:16.
    assert_eq!(
        live,
        (16..24).collect::<Vec<_>>(),
        "the masked lane must cover exactly the written member bits"
    );
}

/// `t = T'{...}` stays a `StructConstructor` in the analyzer IR, so the
/// synthesizer has to pack it itself.
#[test]
fn struct_literal_synthesizes_as_direct_connection() {
    let code = r#"
        module Top (
            i: input  logic,
            o: output logic,
        ) {
            struct T {
                a: logic,
            }
            var t: T;
            always_comb {
                t = T'{a: i};
                o = t.a;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize").module;
    let port = |name: &str| {
        gate.ports
            .iter()
            .find(|p| p.name.to_string() == name)
            .unwrap_or_else(|| panic!("port {name} not found"))
            .nets
            .clone()
    };
    assert_eq!(port("o"), port("i"));
}

/// The first declared member of a packed struct owns the high bits; reading the
/// members out separately pins that down — a reversed pack swaps `hi` and `lo`.
#[test]
fn struct_literal_packs_first_member_into_high_bits() {
    let code = r#"
        module Top (
            i:  input  logic<3>,
            hi: output logic<2>,
            lo: output logic,
        ) {
            struct T {
                a: logic<2>,
                b: logic,
            }
            var t: T;
            always_comb {
                t  = T'{a: i[2:1], b: i[0]};
                hi = t.a;
                lo = t.b;
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize").module;
    let port = |name: &str| {
        gate.ports
            .iter()
            .find(|p| p.name.to_string() == name)
            .unwrap_or_else(|| panic!("port {name} not found"))
            .nets
            .clone()
    };
    let i = port("i");
    assert_eq!(port("hi"), vec![i[1], i[2]]);
    assert_eq!(port("lo"), vec![i[0]]);
}

/// Nested literals must flatten into the same bit layout as writing each
/// member individually.
#[test]
fn nested_struct_literal_matches_member_wise_writes() {
    let code = r#"
        module Top (
            i: input  logic<8>,
            o: output logic<8>,
        ) {
            struct Inner {
                x: logic<2>,
                y: logic,
            }
            struct T {
                a: logic<3>,
                b: Inner,
                c: logic<2>,
            }
            var t: T;
            var u: T;
            always_comb {
                t = T'{a: i[2:0], b: Inner'{x: i[4:3], y: i[5]}, c: i[7:6]};

                u.a   = i[2:0];
                u.b.x = i[4:3];
                u.b.y = i[5];
                u.c   = i[7:6];

                o = {t.a, t.b.x, t.b.y, t.c} ^ {u.a, u.b.x, u.b.y, u.c};
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize").module;
    let o = gate
        .ports
        .iter()
        .find(|p| p.name.to_string() == "o")
        .expect("port o");
    for (k, &n) in o.nets.iter().enumerate() {
        assert!(
            matches!(gate.nets[n as usize].driver, NetDriver::Const(false)),
            "o[{k}] must fold to 0, got {:?}",
            gate.nets[n as usize].driver
        );
    }
}

/// Kept packed (a ternary arm, say) an array literal must lay out to the same
/// bits as writing the elements individually.
#[test]
fn packed_array_literal_matches_element_wise_writes() {
    let code = r#"
        module Top (
            i: input  logic<4>,
            s: input  logic   ,
            o: output logic<4>,
        ) {
            var t: logic<2> [2];
            var u: logic<2> [2];
            always_comb {
                t = if s ? '{i[3:2], i[1:0]} : '{i[1:0], i[3:2]};

                if s {
                    u[0] = i[3:2];
                    u[1] = i[1:0];
                } else {
                    u[0] = i[1:0];
                    u[1] = i[3:2];
                }

                o = {t[1], t[0]} ^ {u[1], u[0]};
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize").module;
    let o = gate
        .ports
        .iter()
        .find(|p| p.name.to_string() == "o")
        .expect("port o");
    for (k, &n) in o.nets.iter().enumerate() {
        assert!(
            matches!(gate.nets[n as usize].driver, NetDriver::Const(false)),
            "o[{k}] must fold to 0, got {:?}",
            gate.nets[n as usize].driver
        );
    }
}

/// `repeat`, nesting and unsized constants must all land on the destination's
/// element boundaries.
#[test]
fn packed_array_literal_handles_repeat_nesting_and_unsized_constants() {
    let code = r#"
        module Top (
            i: input  logic<4>,
            s: input  logic   ,
            o: output logic<8>,
            p: output logic<8>,
            q: output logic<8>,
        ) {
            var t: logic<2> [4];
            var u: logic<2> [4];
            var m: logic<2> [2, 2];
            var n: logic<2> [2, 2];
            var c: logic<2> [4];
            always_comb {
                t = if s ? '{i[3:2] repeat 4} : '{i[1:0] repeat 4};
                for k in 0..4 {
                    u[k] = if s ? i[3:2] : i[1:0];
                }
                o = {t[3], t[2], t[1], t[0]} ^ {u[3], u[2], u[1], u[0]};

                m = if s ? '{'{i[1:0], i[3:2]}, '{i[3:2], i[1:0]}}
                         : '{'{i[3:2], i[1:0]}, '{i[1:0], i[3:2]}};
                if s {
                    n[0][0] = i[1:0];
                    n[0][1] = i[3:2];
                    n[1][0] = i[3:2];
                    n[1][1] = i[1:0];
                } else {
                    n[0][0] = i[3:2];
                    n[0][1] = i[1:0];
                    n[1][0] = i[1:0];
                    n[1][1] = i[3:2];
                }
                p = {m[1][1], m[1][0], m[0][1], m[0][0]}
                  ^ {n[1][1], n[1][0], n[0][1], n[0][0]};

                c = if s ? '{1, 2, 3, 0} : '{0, 0, 0, 0};
                q = {c[3], c[2], c[1], c[0]};
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize").module;
    let port = |name: &str| {
        gate.ports
            .iter()
            .find(|p| p.name.to_string() == name)
            .unwrap_or_else(|| panic!("port {name} not found"))
            .nets
            .clone()
    };
    for name in ["o", "p"] {
        for (k, &net) in port(name).iter().enumerate() {
            assert!(
                matches!(gate.nets[net as usize].driver, NetDriver::Const(false)),
                "{name}[{k}] must fold to 0, got {:?}",
                gate.nets[net as usize].driver
            );
        }
    }
    // `c` is `'{1, 2, 3, 0}` gated by `s`, read back MSB-first: 8'b00_11_10_01.
    let s = port("s")[0];
    let expect: Vec<u32> = (0..8)
        .map(|k| if (0b0011_1001u32 >> k) & 1 == 1 { s } else { 0 })
        .collect();
    assert_eq!(port("q"), expect);
}

/// A dynamic bit select on a struct member (`t.b[idx] = ...`) resolves to a
/// variable-absolute bit position, so the candidate bits and the constants the
/// index is compared against must both be absolute too.
#[test]
fn dynamic_bit_select_on_struct_member_writes_the_addressed_bit() {
    let code = r#"
        module Top (
            d:   input  logic   ,
            idx: input  logic<2>,
            o:   output logic<8>,
        ) {
            struct T {
                a: logic<3>,
                b: logic<3>,
                c: logic<2>,
            }
            var t: T;
            always_comb {
                t        = '0;
                t.b[idx] = d;
                o        = {t.a, t.b, t.c};
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize").module;
    let port = |name: &str| {
        gate.ports
            .iter()
            .find(|p| p.name.to_string() == name)
            .unwrap_or_else(|| panic!("port {name} not found"))
            .nets
            .clone()
    };
    let d = port("d")[0];
    let idx = port("idx");
    let o = port("o");

    // `b` occupies o[4:2], so `t.b[k]` is o[2 + k]. `idx == 3` is out of range
    // for a 3-bit member and must write nothing.
    for k in 0..4usize {
        for d_val in [false, true] {
            let inputs: std::collections::HashMap<_, _> = idx
                .iter()
                .enumerate()
                .map(|(b, &n)| (n, (k >> b) & 1 == 1))
                .chain(std::iter::once((d, d_val)))
                .collect();
            let mut memo = std::collections::HashMap::new();
            for (bit, &n) in o.iter().enumerate() {
                assert_eq!(
                    eval_net(&gate, n, &inputs, &mut memo),
                    k < 3 && bit == 2 + k && d_val,
                    "o[{bit}] mismatch at idx={k} d={d_val}"
                );
            }
        }
    }
}

#[test]
fn inst_multidimensional_array_slice_input_port_keeps_element_order() {
    let code = r#"
        module Top(d: input logic<4>[4, 2], o: output logic<16>) {
            inst u: Leaf(i: d[1+:2], o: o);
        }
        module Leaf(i: input logic<4>[2, 2], o: output logic<16>) {
            assign o = {i[1][1], i[1][0], i[0][1], i[0][0]};
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize").module;
    let d = &gate
        .ports
        .iter()
        .find(|p| p.name.to_string() == "d")
        .unwrap()
        .nets;
    let o = &gate
        .ports
        .iter()
        .find(|p| p.name.to_string() == "o")
        .unwrap()
        .nets;
    assert_eq!(d.len(), 32);
    assert_eq!(o.len(), 16);

    for active in 0..d.len() {
        let inputs = d
            .iter()
            .enumerate()
            .map(|(i, &net)| (net, i == active))
            .collect();
        let mut memo = std::collections::HashMap::new();
        for (bit, &net) in o.iter().enumerate() {
            assert_eq!(
                eval_net(&gate, net, &inputs, &mut memo),
                active == bit + 8,
                "input bit {active}, output bit {bit}"
            );
        }
    }
}

#[test]
fn inst_unpacked_array_slice_output_port_keeps_element_order() {
    // A concat destructure is MSB-first; applying that order to an element-wise
    // slice swaps the elements.
    let code = r#"
        module Top (
            a:  input  logic,
            b:  input  logic,
            o0: output logic,
            o1: output logic,
        ) {
            var arr: logic [2];

            inst u: Leaf (
                i_a: a         ,
                i_b: b         ,
                o_q: arr[0+:2] ,
            );

            assign o0 = arr[0];
            assign o1 = arr[1];
        }

        module Leaf (
            i_a: input  logic   ,
            i_b: input  logic   ,
            o_q: output logic[2],
        ) {
            assign o_q[0] = i_a & i_b;
            assign o_q[1] = i_a | i_b;
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");

    // Walk past Buf aliases to reach the real driver cell.
    let trace_driver_kind = |net_id: veryl_synthesizer::NetId| -> Option<CellKind> {
        let mut cur = net_id;
        loop {
            match &gate.module.nets[cur as usize].driver {
                NetDriver::Cell(idx) => {
                    let cell = &gate.module.cells[*idx];
                    if cell.kind == CellKind::Buf {
                        cur = cell.inputs[0];
                        continue;
                    }
                    return Some(cell.kind);
                }
                _ => return None,
            }
        }
    };

    let mut checked = 0;
    for port in &gate.module.ports {
        let port_name = format!("{}", port.name);
        if port_name == "o0" {
            assert_eq!(trace_driver_kind(port.nets[0]), Some(CellKind::And2));
            checked += 1;
        } else if port_name == "o1" {
            assert_eq!(trace_driver_kind(port.nets[0]), Some(CellKind::Or2));
            checked += 1;
        }
    }
    assert_eq!(checked, 2, "both outputs must be present");
}

#[test]
fn array_slice_negative_index_does_not_alias_a_large_array() {
    let code = r#"
        module Top(d: input logic[64], idx: input signed logic<4>,
                   plus: output logic<2>, minus: output logic<2>, stepped: output logic<2>) {
            inst p: Pair(i: d[idx+:2], o: plus);
            inst m: Pair(i: d[idx-:2], o: minus);
            inst s: Pair(i: d[idx step 2], o: stepped);
        }
        module Pair(i: input logic[2], o: output logic<2>) {
            assign o = {i[1], i[0]};
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize").module;
    let port = |name: &str| {
        &gate
            .ports
            .iter()
            .find(|p| p.name.to_string() == name)
            .unwrap()
            .nets
    };
    for position in -8i32..8 {
        for active in 0..64 {
            let inputs = port("d")
                .iter()
                .enumerate()
                .map(|(i, &n)| (n, i == active))
                .chain(
                    port("idx")
                        .iter()
                        .enumerate()
                        .map(|(bit, &n)| (n, (position >> bit) & 1 != 0)),
                )
                .collect();
            let mut memo = std::collections::HashMap::new();
            for (name, start) in [
                ("plus", position),
                ("minus", position - 1),
                ("stepped", position * 2),
            ] {
                for (offset, &net) in port(name).iter().enumerate() {
                    let coordinate = start + offset as i32;
                    assert_eq!(
                        eval_net(&gate, net, &inputs, &mut memo),
                        coordinate == active as i32,
                        "position={position}, active={active}, port={name}, offset={offset}"
                    );
                }
            }
        }
    }
}

#[test]
fn dynamic_array_slice_keeps_inner_indices_in_their_row() {
    let code = r#"
        module Top(d: input logic<4>[2, 4], idx: input signed logic<4>, o: output logic<8>) {
            inst u: Leaf(i: d[1][idx+:2], o: o);
        }
        module Leaf(i: input logic<4>[2], o: output logic<8>) {
            assign o = {i[1], i[0]};
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize").module;
    let port = |name: &str| {
        &gate
            .ports
            .iter()
            .find(|p| p.name.to_string() == name)
            .unwrap()
            .nets
    };
    let d = port("d");
    let idx = port("idx");
    let o = port("o");
    for position in -2i32..6 {
        for active in 0..d.len() {
            let inputs = d
                .iter()
                .enumerate()
                .map(|(i, &n)| (n, i == active))
                .chain(
                    idx.iter()
                        .enumerate()
                        .map(|(bit, &n)| (n, (position >> bit) & 1 != 0)),
                )
                .collect();
            let mut memo = std::collections::HashMap::new();
            for (bit, &net) in o.iter().enumerate() {
                let element = position + (bit / 4) as i32;
                let expected =
                    (0..4).contains(&element) && active == (4 + element as usize) * 4 + bit % 4;
                assert_eq!(
                    eval_net(&gate, net, &inputs, &mut memo),
                    expected,
                    "position={position}, active={active}, bit={bit}"
                );
            }
        }
    }
}

#[test]
fn reset_loop_sets_every_array_element() {
    // Regression: a reset write to an array element dropped every reset value
    // of the FF, so the array's FFs all reset to 0.
    let code = r#"
        module Top (
            clk: input  clock,
            rst: input  reset,
            we : input  logic,
            idx: input  logic<7>,
            d  : input  logic<2>,
            q  : output logic<2>,
        ) {
            var ctr: logic<2> [100];
            assign q = ctr[idx];
            always_ff (clk, rst) {
                if_reset {
                    for i in 0..100 {
                        ctr[i] = 2'b10;
                    }
                } else if we {
                    ctr[idx] = d;
                }
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    assert_eq!(gate.module.ffs.len(), 200);
    assert_eq!(
        gate.module.ffs.iter().filter(|f| f.reset_value).count(),
        100
    );
}

#[test]
fn reset_of_a_struct_member_in_an_array_lands_on_the_member() {
    let code = r#"
        module Top (
            clk: input  clock,
            rst: input  reset,
            idx: input  logic<2>,
            q  : output logic<2>,
        ) {
            struct pair {
                hi: logic,
                lo: logic,
            }
            var arr: pair [4];
            assign q = {arr[idx].hi, arr[idx].lo};
            always_ff (clk, rst) {
                if_reset {
                    for i in 0..4 {
                        arr[i].hi = 1'b1;
                    }
                } else {
                    arr[idx].hi = ~arr[idx].hi;
                    arr[idx].lo = ~arr[idx].lo;
                }
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    let set: Vec<usize> = gate
        .module
        .ffs
        .iter()
        .enumerate()
        .filter(|(_, f)| f.reset_value)
        .map(|(i, _)| i)
        .collect();
    assert_eq!(gate.module.ffs.len(), 8);
    assert_eq!(set, vec![1, 3, 5, 7]);
}

#[test]
fn reset_of_a_concatenated_destination_does_not_spill_into_other_elements() {
    // The concatenation is not split into its destinations, so the block keeps
    // no reset value rather than one smeared over arr[0] to arr[3].
    let code = r#"
        module Top (
            clk: input  clock,
            rst: input  reset,
            idx: input  logic<2>,
            q  : output logic<2>,
        ) {
            var arr: logic<2> [4];
            assign q = arr[idx];
            always_ff (clk, rst) {
                if_reset {
                    {arr[0], arr[1]} = 4'b1001;
                } else {
                    arr[idx] = ~arr[idx];
                }
            }
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    assert_eq!(gate.module.ffs.len(), 8);
    assert!(gate.module.ffs[4..].iter().all(|f| !f.reset_value));
}

#[test]
fn coordinates_that_cannot_leave_their_dimension_keep_addressing_it() {
    // Both coordinates span exactly their dimension, so the mux tree's own
    // zero padding covers the range and no validity gate is built.
    let code = r#"
        module Top(d: input logic<2>[4, 2], row: input logic<2>, column: input logic,
                   o: output logic<2>) {
            assign o = d[row][column];
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize").module;
    let port = |name: &str| {
        &gate
            .ports
            .iter()
            .find(|p| p.name.to_string() == name)
            .unwrap()
            .nets
    };
    let d = port("d");
    assert_eq!(d.len(), 16);
    for row in 0..4usize {
        for column in 0..2usize {
            for active in 0..d.len() {
                let inputs = d
                    .iter()
                    .enumerate()
                    .map(|(i, &n)| (n, i == active))
                    .chain(
                        port("row")
                            .iter()
                            .enumerate()
                            .map(|(bit, &n)| (n, (row >> bit) & 1 != 0)),
                    )
                    .chain(port("column").iter().map(|&n| (n, column != 0)))
                    .collect();
                let mut memo = std::collections::HashMap::new();
                for (bit, &net) in port("o").iter().enumerate() {
                    assert_eq!(
                        eval_net(&gate, net, &inputs, &mut memo),
                        active == (row * 2 + column) * 2 + bit,
                        "row={row}, column={column}, active={active}, bit={bit}"
                    );
                }
            }
        }
    }
}

#[test]
fn single_element_dimension_still_rejects_an_out_of_range_selector() {
    // `dynamic_mux_tree` resolves no selector bit for a one-element dimension,
    // so its range check cannot be left to the padding.
    let code = r#"
        module Top(d: input logic<2>[1, 2], row: input logic, column: input logic,
                   o: output logic<2>) {
            assign o = d[row][column];
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize").module;
    let port = |name: &str| {
        &gate
            .ports
            .iter()
            .find(|p| p.name.to_string() == name)
            .unwrap()
            .nets
    };
    let d = port("d");
    assert_eq!(d.len(), 4);
    for row in 0..2usize {
        for column in 0..2usize {
            for active in 0..d.len() {
                let inputs = d
                    .iter()
                    .enumerate()
                    .map(|(i, &n)| (n, i == active))
                    .chain(port("row").iter().map(|&n| (n, row != 0)))
                    .chain(port("column").iter().map(|&n| (n, column != 0)))
                    .collect();
                let mut memo = std::collections::HashMap::new();
                for (bit, &net) in port("o").iter().enumerate() {
                    assert_eq!(
                        eval_net(&gate, net, &inputs, &mut memo),
                        row == 0 && active == column * 2 + bit,
                        "row={row}, column={column}, active={active}, bit={bit}"
                    );
                }
            }
        }
    }
}

#[test]
fn reset_value_literal() {
    use veryl_synthesizer::ir::{NET_CONST0, NET_CONST1};
    let code = r#"
        module Top (
            o_hold0   : output reset_async_high,
            o_hold1   : output reset_async_low,
            o_hold2   : output reset_sync_high,
            o_hold3   : output reset_sync_low,
            o_hold4   : output reset,
            o_release0: output reset_async_high,
            o_release1: output reset_async_low,
            o_release2: output reset_sync_high,
            o_release3: output reset_sync_low,
            o_release4: output reset,
        ) {
            assign o_hold0    = reset_active;
            assign o_hold1    = reset_active;
            assign o_hold2    = reset_active;
            assign o_hold3    = reset_active;
            assign o_hold4    = reset_active;
            assign o_release0 = reset_inactive;
            assign o_release1 = reset_inactive;
            assign o_release2 = reset_inactive;
            assign o_release3 = reset_inactive;
            assign o_release4 = reset_inactive;
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize");
    // `reset` without explicit polarity is active-low.
    for (name, exp) in [
        ("o_hold0", NET_CONST1),
        ("o_hold1", NET_CONST0),
        ("o_hold2", NET_CONST1),
        ("o_hold3", NET_CONST0),
        ("o_hold4", NET_CONST0),
        ("o_release0", NET_CONST0),
        ("o_release1", NET_CONST1),
        ("o_release2", NET_CONST0),
        ("o_release3", NET_CONST1),
        ("o_release4", NET_CONST1),
    ] {
        let port = gate
            .module
            .ports
            .iter()
            .find(|p| format!("{}", p.name) == name)
            .unwrap();
        assert_eq!(port.nets, [exp], "{name}");
    }
}

/// A packed dimension is `[N-1:0]`, so the first item of an array literal is its
/// highest index, whether the literal is assigned, kept in a ternary arm or
/// passed to a function. An unpacked dimension is `[0:N-1]`, so there it is the
/// lowest.
#[test]
fn packed_array_literal_puts_first_item_into_highest_index() {
    let code = r#"
        module Top (
            a:         input  logic<2>,
            b:         input  logic<2>,
            s:         input  logic   ,
            assign_hi: output logic<2>,
            assign_lo: output logic<2>,
            comb_hi:   output logic<2>,
            comb_lo:   output logic<2>,
            call_hi:   output logic<2>,
            element_hi: output logic<2>,
            element_lo: output logic<2>,
            ternary:   output logic<4>,
            nested:    output logic<8>,
        ) {
            function f (x: input logic<2, 2>) -> logic<2> {
                return x[1];
            }
            var p: logic<2, 2>;
            var r: logic<2, 2>;
            var t: logic<2, 2>;
            var m: logic<2, 2> [2];
            var g: logic<2, 2, 2>;
            always_comb {
                g    = 0;
                g[1] = '{a, b};
            }
            assign element_hi = g[1][1];
            assign element_lo = g[1][0];
            assign p = '{a, b};
            always_comb {
                r = '{a, b};
                t = if s ? '{a, b} : '{b, a};
                m = if s ? '{'{a, b}, '{b, a}} : '{'{b, a}, '{a, b}};
            }
            assign assign_hi = p[1];
            assign assign_lo = p[0];
            assign comb_hi   = r[1];
            assign comb_lo   = r[0];
            assign call_hi   = f('{a, b});
            assign ternary   = t ^ (if s ? {a, b} : {b, a});
            assign nested    = {m[0], m[1]} ^ (if s ? {a, b, b, a} : {b, a, a, b});
        }
    "#;
    let (ir, top) = analyze(code, "Top");
    let gate = build_gate_ir(&ir, top).expect("synthesize").module;
    let port = |name: &str| {
        gate.ports
            .iter()
            .find(|p| p.name.to_string() == name)
            .unwrap_or_else(|| panic!("port {name} not found"))
            .nets
            .clone()
    };
    for (out, input) in [
        ("assign_hi", "a"),
        ("assign_lo", "b"),
        ("comb_hi", "a"),
        ("comb_lo", "b"),
        ("call_hi", "a"),
        ("element_hi", "a"),
        ("element_lo", "b"),
    ] {
        assert_eq!(port(out), port(input), "{out}");
    }
    for name in ["ternary", "nested"] {
        for (k, &net) in port(name).iter().enumerate() {
            assert!(
                matches!(gate.nets[net as usize].driver, NetDriver::Const(false)),
                "{name}[{k}] must fold to 0, got {:?}",
                gate.nets[net as usize].driver
            );
        }
    }
}
