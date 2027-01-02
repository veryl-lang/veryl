use crate::Emitter;
use std::path::PathBuf;
use veryl_analyzer::{Analyzer, Context, attribute_table, symbol_table};
use veryl_metadata::{ClockType, Metadata, ProjectProperty, ResetType};
use veryl_parser::Parser;

#[test]
fn array_literal_mixed_items_emit_valid_systemverilog() {
    let code = r#"
module Top (
    x : input  logic<8>,
    o0: output logic<8>,
    o1: output logic<8>,
    o2: output logic<8>,
    o3: output logic<8>,
) {
    const COUNT: u32 = 2;
    var a: logic<8> [4];
    var b: logic<8> [4];
    var c: logic<8> [4];
    always_comb {
        a = '{8'h11, 8'h22, default: 8'hFF};
        b = '{x repeat COUNT, default: 8'h00};
        c = '{x repeat 2, 8'h01, 8'h02};
    }
    assign o0 = a[0];
    assign o1 = a[2];
    assign o2 = b[1];
    assign o3 = c[3];
}
"#;

    let metadata = Metadata::create_default("prj").unwrap();
    let ret = emit(&metadata, code);

    assert!(ret.contains("a = '{0: 8'h11, 1: 8'h22, default: 8'hFF};"));
    assert!(ret.contains("b = '{0: x, 1: x, default: 8'h00};"));
    assert!(ret.contains("c = '{x, x, 8'h01, 8'h02};"));
}

#[test]
fn array_literal_repeat_uses_generic_argument() {
    let code = r#"
module Child::<N: u32> (
    x: input  logic<8>,
    o: output logic<8>,
) {
    var b: logic<8> [4];
    always_comb {
        b = '{x repeat N, default: 8'h00};
    }
    assign o = b[2];
}

module Top (
    x: input  logic<8>,
    o: output logic<8>,
) {
    inst u: Child::<3> (
        x,
        o,
    );
}
"#;

    let metadata = Metadata::create_default("prj").unwrap();
    let ret = emit(&metadata, code);

    assert!(ret.contains("b = '{0: x, 1: x, 2: x, default: 8'h00};"));
    assert!(!ret.contains("3{x}"));
}

#[track_caller]
fn emit(metadata: &Metadata, code: &str) -> String {
    emit_project(metadata, "prj", code)
}

#[track_caller]
fn emit_project(metadata: &Metadata, project: &str, code: &str) -> String {
    emit_projects(metadata, &[(project, code)])
}

/// Analyzes every input, then emits the last one; the preceding inputs stand in
/// for the dependencies it is built against. One `Analyzer` serves them all, as
/// in a real build.
#[track_caller]
fn emit_projects(metadata: &Metadata, inputs: &[(&str, &str)]) -> String {
    symbol_table::clear();
    attribute_table::clear();

    let analyzer = Analyzer::new(metadata);
    let parsers: Vec<_> = inputs
        .iter()
        .enumerate()
        .map(|(i, (project, input))| {
            let path = format!("test_{i}.veryl");
            let parser = Parser::parse(input, &path).unwrap();
            analyzer.analyze_pass1(project, &parser.veryl);
            parser
        })
        .collect();

    Analyzer::analyze_post_pass1();

    let mut context = Context::default();
    for parser in &parsers {
        analyzer.analyze_pass2(&parser.veryl, &mut context, None);
    }

    let (project, code) = inputs.last().copied().unwrap();
    let parser = parsers.last().unwrap();
    let mut emitter = Emitter::new(
        metadata,
        project,
        &PathBuf::from("test.veryl"),
        &PathBuf::from("test.sv"),
        &PathBuf::from("test.sv.map"),
    );
    emitter.emit(&parser.veryl, code);
    emitter.as_str().to_string()
}

#[test]
fn prefix_suffix_clock_posedge_reset_high() {
    let code = r#"module ModuleA (
    clk: input clock,
    rst: input reset,
) {
    inst u: ModuleB (
        clk,
        rst,
    );

    let _a: logic = clk;
    let _b: logic = rst;

    var _c: logic;
    always_ff {
        if_reset {
            _c = 0;
        } else {
            _c = 1;
        }
    }
}

module ModuleB (
    clk: input clock,
    rst: input reset,
) {}
"#;

    let expect = r#"module prj_ModuleA (
    input var logic clk_pos_clk_clk_pos  ,
    input var logic rst_high_rst_rst_high
);
    prj_ModuleB u (
        .clk_pos_clk_clk_pos   (clk_pos_clk_clk_pos  ),
        .rst_high_rst_rst_high (rst_high_rst_rst_high)
    );

    logic _a; always_comb _a = clk_pos_clk_clk_pos;
    logic _b; always_comb _b = rst_high_rst_rst_high;

    logic _c;
    always_ff @ (posedge clk_pos_clk_clk_pos, posedge rst_high_rst_rst_high) begin
        if (rst_high_rst_rst_high) begin
            _c <= 0;
        end else begin
            _c <= 1;
        end
    end
endmodule

module prj_ModuleB (
    input var logic clk_pos_clk_clk_pos  ,
    input var logic rst_high_rst_rst_high
);
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let mut metadata = Metadata::create_default("prj").unwrap();

    metadata.build.clock_type = ClockType::PosEdge;
    metadata.build.reset_type = ResetType::AsyncHigh;
    metadata.build.clock_posedge_prefix = Some("clk_pos_".to_string());
    metadata.build.clock_posedge_suffix = Some("_clk_pos".to_string());
    metadata.build.reset_high_prefix = Some("rst_high_".to_string());
    metadata.build.reset_high_suffix = Some("_rst_high".to_string());

    let ret = emit(&metadata, code);

    assert_eq!(ret, expect);
}

#[test]
fn prefix_suffix_clock_negedge_reset_low() {
    let code = r#"module ModuleA (
    clk: input clock,
    rst: input reset,
) {
    inst u: ModuleB (
        clk,
        rst,
    );

    let _a: logic = clk;
    let _b: logic = rst;

    var _c: logic;
    always_ff {
        if_reset {
            _c = 0;
        } else {
            _c = 1;
        }
    }
}

module ModuleB (
    clk: input clock,
    rst: input reset,
) {}
"#;

    let expect = r#"module prj_ModuleA (
    input var logic clk_neg_clk_clk_neg,
    input var logic rst_low_rst_rst_low
);
    prj_ModuleB u (
        .clk_neg_clk_clk_neg (clk_neg_clk_clk_neg),
        .rst_low_rst_rst_low (rst_low_rst_rst_low)
    );

    logic _a; always_comb _a = clk_neg_clk_clk_neg;
    logic _b; always_comb _b = rst_low_rst_rst_low;

    logic _c;
    always_ff @ (negedge clk_neg_clk_clk_neg) begin
        if (!rst_low_rst_rst_low) begin
            _c <= 0;
        end else begin
            _c <= 1;
        end
    end
endmodule

module prj_ModuleB (
    input var logic clk_neg_clk_clk_neg,
    input var logic rst_low_rst_rst_low
);
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let mut metadata = Metadata::create_default("prj").unwrap();

    metadata.build.clock_type = ClockType::NegEdge;
    metadata.build.reset_type = ResetType::SyncLow;
    metadata.build.clock_negedge_prefix = Some("clk_neg_".to_string());
    metadata.build.clock_negedge_suffix = Some("_clk_neg".to_string());
    metadata.build.reset_low_prefix = Some("rst_low_".to_string());
    metadata.build.reset_low_suffix = Some("_rst_low".to_string());

    let ret = emit(&metadata, code);

    assert_eq!(ret, expect);
}

#[test]
fn clock_reset_port_name() {
    let code = r#"module ModuleA (
    i_clk: input clock,
    i_rst: input reset,
) {}
module ModuleB (
    i_clock: input clock,
    i_reset: input reset,
) {
    inst u: ModuleA (
        i_clk: i_clock,
        i_rst: i_reset,
    );
}
"#;

    let expect = r#"module prj_ModuleA (
    input var logic i_clk_p,
    input var logic i_rst_x
);
endmodule
module prj_ModuleB (
    input var logic i_clock_p,
    input var logic i_reset_x
);
    prj_ModuleA u (
        .i_clk_p (i_clock_p),
        .i_rst_x (i_reset_x)
    );
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let mut metadata = Metadata::create_default("prj").unwrap();
    metadata.build.clock_posedge_suffix = Some("_p".to_string());
    metadata.build.reset_low_suffix = Some("_x".to_string());

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn hierarchical_referenced_clock_reset_signals() {
    let code = r#"interface FooIF {
    var clk: clock;
    var rst: reset;
}
module ModuleA (
    i_clk: input clock,
    i_rst: input reset,
) {
    inst foo_if: FooIF;
    always_comb {
        foo_if.clk = i_clk;
        foo_if.rst = i_rst;
    }
}
"#;

    let expect = r#"interface prj_FooIF;
    logic clk_p;
    logic rst_x;
endinterface
module prj_ModuleA (
    input var logic i_clk_p,
    input var logic i_rst_x
);
    prj_FooIF foo_if ();
    always_comb begin
        foo_if.clk_p = i_clk_p;
        foo_if.rst_x = i_rst_x;
    end
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let mut metadata = Metadata::create_default("prj").unwrap();
    metadata.build.clock_posedge_suffix = Some("_p".to_string());
    metadata.build.reset_low_suffix = Some("_x".to_string());

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn struct_clock_reset_prefix_suffix() {
    let code = r#"package PackageA {
    struct Clocks {
        clk_a: clock,
        clk_b: clock,
    }
    struct Resets {
        rst_a: reset,
        rst_b: reset,
    }
    type ResetsAlias = Resets;
    struct NestedResets {
        rsts: Resets,
    }
}
module ModuleA (
    i_clks: input  PackageA::Clocks     ,
    i_rsts: input  PackageA::ResetsAlias,
    o_rsts: output PackageA::NestedResets,
) {
    var clks: PackageA::Clocks;
    var rsts: PackageA::Resets;
    assign clks = i_clks;
    assign rsts = i_rsts;
    assign o_rsts.rsts = rsts;

    var _a: logic;
    always_ff (clks.clk_a, rsts.rst_a) {
        if_reset {
            _a = 0;
        } else {
            _a = 1;
        }
    }

    var _b: logic;
    always_ff (i_clks.clk_b, o_rsts.rsts.rst_b) {
        if_reset {
            _b = 0;
        } else {
            _b = 1;
        }
    }

    inst u: ModuleB (
        i_clks,
        i_rsts: rsts,
    );
}
module ModuleB (
    i_clks: input PackageA::Clocks,
    i_rsts: input PackageA::Resets,
) {}
"#;

    let expect = r#"package prj_PackageA;
    typedef struct packed {
        logic clk_a;
        logic clk_b;
    } Clocks;
    typedef struct packed {
        logic rst_a;
        logic rst_b;
    } Resets;
    typedef Resets ResetsAlias;
    typedef struct packed {
        Resets rsts;
    } NestedResets;
endpackage
module prj_ModuleA (
    input  var prj_PackageA::Clocks       i_clks_p,
    input  var prj_PackageA::ResetsAlias  i_rsts_x,
    output var prj_PackageA::NestedResets o_rsts_x
);
    prj_PackageA::Clocks clks_p       ;
    prj_PackageA::Resets rsts_x       ;
    always_comb clks_p        = i_clks_p;
    always_comb rsts_x        = i_rsts_x;
    always_comb o_rsts_x.rsts = rsts_x;

    logic _a;
    always_ff @ (posedge clks_p.clk_a, negedge rsts_x.rst_a) begin
        if (!rsts_x.rst_a) begin
            _a <= 0;
        end else begin
            _a <= 1;
        end
    end

    logic _b;
    always_ff @ (posedge i_clks_p.clk_b, negedge o_rsts_x.rsts.rst_b) begin
        if (!o_rsts_x.rsts.rst_b) begin
            _b <= 0;
        end else begin
            _b <= 1;
        end
    end

    prj_ModuleB u (
        .i_clks_p (i_clks_p),
        .i_rsts_x (rsts_x  )
    );
endmodule
module prj_ModuleB (
    input var prj_PackageA::Clocks i_clks_p,
    input var prj_PackageA::Resets i_rsts_x
);
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let mut metadata = Metadata::create_default("prj").unwrap();
    metadata.build.clock_posedge_suffix = Some("_p".to_string());
    metadata.build.reset_low_suffix = Some("_x".to_string());

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn reset_array_element_prefix_suffix() {
    let code = r#"module ModuleA (
    i_clk: input clock   ,
    i_rst: input reset[2],
) {
    var _a: logic;
    always_ff (i_clk, i_rst[1]) {
        if_reset {
            _a = 0;
        } else {
            _a = 1;
        }
    }
}
"#;

    let expect = r#"module prj_ModuleA (
    input var logic i_clk_p    ,
    input var logic i_rst_x [2]
);
    logic _a;
    always_ff @ (posedge i_clk_p, negedge i_rst_x[1]) begin
        if (!i_rst_x[1]) begin
            _a <= 0;
        end else begin
            _a <= 1;
        end
    end
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let mut metadata = Metadata::create_default("prj").unwrap();
    metadata.build.clock_posedge_suffix = Some("_p".to_string());
    metadata.build.reset_low_suffix = Some("_x".to_string());

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn omit_prject_prefix() {
    let code = r#"module ModuleA {
    inst u: InterfaceB::<10>;
}

package PackageA {
}

interface InterfaceA {
}

interface InterfaceB::<N: u32> {
}
"#;

    let expect = r#"module ModuleA;
    __InterfaceB__10 u ();
endmodule

package PackageA;
endpackage

interface InterfaceA;
endinterface

interface __InterfaceB__10;
endinterface
//# sourceMappingURL=test.sv.map
"#;

    let mut metadata = Metadata::create_default("prj").unwrap();

    metadata.build.omit_project_prefix = true;

    let ret = emit(&metadata, code);

    assert_eq!(ret, expect);
}

#[test]
fn expand_case_statement() {
    let code = r#"module ModuleA {
    const y: bit = 1;

    var a: logic;
    let x: logic = 1;

    always_comb {
        case x {
            0: a = 1;
            1: a = 1;
            2: {
                a = 1;
                a = 1;
                a = 1;
            }
            3, 4   : a = 1;
            5..=7  : a = 1;
            y - 1  : a = 1;
            default: a = 1;
        }
    }
}
"#;

    let expect = r#"module ModuleA;
    localparam bit y = 1;

    logic a;
    logic x; always_comb x = 1;

    always_comb begin
        case (1'b1)
            (x) ==? (0): a = 1;
            (x) ==? (1): a = 1;
            (x) ==? (2): begin
                a = 1;
                a = 1;
                a = 1;
            end
            (x) ==? (3), (x) ==? (4    ): a = 1;
            ((x) >= (5)) && ((x) <= (7)): a = 1;
            (x) ==? (y - 1             ): a = 1;
            default                     : a = 1;
        endcase
    end
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let mut metadata = Metadata::create_default("prj").unwrap();

    metadata.build.omit_project_prefix = true;
    metadata.build.expand_inside_operation = true;

    let ret = emit(&metadata, code);

    assert_eq!(ret, expect);
}

#[test]
fn expand_inside_operator() {
    let code = r#"module ModuleA {
    var a: logic;
    var b: logic;

    assign a = inside 1 + 2 / 3 {0, 0..10, 1..=10};
    assign b = outside 1 * 2 - 1 {0, 0..10, 1..=10};
    }
"#;

    let expect = r#"module ModuleA;
    logic a;
    logic b;

    always_comb a = ((1 + 2 / 3) ==? (0) || ((1 + 2 / 3) >= (0)) && ((1 + 2 / 3) < (10)) || ((1 + 2 / 3) >= (1)) && ((1
        + 2 / 3) <= (10)));
    always_comb b = !((1 * 2 - 1) ==? (0) || ((1 * 2 - 1) >= (0)) && ((1 * 2 - 1) < (10)) || ((1 * 2 - 1) >= (1)) && ((1
        * 2 - 1) <= (10)));
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let mut metadata = Metadata::create_default("prj").unwrap();

    metadata.build.omit_project_prefix = true;
    metadata.build.expand_inside_operation = true;

    let ret = emit(&metadata, code);

    assert_eq!(ret, expect);
}

#[test]
fn expand_case_expression() {
    let code = r#"module ModuleA {
    let a: logic = 1;
    var b: logic;

    assign b = case a {
        1      : 0,
        2      : 1,
        3, 4   : 2,
        5..=7  : 3,
        default: 4,
    };
}
"#;

    let expect = r#"module ModuleA;
    logic a; always_comb a = 1;
    logic b;

    always_comb b = (((a) ==? (1)) ? (
        0
    ) : ((a) ==? (2)) ? (
        1
    ) : ((a) ==? (3)) ? (
        2
    ) : ((a) ==? (4)) ? (
        2
    ) : (((a) >= (5)) && ((a) <= (7))) ? (
        3
    ) : (
        4
    ));
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let mut metadata = Metadata::create_default("prj").unwrap();

    metadata.build.omit_project_prefix = true;
    metadata.build.expand_inside_operation = true;

    let ret = emit(&metadata, code);

    assert_eq!(ret, expect);
}

#[test]
fn async_reset_cast() {
    let code = r#"module ModuleA {
    var a: reset;
    var b: reset_async_high;
    var c: reset_async_low;

    let d: reset_async_high = a as reset_async_high;
    let e: reset_async_low  = a as reset_async_low ;
    let f: reset            = b as reset           ;
    let g: reset            = c as reset           ;
}
"#;

    let expect = r#"module prj_ModuleA;
    logic a;
    logic b;
    logic c;

    logic d; always_comb d = a;
    logic e; always_comb e = ~a;
    logic f; always_comb f = b;
    logic g; always_comb g = ~c;
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let mut metadata = Metadata::create_default("prj").unwrap();

    metadata.build.reset_type = ResetType::AsyncHigh;

    let ret = emit(&metadata, code);

    assert_eq!(ret, expect);
}

#[test]
fn reset_port_cast() {
    let code = r#"module ModuleA (
    rst: input reset,
) {
    let r_h: reset_async_high = rst as reset_async_high;
    let r_l: reset_async_low  = rst as reset_async_low ;
}

interface InterfaceA {
    var rst: reset;
    modport mp {
        rst: input,
    }
}

module ModuleB (
    port: modport InterfaceA::mp,
) {
    let r_h: reset_async_high = port.rst as reset_async_high;
    let r_l: reset_async_low  = port.rst as reset_async_low ;
}
"#;

    let expect = r#"module prj_ModuleA (
    input var logic rst
);
    logic r_h; always_comb r_h = ~rst;
    logic r_l; always_comb r_l = rst;
endmodule

interface prj_InterfaceA;
    logic rst;
    modport mp (
        input rst
    );
endinterface

module prj_ModuleB (
    prj_InterfaceA.mp port
);
    logic r_h; always_comb r_h = ~port.rst;
    logic r_l; always_comb r_l = port.rst;
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let mut metadata = Metadata::create_default("prj").unwrap();

    metadata.build.reset_type = ResetType::AsyncLow;

    let ret = emit(&metadata, code);

    assert_eq!(ret, expect);
}

#[test]
fn sync_reset_cast() {
    let code = r#"module ModuleA {
    var a: reset;
    var b: reset_sync_high;
    var c: reset_sync_low;

    let d: reset_sync_high = a as reset_sync_high;
    let e: reset_sync_low  = a as reset_sync_low ;
    let f: reset           = b as reset          ;
    let g: reset           = c as reset          ;
}
"#;

    let expect = r#"module prj_ModuleA;
    logic a;
    logic b;
    logic c;

    logic d; always_comb d = ~a;
    logic e; always_comb e = a;
    logic f; always_comb f = ~b;
    logic g; always_comb g = c;
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let mut metadata = Metadata::create_default("prj").unwrap();

    metadata.build.reset_type = ResetType::SyncLow;

    let ret = emit(&metadata, code);

    assert_eq!(ret, expect);
}

#[test]
fn emit_cond_type() {
    let code = r#"module ModuleA (
    i_clk: input clock,
    i_rst: input reset,
) {
    let x: logic = 1;
    var a: logic;
    var b: logic;
    var c: logic;
    var d: logic;
    var e: logic;
    var f: logic;
    var g: logic;
    var h: logic;
    var i: logic;

    always_comb {
        #[cond_type(unique)]
        case x {
            0: a = 1;
            1: a = 1;
        }
        #[cond_type(unique0)]
        case x {
            0: b = 1;
            1: b = 1;
        }
        #[cond_type(priority)]
        case x {
            0: c = 1;
            1: c = 1;
        }
    }

    always_comb {
        #[cond_type(unique)]
        if x == 0 {
            d = 1;
        } else if x == 1 {
            d = 1;
        }
        #[cond_type(unique0)]
        if x == 0 {
            e = 1;
        } else if x == 1 {
            e = 1;
        }
        #[cond_type(priority)]
        if x == 0 {
            f = 1;
        } else if x == 1 {
            f = 1;
        }
    }

    always_ff {
        #[cond_type(unique)]
        if_reset {
            g = 1;
        } else if x == 1 {
            g = 1;
        }
    }
    always_ff {
        #[cond_type(unique0)]
        if_reset {
            h = 1;
        } else if x == 1 {
            h = 1;
        }
    }
    always_ff {
        #[cond_type(priority)]
        if_reset {
            i = 1;
        } else if x == 1 {
            i = 1;
        }
    }
}
"#;

    let expect = r#"module prj_ModuleA (
    input var logic i_clk,
    input var logic i_rst
);
    logic x; always_comb x = 1;
    logic a;
    logic b;
    logic c;
    logic d;
    logic e;
    logic f;
    logic g;
    logic h;
    logic i;

    always_comb begin

        unique case (x)
            0: a = 1;
            1: a = 1;
        endcase

        unique0 case (x)
            0: b = 1;
            1: b = 1;
        endcase

        priority case (x)
            0: c = 1;
            1: c = 1;
        endcase
    end

    always_comb begin

        unique if (x == 0) begin
            d = 1;
        end else if (x == 1) begin
            d = 1;
        end

        unique0 if (x == 0) begin
            e = 1;
        end else if (x == 1) begin
            e = 1;
        end

        priority if (x == 0) begin
            f = 1;
        end else if (x == 1) begin
            f = 1;
        end
    end

    always_ff @ (posedge i_clk, negedge i_rst) begin

        unique if (!i_rst) begin
            g <= 1;
        end else if (x == 1) begin
            g <= 1;
        end
    end
    always_ff @ (posedge i_clk, negedge i_rst) begin

        unique0 if (!i_rst) begin
            h <= 1;
        end else if (x == 1) begin
            h <= 1;
        end
    end
    always_ff @ (posedge i_clk, negedge i_rst) begin

        priority if (!i_rst) begin
            i <= 1;
        end else if (x == 1) begin
            i <= 1;
        end
    end
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let mut metadata = Metadata::create_default("prj").unwrap();

    metadata.build.emit_cond_type = true;

    let ret = emit(&metadata, code);

    assert_eq!(ret, expect);
}

#[test]
fn declaration_before_if_reset() {
    let code = r#"module ModuleA (
    i_clk: input clock,
    i_rst: input reset,
    i_dat: input logic,
) {
    var a: logic;
    var b: logic;
    var c: logic;

    always_ff {
        var x: logic;
        if_reset {
            a = 0;
        } else {
            x = i_dat;
            a = x;
        }
    }

    always_ff (i_clk, i_rst) {
        var y: logic;
        if_reset {
            b = 0;
        } else {
            y = i_dat;
            b = y;
        }
    }

    always_ff {
        const C: u32 = 1;
        block {
            var _z: logic;
        }
        if_reset {
            c = 0;
        } else {
            c = C;
        }
    }
}
"#;

    let expect = r#"module prj_ModuleA (
    input var logic i_clk,
    input var logic i_rst,
    input var logic i_dat
);
    logic a;
    logic b;
    logic c;

    always_ff @ (posedge i_clk, negedge i_rst) begin
        logic x;
        if (!i_rst) begin
            a <= 0;
        end else begin
            x =  i_dat;
            a <= x;
        end
    end

    always_ff @ (posedge i_clk, negedge i_rst) begin
        logic y;
        if (!i_rst) begin
            b <= 0;
        end else begin
            y =  i_dat;
            b <= y;
        end
    end

    always_ff @ (posedge i_clk, negedge i_rst) begin
        localparam int unsigned C = 1;
        logic _z;

        if (!i_rst) begin
            c <= 0;
        end else begin
            c <= C;
        end
    end
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    assert_eq!(ret, expect);
}

#[test]
fn emit_nested_generic_instances() {
    let code = r#"proto package ProtoPkgA {
    const WIDTH: u32;
    enum Foo: logic<WIDTH> {
        FOO,
    }
}
package PkgA::<W: u32> for ProtoPkgA {
    const WIDTH: u32 = W;
    enum Foo: logic<WIDTH> {
        FOO,
    }
}
package PkgB::<PKG: ProtoPkgA> {
    import PKG::*;
    function Func::<B: u32> -> u32 {
        return Foo::FOO + B;
    }
    struct Struct::<W: u32> {
        foo: Foo     ,
        bar: logic<W>,
    }
}
module Module {
    let _a: i32 = PkgB::<PkgA::<1>>::Func::<1>();
    let _b: i32 = PkgB::<PkgA::<1>>::Func::<2>();
    let _c: i32 = PkgB::<PkgA::<2>>::Func::<1>();
    var _d: PkgB::<PkgA::<1>>::Struct::<2>;
    var _e: PkgB::<PkgA::<2>>::Struct::<1>;
    var _f: PkgB::<PkgA::<2>>::Struct::<2>;
}
"#;

    let expect = r#"

package prj___PkgA__1;
    localparam int unsigned WIDTH = 1;
    typedef enum logic [WIDTH-1:0] {
        Foo_FOO
    } Foo;
endpackage
package prj___PkgA__2;
    localparam int unsigned WIDTH = 2;
    typedef enum logic [WIDTH-1:0] {
        Foo_FOO
    } Foo;
endpackage
package prj___PkgB____PkgA__1;
    import prj___PkgA__1::*;

    function automatic int unsigned __Func__1;
        return prj___PkgA__1::Foo_FOO + 1;
    endfunction
    function automatic int unsigned __Func__2;
        return prj___PkgA__1::Foo_FOO + 2;
    endfunction
    typedef struct packed {
        prj___PkgA__1::Foo         foo;
        logic              [2-1:0] bar;
    } __Struct__2;
endpackage
package prj___PkgB____PkgA__2;
    import prj___PkgA__2::*;

    function automatic int unsigned __Func__1;
        return prj___PkgA__2::Foo_FOO + 1;
    endfunction
    typedef struct packed {
        prj___PkgA__2::Foo         foo;
        logic              [1-1:0] bar;
    } __Struct__1;
    typedef struct packed {
        prj___PkgA__2::Foo         foo;
        logic              [2-1:0] bar;
    } __Struct__2;
endpackage
module prj_Module;
    int                                _a; always_comb _a = prj___PkgB____PkgA__1::__Func__1();
    int                                _b; always_comb _b = prj___PkgB____PkgA__1::__Func__2();
    int                                _c; always_comb _c = prj___PkgB____PkgA__2::__Func__1();
    prj___PkgB____PkgA__1::__Struct__2 _d;
    prj___PkgB____PkgA__2::__Struct__1 _e;
    prj___PkgB____PkgA__2::__Struct__2 _f;
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}\nexp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn emit_connect_operation() {
    let code = r#"interface InterfaceA {
    var a: logic;
    var b: logic;
    var c: logic;
    var d: logic;
    var e: tri logic;
    var f: tri logic;
    modport mp_0 {
        a: input ,
        b: output,
        c: input ,
        d: output,
        e: inout ,
        f: inout ,
    }
    modport mp_1 {
        a: output,
        b: input ,
        c: output,
        d: input ,
        e: inout ,
        f: inout ,
    }
}
module ModuleA (
    if_0: modport InterfaceA::mp_0,
) {
    inst if_1: InterfaceA;

    connect if_1.mp_1 <> if_0;
    connect if_1.mp_0 <> '0;
}
"#;

    let expect = r#"interface prj_InterfaceA;
    logic     a;
    logic     b;
    logic     c;
    logic     d;
    tri logic e;
    tri logic f;
    modport mp_0 (
        input  a,
        output b,
        input  c,
        output d,
        inout  e,
        inout  f
    );
    modport mp_1 (
        output a,
        input  b,
        output c,
        input  d,
        inout  e,
        inout  f
    );
endinterface
module prj_ModuleA (
    prj_InterfaceA.mp_0 if_0
);
    prj_InterfaceA if_1 ();

    always_comb begin
        if_1.a = if_0.a;
        if_0.b = if_1.b;
        if_1.c = if_0.c;
        if_0.d = if_1.d;
    end
    tran (if_1.e, if_0.e);
    tran (if_1.f, if_0.f);
    always_comb begin
        if_1.b = '0;
        if_1.d = '0;
    end
    assign if_1.e = '0;
    assign if_1.f = '0;
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    assert_eq!(ret, expect);

    let code = r#"interface InterfaceB {
    var a: logic;
    var b: logic;
    var c: logic;
    var d: logic;
    modport mp_0 {
        a: input ,
        b: output,
        c: input ,
        d: output,
    }
    modport mp_1 {
        a: output,
        b: input ,
        c: output,
        d: input ,
    }
}
module ModuleB (
    if_0: modport InterfaceB::mp_0,
) {
    inst if_1: InterfaceB;

    always_comb {
        if_1.mp_1 <> if_0;
    }
    always_comb {
        if_1.mp_0 <> '0;
    }
}
"#;

    let expect = r#"interface prj_InterfaceB;
    logic a;
    logic b;
    logic c;
    logic d;
    modport mp_0 (
        input  a,
        output b,
        input  c,
        output d
    );
    modport mp_1 (
        output a,
        input  b,
        output c,
        input  d
    );
endinterface
module prj_ModuleB (
    prj_InterfaceB.mp_0 if_0
);
    prj_InterfaceB if_1 ();

    always_comb begin
        begin
            if_1.a = if_0.a;
            if_0.b = if_1.b;
            if_1.c = if_0.c;
            if_0.d = if_1.d;
        end
    end
    always_comb begin
        begin
            if_1.b = '0;
            if_1.d = '0;
        end
    end
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    assert_eq!(ret, expect);

    let code = r#"proto package ProtPkg {
    const COMMAND_WIDTH: u32;
    enum Command: logic<COMMAND_WIDTH> {
        WRITE,
        READ,
    }
}
package Pkg::<W: u32> {
    const COMMAND_WIDTH: u32 = W;

    enum Command: logic<COMMAND_WIDTH> {
        WRITE,
        READ,
    }
}
interface InterfaceC::<PKG: ProtPkg> {
    var valid  : logic;
    var command: PKG::Command;
    modport mp {
        valid  : output,
        command: output,
    }
}
alias interface AliasInterfaceC = InterfaceC::<Pkg::<2>>;
module ModuleC (
    a_if: modport InterfaceC::<Pkg::<2>>::mp,
    b_if: modport AliasInterfaceC::mp       ,
) {
    inst c_if: InterfaceC::<Pkg::<2>>;
    inst d_if: AliasInterfaceC;

    connect a_if    <> 0;
    connect b_if    <> 0;
    connect c_if.mp <> 0;
    connect d_if.mp <> 0;
}
"#;

    let expect = r#"

package prj___Pkg__2;
    localparam int unsigned COMMAND_WIDTH = 2;

    typedef enum logic [COMMAND_WIDTH-1:0] {
        Command_WRITE,
        Command_READ
    } Command;
endpackage
interface prj___InterfaceC____Pkg__2;
    logic                 valid  ;
    prj___Pkg__2::Command command;
    modport mp (
        output valid  ,
        output command
    );
endinterface


module prj_ModuleC (
    prj___InterfaceC____Pkg__2.mp a_if,
    prj___InterfaceC____Pkg__2.mp b_if
);
    prj___InterfaceC____Pkg__2 c_if ();
    prj___InterfaceC____Pkg__2 d_if ();

    always_comb begin
        a_if.valid   = 0;
        a_if.command = prj___Pkg__2::Command'(0);
    end
    always_comb begin
        b_if.valid   = 0;
        b_if.command = prj___Pkg__2::Command'(0);
    end
    always_comb begin
        c_if.valid   = 0;
        c_if.command = prj___Pkg__2::Command'(0);
    end
    always_comb begin
        d_if.valid   = 0;
        d_if.command = prj___Pkg__2::Command'(0);
    end
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);

    let code = r#"proto package ProtoPkg {
  enum Foo {
    FOO
  }
  type Bar;
}
package Pkg::<W: u32> for ProtoPkg {
  enum Foo {
    FOO
  }
  type Bar = logic<W>;
}
interface IfA::<PKG: ProtoPkg> {
  import PKG::*;
  var foo: Foo;
  var bar: Bar;
  modport mp {
    foo: output,
    bar: output,
  }
}
module ModuleA {
  inst if_a: IfA::<Pkg::<32>>;
  connect if_a.mp <> 0;
}
"#;

    let expect = r#"

package prj___Pkg__32;
    typedef enum logic [1-1:0] {
        Foo_FOO
    } Foo;
    typedef logic [32-1:0] Bar;
endpackage
interface prj___IfA____Pkg__32;
    import prj___Pkg__32::*;
    prj___Pkg__32::Foo foo;
    prj___Pkg__32::Bar bar;
    modport mp (
        output foo,
        output bar
    );
endinterface
module prj_ModuleA;
    prj___IfA____Pkg__32 if_a     ();
    always_comb begin
        if_a.foo = prj___Pkg__32::Foo'(0);
        if_a.bar = prj___Pkg__32::Bar'(0);
    end
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn inst_module_givne_via_package() {
    let code = r#"proto module ProtoModuleA;
module ModuleA for ProtoModuleA {
}
proto package ProtoPkgA {
    alias module InstModule: ProtoModuleA;
}
package PkgA::<M: ProtoModuleA> {
    alias module InstModule = M;
}
module ModuleB {
    inst u: PkgA::<ModuleA>::InstModule;
}
"#;
    let expect = r#"
module prj_ModuleA;
endmodule


package prj___PkgA__ModuleA;


endpackage
module prj_ModuleB;
    prj_ModuleA u ();
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    assert_eq!(ret, expect);

    let code = r#"
proto module a_proto_module;

module a_module for a_proto_module {
}
proto package b_proto_pkg {
    alias module A_MODULE: a_proto_module;
}
package b_pkg::<MOD: a_proto_module> for b_proto_pkg {
    alias module A_MODULE = MOD;
}
proto package c_proto_pkg {
    alias module A_MODULE: a_proto_module;
}
package c_pkg::<MOD: a_proto_module> for c_proto_pkg {
    alias module A_MODULE = MOD;
}
module d_module::<PKG: b_proto_pkg> {
    import PKG::*;
    inst u: A_MODULE;
}
module e_module::<PKG: c_proto_pkg> {
    import PKG::*;
    alias package B_PKG = b_pkg::<A_MODULE>;
    inst u: d_module::<B_PKG>;
}
alias package C_PKG    = c_pkg::<a_module>;
alias module  E_MODULE = e_module::<C_PKG>;
"#;

    let expect = r#"

module prj_a_module;
endmodule


package prj___b_pkg__a_module;


endpackage


package prj___c_pkg__a_module;


endpackage
module prj___d_module____b_pkg__a_module;
    import prj___b_pkg__a_module::*;

    prj_a_module u ();
endmodule
module prj___e_module____c_pkg__a_module;
    import prj___c_pkg__a_module::*;



    prj___d_module____b_pkg__a_module u ();
endmodule


//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);

    // The package's generic arguments left to their defaults
    let code = r#"
proto module ProtoModuleA;
module ModuleA for ProtoModuleA {
}
module ModuleB for ProtoModuleA {
}
proto package ProtoPkgA {
    alias module InstModule: ProtoModuleA;
}
package PkgA::<M: ProtoModuleA = ModuleA> for ProtoPkgA {
    alias module InstModule = M;
}
package PkgB::<M: ProtoModuleA, N: ProtoModuleA = ModuleA> for ProtoPkgA {
    alias module InstModule = N;
}
module ModuleC::<PKG: ProtoPkgA> {
    inst u: PKG::InstModule;
}
module ModuleD {
    inst u0: ModuleC::<PkgA::<>>;
    inst u1: ModuleC::<PkgB::<ModuleB>>;
    inst u2: PkgA::<>::InstModule;
}
"#;

    let expect = r#"

module prj_ModuleA;
endmodule
module prj_ModuleB;
endmodule


package prj___PkgA__ModuleA;


endpackage
package prj___PkgB__ModuleB__ModuleA;


endpackage
module prj___ModuleC__PkgA;
    prj_ModuleA u ();
endmodule
module prj___ModuleC____PkgB__ModuleB;
    prj_ModuleA u ();
endmodule
module prj_ModuleD;
    prj___ModuleC__PkgA            u0 ();
    prj___ModuleC____PkgB__ModuleB u1 ();
    prj_ModuleA                    u2 ();
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn inst_alias_module_of_package_given_generic_parameter() {
    // `ModuleD` names its parameter as `PkgA` does, but for another module.
    let code = r#"
proto module ProtoModuleA;
module ModuleA for ProtoModuleA {
}
module ModuleB for ProtoModuleA {
}
package PkgA::<M: ProtoModuleA, N: ProtoModuleA = ModuleB> {
    alias module InstM = M;
    alias module InstN = N;
}
module ModuleC::<T: ProtoModuleA> {
    inst u0: PkgA::<T>::InstM;
    inst u1: PkgA::<T>::InstN;
    inst u2: PkgA::<T, ModuleB>::InstN;
}
module ModuleD::<N: ProtoModuleA> {
    inst u0: PkgA::<N>::InstM;
    inst u1: PkgA::<N>::InstN;
}
module ModuleE {
    inst u0: ModuleC::<ModuleA>;
    inst u1: ModuleD::<ModuleA>;
}
"#;

    let expect = r#"

module prj_ModuleA;
endmodule
module prj_ModuleB;
endmodule
package prj___PkgA__ModuleA__ModuleB;



endpackage
module prj___ModuleC__ModuleA;
    prj_ModuleA u0 ();
    prj_ModuleB u1 ();
    prj_ModuleB u2 ();
endmodule
module prj___ModuleD__ModuleA;
    prj_ModuleA u0 ();
    prj_ModuleB u1 ();
endmodule
module prj_ModuleE;
    prj___ModuleC__ModuleA u0 ();
    prj___ModuleD__ModuleA u1 ();
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn expand_modport() {
    let code = r#"
proto package ProtoPkgA {
    enum Command {
        WRITE,
        READ
    }
}
package PkgA for ProtoPkgA {
    enum Command {
        WRITE,
        READ
    }
}
interface InterfaceA::<PKG: ProtoPkgA> {
    var ready  : logic;
    var valid  : logic;
    var command: PKG::Command;

    modport master {
        ready  : input ,
        valid  : output,
        command: output,
    }

    modport slave {
        ready  : output,
        valid  : input ,
        command: input ,
    }
}
#[expand(modport)]
module ModuleA::<X: u32, Y: u32> (
    a_if: modport InterfaceA::<PkgA>::master[X, Y],
    b_if: modport InterfaceA::<PkgA>::slave [X, Y],
) {
    for i in 0..X: g {
        for j in 0..Y: g {
            connect a_if[i][j] <> b_if[i][j];
        }
    }
}
module ModuleB {
    inst a_if: InterfaceA::<PkgA>[1, 2];
    inst b_if: InterfaceA::<PkgA>[1, 2];

    for i in 0..1: g {
        for j in 0..2: g {
            always_comb {
                a_if[i][j].ready = '0;
            }

            always_comb {
                b_if[i][j].valid   = '0;
                b_if[i][j].command = 0 as PkgA::Command;
            }
        }
    }

    inst u: ModuleA::<1, 2> (
        a_if,
        b_if,
    );
}
"#;

    let expect = r#"

package prj_PkgA;
    typedef enum logic [1-1:0] {
        Command_WRITE,
        Command_READ
    } Command;
endpackage
interface prj___InterfaceA__PkgA;
    logic             ready  ;
    logic             valid  ;
    prj_PkgA::Command command;

    modport master (
        input  ready  ,
        output valid  ,
        output command
    );

    modport slave (
        output ready  ,
        input  valid  ,
        input  command
    );
endinterface

module prj___ModuleA__1__2 (
    input  var logic             __a_if_0_0_ready  ,
    output var logic             __a_if_0_0_valid  ,
    output var prj_PkgA::Command __a_if_0_0_command,
    input  var logic             __a_if_0_1_ready  ,
    output var logic             __a_if_0_1_valid  ,
    output var prj_PkgA::Command __a_if_0_1_command,
    output var logic             __b_if_0_0_ready  ,
    input  var logic             __b_if_0_0_valid  ,
    input  var prj_PkgA::Command __b_if_0_0_command,
    output var logic             __b_if_0_1_ready  ,
    input  var logic             __b_if_0_1_valid  ,
    input  var prj_PkgA::Command __b_if_0_1_command
);
    prj___InterfaceA__PkgA a_if [1][2] ();
    always_comb begin
        a_if[0][0].ready   = __a_if_0_0_ready  ;
        __a_if_0_0_valid   = a_if[0][0].valid  ;
        __a_if_0_0_command = a_if[0][0].command;
    end
    always_comb begin
        a_if[0][1].ready   = __a_if_0_1_ready  ;
        __a_if_0_1_valid   = a_if[0][1].valid  ;
        __a_if_0_1_command = a_if[0][1].command;
    end
    prj___InterfaceA__PkgA b_if [1][2] ();
    always_comb begin
        __b_if_0_0_ready   = b_if[0][0].ready  ;
        b_if[0][0].valid   = __b_if_0_0_valid  ;
        b_if[0][0].command = __b_if_0_0_command;
    end
    always_comb begin
        __b_if_0_1_ready   = b_if[0][1].ready  ;
        b_if[0][1].valid   = __b_if_0_1_valid  ;
        b_if[0][1].command = __b_if_0_1_command;
    end
    for (genvar i = 0; i < 1; i++) begin :g
        for (genvar j = 0; j < 2; j++) begin :g
            always_comb begin
                b_if[i][j].ready   = a_if[i][j].ready;
                a_if[i][j].valid   = b_if[i][j].valid;
                a_if[i][j].command = b_if[i][j].command;
            end
        end
    end
endmodule
module prj_ModuleB;
    prj___InterfaceA__PkgA a_if [1][2] ();
    prj___InterfaceA__PkgA b_if [1][2] ();

    for (genvar i = 0; i < 1; i++) begin :g
        for (genvar j = 0; j < 2; j++) begin :g
            always_comb begin
                a_if[i][j].ready = '0;
            end

            always_comb begin
                b_if[i][j].valid   = '0;
                b_if[i][j].command = prj_PkgA::Command'(0);
            end
        end
    end

    prj___ModuleA__1__2 u (
        .__a_if_0_0_ready   (a_if[0][0].ready  ),
        .__a_if_0_0_valid   (a_if[0][0].valid  ),
        .__a_if_0_0_command (a_if[0][0].command),
        .__a_if_0_1_ready   (a_if[0][1].ready  ),
        .__a_if_0_1_valid   (a_if[0][1].valid  ),
        .__a_if_0_1_command (a_if[0][1].command),
        .__b_if_0_0_ready   (b_if[0][0].ready  ),
        .__b_if_0_0_valid   (b_if[0][0].valid  ),
        .__b_if_0_0_command (b_if[0][0].command),
        .__b_if_0_1_ready   (b_if[0][1].ready  ),
        .__b_if_0_1_valid   (b_if[0][1].valid  ),
        .__b_if_0_1_command (b_if[0][1].command)
    );
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);

    let code = r#"
package a_pkg {
  const A: u32 = 8;
}
interface b_if {
  import a_pkg::A;

  var b: logic<A>;

  modport mp {
    b: input,
  }
}
#[expand(modport)]
module c_module (
  b: modport b_if::mp,
) {}
"#;

    let expect = r#"package prj_a_pkg;
    localparam int unsigned A = 8;
endpackage
interface prj_b_if;
    import prj_a_pkg::A;

    logic [A-1:0] b;

    modport mp (
        input b
    );
endinterface

module prj_c_module (
    input var logic [prj_a_pkg::A-1:0] __b_b
);
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn expand_modport_in_function() {
    let code = r#"
interface InterfaceA::<W: u32> {
    var ready  : logic;
    var valid  : logic;
    var command: logic<W>;

    modport master {
        ready  : input ,
        valid  : output,
        command: output,
    }

    modport slave {
        ready  : output,
        valid  : input ,
        command: input ,
    }

    modport monitor {
        ready  : input,
        valid  : input,
        command: input,
    }
}
package PkgA::<W: u32> {
    function FuncA (
        a: modport InterfaceA::<W>::master,
        b: modport InterfaceA::<W>::slave ,
    ) {
        a <> b;
    }

    function FuncB (
        enable: input   lbool                  ,
        a     : modport InterfaceA::<W>::master,
    ) {
        if enable {
            a.valid   = 1;
            a.command = 1;
        } else {
            a <> 0;
        }
    }

    function FuncC (
        a: modport InterfaceA::<W>::monitor,
    ) -> logic {
        return a.command[0];
    }
}
module ModuleA {
    inst a_if: InterfaceA::<8>;
    inst b_if: InterfaceA::<8>;

    connect a_if.slave  <> 0;
    connect b_if.master <> 0;

    always_comb {
        PkgA::<8>::FuncA(a_if, b_if);
    }

    inst c_if: InterfaceA::<8>;
    inst d_if: InterfaceA::<8>;

    connect c_if.slave  <> 0;
    connect d_if.master <> 0;

    always_comb {
        PkgA::<8>::FuncA(a: c_if, b: d_if);
    }

    inst e_if: InterfaceA::<8>;

    connect e_if.slave  <> 0;

    function get_enable(v: input u32) -> lbool {
        return v != 0;
    }

    let enable: u32 = 0;
    always_comb {
        PkgA::<8>::FuncB(get_enable(enable), e_if);
    }

    var _f: logic;
    always_comb {
        _f = PkgA::<8>::FuncC(e_if);
    }
}
"#;

    let expect = r#"interface prj___InterfaceA__8;
    logic         ready  ;
    logic         valid  ;
    logic [8-1:0] command;

    modport master (
        input  ready  ,
        output valid  ,
        output command
    );

    modport slave (
        output ready  ,
        input  valid  ,
        input  command
    );

    modport monitor (
        input ready  ,
        input valid  ,
        input command
    );
endinterface
package prj___PkgA__8;
    function automatic void FuncA(
        input  var logic         __a_ready  ,
        output var logic         __a_valid  ,
        output var logic [8-1:0] __a_command,
        output var logic         __b_ready  ,
        input  var logic         __b_valid  ,
        input  var logic [8-1:0] __b_command
    ) ;
        begin
            __b_ready   = __a_ready;
            __a_valid   = __b_valid;
            __a_command = __b_command;
        end
    endfunction

    function automatic void FuncB(
        input  var logic         enable     ,
        input  var logic         __a_ready  ,
        output var logic         __a_valid  ,
        output var logic [8-1:0] __a_command
    ) ;
        if (enable) begin
            __a_valid   = 1;
            __a_command = 1;
        end else begin
            begin
                __a_valid   = 0;
                __a_command = 0;
            end
        end
    endfunction

    function automatic logic FuncC(
        input var logic         __a_ready  ,
        input var logic         __a_valid  ,
        input var logic [8-1:0] __a_command
    ) ;
        return __a_command[0];
    endfunction
endpackage
module prj_ModuleA;
    prj___InterfaceA__8 a_if ();
    prj___InterfaceA__8 b_if ();

    always_comb begin
        a_if.ready = 0;
    end
    always_comb begin
        b_if.valid   = 0;
        b_if.command = 0;
    end

    always_comb begin
        prj___PkgA__8::FuncA(a_if.ready, a_if.valid, a_if.command, b_if.ready, b_if.valid, b_if.command);
    end

    prj___InterfaceA__8 c_if ();
    prj___InterfaceA__8 d_if ();

    always_comb begin
        c_if.ready = 0;
    end
    always_comb begin
        d_if.valid   = 0;
        d_if.command = 0;
    end

    always_comb begin
        prj___PkgA__8::FuncA(
            .__a_ready   (c_if.ready  ),
            .__a_valid   (c_if.valid  ),
            .__a_command (c_if.command),
            .__b_ready   (d_if.ready  ),
            .__b_valid   (d_if.valid  ),
            .__b_command (d_if.command)
        );
    end

    prj___InterfaceA__8 e_if ();

    always_comb begin
        e_if.ready = 0;
    end

    function automatic logic get_enable(
        input var int unsigned v
    ) ;
        return v != 0;
    endfunction

    int unsigned enable; always_comb enable = 0;
    always_comb begin
        prj___PkgA__8::FuncB(get_enable(enable), e_if.ready, e_if.valid, e_if.command);
    end

    logic _f;
    always_comb begin
        _f = prj___PkgA__8::FuncC(e_if.ready, e_if.valid, e_if.command);
    end
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);

    let code = r#"
interface a_if::<T: type> {
    var ready  : logic;
    var valid  : logic;
    var payload: T    ;

    modport slave {
        ready  : output,
        valid  : input ,
        payload: input ,
    }
}

proto package b_proto_pkg {
    const WIDTH: u32;
    struct b_struct {
        b: logic<WIDTH>,
    }
}

package b_pkg::<W: u32> for b_proto_pkg {
    const WIDTH: u32 = W;
    struct b_struct {
        b: logic<WIDTH>,
    }
}

interface c_if::<B_PKG: b_proto_pkg> {
    var ready  : logic          ;
    var valid  : logic          ;
    var payload: B_PKG::b_struct;

    function connect_if(
        aif: modport a_if::<B_PKG::b_struct>::slave,
    ) {
        aif.ready = ready;
        valid     = aif.valid;
        payload.b = aif.payload.b;
    }

    modport master {
        ready     : input ,
        valid     : output,
        payload   : output,
        connect_if: import,
    }
}

module d_module {
    alias package PKG = b_pkg::<32>;

    inst aif: a_if::<PKG::b_struct>   ;
    inst bif: c_if::<PKG>             ;
    inst cif: a_if::<PKG::b_struct>[1];
    inst dif: c_if::<PKG>[1]          ;
    inst eif: a_if::<PKG::b_struct>[1];
    inst fif: c_if::<PKG>[1]          ;

    always_comb {
        aif.valid     = '0;
        aif.payload.b = '0;
    }

    always_comb {
        bif.ready = '0;
        bif.connect_if(aif);
    }

    always_comb {
        cif[0].valid     = '0;
        cif[0].payload.b = '0;
    }

    always_comb {
        dif[0].ready = '0;
        dif[0].connect_if(aif: cif[0]);
    }

    always_comb {
        eif[0].valid     = '0;
        eif[0].payload.b = '0;
    }

    always_comb {
        fif[0].ready = '0;
        fif[0].connect_if(eif[0]);
    }
}

module e_module (
    aif: modport a_if::<b_pkg::<32>::b_struct>::slave   ,
    bif: modport c_if::<b_pkg::<32>>::master            ,
    cif: modport a_if::<b_pkg::<32>::b_struct>::slave[1],
    dif: modport c_if::<b_pkg::<32>>::master[1]         ,
    eif: modport a_if::<b_pkg::<32>::b_struct>::slave[1],
    fif: modport c_if::<b_pkg::<32>>::master[1]         ,
) {
    always_comb {
        bif.connect_if(aif);
    }

    always_comb {
        dif[0].connect_if(aif: cif[0]);
    }

    always_comb {
        fif[0].connect_if(eif[0]);
    }
}
"#;

    let expect = r#"interface prj___a_if____b_pkg__32_b_struct;
    logic                     ready  ;
    logic                     valid  ;
    prj___b_pkg__32::b_struct payload;

    modport slave (
        output ready  ,
        input  valid  ,
        input  payload
    );
endinterface


package prj___b_pkg__32;
    localparam int unsigned WIDTH = 32;
    typedef struct packed {
        logic [WIDTH-1:0] b;
    } b_struct;
endpackage

interface prj___c_if____b_pkg__32;
    logic                         ready        ;
    logic                         valid        ;
    prj___b_pkg__32::b_struct     payload      ;

    function automatic void connect_if(
        output var logic                     __aif_ready  ,
        input  var logic                     __aif_valid  ,
        input  var prj___b_pkg__32::b_struct __aif_payload
    ) ;
        __aif_ready = ready;
        valid       = __aif_valid;
        payload.b   = __aif_payload.b;
    endfunction

    modport master (
        input  ready     ,
        output valid     ,
        output payload   ,
        import connect_if
    );
endinterface

module prj_d_module;


    prj___a_if____b_pkg__32_b_struct aif ();
    prj___c_if____b_pkg__32          bif ();
    prj___a_if____b_pkg__32_b_struct cif [1] ();
    prj___c_if____b_pkg__32          dif [1] ();
    prj___a_if____b_pkg__32_b_struct eif [1] ();
    prj___c_if____b_pkg__32          fif [1] ();

    always_comb begin
        aif.valid     = '0;
        aif.payload.b = '0;
    end

    always_comb begin
        bif.ready = '0;
        bif.connect_if(aif.ready, aif.valid, aif.payload);
    end

    always_comb begin
        cif[0].valid     = '0;
        cif[0].payload.b = '0;
    end

    always_comb begin
        dif[0].ready = '0;
        dif[0].connect_if(
            .__aif_ready   (cif[0].ready  ),
            .__aif_valid   (cif[0].valid  ),
            .__aif_payload (cif[0].payload)
        );
    end

    always_comb begin
        eif[0].valid     = '0;
        eif[0].payload.b = '0;
    end

    always_comb begin
        fif[0].ready = '0;
        fif[0].connect_if(eif[0].ready, eif[0].valid, eif[0].payload);
    end
endmodule

module prj_e_module (
    prj___a_if____b_pkg__32_b_struct.slave aif    ,
    prj___c_if____b_pkg__32.master         bif    ,
    prj___a_if____b_pkg__32_b_struct.slave cif [1],
    prj___c_if____b_pkg__32.master         dif [1],
    prj___a_if____b_pkg__32_b_struct.slave eif [1],
    prj___c_if____b_pkg__32.master         fif [1]
);
    always_comb begin
        bif.connect_if(aif.ready, aif.valid, aif.payload);
    end

    always_comb begin
        dif[0].connect_if(
            .__aif_ready   (cif[0].ready  ),
            .__aif_valid   (cif[0].valid  ),
            .__aif_payload (cif[0].payload)
        );
    end

    always_comb begin
        fif[0].connect_if(eif[0].ready, eif[0].valid, eif[0].payload);
    end
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);

    let code = r#"
package a_pkg {
    const A: u32 = 8;
}
interface b_if {
    import a_pkg::A;

    var b: logic<A>;

    modport mp {
        b: output,
    }
}
module c_module (
    b: modport b_if::mp,
) {
    function func(b: modport b_if::mp) {
        b.b = 0;
    }

    always_comb {
        func(b);
    }
}
"#;

    let expect = r#"package prj_a_pkg;
    localparam int unsigned A = 8;
endpackage
interface prj_b_if;
    import prj_a_pkg::A;

    logic [A-1:0] b;

    modport mp (
        output b
    );
endinterface
module prj_c_module (
    prj_b_if.mp b
);
    function automatic void func(
        output var logic [prj_a_pkg::A-1:0] __b_b
    ) ;
        __b_b = 0;
    endfunction

    always_comb begin
        func(b.b);
    end
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn serialize_array_interface() {
    let code = r#"
interface InterfaceA {
    var a: logic;
    modport mp {
        a: input,
    }
}
module ModuleA (
    if_a: modport InterfaceA::mp
) {}
module ModuleB (
    if_a: modport InterfaceA::mp[4]
) {}
module ModuleC (
    if_a: modport InterfaceA::mp[3, 4]
) {}
module ModuleD (
    if_a: modport InterfaceA::mp[2, 3, 4]
) {}
module ModuleE (
    if_a: modport InterfaceA::mp[2]
) {}
module ModuleG (
    if_a: modport InterfaceA::mp[2, 4]
) {}
module ModuleF {
    inst if_a: InterfaceA[2, 3, 4];

    inst u_a: ModuleA (
        if_a: if_a[1][2][3]
    );
    inst u_b: ModuleB (
        if_a: if_a[1][2]
    );
    inst u_c: ModuleC (
        if_a: if_a[1]
    );
    inst u_d: ModuleD (
        if_a: if_a
    );
    inst u_e0: ModuleE (
        if_a: if_a[1][2][2:3]
    );
    inst u_e1: ModuleE (
        if_a: if_a[1][2][2+:2]
    );
    inst u_e2: ModuleE (
        if_a: if_a[1][2][3-:2]
    );
    inst u_e3: ModuleE (
        if_a: if_a[1][2][1 step 2]
    );
    inst u_g0: ModuleG (
        if_a: if_a[1][0:1]
    );
    inst u_g1: ModuleG (
        if_a: if_a[1][0+:2]
    );
    inst u_g2: ModuleG (
        if_a: if_a[1][2-:2]
    );
    inst u_g3: ModuleG (
        if_a: if_a[1][0 step 2]
    );
    inst u_c0: ModuleC (
        if_a: if_a[1+:1]
    );
    inst u_c1: ModuleC (
        if_a: if_a[1 step 1]
    );
}
"#;

    let expect = r#"interface prj_InterfaceA;
    logic a;
    modport mp (
        input a
    );
endinterface
module prj_ModuleA (
    prj_InterfaceA.mp if_a
);
endmodule
module prj_ModuleB (
    prj_InterfaceA.mp if_a [4]
);
endmodule
module prj_ModuleC (
    prj_InterfaceA.mp if_a [3*4]
);
endmodule
module prj_ModuleD (
    prj_InterfaceA.mp if_a [2*3*4]
);
endmodule
module prj_ModuleE (
    prj_InterfaceA.mp if_a [2]
);
endmodule
module prj_ModuleG (
    prj_InterfaceA.mp if_a [2*4]
);
endmodule
module prj_ModuleF;
    prj_InterfaceA if_a [2*3*4] ();

    prj_ModuleA u_a (
        .if_a (if_a[(1)*(3)*(4)+(2)*(4)+(3)])
    );
    prj_ModuleB u_b (
        .if_a (if_a[(1)*(3)*(4)+(2)*(4):(1)*(3)*(4)+((2)+1)*(4)-1])
    );
    prj_ModuleC u_c (
        .if_a (if_a[(1)*(3)*(4):((1)+1)*(3)*(4)-1])
    );
    prj_ModuleD u_d (
        .if_a (if_a)
    );
    prj_ModuleE u_e0 (
        .if_a (if_a[(1)*(3)*(4)+(2)*(4)+(2):(1)*(3)*(4)+(2)*(4)+(3)])
    );
    prj_ModuleE u_e1 (
        .if_a (if_a[(1)*(3)*(4)+(2)*(4)+(2):(1)*(3)*(4)+(2)*(4)+(2)+(2)-1])
    );
    prj_ModuleE u_e2 (
        .if_a (if_a[(1)*(3)*(4)+(2)*(4)+(3)-(2)+1:(1)*(3)*(4)+(2)*(4)+(3)])
    );
    prj_ModuleE u_e3 (
        .if_a (if_a[(1)*(3)*(4)+(2)*(4)+(1)*(2):(1)*(3)*(4)+(2)*(4)+((1)+1)*(2)-1])
    );
    prj_ModuleG u_g0 (
        .if_a (if_a[(1)*(3)*(4)+(0)*(4):(1)*(3)*(4)+((1)+1)*(4)-1])
    );
    prj_ModuleG u_g1 (
        .if_a (if_a[(1)*(3)*(4)+(0)*(4):(1)*(3)*(4)+((0)+(2))*(4)-1])
    );
    prj_ModuleG u_g2 (
        .if_a (if_a[(1)*(3)*(4)+((2)-(2)+1)*(4):(1)*(3)*(4)+((2)+1)*(4)-1])
    );
    prj_ModuleG u_g3 (
        .if_a (if_a[(1)*(3)*(4)+(0)*(2)*(4):(1)*(3)*(4)+((0)+1)*(2)*(4)-1])
    );
    prj_ModuleC u_c0 (
        .if_a (if_a[(1)*(3)*(4):((1)+(1))*(3)*(4)-1])
    );
    prj_ModuleC u_c1 (
        .if_a (if_a[(1)*(1)*(3)*(4):((1)+1)*(1)*(3)*(4)-1])
    );
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let mut metadata = Metadata::create_default("prj").unwrap();

    metadata.build.flatten_array_interface = true;

    let ret = emit(&metadata, code);

    assert_eq!(ret, expect);
}

#[test]
fn generic_function_call_in_function() {
    let code = r#"
proto package ProtoPkg {
    type T;
}
package Pkg::<W: u32> for ProtoPkg {
    type T = logic<W>;
}
module ModuleA::<PKG: ProtoPkg> {
    function FuncA::<T: type>() -> T {
        return 0 as T;
    }
    function FuncB() -> u32 {
        return FuncA::<PKG::T>();
    }
}
module ModuleB {
    inst u: ModuleA::<Pkg::<8>>;
}
"#;

    let expect = r#"

package prj___Pkg__8;
    typedef logic [8-1:0] T;
endpackage
module prj___ModuleA____Pkg__8;
    function automatic prj___Pkg__8::T __FuncA____Pkg__8_T() ;
        return prj___Pkg__8::T'(0);
    endfunction
    function automatic int unsigned FuncB() ;
        return __FuncA____Pkg__8_T();
    endfunction
endmodule
module prj_ModuleB;
    prj___ModuleA____Pkg__8 u ();
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}\nexp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn generic_function_with_fixed_args_in_generic_module() {
    let code = r#"
proto package ProtoPkg {
    const W: u32;
}
package PkgA for ProtoPkg {
    const W: u32 = 4;
}
package PkgB for ProtoPkg {
    const W: u32 = 8;
}
module ModuleA::<PKG: ProtoPkg> (
    i_a: input  logic<8>,
    o_y: output logic<8>,
) {
    function FuncA::<N: u32> (
        a: input logic<N>,
    ) -> logic<N> {
        return a + PKG::W;
    }
    assign o_y = FuncA::<8>(i_a);
}
module ModuleB (
    i_a: input  logic<8>,
    o_a: output logic<8>,
    o_b: output logic<8>,
) {
    inst u_a: ModuleA::<PkgA> (i_a, o_y: o_a);
    inst u_b: ModuleA::<PkgB> (i_a, o_y: o_b);
}
"#;

    let expect = r#"

package prj_PkgA;
    localparam int unsigned W = 4;
endpackage
package prj_PkgB;
    localparam int unsigned W = 8;
endpackage
module prj___ModuleA__PkgA (
    input  var logic [8-1:0] i_a,
    output var logic [8-1:0] o_y
);
    function automatic logic [8-1:0] __FuncA__8(
        input var logic [8-1:0] a
    ) ;
        return a + prj_PkgA::W;
    endfunction
    always_comb o_y = __FuncA__8(i_a);
endmodule
module prj___ModuleA__PkgB (
    input  var logic [8-1:0] i_a,
    output var logic [8-1:0] o_y
);
    function automatic logic [8-1:0] __FuncA__8(
        input var logic [8-1:0] a
    ) ;
        return a + prj_PkgB::W;
    endfunction
    always_comb o_y = __FuncA__8(i_a);
endmodule
module prj_ModuleB (
    input  var logic [8-1:0] i_a,
    output var logic [8-1:0] o_a,
    output var logic [8-1:0] o_b
);
    prj___ModuleA__PkgA u_a (
        .i_a (i_a),
        .o_y (o_a)
    );
    prj___ModuleA__PkgB u_b (
        .i_a (i_a),
        .o_y (o_b)
    );
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}\nexp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn nested_generic_function_in_generic_module() {
    let code = r#"
proto package ProtoPkg {
    const W: u32;
}
package PkgA for ProtoPkg {
    const W: u32 = 4;
}
module ModuleA::<PKG: ProtoPkg> (
    i_a: input  logic<8>,
    o_y: output logic<8>,
) {
    function FuncA::<N: u32> (
        a: input logic<N>,
    ) -> logic<N> {
        return a + PKG::W;
    }
    function FuncB::<N: u32> (
        a: input logic<N>,
    ) -> logic<N> {
        return FuncA::<N>(a) ^ a;
    }
    assign o_y = FuncB::<8>(i_a);
}
module ModuleB (
    i_a: input  logic<8>,
    o_a: output logic<8>,
) {
    inst u_a: ModuleA::<PkgA> (i_a, o_y: o_a);
}
"#;

    let expect = r#"

package prj_PkgA;
    localparam int unsigned W = 4;
endpackage
module prj___ModuleA__PkgA (
    input  var logic [8-1:0] i_a,
    output var logic [8-1:0] o_y
);
    function automatic logic [8-1:0] __FuncA__8(
        input var logic [8-1:0] a
    ) ;
        return a + prj_PkgA::W;
    endfunction
    function automatic logic [8-1:0] __FuncB__8(
        input var logic [8-1:0] a
    ) ;
        return __FuncA__8(a) ^ a;
    endfunction
    always_comb o_y = __FuncB__8(i_a);
endmodule
module prj_ModuleB (
    input  var logic [8-1:0] i_a,
    output var logic [8-1:0] o_a
);
    prj___ModuleA__PkgA u_a (
        .i_a (i_a),
        .o_y (o_a)
    );
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}\nexp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn nested_generic_function_three_deep_in_generic_module() {
    let code = r#"
proto package ProtoPkg {
    const W: u32;
}
package PkgA for ProtoPkg {
    const W: u32 = 4;
}
module ModuleA::<PKG: ProtoPkg> (
    i_a: input  logic<8>,
    o_y: output logic<8>,
) {
    function FuncA::<N: u32> (
        a: input logic<N>,
    ) -> logic<N> {
        return a + PKG::W;
    }
    function FuncB::<N: u32> (
        a: input logic<N>,
    ) -> logic<N> {
        return FuncA::<N>(a) ^ a;
    }
    function FuncC::<N: u32> (
        a: input logic<N>,
    ) -> logic<N> {
        return FuncB::<N>(a) | a;
    }
    assign o_y = FuncC::<8>(i_a);
}
module ModuleB (
    i_a: input  logic<8>,
    o_a: output logic<8>,
) {
    inst u_a: ModuleA::<PkgA> (i_a, o_y: o_a);
}
"#;

    let expect = r#"

package prj_PkgA;
    localparam int unsigned W = 4;
endpackage
module prj___ModuleA__PkgA (
    input  var logic [8-1:0] i_a,
    output var logic [8-1:0] o_y
);
    function automatic logic [8-1:0] __FuncA__8(
        input var logic [8-1:0] a
    ) ;
        return a + prj_PkgA::W;
    endfunction
    function automatic logic [8-1:0] __FuncB__8(
        input var logic [8-1:0] a
    ) ;
        return __FuncA__8(a) ^ a;
    endfunction
    function automatic logic [8-1:0] __FuncC__8(
        input var logic [8-1:0] a
    ) ;
        return __FuncB__8(a) | a;
    endfunction
    always_comb o_y = __FuncC__8(i_a);
endmodule
module prj_ModuleB (
    input  var logic [8-1:0] i_a,
    output var logic [8-1:0] o_a
);
    prj___ModuleA__PkgA u_a (
        .i_a (i_a),
        .o_y (o_a)
    );
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}\nexp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn nested_generic_function_in_generic_package() {
    let code = r#"
package PkgA::<W: u32> {
    function FuncA::<N: u32> (
        a: input logic<N>,
    ) -> logic<N> {
        return a + W;
    }
    function FuncB::<N: u32> (
        a: input logic<N>,
    ) -> logic<N> {
        return FuncA::<N>(a) ^ a;
    }
}
module ModuleA (
    i_a: input  logic<8>,
    o_y: output logic<8>,
) {
    assign o_y = PkgA::<3>::FuncB::<8>(i_a);
}
"#;

    let expect = r#"package prj___PkgA__3;
    function automatic logic [8-1:0] __FuncA__8(
        input var logic [8-1:0] a
    ) ;
        return a + 3;
    endfunction
    function automatic logic [8-1:0] __FuncB__8(
        input var logic [8-1:0] a
    ) ;
        return __FuncA__8(a) ^ a;
    endfunction
endpackage
module prj_ModuleA (
    input  var logic [8-1:0] i_a,
    output var logic [8-1:0] o_y
);
    always_comb o_y = prj___PkgA__3::__FuncB__8(i_a);
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}\nexp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn generic_function_with_fixed_args_in_generic_package() {
    let code = r#"
package PkgA::<W: u32> {
    function FuncA::<N: u32> (
        a: input logic<N>,
    ) -> logic<N> {
        return a + W;
    }
    function FuncB (
        a: input logic<8>,
    ) -> logic<8> {
        return FuncA::<8>(a);
    }
}
module ModuleA (
    i_a: input  logic<8>,
    o_a: output logic<8>,
    o_b: output logic<8>,
) {
    assign o_a = PkgA::<4>::FuncB(i_a);
    assign o_b = PkgA::<8>::FuncB(i_a);
}
"#;

    let expect = r#"package prj___PkgA__4;
    function automatic logic [8-1:0] __FuncA__8(
        input var logic [8-1:0] a
    ) ;
        return a + 4;
    endfunction
    function automatic logic [8-1:0] FuncB(
        input var logic [8-1:0] a
    ) ;
        return __FuncA__8(a);
    endfunction
endpackage
package prj___PkgA__8;
    function automatic logic [8-1:0] __FuncA__8(
        input var logic [8-1:0] a
    ) ;
        return a + 8;
    endfunction
    function automatic logic [8-1:0] FuncB(
        input var logic [8-1:0] a
    ) ;
        return __FuncA__8(a);
    endfunction
endpackage
module prj_ModuleA (
    input  var logic [8-1:0] i_a,
    output var logic [8-1:0] o_a,
    output var logic [8-1:0] o_b
);
    always_comb o_a = prj___PkgA__4::FuncB(i_a);
    always_comb o_b = prj___PkgA__8::FuncB(i_a);
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}\nexp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn generic_function_with_fixed_args_in_generic_interface() {
    let code = r#"
proto package ProtoPkg {
    const W: u32;
}
package PkgA for ProtoPkg {
    const W: u32 = 4;
}
package PkgB for ProtoPkg {
    const W: u32 = 8;
}
interface InterfaceA::<PKG: ProtoPkg> {
    var a: logic<8>;
    var y: logic<8>;
    function FuncA::<N: u32> (
        x: input logic<N>,
    ) -> logic<N> {
        return x + PKG::W;
    }
    assign y = FuncA::<8>(a);
}
module ModuleA {
    inst u_a: InterfaceA::<PkgA>;
    inst u_b: InterfaceA::<PkgB>;
    assign u_a.a = 1;
    assign u_b.a = 2;
}
"#;

    let expect = r#"

package prj_PkgA;
    localparam int unsigned W = 4;
endpackage
package prj_PkgB;
    localparam int unsigned W = 8;
endpackage
interface prj___InterfaceA__PkgA;
    logic [8-1:0] a;
    logic [8-1:0] y;
    function automatic logic [8-1:0] __FuncA__8(
        input var logic [8-1:0] x
    ) ;
        return x + prj_PkgA::W;
    endfunction
    always_comb y = __FuncA__8(a);
endinterface
interface prj___InterfaceA__PkgB;
    logic [8-1:0] a;
    logic [8-1:0] y;
    function automatic logic [8-1:0] __FuncA__8(
        input var logic [8-1:0] x
    ) ;
        return x + prj_PkgB::W;
    endfunction
    always_comb y = __FuncA__8(a);
endinterface
module prj_ModuleA;
    prj___InterfaceA__PkgA u_a   ();
    prj___InterfaceA__PkgB u_b   ();
    always_comb u_a.a = 1;
    always_comb u_b.a = 2;
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}\nexp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn hashed_mangled_name() {
    let code = r#"
package PkgA::<
    A: u32,
    B: u32,
    C: u32,
    D: u32,
> {
    const V: u32 = A + B + C + D;
}
module ModuleA {
    function FuncA::<V: u32>() -> u32 {
        return V;
    }
    let _a: u32 = FuncA::<PkgA::<0, 1, 2, 3>::V>();
    let _b: u32 = FuncA::<PkgA::<0, 1, 2, 3>::V>();
    let _c: u32 = FuncA::<PkgA::<4, 5, 6, 7>::V>();
}
"#;

    let expect = r#"// __PkgA__0__1__2__3
package prj___PkgA__97b1a4fc9479185f;
    localparam int unsigned V = 0 + 1 + 2 + 3;
endpackage
// __PkgA__4__5__6__7
package prj___PkgA__a23a9e5c80a698c2;
    localparam int unsigned V = 4 + 5 + 6 + 7;
endpackage
module prj_ModuleA;
    // __FuncA____PkgA__0__1__2__3_V
    function automatic int unsigned __FuncA__1625729981fddf71() ;
        return prj___PkgA__97b1a4fc9479185f::V;
    endfunction
    // __FuncA____PkgA__4__5__6__7_V
    function automatic int unsigned __FuncA__1c60de7541878b99() ;
        return prj___PkgA__a23a9e5c80a698c2::V;
    endfunction
    int unsigned _a; always_comb _a = __FuncA__1625729981fddf71();
    int unsigned _b; always_comb _b = __FuncA__1625729981fddf71();
    int unsigned _c; always_comb _c = __FuncA__1c60de7541878b99();
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let mut metadata = Metadata::create_default("prj").unwrap();

    metadata.build.hashed_mangled_name = true;

    let ret = emit(&metadata, code);

    println!("ret\n{}\nexp\n{}", ret, expect);
    assert_eq!(ret, expect);

    let code = r#"
proto package a_proto_pkg {
  const A: u32;
}
package a_pkg::<V: u32> for a_proto_pkg {
  const A: u32 = V;
}
module b_module::<PKG: a_proto_pkg> {
  import PKG::*;
}
module c_module::<PKG: a_proto_pkg> {
  inst u: b_module::<PKG>;
}
alias package pkg = a_pkg::<32>;
alias module mod = c_module::<pkg>;
"#;

    let expect = r#"
// __a_pkg__32

package prj___a_pkg__cd2bef6d30dada19;
    localparam int unsigned A = 32;
endpackage
// __b_module____a_pkg__32
module prj___b_module__c0fb5ed5baf172ab;
    import prj___a_pkg__cd2bef6d30dada19::*;

endmodule
// __c_module____a_pkg__32
module prj___c_module__c0fb5ed5baf172ab;
    prj___b_module__c0fb5ed5baf172ab u ();
endmodule


//# sourceMappingURL=test.sv.map
"#;

    let mut metadata = Metadata::create_default("prj").unwrap();

    metadata.build.hashed_mangled_name = true;

    let ret = emit(&metadata, code);

    println!("ret\n{}\nexp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn struct_member_as_generic_arg() {
    let code = r#"
module ModuleA {
    struct Foo {
        foo: logic,
    }
    struct Bar {
        bar: Foo,
    }
    struct Baz {
        baz: Bar,
    }

    const QUX: Baz = Baz'{ baz: Bar'{ bar: Foo'{ foo: 0 } } };

    function Func::<bar: Bar> -> logic {
        return bar.bar.foo;
    }

    let _a: logic = Func::<QUX.baz>();
}
"#;

    let expect = r#"module prj_ModuleA;
    typedef struct packed {
        logic foo;
    } Foo;
    typedef struct packed {
        Foo bar;
    } Bar;
    typedef struct packed {
        Bar baz;
    } Baz;

    localparam Baz QUX = Baz'{baz: Bar'{bar: Foo'{foo: 0}}};

    function automatic logic __Func__QUX_baz;
        return QUX.baz.bar.foo;
    endfunction

    logic _a; always_comb _a = __Func__QUX_baz();
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}\nexp\n{}", ret, expect);
    assert_eq!(ret, expect);

    let code = r#"
package Pkg {
    struct Foo {
        foo: logic,
    }
    struct Bar {
        bar: Foo,
    }
    struct Baz {
        baz: Bar,
    }

    const QUX: Baz = Baz'{ baz: Bar'{ bar: Foo'{ foo: 0 } } };
}
module ModuleB {
    function Func::<bar: Pkg::Bar> -> logic {
        return bar.bar.foo;
    }
    let _a: logic = Func::<Pkg::QUX.baz>();
}
"#;

    let expect = r#"package prj_Pkg;
    typedef struct packed {
        logic foo;
    } Foo;
    typedef struct packed {
        Foo bar;
    } Bar;
    typedef struct packed {
        Bar baz;
    } Baz;

    localparam Baz QUX = Baz'{baz: Bar'{bar: Foo'{foo: 0}}};
endpackage
module prj_ModuleB;
    function automatic logic __Func__Pkg_QUX_baz;
        return prj_Pkg::QUX.baz.bar.foo;
    endfunction
    logic _a; always_comb _a = __Func__Pkg_QUX_baz();
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}\nexp\n{}", ret, expect);
    assert_eq!(ret, expect);

    let code = r#"package foo_pkg::<V: u32> {
    struct foo_struct {
      foo: u32,
    }

    const FOO: foo_struct = foo_struct'{ foo: V };
}
package bar_pkg::<V: u32> {
   const BAR: u32 = V;
}

alias package FooPkg = foo_pkg::<32>;
alias package BarPkg = bar_pkg::<FooPkg::FOO.foo>;
"#;

    let expect = r#"package prj___foo_pkg__32;
    typedef struct packed {
        int unsigned foo;
    } foo_struct;

    localparam foo_struct FOO = foo_struct'{foo: 32};
endpackage
package prj___bar_pkg____foo_pkg__32_FOO_foo;
    localparam int unsigned BAR = prj___foo_pkg__32::FOO.foo;
endpackage


//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}\nexp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn emmit_inst_param_port_item_assigned_by_name() {
    let code = r#"
module ModuleA #(
    param A: u32 = 32,
) (
    b: input logic,
) {
}
module ModuleB::<A: u32, b: u32> {
    inst a: ModuleA #(A) (b);
}
module ModuleC {
  inst b: ModuleB::<1, 2>;
}
"#;

    let expect = r#"module prj_ModuleA #(
    parameter int unsigned A = 32
) (
    input var logic b
);
endmodule
module prj___ModuleB__1__2;
    prj_ModuleA #(
        .A (1)
    ) a (
        .b (2)
    );
endmodule
module prj_ModuleC;
    prj___ModuleB__1__2 b ();
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn emit_generic_function_with_imported_proto_item() {
    let code = r#"proto package ProtoPkgA {
    type A;
}
package PkgA::<W: u32> for ProtoPkgA {
    type A = logic<W>;
}
module ModuleA::<PKG: ProtoPkgA> {
    import PKG::*;
    function func::<T: type>() -> u32 {
        return $bits(T);
    }
    let _w: u32 = func::<A>();
}
module ModuleB {
    inst u_a: ModuleA::<PkgA::<16>>;
    inst u_b: ModuleA::<PkgA::<32>>;
}
"#;

    let expect = r#"

package prj___PkgA__16;
    typedef logic [16-1:0] A;
endpackage
package prj___PkgA__32;
    typedef logic [32-1:0] A;
endpackage
module prj___ModuleA____PkgA__16;
    import prj___PkgA__16::*;

    function automatic int unsigned __func____PkgA__16_A() ;
        return $bits(prj___PkgA__16::A);
    endfunction
    int unsigned _w; always_comb _w = __func____PkgA__16_A();
endmodule
module prj___ModuleA____PkgA__32;
    import prj___PkgA__32::*;

    function automatic int unsigned __func____PkgA__32_A() ;
        return $bits(prj___PkgA__32::A);
    endfunction
    int unsigned _w; always_comb _w = __func____PkgA__32_A();
endmodule
module prj_ModuleB;
    prj___ModuleA____PkgA__16 u_a ();
    prj___ModuleA____PkgA__32 u_b ();
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn generic_package_global_function_reached_only_by_import() {
    // The package instance is reached only through an import, whose scope
    // also sees `W`.
    let code = r#"function FuncA::<W: u32, N: u32> (
    a: input logic<W>,
) -> logic<W> {
    return a + N;
}
proto package ProtoPkgA {
    const N: u32;
}
package PkgA for ProtoPkgA {
    const N: u32 = 3;
}
package PkgB::<P: ProtoPkgA> {
    const W: u32 = 4;
    function FuncB (
        a: input logic<W>,
    ) -> logic<W> {
        return FuncA::<W, P::N>(a);
    }
}
module ModuleA {
    import PkgB::<PkgA>::*;
    let _a: logic<W> = 0;
}
"#;

    let expect = r#"


package prj_PkgA;
    localparam int unsigned N = 3;
endpackage
package prj___PkgB__PkgA;
    localparam int unsigned W = 4;
    function automatic logic [W-1:0] FuncB(
        input var logic [W-1:0] a
    ) ;
        return __FuncA__W__PkgA_N(a);
    endfunction

    function automatic logic [W-1:0] __FuncA__W__PkgA_N(
        input var logic [W-1:0] a
    ) ;
        return a + prj_PkgA::N;
    endfunction
endpackage
module prj_ModuleA;
    import prj___PkgB__PkgA::*;

    logic [W-1:0] _a; always_comb _a = 0;
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn boolean_literal_as_generic_arg() {
    let code = r#"module ModuleA::<A: lbool> {
    let _a: lbool = A;
}
module ModuleB {
    inst u0: ModuleA::<true> ;
    inst u1: ModuleA::<false>;
}
"#;

    let expect = r#"module prj___ModuleA__true;
    logic _a; always_comb _a = 1'b1;
endmodule
module prj___ModuleA__false;
    logic _a; always_comb _a = 1'b0;
endmodule
module prj_ModuleB;
    prj___ModuleA__true  u0 ();
    prj___ModuleA__false u1 ();
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn import_declaration_with_generic_package() {
    let code = r#"package PkgA::<V: u32> {
  const A: u32 = V;
}
module ModuleA {
  import PkgA::<1>::*;
  const A: u32 = PkgA::<2>::A;
}
"#;

    let expect = r#"package prj___PkgA__1;
    localparam int unsigned A = 1;
endpackage
package prj___PkgA__2;
    localparam int unsigned A = 2;
endpackage
module prj_ModuleA;
    import prj___PkgA__1::*;

    localparam int unsigned A = prj___PkgA__2::A;
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn multiple_import_declaration() {
    // `ModuleA` uses a multi-item brace import, `ModuleB` a single-item one.
    let code = r#"package Pkg {
  type A = logic;
  type B = logic;
  type C = logic;
}
module ModuleA {
  import Pkg::{A, B, C};
  var _a: A;
  var _b: B;
  var _c: C;
}
module ModuleB {
  import Pkg::{A};
  var _a: A;
}
"#;

    // `pkg::{a, b}` expands to a comma-separated SystemVerilog import list and
    // stays flat when it fits within `max_width`; `pkg::{a}` to a single import.
    let expect = r#"package prj_Pkg;
    typedef logic A;
    typedef logic B;
    typedef logic C;
endpackage
module prj_ModuleA;
    import prj_Pkg::A, prj_Pkg::B, prj_Pkg::C;

    A _a;
    B _b;
    C _c;
endmodule
module prj_ModuleB;
    import prj_Pkg::A;

    A _a;
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();
    let ret = emit(&metadata, code);
    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);

    // The list wraps (one item per line, indented) once it no longer fits,
    // like a function-call argument list.
    let expect = r#"package prj_Pkg;
    typedef logic A;
    typedef logic B;
    typedef logic C;
endpackage
module prj_ModuleA;
    import prj_Pkg::A,
        prj_Pkg::B,
        prj_Pkg::C;

    A _a;
    B _b;
    C _c;
endmodule
module prj_ModuleB;
    import prj_Pkg::A;

    A _a;
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let mut metadata = Metadata::create_default("prj").unwrap();
    metadata.format.max_width = 20;
    let ret = emit(&metadata, code);
    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);

    let code = r#"module ModuleA {
    import $sv::Pkg::{A, B};
    var _a: $sv::A;
    var _b: $sv::B;
}
"#;

    let expect = r#"module prj_ModuleA;
    import Pkg::A, Pkg::B;

    A _a;
    B _b;
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();
    let ret = emit(&metadata, code);
    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn bind_declaration() {
    let code = r#"
proto package ProtoPkg {
}

package Pkg::<A_VALUE: u32> for ProtoPkg {
}

module ModuleA::<PKG: ProtoPkg> {}

module ModuleB::<PKG: ProtoPkg> {}

alias module mod = ModuleC::<32>;

module ModuleC::<A_VALUE: u32> {
  alias package pkg = Pkg::<A_VALUE>;

  bind ModuleA::<pkg> <- u: ModuleB::<pkg>;
}
"#;

    let expect = r#"

package prj___Pkg__32;
endpackage

module prj___ModuleA____Pkg__32;
endmodule

module prj___ModuleB____Pkg__32;
endmodule


module prj___ModuleC__32;


    bind prj___ModuleA____Pkg__32 prj___ModuleB____Pkg__32 u ();
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn package_alias_defined_in_module() {
    let code = r#"
proto package a_proto_pkg {
    struct a_struct {
        a: u32,
    }
    const A: a_struct;
}
package a_pkg::<A_VALUE: u32> for a_proto_pkg {
    struct a_struct {
        a: u32,
    }
    const A: a_struct = a_struct'{ a: A_VALUE };
}

proto package b_proto_pkg {
    const B: u32;
}
package b_pkg::<B_VALUE: u32> for b_proto_pkg {
    const B: u32 = B_VALUE;
}

module c_module::<PKG: b_proto_pkg> {
}

module d_module::<A_PKG: a_proto_pkg> {
    import A_PKG::*;
    alias package B_PKG = b_pkg::<A.a>;
    inst u: c_module::<B_PKG>;
}

alias package A_PKG    = a_pkg::<32>;
alias module  D_MODULE = d_module::<A_PKG>;
"#;

    let expect = r#"

package prj___a_pkg__32;
    typedef struct packed {
        int unsigned a;
    } a_struct;
    localparam a_struct A = a_struct'{a: 32};
endpackage


package prj___b_pkg____a_pkg__32_A_a;
    localparam int unsigned B = prj___a_pkg__32::A.a;
endpackage

module prj___c_module____b_pkg____a_pkg__32_A_a;
endmodule

module prj___d_module____a_pkg__32;
    import prj___a_pkg__32::*;



    prj___c_module____b_pkg____a_pkg__32_A_a u ();
endmodule


//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn package_alias_defined_in_package() {
    let code = r#"
proto package a_proto_pkg {
    const A_TYPE: type;
}
package a_pkg::<a_type: type> for a_proto_pkg {
    const A_TYPE: type = a_type;
}
proto package b_proto_pkg {
    alias package A_PKG: a_proto_pkg;
}
package b_pkg::<a_type: type> for b_proto_pkg {
    alias package A_PKG = a_pkg::<a_type>;
}
module c_module::<B_PKG: b_proto_pkg> {
    import B_PKG::*;
    let _d: B_PKG::A_PKG::A_TYPE = 0;
    let _e: A_PKG::A_TYPE        = 0;
}
alias package B_PKG    = b_pkg::<lbool>;
alias module  C_MODULE = c_module::<B_PKG>;
"#;

    let expect = r#"

package prj___a_pkg__lbool;
    typedef logic a_type;
    localparam type A_TYPE = logic;
endpackage


package prj___b_pkg__lbool;
    typedef logic a_type;


endpackage
module prj___c_module____b_pkg__lbool;
    import prj___b_pkg__lbool::*;

    prj___a_pkg__lbool::A_TYPE _d; always_comb _d = 0;
    prj___a_pkg__lbool::A_TYPE _e; always_comb _e = 0;
endmodule


//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);

    let code = r#"
package a_pkg::<W: p32> {
    type T = logic<W>;
}
package b_pkg::<W: p32> {
    function func(w: input p32) -> p32 {
        return w;
    }

    type T = logic<func(W)>;

    gen AW: p32 = $bits(T);
    alias package a = a_pkg::<AW>;
}
package c_pkg {
    alias package b = b_pkg::<8>;
    type T = b::a::T;
}
"#;

    let expect = r#"package prj___a_pkg__8;
    typedef logic [8-1:0] T;
endpackage
package prj___b_pkg__8;
    function automatic int unsigned func(
        input var int unsigned w
    ) ;
        return w;
    endfunction

    typedef logic [func(8)-1:0] T;



endpackage
package prj_c_pkg;


    typedef prj___a_pkg__8::T T;
endpackage
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);

    let code = r#"
proto package a_proto_pkg {
    type addr_t;
    type data_t;
}
package a_pkg::<AW: u32, DW: u32> for a_proto_pkg {
    type addr_t = logic<AW>;
    type data_t = logic<DW>;
}
interface b_if::<PKG: a_proto_pkg> {
    import PKG::*;
    var addr: addr_t;
    var data: data_t;
    modport mp {
        ..input
    }
}
package c_pkg {
    const ADDR_WIDTH: u32 = 16;
    const DATA_WIDTH: u32 = 32;
    alias package a_16_32_pkg = a_pkg::<ADDR_WIDTH, DATA_WIDTH>;
}
module d_module (
    a: modport b_if::<a_16_32_pkg>::mp,
) {
    import c_pkg::a_16_32_pkg;
}
"#;

    let expect = r#"

package prj___a_pkg__c_pkg_ADDR_WIDTH__c_pkg_DATA_WIDTH;
    typedef logic [prj_c_pkg::ADDR_WIDTH-1:0] addr_t;
    typedef logic [prj_c_pkg::DATA_WIDTH-1:0] data_t;
endpackage
interface prj___b_if____a_pkg__c_pkg_ADDR_WIDTH__c_pkg_DATA_WIDTH;
    import prj___a_pkg__c_pkg_ADDR_WIDTH__c_pkg_DATA_WIDTH::*;
    prj___a_pkg__c_pkg_ADDR_WIDTH__c_pkg_DATA_WIDTH::addr_t addr;
    prj___a_pkg__c_pkg_ADDR_WIDTH__c_pkg_DATA_WIDTH::data_t data;
    modport mp (
        input addr,
        input data
    );
endinterface
package prj_c_pkg;
    localparam int unsigned ADDR_WIDTH = 16;
    localparam int unsigned DATA_WIDTH = 32;


endpackage
module prj_d_module

(
    prj___b_if____a_pkg__c_pkg_ADDR_WIDTH__c_pkg_DATA_WIDTH.mp a
);

endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn interface_alias_defined_in_package() {
    let code = r#"
proto package a_proto_pkg {
    const W: p32;
}
package a_pkg::<w: p32> for a_proto_pkg {
    const W: p32 = w;
}
interface a_if::<pkg: a_proto_pkg> {
    var a: logic<pkg::W>;
    modport mp {
        a: output,
    }
}
package b_pkg::<W: p32> {
    alias package   apkg = a_pkg::<W>;
    alias interface aif  = a_if::<apkg>;
}
module module_b (
    aif: modport b_pkg::<8>::aif::mp,
) {
    assign aif.a = 0;
}
"#;

    let expect = r#"

package prj___a_pkg__8;
    localparam int unsigned W = 8;
endpackage
interface prj___a_if____a_pkg__8;
    logic [prj___a_pkg__8::W-1:0] a;
    modport mp (
        output a
    );
endinterface
package prj___b_pkg__8;



endpackage
module prj_module_b (
    prj___a_if____a_pkg__8.mp aif
);
    always_comb aif.a = 0;
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn function_call_via_generic_interface() {
    let code = r#"module ModuleA (
    a_if: interface::slave,
) {
    let _b: logic = 0;
    let _c: logic = 1;
    let _d: logic = a_if.func_a(_b, _c);
}
"#;

    let expect = r#"module prj_ModuleA (
    interface.slave a_if
);
    logic _b; always_comb _b = 0;
    logic _c; always_comb _c = 1;
    logic _d; always_comb _d = a_if.func_a(_b, _c);
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn emit_comment() {
    let code = r#"module ModuleA {
    // /*
    let _a: u32 = 0;
    // */
}
"#;

    let expect = r#"module prj_ModuleA;
    // /*
    int unsigned _a; always_comb _a = 0;
    // */
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn local_concatenation_assignment_in_always_ff() {
    let code = r#"module ModuleA (
    clk: input clock,
    data: input logic<8>,
    result: output logic<8>,
) {
    struct Nibbles {
        hi: logic<4>,
        lo: logic<4>,
    }

    var reg_hi: logic<4>;
    var reg_lo: logic<4>;

    always_ff {
        var hi: logic<4>;
        var lo: logic<4>;
        var parts: logic<4>[2];
        var nibbles: Nibbles;
        {hi, lo} = data;
        {parts[0], parts[1]} = data;
        {nibbles.hi, nibbles.lo} = data;
        {reg_hi, reg_lo} = data;
        result = {lo, hi};
    }
}
"#;

    let expect = r#"module prj_ModuleA (
    input  var logic         clk   ,
    input  var logic [8-1:0] data  ,
    output var logic [8-1:0] result
);
    typedef struct packed {
        logic [4-1:0] hi;
        logic [4-1:0] lo;
    } Nibbles;

    logic [4-1:0] reg_hi;
    logic [4-1:0] reg_lo;

    always_ff @ (posedge clk) begin
        logic   [4-1:0] hi                          ;
        logic   [4-1:0] lo                          ;
        logic   [4-1:0] parts                    [2];
        Nibbles         nibbles                     ;
        {hi, lo}                 =  data;
        {parts[0], parts[1]}     =  data;
        {nibbles.hi, nibbles.lo} =  data;
        {reg_hi, reg_lo}         <= data;
        result                   <= {lo, hi};
    end
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();
    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn local_concatenation_assignment_in_nested_statement_block() {
    let code = r#"module ModuleA (
    clk: input clock,
    data: input logic<8>,
    result: output logic<8>,
) {
    var reg_hi: logic<4>;
    var reg_lo: logic<4>;

    always_ff {
        if data[0] {
            var hi: logic<4>;
            var lo: logic<4>;
            {hi, lo} = data;
            {reg_hi, reg_lo} = {lo, hi};
        } else {
            for _i in 0..2 {
                var hi: logic<4>;
                var lo: logic<4>;
                {hi, lo} = data;
                result = {hi, lo};
            }
        }
    }
}
"#;

    let expect = r#"module prj_ModuleA (
    input  var logic         clk   ,
    input  var logic [8-1:0] data  ,
    output var logic [8-1:0] result
);
    logic [4-1:0] reg_hi;
    logic [4-1:0] reg_lo;

    always_ff @ (posedge clk) begin
        if (data[0]) begin
            logic [4-1:0] hi              ;
            logic [4-1:0] lo              ;
            {hi, lo}         =  data;
            {reg_hi, reg_lo} <= {lo, hi};
        end else begin
            for (int _i = 0; _i < 2; _i++) begin
                logic [4-1:0] hi      ;
                logic [4-1:0] lo      ;
                {hi, lo} =  data;
                result   <= {hi, lo};
            end
        end
    end
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();
    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn nested_concatenation() {
    let code = r#"module ModuleA {
    let _a: u32 = {1'b1};
    let _b: u32 = {{1'b1}};
    let _c: u32 = {{{1'b1}}};
    let _d: u32 = {1'b1 repeat 0, 1'b1};
    let _e: u32 = {{{1'b1}} repeat 0, 1'b1};
    let _f: u32 = {{{1'b1} repeat 0}, {1'b1}};
    let _g: u32 = {{{{{1'b1}} repeat 0}}, {{1'b1}}};
    let _h: u32 = {1'b1, {1'b1 repeat 0}};
    let _i: u32 = {1'b1, {{1'b1} repeat 0}};
}
"#;

    let expect = r#"module prj_ModuleA;
    int unsigned _a; always_comb _a = {1'b1};
    int unsigned _b; always_comb _b = {1'b1};
    int unsigned _c; always_comb _c = {1'b1};
    int unsigned _d; always_comb _d = {{0{1'b1}}, 1'b1};
    int unsigned _e; always_comb _e = {{0{{1'b1}}}, 1'b1};
    int unsigned _f; always_comb _f = {{0{{1'b1}}}, {1'b1}};
    int unsigned _g; always_comb _g = {{0{{1'b1}}}, {1'b1}};
    int unsigned _h; always_comb _h = {1'b1, {0{1'b1}}};
    int unsigned _i; always_comb _i = {1'b1, {0{{1'b1}}}};
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn array_notation() {
    let code = r#"module ModuleA {
    const W: u32 = 8;
    var _a: logic<W>[W];
    var _b: logic<W+1>[W+1];
}
"#;

    let expect = r#"module prj_ModuleA;
    localparam int unsigned               W          = 8;
    logic        [W-1:0]       _a [W]    ;
    logic        [(W + 1)-1:0] _b [W + 1];
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn no_vertical_align() {
    let code = r#"module ModuleA {
    let _a: u32 = if true ? if true ? 1 : 2 : 3;
}
"#;

    let expect = r#"module prj_ModuleA;
    int unsigned _a; always_comb _a = ((1'b1) ? (
        ((1'b1) ? (
            1
        ) : (
            2
        ))
    ) : (
        3
    ));
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let mut metadata = Metadata::create_default("prj").unwrap();
    metadata.format.vertical_align = false;
    metadata.format.max_width = 20;

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn case_statement() {
    let code = r#"
module ModuleA {
    const A: bit   = 0;
    const B: u32   = 1;
    const C: logic = 2;

    var _a: u32;
    var _b: u32;
    var _c: u32;

    always_comb {
        case 0 {
            A      : _a = 0;
            B      : _a = 1;
            2      : _a = 2;
            A + 1  : _a = 3;
            B - 1  : _a = 4;
            default: _a = 5;
        }

        case 1 {
            A      : _b = 0;
            B      : _b = 1;
            C      : _b = 2;
            3      : _b = 3;
            default: _b = 4;
        }

        case 2 {
            A      : _c = 0;
            B      : _c = 1;
            2      : _c = 2;
            3..=4  : _c = 3;
            default: _c = 4;
        }
    }
}
"#;

    let expect = r#"module prj_ModuleA;
    localparam bit          A = 0;
    localparam int unsigned B = 1;
    localparam logic        C = 2;

    int unsigned _a;
    int unsigned _b;
    int unsigned _c;

    always_comb begin
        case (0)
            A      : _a = 0;
            B      : _a = 1;
            2      : _a = 2;
            A + 1  : _a = 3;
            B - 1  : _a = 4;
            default: _a = 5;
        endcase

        case (1) inside
            A      : _b = 0;
            B      : _b = 1;
            C      : _b = 2;
            3      : _b = 3;
            default: _b = 4;
        endcase

        case (2) inside
            A      : _c = 0;
            B      : _c = 1;
            2      : _c = 2;
            [3:4  ]: _c = 3;
            default: _c = 4;
        endcase
    end
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn case_expression() {
    let code = r#"
module ModuleA {
    const A: bit   = 0;
    const B: u32   = 1;
    const C: logic = 2;

    var x: logic<2>;

    let _a: u32 = case x {
        A      : 0,
        B, 2   : 1,
        A + 1  : 2,
        default: 3,
    };

    let _b: u32 = case x {
        A      : 0,
        B, C   : 1,
        3      : 2,
        default: 3,
    };

    let _c: u32 = case x {
        A      : 0,
        2'b1x  : 1,
        default: 2,
    };

    let _d: u32 = case x {
        A      : 0,
        B      : 1,
        2..=3  : 2,
        default: 3,
    };
}
"#;

    let expect = r#"module prj_ModuleA;
    localparam bit          A = 0;
    localparam int unsigned B = 1;
    localparam logic        C = 2;

    logic [2-1:0] x;

    int unsigned _a; always_comb _a = (((x) == (A)) ? (
        0
    ) : ((x) == (B)) ? (
        1
    ) : ((x) == (2)) ? (
        1
    ) : ((x) == (A + 1)) ? (
        2
    ) : (
        3
    ));

    int unsigned _b; always_comb _b = (((x) ==? (A)) ? (
        0
    ) : ((x) ==? (B)) ? (
        1
    ) : ((x) ==? (C)) ? (
        1
    ) : ((x) ==? (3)) ? (
        2
    ) : (
        3
    ));

    int unsigned _c; always_comb _c = (((x) ==? (A)) ? (
        0
    ) : ((x) ==? (2'b1x)) ? (
        1
    ) : (
        2
    ));

    int unsigned _d; always_comb _d = (((x) ==? (A)) ? (
        0
    ) : ((x) ==? (B)) ? (
        1
    ) : ((x) inside {[2:3]}) ? (
        2
    ) : (
        3
    ));
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn emit_global_function() {
    let code = r#"
function func::<A: u32>() -> u32 {
    return A;
}
module ModuleA #(
    param A: u32 = 0,
) {
    let _a: u32 = func::<A>();
}
"#;

    let expect = r#"

module prj_ModuleA #(
    parameter int unsigned A = 0
);
    int unsigned _a; always_comb _a = __func__A();

    function automatic int unsigned __func__A() ;
        return A;
    endfunction
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);

    let code = r#"
    function func_ab::<W: u32>(
        a: input logic<W>,
        b: input logic<W>,
    ) -> logic<W> {
        return a + b;
    }
    function func_abc::<W: u32, C: u32> (
        a: input logic<W>,
        b: input logic<W>,
    ) -> logic<W> {
        const C_VALUE: bit<W> = C;
        return func_ab::<W>(a, b) + C_VALUE;
    }
    module ModuleA #(
        param WIDTH: u32 = 8,
    )(
        a: input  logic<WIDTH>,
        b: input  logic<WIDTH>,
        c: output logic<WIDTH>,
    ) {
        assign d = func_abc::<WIDTH, 2>(a, b);
    }
    "#;

    let expect = r#"


module prj_ModuleA #(
    parameter int unsigned WIDTH = 8
) (
    input  var logic [WIDTH-1:0] a,
    input  var logic [WIDTH-1:0] b,
    output var logic [WIDTH-1:0] c
);
    assign d = __func_abc__WIDTH__2(a, b);

    function automatic logic [WIDTH-1:0] __func_ab__WIDTH(
        input var logic [WIDTH-1:0] a,
        input var logic [WIDTH-1:0] b
    ) ;
        return a + b;
    endfunction
    function automatic logic [WIDTH-1:0] __func_abc__WIDTH__2(
        input var logic [WIDTH-1:0] a,
        input var logic [WIDTH-1:0] b
    ) ;
        localparam bit [WIDTH-1:0] C_VALUE = 2;
        return __func_ab__WIDTH(a, b) + C_VALUE;
    endfunction
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);

    let code = r#"
function func_a::<A: u32> -> u32 {
    return A;
}
package Pkg::<A: u32> {
    const B: u32 = A;
    function func_b() -> u32 {
        return func_a::<B>();
    }
}
module ModuleA {
    let _a: u32 = Pkg::<1>::func_b();
}
"#;

    let expect = r#"

package prj___Pkg__1;
    localparam int unsigned B = 1;
    function automatic int unsigned func_b() ;
        return __func_a__B();
    endfunction

    function automatic int unsigned __func_a__B;
        return B;
    endfunction
endpackage
module prj_ModuleA;
    int unsigned _a; always_comb _a = prj___Pkg__1::func_b();
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);

    let code = r#"
function func_a::<A: u32> -> u32 {
    return A;
}
package Pkg::<A: u32> {
    function func_b::<B: u32>() -> u32 {
        return func_a::<A>() + B;
    }
}
module ModuleA {
    let _a: u32 = Pkg::<1>::func_b::<2>();
}
"#;

    let expect = r#"

package prj___Pkg__1;
    function automatic int unsigned __func_b__2() ;
        return __func_a__1() + 2;
    endfunction

    function automatic int unsigned __func_a__1;
        return 1;
    endfunction
endpackage
module prj_ModuleA;
    int unsigned _a; always_comb _a = prj___Pkg__1::__func_b__2();
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);

    let code = r#"
function func_a::<V: u32, T: type> -> T {
    return V as T;
}
function func_b::<V: u32, T: type> -> T {
    return func_a::<V, T>();
}
module ModuleA::<T: type> #(
    param V: u32 = 1,
) {
    const A: bbool = func_b::<V, bbool>();
    const B: T     = func_b::<V, T>();
}
module ModuleB::<T: type> #(
    param V: u32 = 1,
) {
    const A: bbool = func_b::<V, bbool>();
    const B: T     = func_b::<V, T>();
}
module ModuleC {
    inst u0: ModuleB::<i16>;
    inst u1: ModuleB::<i32>;
}
"#;

    let expect = r#"



module prj___ModuleB__i16 #(
    parameter int unsigned V = 1
);
    typedef shortint T;
    localparam bit A = __func_b__V__bbool();
    localparam shortint B = __func_b__V__i16();

    function automatic bit __func_a__V__bbool;
        typedef bit T;
        return T'(V);
    endfunction
    function automatic shortint __func_a__V__i16;
        typedef shortint T;
        return T'(V);
    endfunction
    function automatic bit __func_b__V__bbool;
        typedef bit T;
        return __func_a__V__bbool();
    endfunction
    function automatic shortint __func_b__V__i16;
        typedef shortint T;
        return __func_a__V__i16();
    endfunction
endmodule
module prj___ModuleB__i32 #(
    parameter int unsigned V = 1
);
    typedef int T;
    localparam bit A = __func_b__V__bbool();
    localparam int B = __func_b__V__i32();

    function automatic bit __func_a__V__bbool;
        typedef bit T;
        return T'(V);
    endfunction
    function automatic int __func_a__V__i32;
        typedef int T;
        return T'(V);
    endfunction
    function automatic bit __func_b__V__bbool;
        typedef bit T;
        return __func_a__V__bbool();
    endfunction
    function automatic int __func_b__V__i32;
        typedef int T;
        return __func_a__V__i32();
    endfunction
endmodule
module prj_ModuleC;
    prj___ModuleB__i16 u0 ();
    prj___ModuleB__i32 u1 ();
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);

    let code = r#"
function count_ones::<N: p32> (
    x: input logic<N>,
) -> logic<8> {
    var n: logic<8>;
    n = 0;
    for i in 0..N {
        if x[i] == 1 {
            n = n + 1;
        }
    }
    return n;
}
function helper (
    x: input logic<16>,
) -> logic<8> {
    return count_ones::<16>(x);
}
module User (
    i_x: input  logic<16>,
    o_n: output logic<8> ,
) {
    always_comb {
        o_n = helper(i_x);
    }
}
    "#;

    let expect = r#"


module prj_User (
    input  var logic [16-1:0] i_x,
    output var logic [8-1:0]  o_n
);
    always_comb begin
        o_n = helper(i_x);
    end

    function automatic logic [8-1:0] __count_ones__16(
        input var logic [16-1:0] x
    ) ;
        logic [8-1:0] n;
        n = 0;
        for (int i = 0; i < 16; i++) begin
            if (x[i] == 1) begin
                n = n + 1;
            end
        end
        return n;
    endfunction
    function automatic logic [8-1:0] helper(
        input var logic [16-1:0] x
    ) ;
        return __count_ones__16(x);
    endfunction
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn gen_declaration() {
    let code = r#"
    module ModuleA::<W: u32, T: type> (
        a: input logic<W>,
        b: input T       ,
    ) {}
    module ModuleB::<A: u32, B: u32, C: u32, D: u32> {
        gen WIDTH_A: u32  = $clog2(A + B);
        gen TYPE_A : u32  = logic<WIDTH_A>;
        gen TYPE_B : type = logic<C, D>;

        let a: TYPE_A = '0;
        let b: TYPE_B = '0;

        inst u: ModuleA::<WIDTH_A, TYPE_B> (
            a: a,
            b: a,
        );
    }
    module ModuleC {
        inst u: ModuleB::<1, 2, 3, 4>;
    }
    "#;

    let expect = r#"module prj___ModuleA__2__logic_3_4 (
    input var logic [2-1:0]        a,
    input var logic [3-1:0][4-1:0] b
);
    typedef logic [3-1:0][4-1:0] T;
endmodule
module prj___ModuleB__1__2__3__4;



    typedef logic [3-1:0][4-1:0] TYPE_B;

    logic [2-1:0]        a; always_comb a = '0;
    logic [3-1:0][4-1:0] b; always_comb b = '0;

    prj___ModuleA__2__logic_3_4 u (
        .a (a),
        .b (a)
    );
endmodule
module prj_ModuleC;
    prj___ModuleB__1__2__3__4 u ();
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = if cfg!(windows) {
        emit(&metadata, code).replace("\r\n", "\n")
    } else {
        emit(&metadata, code)
    };

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);

    let code = r#"
module ModuleA {
    function func::<N: u32> {
        gen W: u32 = N;
        var a: u32;
        a = 0 as W;
    }
    always_comb {
        func::<8>();
    }
}
    "#;

    let expect = r#"module prj_ModuleA;
    function automatic void __func__8;

        int unsigned a;
        a = 8'(0);
    endfunction
    always_comb begin
        __func__8();
    end
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = if cfg!(windows) {
        emit(&metadata, code).replace("\r\n", "\n")
    } else {
        emit(&metadata, code)
    };

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);

    let code = r#"
module ModuleA {
    gen TA: type = logic<8>;
    gen TB: type = logic<16, 8>;
    let _a: TA<16> = 0;
    let _b: TB<32> = 0;
}
"#;

    let expect = r#"module prj_ModuleA;
    typedef logic [8-1:0] TA;
    typedef logic [16-1:0][8-1:0] TB;
    logic [16-1:0][8-1:0]         _a; always_comb _a = 0;
    logic [32-1:0][16-1:0][8-1:0] _b; always_comb _b = 0;
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = if cfg!(windows) {
        emit(&metadata, code).replace("\r\n", "\n")
    } else {
        emit(&metadata, code)
    };

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn imported_alias_package() {
    let code = r#"
package a_pkg::<a: u32> {
    const A: u32 = a;
}
package b_pkg::<b: u32> {
    alias package a = a_pkg::<b>;
}
module c_module {
    import b_pkg::<32>::a;
    import a::*;
    const C: u32 = A;
}
"#;

    let expect = r#"package prj___a_pkg__32;
    localparam int unsigned A = 32;
endpackage
package prj___b_pkg__32;


endpackage
module prj_c_module;

    import prj___a_pkg__32::*;


    localparam int unsigned C = A;
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = if cfg!(windows) {
        emit(&metadata, code).replace("\r\n", "\n")
    } else {
        emit(&metadata, code)
    };

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);

    let code = r#"
proto package a_proto_pkg {
    const A: u32;
}
package a_pkg::<a: u32> for a_proto_pkg {
    const A: u32 = a;
}
proto package b_proto_pkg {
    alias package a: a_proto_pkg;
}
package b_pkg::<b: u32> for b_proto_pkg {
    alias package a = a_pkg::<b>;
}
module c_module::<pkg: b_proto_pkg> {
    import pkg::*;
    import a::*;
    const C: u32 = A;
}
module d_module::<pkg: b_proto_pkg> {
    import pkg::*;
    import a::A;
    const D: u32 = A;
}
module e_module {
    inst u0: c_module::<b_pkg::<32>>;
    inst u1: d_module::<b_pkg::<32>>;
}
"#;

    let expect = r#"

package prj___a_pkg__32;
    localparam int unsigned A = 32;
endpackage


package prj___b_pkg__32;


endpackage
module prj___c_module____b_pkg__32;
    import prj___b_pkg__32::*;
    import prj___a_pkg__32::*;


    localparam int unsigned C = prj___a_pkg__32::A;
endmodule
module prj___d_module____b_pkg__32;
    import prj___b_pkg__32::*;
    import prj___a_pkg__32::A;


    localparam int unsigned D = prj___a_pkg__32::A;
endmodule
module prj_e_module;
    prj___c_module____b_pkg__32 u0 ();
    prj___d_module____b_pkg__32 u1 ();
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = if cfg!(windows) {
        emit(&metadata, code).replace("\r\n", "\n")
    } else {
        emit(&metadata, code)
    };

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn bare_component_import_suppressed() {
    // SystemVerilog `import` only accepts `package::*` or `package::item`; a
    // bare component import (package/module/interface or a generic instance)
    // is invalid SV, and unnecessary because references through it are
    // emitted as fully qualified paths.
    let code = r#"
package PkgA {
    const A: u32 = 1;
    struct S {
        x: logic<A>,
    }
}
package PkgG::<W: u32> {
    const C: u32 = W;
}
interface IfA {
    var v: logic<8>;
}
module ModA {
    var _y: logic<8>;
    assign _y = 0;
}
module top {
    import PkgA;
    import PkgG;
    import IfA;
    import ModA;
    inst u0: IfA;
    inst u1: ModA;
    var s: PkgA::S;
    const X: u32 = PkgG::<8>::C;
    assign u0.v = 0;
    assign s.x = PkgA::A;
}
"#;

    let expect = r#"package prj_PkgA;
    localparam int unsigned A = 1;
    typedef struct packed {
        logic [A-1:0] x;
    } S;
endpackage
package prj___PkgG__8;
    localparam int unsigned C = 8;
endpackage
interface prj_IfA;
    logic [8-1:0] v;
endinterface
module prj_ModA;
    logic [8-1:0] _y;
    always_comb _y = 0;
endmodule
module prj_top;








    prj_IfA      u0   ();
    prj_ModA     u1   ();
    prj_PkgA::S  s   ;
    localparam int unsigned X    = prj___PkgG__8::C;
    always_comb u0.v = 0;
    always_comb s.x  = prj_PkgA::A;
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();
    let ret = emit(&metadata, code);
    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[track_caller]
fn emit_with_default(code: &str) -> String {
    let metadata = Metadata::create_default("prj").unwrap();
    emit(&metadata, code)
}

#[test]
fn proto_package_import_suppressed() {
    // A proto package import is a bare component import; it has no
    // SystemVerilog form and references through it are emitted as fully
    // qualified paths.
    let code = r#"
proto package ProtoPkg {
    const WIDTH: u32;
}
package Impl for ProtoPkg {
    const WIDTH: u32 = 8;
}
module top {
    import prj::ProtoPkg;
    var x: logic<Impl::WIDTH>;
    assign x = 0;
}
"#;

    let ret = emit_with_default(code);
    assert!(
        !ret.contains("import prj_ProtoPkg;"),
        "proto package import must not be emitted: {ret}"
    );
}

#[test]
fn project_scope_function_import_suppressed() {
    // SystemVerilog `import` requires a package qualifier. A project-scope
    // function has no package in its emitted form, so its import is dropped;
    // the function is already available at the use site.
    let code = r#"
function project_func::<W: u32> (value: input logic<W>) -> logic<W> {
    return value;
}
module M {
    import prj::project_func;
    var r: logic<8>;
    assign r = project_func::<8>(8'd1);
}
"#;

    let ret = emit_with_default(code);
    assert!(
        !ret.contains("import prj_project_func;"),
        "project-scope function import must not be emitted: {ret}"
    );
    assert!(
        ret.contains("__project_func__8"),
        "function must be emitted: {ret}"
    );
}

#[test]
fn project_qualified_global_function_call_matches_definition() {
    let code = r#"
function global_func() -> u32 {
    return 2;
}
module M {
    var value: u32;
    assign value = prj::global_func();
}
"#;

    let ret = emit_with_default(code);
    assert!(
        ret.contains("always_comb value = global_func();"),
        "spelling the own project must not add a prefix: {ret}"
    );
    assert!(
        ret.contains("function automatic int unsigned global_func()"),
        "the call and definition must use the same name: {ret}"
    );
}

#[test]
fn dependency_global_function_reference_uses_local_name() {
    let code = r#"
function global_func() -> u32 {
    return 2;
}
module M {
    var value: u32;
    assign value = global_func();
}
"#;

    let metadata = Metadata::create_default("root").unwrap();
    let ret = emit_project(&metadata, "dep", code);
    assert!(
        ret.contains("always_comb value = global_func();"),
        "a dependency must use its local function name: {ret}"
    );
    assert!(
        ret.contains("function automatic int unsigned global_func()"),
        "the call and definition must use the same name: {ret}"
    );
    assert!(
        !ret.contains("dep_global_func()"),
        "a dependency must not qualify its own function: {ret}"
    );
}

#[test]
fn copied_dependency_global_function_qualifies_nested_calls() {
    let dependency = r#"
pub function outer_func() -> u32 {
    return inner_func();
}
pub function inner_func() -> u32 {
    return 2;
}
"#;
    let root = r#"
module M {
    import dep::outer_func;
    var value: u32;
    assign value = outer_func();
}
"#;

    let metadata = Metadata::create_default("root").unwrap();
    let ret = emit_projects(&metadata, &[("dep", dependency), ("root", root)]);
    assert!(
        ret.contains("always_comb value = dep_outer_func();"),
        "a copied dependency function must be called with its project prefix: {ret}"
    );
    assert!(
        ret.contains("return dep_inner_func();"),
        "nested dependency calls must match their copied definitions: {ret}"
    );
    assert!(
        ret.contains("function automatic int unsigned dep_inner_func()"),
        "the nested function definition must retain its project prefix: {ret}"
    );
}

#[test]
fn copied_global_function_qualifies_arguments_invisible_from_caller() {
    // Both projects have `cfg_pkg`. The one named in a function of `dep` is
    // not visible from `M`, which the function is copied into.
    let dependency = r#"
pub package cfg_pkg {
    const W: u32 = 8;
    type data_t = logic<8>;
}
pub function inner::<W: u32, T: type> (x: input logic<32>) -> logic<32> {
    var t: T;
    t = x as T;
    return t + W;
}
pub function relay::<W: u32, T: type> (x: input logic<32>) -> logic<32> {
    return inner::<W, T>(x);
}
pub function plain (x: input logic<32>) -> logic<32> {
    return inner::<cfg_pkg::W, cfg_pkg::data_t>(x);
}
pub function plain_relay (x: input logic<32>) -> logic<32> {
    return relay::<cfg_pkg::W, cfg_pkg::data_t>(x);
}
"#;
    let root = |a: &str, b: &str| {
        format!(
            r#"
package cfg_pkg {{
    const W: u32 = 4;
    type data_t = logic<4>;
}}
module M (
    x: input  logic<32>,
    a: output logic<32>,
    b: output logic<32>,
) {{
    assign a = dep::{a}::<cfg_pkg::W, cfg_pkg::data_t>(x);
    assign b = dep::{b}(x);
}}
"#
        )
    };

    let metadata = Metadata::create_default("root").unwrap();
    let local = "cfg_pkg_W__cfg_pkg_data_t";
    let foreign = "dep_cfg_pkg_W__dep_cfg_pkg_data_t";

    for (a, b) in [("inner", "plain"), ("relay", "plain_relay")] {
        let ret = emit_projects(&metadata, &[("dep", dependency), ("root", &root(a, b))]);
        assert!(
            ret.contains(&format!("always_comb a = dep___{a}__{local}(x);")),
            "{ret}"
        );
        assert!(
            ret.contains(&format!("return dep___{a}__{foreign}(x);")),
            "{ret}"
        );
        for (args, package) in [(local, "root_cfg_pkg"), (foreign, "dep_cfg_pkg")] {
            let head = format!("function automatic logic [32-1:0] dep___inner__{args}(");
            assert_eq!(ret.matches(&head).count(), 1, "{head}\n{ret}");
            let body = ret.split(&head).nth(1).unwrap();
            let body = body.split("endfunction").next().unwrap();
            assert!(body.contains(&format!("{package}::data_t t;")), "{ret}");
            assert!(body.contains(&format!("return t + {package}::W;")), "{ret}");
            if a == "relay" {
                let head = format!("function automatic logic [32-1:0] dep___relay__{args}(");
                assert_eq!(ret.matches(&head).count(), 1, "{head}\n{ret}");
                let body = ret.split(&head).nth(1).unwrap();
                let body = body.split("endfunction").next().unwrap();
                assert!(
                    body.contains(&format!("return dep___inner__{args}(x);")),
                    "{ret}"
                );
            }
        }
    }
}

#[test]
fn copied_global_function_keeps_arguments_visible_from_caller() {
    // https://github.com/veryl-lang/veryl/issues/3885
    let dependency = r#"
pub function inner::<N: p32, T: type> (sel: input logic<N>, data: input T) -> T {
    return if sel[0] ? data : 0 as T;
}
pub function outer::<N: p32, T: type> (sel: input logic<N>, data: input T) -> T {
    return inner::<N, T>(sel, data);
}
"#;
    let root = r#"
package repro_pkg {
    type data_t = logic<8>;
}
module M (
    sel : input  logic<4>         ,
    data: input  repro_pkg::data_t,
    o   : output repro_pkg::data_t,
) {
    assign o = dep::outer::<4, repro_pkg::data_t>(sel, data);
}
"#;

    let metadata = Metadata::create_default("root").unwrap();
    let ret = emit_projects(&metadata, &[("dep", dependency), ("root", root)]);
    for expect in [
        "always_comb o = dep___outer__4__repro_pkg_data_t(sel, data);",
        "return dep___inner__4__repro_pkg_data_t(sel, data);",
        "dep___outer__4__repro_pkg_data_t(\n",
        "dep___inner__4__repro_pkg_data_t(\n",
    ] {
        assert!(ret.contains(expect), "{expect}\n{ret}");
    }

    // The functions are copied into the package declaring `W`.
    let code = r#"
function inner::<W: u32> (x: input logic<W>) -> logic<W> {
    return x;
}
function outer::<W: u32> (x: input logic<W>) -> logic<W> {
    return inner::<W>(x);
}
package Pkg::<N: u32> {
    const W: u32 = N;
    function func (x: input logic<W>) -> logic<W> {
        return outer::<W>(x);
    }
}
module M (
    x: input  logic<4>,
    o: output logic<4>,
) {
    assign o = Pkg::<4>::func(x);
}
"#;

    let ret = emit_with_default(code);
    for expect in [
        "return __outer__W(x);",
        "return __inner__W(x);",
        "function automatic logic [W-1:0] __outer__W(",
        "function automatic logic [W-1:0] __inner__W(",
    ] {
        assert!(ret.contains(expect), "{expect}\n{ret}");
    }
}

#[test]
fn copied_global_function_fills_default_arguments() {
    // `relay` leaves `T` of `inner` to its default, which names `cfg_pkg` of
    // `dep`, not the one visible from `M`.
    let dependency = r#"
pub package cfg_pkg {
    const W: u32 = 8;
    type data_t = logic<8>;
}
pub function inner::<W: u32, T: type = cfg_pkg::data_t> (x: input logic<32>) -> logic<32> {
    var t: T;
    t = x as T;
    return t + W;
}
pub function relay::<W: u32 = cfg_pkg::W> (x: input logic<32>) -> logic<32> {
    return inner::<W>(x);
}
"#;
    let root = r#"
package cfg_pkg {
    const W: u32 = 4;
    type data_t = logic<4>;
}
module M (
    x: input  logic<32>,
    a: output logic<32>,
    b: output logic<32>,
) {
    assign a = dep::relay::<>(x);
    assign b = dep::relay::<cfg_pkg::W>(x);
}
"#;

    let metadata = Metadata::create_default("root").unwrap();
    let ret = emit_projects(&metadata, &[("dep", dependency), ("root", root)]);
    for expect in [
        "always_comb a = dep___relay__dep_cfg_pkg_W(x);",
        "always_comb b = dep___relay__cfg_pkg_W(x);",
        "return dep___inner__dep_cfg_pkg_W__dep_cfg_pkg_data_t(x);",
        "return dep___inner__cfg_pkg_W__dep_cfg_pkg_data_t(x);",
    ] {
        assert!(ret.contains(expect), "{expect}\n{ret}");
    }
    for (args, package) in [
        ("dep_cfg_pkg_W__dep_cfg_pkg_data_t", "dep_cfg_pkg"),
        ("cfg_pkg_W__dep_cfg_pkg_data_t", "root_cfg_pkg"),
    ] {
        let head = format!("function automatic logic [32-1:0] dep___inner__{args}(");
        assert_eq!(ret.matches(&head).count(), 1, "{head}\n{ret}");
        let body = ret.split(&head).nth(1).unwrap();
        let body = body.split("endfunction").next().unwrap();
        assert!(body.contains("dep_cfg_pkg::data_t t;"), "{ret}");
        assert!(body.contains(&format!("return t + {package}::W;")), "{ret}");
    }
}

#[test]
fn copied_global_function_expands_alias_argument() {
    // `AP` of `dep` names `cfg_pkg` of `dep`, not the one visible from `M`.
    let dependency = r#"
pub package cfg_pkg {
    const W: u32 = 8;
}
pub alias package AP = cfg_pkg;
pub function inner::<W: u32> (x: input logic<32>) -> logic<32> {
    return x + W;
}
pub function relay::<W: u32> (x: input logic<32>) -> logic<32> {
    return inner::<W>(x);
}
pub function plain (x: input logic<32>) -> logic<32> {
    return relay::<AP::W>(x);
}
"#;
    let root = r#"
package cfg_pkg {
    const W: u32 = 4;
}
alias package AP = cfg_pkg;
module M (
    x: input  logic<32>,
    a: output logic<32>,
    b: output logic<32>,
) {
    assign a = dep::plain(x);
    assign b = dep::relay::<AP::W>(x);
}
"#;

    let metadata = Metadata::create_default("root").unwrap();
    let ret = emit_projects(&metadata, &[("dep", dependency), ("root", root)]);
    assert!(
        ret.contains("always_comb b = dep___relay__cfg_pkg_W(x);"),
        "{ret}"
    );
    assert!(
        ret.contains("return dep___relay__dep_cfg_pkg_W(x);"),
        "{ret}"
    );
    for (args, package) in [
        ("cfg_pkg_W", "root_cfg_pkg"),
        ("dep_cfg_pkg_W", "dep_cfg_pkg"),
    ] {
        let head = format!("function automatic logic [32-1:0] dep___inner__{args}(");
        assert_eq!(ret.matches(&head).count(), 1, "{head}\n{ret}");
        let body = ret.split(&head).nth(1).unwrap();
        let body = body.split("endfunction").next().unwrap();
        assert!(body.contains(&format!("return x + {package}::W;")), "{ret}");
    }
}

#[test]
fn global_function_calls_with_inferred_arguments() {
    let code = r#"
function inner::<W: u32 = 8> (x: input logic<W>) -> logic<W> {
    return x;
}
function relay (y: input logic<4>) -> logic<4> {
    return inner(y);
}
module M (
    y: input  logic<4>,
    o: output logic<4>,
) {
    assign o = relay(y);
}
"#;

    let ret = emit_with_default(code);
    assert!(ret.contains("return __inner__4(y);"), "{ret}");
    assert_eq!(
        ret.matches("function automatic logic [4-1:0] __inner__4(")
            .count(),
        1,
        "{ret}"
    );
    assert!(!ret.contains("__inner__8"), "{ret}");
}

#[test]
fn regression_cast_to_positive_type_balanced_parens() {
    // `as p8/p16/p32/p64` must emit balanced parentheses (previously the
    // closing `))` was missing, producing invalid SystemVerilog).
    let code = r#"
    module Top {
        var a: logic<8>;
        var b: logic<8>;
        assign a = 8'd5;
        assign b = a as p8;
    }
    "#;
    let code = emit_with_default(code);
    assert!(
        code.contains("unsigned'(byte'(a))"),
        "cast to p8 should emit balanced parens, got:\n{code}"
    );
    assert!(
        !code.contains("byte'(a;"),
        "cast to p8 must not emit unbalanced parens, got:\n{code}"
    );
}

#[test]
fn regression_reverse_step_for_statement_descends() {
    // `for i in rev 0..10 step += 2` must emit a descending, terminating
    // loop (`i -= 2`), not the verbatim `i += 2` (which never terminates).
    let code = r#"
    module Top (
        o: output logic<32>,
    ) {
        var sum: logic<32>;
        always_comb {
            sum = 0;
            for i in rev 0..10 step += 2 {
                sum += i;
            }
            o = sum;
        }
    }
    "#;
    let code = emit_with_default(code);
    assert!(
        code.contains("i >= 0; i -= 2"),
        "reverse stepped for should descend, got:\n{code}"
    );
    assert!(
        !code.contains("i >= 0; i += 2"),
        "reverse stepped for must not count up toward a >= guard, got:\n{code}"
    );
}

#[test]
fn regression_reverse_step_generate_for_descends() {
    // Same as above for genvar generate-for loops.
    let code = r#"
    module Top {
        for i in rev 0..10 step += 2 :g {
            let _x: logic = 0;
        }
    }
    "#;
    let code = emit_with_default(code);
    assert!(
        code.contains("i >= 0; i -= 2"),
        "reverse stepped generate-for should descend, got:\n{code}"
    );
}

#[test]
fn regression_sv_attribute_backslash_unescape() {
    // `#[sv("...")]` must decode an escaped backslash to a single one
    // (previously only `\"` was decoded, doubling backslashes).
    let code = r#"
    module M2 {
        #[sv("a\\b")]
        var a: logic;
        assign a = 1;
    }
    "#;
    let code = emit_with_default(code);
    assert!(
        code.contains("(* a\\b *)"),
        "sv attribute should decode backslash-backslash to one backslash, got:\n{code}"
    );
    assert!(
        !code.contains("a\\\\b"),
        "sv attribute must not emit a doubled backslash, got:\n{code}"
    );
}

#[test]
fn msb_on_struct_array_uses_the_unpacked_dimension() {
    // Pins the emitted dimension against the constant the analyzer folds.
    let metadata = Metadata::create_default("prj").unwrap();

    let code = r#"module M (
    o: output logic<8>,
) {
    struct S {
        a: logic<8>,
    }
    var b: S [2];
    always_comb {
        b[0].a = 0;
        b[1].a = 0;
        o      = b[msb].a;
    }
}
"#;

    let ret = emit(&metadata, code);
    assert!(
        ret.contains("b[($size(b, 1) - 1)].a"),
        "msb on a struct array must use the unpacked dimension:\n{ret}"
    );
}

#[test]
fn width_on_named_type_as_a_value() {
    let metadata = Metadata::create_default("prj").unwrap();

    let code = r#"module M #(
    param W: u32  = 3       ,
    param P: type = logic<8>,
    const Q: type = P<4>    ,
    const R: type = Q<W, 2> ,
) (
    q: input Q,
    r: input R,
) {}
"#;

    let ret = emit(&metadata, code);
    assert!(ret.contains("type         Q = P [4-1:0]"), "{ret}");
    assert!(ret.contains("type         R = Q [W-1:0][2-1:0]"), "{ret}");
}

#[test]
fn msb_dimension_through_a_named_type() {
    let metadata = Metadata::create_default("prj").unwrap();

    let code = r#"module M #(
    const P: type = logic<8>,
    const Q: type = P<4>,
    const R: type = S,
) (
    p: input P,
    q: input Q,
    r: input R [2],
) {
    struct S {
        a: logic<8>,
        b: logic<4>,
    }
    enum E: logic<3> {
        X,
        Y,
    }
    type T = logic<8>;
    type U = T<4>;
    var t: T<4>;
    var u: U [5];
    var s: S [2];
    var e: E [2];
    always_comb {
        t = '0;
        u = '{default: '0};
        s = '{default: '0};
        e = '{default: E::X};
    }
    let _p0: logic = p[msb];
    let _q0: P     = q[msb];
    let _q1: logic = q[0][msb];
    let _r0: R     = r[msb];
    let _r1: logic = r[0][msb];
    let _t0: T     = t[msb];
    let _t1: logic = t[0][msb];
    let _u0: U     = u[msb];
    let _u1: T     = u[0][msb];
    let _u2: logic = u[0][0][msb];
    let _s1: logic = s[0][msb];
    let _e1: logic = e[0][msb];
}
"#;

    let ret = emit(&metadata, code);
    for expected in [
        "p[($size(p, 1) - 1)]",
        "q[($size(q, 1) - 1)]",
        "q[0][($size(q, 2) - 1)]",
        "r[($size(r, 1) - 1)]",
        "r[0][($bits(r[0]) - 1)]",
        "t[($size(t, 1) - 1)]",
        "t[0][($size(t, 2) - 1)]",
        "u[($size(u, 1) - 1)]",
        "u[0][($size(u, 2) - 1)]",
        "u[0][0][($size(u, 3) - 1)]",
        "s[0][($bits(s[0]) - 1)]",
        "e[0][($bits(e[0]) - 1)]",
    ] {
        assert!(ret.contains(expected), "{expected} is missing:\n{ret}");
    }
}

#[test]
fn msb_after_unpacked_array_select_dimension() {
    // Regression: SV $size numbers unpacked dims first, then packed. msb after
    // an unpacked-array select must reference the packed dimension of the
    // selected element (`$size(a, 2)`), and msb on the unpacked dimension
    // itself must reference dimension 1 (`$size(a, 1)`).
    let metadata = Metadata::create_default("prj").unwrap();

    let code = r#"module M (
    o: output logic,
) {
    var a: logic<8> [4];
    always_comb {
        a = '{0, 0, 0, 0};
        o = a[0][msb];
    }
}
"#;
    let ret = emit(&metadata, code);
    assert!(
        ret.contains("a[0][($size(a, 2) - 1)]"),
        "msb after unpacked select must use packed dimension 2:\n{ret}"
    );

    let code = r#"module M (
    o: output logic<8>,
) {
    var a: logic<8> [4];
    always_comb {
        a = '{0, 0, 0, 0};
        o = a[msb];
    }
}
"#;
    let ret = emit(&metadata, code);
    assert!(
        ret.contains("a[($size(a, 1) - 1)]"),
        "msb on the unpacked dimension must use dimension 1:\n{ret}"
    );
}

#[test]
fn elsif_else_attribute_guarded_in_statement_block() {
    // Regression: `#[else]` / `#[elsif]` inside a statement block were dropped,
    // emitting the guarded statement unconditionally with no `` `else ``/`` `endif ``.
    let code = r#"module Top {
    var a: logic;
    always_comb {
        #[ifdef(FOO)]
        a = 0;
        #[else]
        a = 1;
    }
}
"#;
    let metadata = Metadata::create_default("prj").unwrap();
    let ret = emit(&metadata, code);
    assert!(ret.contains("`ifdef FOO"), "missing `ifdef:\n{ret}");
    assert!(ret.contains("`else"), "missing `else guard:\n{ret}");
    assert!(ret.contains("`endif"), "missing `endif guard:\n{ret}");
}

#[test]
fn enum_with_conditional_member_emits_explicit_values() {
    // Regression: a sequential enum with an `#[ifdef]` member emitted no
    // explicit values, so SV renumbered later members when the define was off.
    let code = r#"module Top {
    enum E: logic<2> {
        A,
        #[ifdef(FOO)]
        B,
        C,
    }
    var o: logic<2>;
    always_comb {
        o = E::C;
    }
}
"#;
    let metadata = Metadata::create_default("prj").unwrap();
    let ret = emit(&metadata, code);
    assert!(
        ret.contains("E_C = 2'd2"),
        "enum member C must keep explicit value 2:\n{ret}"
    );
}

#[test]
fn inferred_type_keeps_signed_qualifier() {
    // Regression: a type-inferred `let` of a signed value must stay `signed` in
    // the emitted SystemVerilog, otherwise later signed ops (`>>>`, `<:`, `*`)
    // silently use unsigned semantics.
    let code = r#"module top {
    var o: signed logic<8>;
    always_comb {
        let a: signed logic<8> = 8'hF0;
        let s = a;
        o = s >>> 2;
    }
}
"#;
    let metadata = Metadata::create_default("prj").unwrap();
    let ret = emit(&metadata, code);
    assert!(
        ret.contains("logic signed [8-1:0] s"),
        "inferred signed type lost the `signed` qualifier:\n{ret}"
    );
}

#[test]
fn inferred_type_keeps_unpacked_array() {
    // Regression: a type-inferred `let` of an array must keep its unpacked
    // dimensions, otherwise an array is emitted as a scalar (invalid SV).
    let code = r#"module top {
    var a: logic<8> [4];
    var o: logic<8>;
    always_comb {
        a = '{8'h0, 8'h0, 8'h0, 8'h0};
        let s = a;
        o = s[0];
    }
}
"#;
    let metadata = Metadata::create_default("prj").unwrap();
    let ret = emit(&metadata, code);
    assert!(
        ret.contains("s [4]"),
        "inferred array type lost its unpacked dimension:\n{ret}"
    );
}

#[test]
fn module_level_inferred_let_keeps_unpacked_array() {
    // Regression: emit_inferred_array was added to statement-level let and to
    // var/const declarations, but NOT to the module-level let_declaration, so a
    // module-scope `let s = a;` of an array still emitted a scalar (invalid SV).
    let code = r#"module top (
    o: output logic<8>,
) {
    var a: logic<8> [4];
    always_comb {
        a = '{0, 0, 0, 0};
    }
    let s = a;
    assign o = s[0];
}
"#;
    let metadata = Metadata::create_default("prj").unwrap();
    let ret = emit(&metadata, code);
    assert!(
        ret.contains("s [4]"),
        "module-level inferred let lost its unpacked array dimension:\n{ret}"
    );
}

#[test]
fn widthless_decimal_zero_with_underscore_no_panic() {
    // Regression: `'d0_0` panicked in calc_emitted_width (strnum_bitwidth on a
    // decimal zero with underscores). It must emit unsized like `'d0`, not crash.
    let code = r#"module top {
    const a: logic<32> = 'd0_0;
}
"#;
    let metadata = Metadata::create_default("prj").unwrap();
    let ret = emit(&metadata, code);
    assert!(ret.contains("'d0_0"), "{ret}");
}

#[test]
fn one_hot_enum_wider_than_64_bits() {
    // A one_hot enum with >64 variants needs >64-bit values (variant 64 is
    // 1<<64). The implicit value was computed in usize and silently wrapped to
    // 0 past bit 63; it is now a BigUint, so the high variant emits correctly.
    let mut members = String::new();
    for i in 0..65 {
        members.push_str(&format!("        V{i},\n"));
    }
    let code = format!(
        "module top {{\n    #[enum_encoding(onehot)]\n    enum E: logic<65> {{\n{members}    }}\n    let x: E = E::V64;\n}}\n"
    );
    let metadata = Metadata::create_default("prj").unwrap();
    let ret = emit(&metadata, &code);
    // V64 (the 65th one-hot variant) = 1<<64 = 18446744073709551616.
    assert!(ret.contains("18446744073709551616"), "{ret}");
}

#[test]
fn all_bit_underscore_width_expands() {
    // `1_0'1` (width 10) must strip the underscore and expand like `10'1`;
    // emitting the size-prefixed fill literal `1_0'1` verbatim is illegal SV.
    let code = r#"module top {
    const a: logic<10> = 1_0'1;
}
"#;
    let metadata = Metadata::create_default("prj").unwrap();
    let ret = emit(&metadata, code);
    assert!(ret.contains("10'b1111111111"), "{ret}");
}

#[test]
fn widthless_signed_based_literal_does_not_panic() {
    // Regression: `'sd3` hit `unreachable!()` in Emitter::based because the
    // signed marker was not skipped before extracting the base character.
    let code = r#"module ModuleA (
    a: output logic<8>,
) {
    assign a = 'sd3 as 8;
}
"#;

    let metadata = Metadata::create_default("prj").unwrap();
    let ret = emit(&metadata, code);
    assert!(ret.contains("2'sd3"), "sized signed literal: {ret}");
}

#[test]
fn wildcard_import_of_package_with_same_named_member() {
    // `import abcd::*` must emit `pkg::*`, not the invalid `pkg::abcd::*`, even
    // though the head resolves to the same-named imported member.
    let code = r#"package abcd {
    function abcd () -> logic {
        return 1;
    }
}
package wild {
    import abcd::*;
    const C: logic = abcd();
}
"#;

    let metadata = Metadata::create_default("prj").unwrap();
    let ret = emit(&metadata, code);
    assert!(ret.contains("import prj_abcd::*;"), "{ret}");
    assert!(!ret.contains("prj_abcd::abcd::*"), "{ret}");
}

#[test]
fn step_select_parenthesizes_base_index() {
    // Regression: `x[expr step w]` lowers to `x[expr*(w)+:(w)]`; a non-atomic
    // base (`i + 1`) must be parenthesized or `*` rebinds it. A single factor
    // needs no parentheses.
    let code = r#"module ModuleA (
    i: input  logic<2>,
    a: input  logic<16>,
    o: output logic<4>,
) {
    assign o = a[i + 1 step 4];
}
"#;

    let metadata = Metadata::create_default("prj").unwrap();
    let ret = emit(&metadata, code);
    assert!(
        ret.contains("a[(i + 1)*(4)+:(4)]"),
        "non-atomic base must be parenthesized: {ret}"
    );

    let code = r#"module ModuleB (
    i: input  logic<2>,
    a: input  logic<16>,
    o: output logic<4>,
) {
    assign o = a[i step 4];
}
"#;
    let ret = emit(&metadata, code);
    assert!(
        ret.contains("a[i*(4)+:(4)]"),
        "single-factor base needs no parentheses: {ret}"
    );
}

#[test]
fn reverse_range_bound_is_parenthesized() {
    // Regression: `for j in rev 0..W << 1` emitted `int j = W << 1 - 1`,
    // which SV parses as `W << (1 - 1)`. A single factor needs no parentheses.
    let code = r#"module ModuleA (
    o: output logic<32>,
) {
    const W: u32 = 4;
    always_comb {
        o = 0;
        for j in rev 0..W << 1 {
            o += j;
        }
    }
}
"#;

    let metadata = Metadata::create_default("prj").unwrap();
    let ret = emit(&metadata, code);
    assert!(
        ret.contains("(W << 1) - 1"),
        "non-atomic bound must be parenthesized: {ret}"
    );

    let code = r#"module ModuleB (
    o: output logic<32>,
) {
    const W: u32 = 4;
    always_comb {
        o = 0;
        for j in rev 0..W {
            o += j;
        }
    }
}
"#;
    let ret = emit(&metadata, code);
    assert!(
        ret.contains("j = W - 1") && !ret.contains("(W) - 1"),
        "single-factor bound needs no parentheses: {ret}"
    );
}

#[test]
fn inferred_array_keeps_parametric_dims() {
    // Regression: `let s = i_a;` for `i_a: logic<N> [N]` emitted the unpacked
    // dimension baked to the parameter's DEFAULT value (`s [4]`) while the
    // packed width stayed parametric.
    let code = r#"module ModuleA #(
    param N: u32 = 4,
) (
    i_a: input  logic<N> [N],
    o_x: output logic<8>,
) {
    always_comb {
        let s = i_a;
        o_x = s[0] as 8;
    }
}
"#;

    let metadata = Metadata::create_default("prj").unwrap();
    let ret = emit(&metadata, code);
    let line = ret
        .lines()
        .find(|l| l.contains(" s ") && l.contains("logic"))
        .unwrap_or("");
    assert!(
        line.contains("[N]"),
        "inferred array dim must stay parametric: {line}\n{ret}"
    );
}

#[test]
fn ifdef_block_group_emits_one_guard_per_group() {
    // Regression: a multi-statement `#[ifdef] block` re-emitted the guard per
    // statement, and the `#[else]` continuation produced two `else inside one
    // `ifdef (illegal SV); statements after the first lost the alternative.
    let code = r#"module ModuleA (
    i_a: input  logic,
    o_x: output logic,
    o_y: output logic,
) {
    always_comb {
        #[ifdef(FEATURE_A)]
        block {
            o_x = i_a;
            o_y = i_a;
        }
        #[else]
        block {
            o_x = 0;
            o_y = 1;
        }
    }
}
"#;

    let metadata = Metadata::create_default("prj").unwrap();
    let ret = emit(&metadata, code);
    assert_eq!(
        ret.matches("`ifdef FEATURE_A").count(),
        1,
        "one guard per group: {ret}"
    );
    assert_eq!(ret.matches("`else").count(), 1, "single else: {ret}");
    assert_eq!(ret.matches("`endif").count(), 1, "single endif: {ret}");
    let ifdef_pos = ret.find("`ifdef FEATURE_A").unwrap();
    let else_pos = ret.find("`else").unwrap();
    let endif_pos = ret.find("`endif").unwrap();
    for stmt in ["o_x = i_a;", "o_y = i_a;"] {
        let p = ret.find(stmt).unwrap();
        assert!(ifdef_pos < p && p < else_pos, "{stmt} inside ifdef: {ret}");
    }
    for stmt in ["o_x = 0;", "o_y = 1;"] {
        let p = ret.find(stmt).unwrap();
        assert!(else_pos < p && p < endif_pos, "{stmt} inside else: {ret}");
    }
}

#[test]
fn nested_ifdef_block_group_keeps_inner_guard() {
    // Regression: a `#[ifdef(B)] block` nested inside `#[ifdef(A)] block`
    // had its guard flattened away entirely.
    let code = r#"module ModuleA (
    i_a: input  logic,
    o_x: output logic,
) {
    always_comb {
        o_x = 0;
        #[ifdef(FEATURE_A)]
        block {
            o_x = i_a;
            #[ifdef(FEATURE_B)]
            block {
                o_x = ~i_a;
            }
        }
    }
}
"#;

    let metadata = Metadata::create_default("prj").unwrap();
    let ret = emit(&metadata, code);
    assert_eq!(ret.matches("`ifdef FEATURE_A").count(), 1, "{ret}");
    assert_eq!(ret.matches("`ifdef FEATURE_B").count(), 1, "{ret}");
    assert_eq!(ret.matches("`endif").count(), 2, "{ret}");
    let a_pos = ret.find("`ifdef FEATURE_A").unwrap();
    let b_pos = ret.find("`ifdef FEATURE_B").unwrap();
    let inner = ret.find("o_x = ~i_a;").unwrap();
    let first_endif = ret.find("`endif").unwrap();
    assert!(
        a_pos < b_pos && b_pos < inner && inner < first_endif,
        "inner statement guarded by both: {ret}"
    );
}

#[track_caller]
fn emit_multiple(metadata: &Metadata, inputs: &[&str]) -> String {
    symbol_table::clear();
    attribute_table::clear();

    let parsers: Vec<_> = inputs
        .iter()
        .enumerate()
        .map(|(i, input)| {
            let path = format!("test_{i}.veryl");
            let parser = Parser::parse(input, &path).unwrap();
            let analyzer = Analyzer::new(metadata);
            analyzer.analyze_pass1("prj", &parser.veryl);
            (parser, analyzer)
        })
        .collect();

    Analyzer::analyze_post_pass1();

    let mut context = Context::default();
    for (parser, analyzer) in &parsers {
        analyzer.analyze_pass2(&parser.veryl, &mut context, None);
    }

    // Emit the last input (the consumer module).
    let (parser, _) = parsers.last().unwrap();
    let mut emitter = Emitter::new(
        metadata,
        "prj",
        &PathBuf::from("test.veryl"),
        &PathBuf::from("test.sv"),
        &PathBuf::from("test.sv.map"),
    );
    emitter.emit(&parser.veryl, inputs.last().unwrap());
    emitter.as_str().to_string()
}

#[test]
fn local_const_shadows_wildcard_import() {
    // A module-local `const` shadows a same-named symbol brought in by a
    // file-level wildcard import of a package declared in another file: the
    // reference resolves to the local declaration and is emitted bare, not
    // package-qualified. The package's `IDLE`/`READ` are distinct symbols, and a
    // wildcard import yields to a local declaration (IEEE 1800 §26.3). The
    // cross-file split matters: a single-file program resolves locally either
    // way; the bug only surfaces when the package lives in another file.
    let pkg = r#"package mst_pkg {
    const IDLE: u32 = 0;
    const READ: u32 = 2;
}
"#;
    let module = r#"import mst_pkg::*;
module ModuleA (
    i_mcmd: input  logic<2>,
    o     : output logic   ,
) {
    const IDLE : u32 = 0;
    const WRITE: u32 = 1;
    const READ : u32 = 2;
    always_comb {
        if (i_mcmd != IDLE) || (i_mcmd == READ) {
            o = 1;
        } else {
            o = 0;
        }
    }
}
"#;

    let metadata = Metadata::create_default("prj").unwrap();
    let ret = emit_multiple(&metadata, &[pkg, module]);
    assert!(
        ret.contains("i_mcmd != IDLE") && ret.contains("i_mcmd == READ"),
        "local const must shadow the cross-file wildcard import and emit bare: {ret}"
    );
    assert!(
        !ret.contains("prj_mst_pkg::IDLE") && !ret.contains("prj_mst_pkg::READ"),
        "reference must not resolve to the wildcard-imported package const: {ret}"
    );
}

#[test]
fn project_properties() {
    let code = r#"module ModuleA {
    const A: i64   = $prop::A;
    const B: bbool = $prop::B;
}
"#;

    let expect = r#"module prj_ModuleA;
    localparam longint A = 32;
    localparam bit     B = 1'b1;
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let mut metadata = Metadata::create_default("prj").unwrap();
    metadata
        .properties
        .insert("A".to_string(), ProjectProperty::Int(32));
    metadata
        .properties
        .insert("B".to_string(), ProjectProperty::Bool(true));

    let ret = if cfg!(windows) {
        emit(&metadata, code).replace("\r\n", "\n")
    } else {
        emit(&metadata, code)
    };

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn statement_function_call_is_not_aligned() {
    let code = r#"module ModuleA {
    initial {
        $display("x");
        $info("y");
        $finish();
    }
}
"#;

    let expect = r#"module prj_ModuleA;
    initial begin
        $display("x");
        $info("y");
        $finish();
    end
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    assert_eq!(ret, expect);
}

#[test]
fn mixin_interface() {
    let code = r#"
interface a_if {
    var a: logic;
    modport mp_a {
        a: input,
    }
}
interface b_if {
    mixin a_if;
}
module c_module (
    b: modport b_if::mp_a,
) {
    let _a: logic = b.a;
}
module d_module {
    inst b: b_if;
    assign b.a = 0;
    inst c: c_module(b);
}
"#;

    let expect = r#"interface prj_a_if;
    logic a;
    modport mp_a (
        input a
    );
endinterface
interface prj_b_if;
    logic a;
    modport mp_a (
        input a
    );

endinterface
module prj_c_module (
    prj_b_if.mp_a b
);
    logic _a; always_comb _a = b.a;
endmodule
module prj_d_module;
    prj_b_if b   ();
    always_comb b.a = 0;
    prj_c_module c (
        .b (b)
    );
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = if cfg!(windows) {
        emit(&metadata, code).replace("\r\n", "\n")
    } else {
        emit(&metadata, code)
    };

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);

    let code = r#"
interface a_if::<W: u32> {
    var a: logic<W>;
    modport mp_a {
        a: input,
    }
}
interface b_if::<W: u32> {
    mixin a_if::<W>;
}
module c_module::<W: u32> (
    b: modport b_if::<W>::mp_a,
) {
    let _a: logic = b.a;
}
module d_module {
    inst b: b_if::<8>;
    assign b.a = 0;
    inst c: c_module::<8>(b);
}
"#;

    let expect = r#"interface prj___a_if__8;
    logic [8-1:0] a;
    modport mp_a (
        input a
    );
endinterface
interface prj___b_if__8;
    logic [8-1:0] a;
    modport mp_a (
        input a
    );

endinterface
module prj___c_module__8 (
    prj___b_if__8.mp_a b
);
    logic _a; always_comb _a = b.a;
endmodule
module prj_d_module;
    prj___b_if__8 b   ();
    always_comb b.a = 0;
    prj___c_module__8 c (
        .b (b)
    );
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = if cfg!(windows) {
        emit(&metadata, code).replace("\r\n", "\n")
    } else {
        emit(&metadata, code)
    };

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);

    let code = r#"
    package a_pkg {
        type T = logic<8>;
    }
    interface a_if {
        import a_pkg::*;
        const A: u32 = 1;
        var a: T<A>;
        modport mp_a {
            a: input,
        }
    }
    package b_pkg::<W: u32> {
        type T = logic<W>;
    }
    interface b_if::<W: u32> {
        import b_pkg::<W>::*;
        const B: u32 = 2;
        var b: T<B>;
        modport mp_b {
            b: input,
        }
    }
    package c_pkg::<W: u32> {
        type T = logic<W>;
    }
    interface abc_if::<W1: u32, W2: u32> {
        mixin a_if;
        mixin b_if::<W1>;
        import c_pkg::<W2>::*;
        const C: u32 = 3;
        var c: T<C>;
        modport mp_abc {
            c: input,
            ..same(mp_a, mp_b)
        }
    }
    module d_module::<W1: u32, W2: u32> (
        abc: modport abc_if::<W1, W2>::mp_abc,
    ) {}
    module e_module {
        inst abc: abc_if::<16, 32>;
        always_comb {
            abc.a = 0;
            abc.b = 0;
            abc.c = 0;
        }
        inst d: d_module::<16, 32>(abc);
    }
    "#;

    let expect = r#"package prj_a_pkg;
    typedef logic [8-1:0] T;
endpackage
interface prj_a_if;
    import prj_a_pkg::*;
    localparam int unsigned         A = 1;
    T            [A-1:0] a;
    modport mp_a (
        input a
    );
endinterface
package prj___b_pkg__16;
    typedef logic [16-1:0] T;
endpackage
interface prj___b_if__16;
    import prj___b_pkg__16::*;
    localparam int unsigned               B = 2;
    T            [B-1:0] b;
    modport mp_b (
        input b
    );
endinterface
package prj___c_pkg__32;
    typedef logic [32-1:0] T;
endpackage
interface prj___abc_if__16__32;
    import prj___c_pkg__32::*;
    localparam int unsigned         A = 1;
    prj_a_pkg::T [A-1:0] a;
    modport mp_a (
        input a
    );

    localparam int unsigned               B = 2;
    prj___b_pkg__16::T [B-1:0] b;
    modport mp_b (
        input b
    );

    localparam int unsigned         C = 3;
    T            [C-1:0] c;
    modport mp_abc (
        input c,
        input a,
        input b
    );
endinterface
module prj___d_module__16__32 (
    prj___abc_if__16__32.mp_abc abc
);
endmodule
module prj_e_module;
    prj___abc_if__16__32 abc ();
    always_comb begin
        abc.a = 0;
        abc.b = 0;
        abc.c = 0;
    end
    prj___d_module__16__32 d (
        .abc (abc)
    );
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = if cfg!(windows) {
        emit(&metadata, code).replace("\r\n", "\n")
    } else {
        emit(&metadata, code)
    };

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);

    let code = r#"
interface ab_if::<W: u32> {
    var a: logic<W>;
    var b: logic<W>;
    function get_a() -> logic<W> {
        return a;
    }
    function get_ab() -> logic<2, W> {
        return {b, get_a()};
    }
    modport mp_ab {
        a     : input ,
        b     : input ,
        get_a : import,
        get_ab: import,
    }
}
interface abc_if::<W: u32> {
    mixin ab_if::<W>;
    var c: logic<W>;
    function get_abc() -> logic<3, W> {
        return {c, get_ab()};
    }
    modport mp_abc {
        c      : input ,
        get_abc: import,
        ..same(mp_ab)
    }
}
alias interface abc_8_if = abc_if::<8>;
"#;

    let expect = r#"interface prj___ab_if__8;
    logic [8-1:0] a;
    logic [8-1:0] b;
    function automatic logic [8-1:0] get_a() ;
        return a;
    endfunction
    function automatic logic [2-1:0][8-1:0] get_ab() ;
        return {b, get_a()};
    endfunction
    modport mp_ab (
        input  a     ,
        input  b     ,
        import get_a ,
        import get_ab
    );
endinterface
interface prj___abc_if__8;
    logic [8-1:0] a;
    logic [8-1:0] b;
    function automatic logic [8-1:0] get_a() ;
        return a;
    endfunction
    function automatic logic [2-1:0][8-1:0] get_ab() ;
        return {b, get_a()};
    endfunction
    modport mp_ab (
        input  a     ,
        input  b     ,
        import get_a ,
        import get_ab
    );

    logic [8-1:0] c;
    function automatic logic [3-1:0][8-1:0] get_abc() ;
        return {c, get_ab()};
    endfunction
    modport mp_abc (
        input  c      ,
        import get_abc,
        input  a      ,
        input  b      ,
        import get_a  ,
        import get_ab \
    );
endinterface

//# sourceMappingURL=test.sv.map
"#;
    let expect = expect.to_string().replace("\\", "");

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = if cfg!(windows) {
        emit(&metadata, code).replace("\r\n", "\n")
    } else {
        emit(&metadata, code)
    };

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn mixin_interface_member_types() {
    // A member mixed in from a generic interface names that interface's
    // parameter, bound by the `mixin` arguments.
    let code = r#"
proto package ProtoPkg {
    type data_t;
}
package PkgA for ProtoPkg {
    type data_t = logic<8>;
}
interface ReqIf::<PKG: ProtoPkg> {
    var data: PKG::data_t;
    modport master {
        data: output,
    }
    modport slave {
        data: input,
    }
}
interface BusIf::<PKG: ProtoPkg> {
    mixin ReqIf::<PKG>;
}
#[expand(modport)]
module ModuleA (
    a_if: modport BusIf::<PkgA>::master,
) {
    assign a_if.data = 0;
}
module ModuleB (
    s_if: modport ReqIf::<PkgA>::slave [2],
) {
    inst b_if: BusIf::<PkgA> [2];
    for i in 0..2 :g {
        connect b_if[i].master <> s_if[i];
    }
}
"#;

    let expect = r#"

package prj_PkgA;
    typedef logic [8-1:0] data_t;
endpackage
interface prj___ReqIf__PkgA;
    prj_PkgA::data_t data;
    modport master (
        output data
    );
    modport slave (
        input data
    );
endinterface
interface prj___BusIf__PkgA;
    prj_PkgA::data_t data;
    modport master (
        output data
    );
    modport slave (
        input data
    );

endinterface

module prj_ModuleA (
    output var prj_PkgA::data_t __a_if_data
);
    prj___BusIf__PkgA a_if ();
    always_comb begin
        __a_if_data = a_if.data;
    end
    always_comb a_if.data = 0;
endmodule
module prj_ModuleB (
    prj___ReqIf__PkgA.slave s_if [2]
);
    prj___BusIf__PkgA b_if [2] ();
    for (genvar i = 0; i < 2; i++) begin :g
        always_comb begin
            b_if[i].data = s_if[i].data;
        end
    end
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn mixin_interface_member_casts_and_dims() {
    // A non-generic host binds the mixin parameters by the `mixin` arguments;
    // a member's dimensions name them too, and a cast to a mixed-in member's
    // type is spelled by the same binding.
    let code = r#"
proto package ProtoPkg {
    const N: u32;
    type data_t;
}
package PkgA for ProtoPkg {
    const N: u32 = 3;
    type data_t = logic<8>;
}
package PkgB for ProtoPkg {
    const N: u32 = 3;
    type data_t = logic<8>;
}
interface ReqIf::<PKG: ProtoPkg> {
    var data: PKG::data_t;
    var arr : logic       [PKG::N];
    modport master {
        data: output,
        arr : output,
    }
    modport slave {
        data: input,
        arr : input,
    }
}
interface FixIf {
    mixin ReqIf::<PkgB>;
}
#[expand(modport)]
module ModuleA (
    f_if: modport FixIf::master,
) {
    assign f_if.data = 0;
    assign f_if.arr  = '{0, 0, 0};
}
module ModuleB (
    p_if: modport ReqIf::<PkgA>::slave,
) {
    inst f_if: FixIf;
    connect f_if.master <> p_if;
}
"#;

    let expect = r#"

package prj_PkgA;
    localparam int unsigned         N      = 3;
    typedef logic        [8-1:0] data_t;
endpackage
package prj_PkgB;
    localparam int unsigned         N      = 3;
    typedef logic        [8-1:0] data_t;
endpackage
interface prj___ReqIf__PkgB;
    prj_PkgB::data_t data              ;
    logic            arr  [prj_PkgB::N];
    modport master (
        output data,
        output arr 
    );
    modport slave (
        input data,
        input arr 
    );
endinterface
interface prj___ReqIf__PkgA;
    prj_PkgA::data_t data              ;
    logic            arr  [prj_PkgA::N];
    modport master (
        output data,
        output arr 
    );
    modport slave (
        input data,
        input arr 
    );
endinterface
interface prj_FixIf;
    prj_PkgB::data_t data              ;
    logic            arr  [prj_PkgB::N];
    modport master (
        output data,
        output arr 
    );
    modport slave (
        input data,
        input arr 
    );

endinterface

module prj_ModuleA (
    output var prj_PkgB::data_t __f_if_data,
    output var logic            __f_if_arr  [prj_PkgB::N]
);
    prj_FixIf f_if ();
    always_comb begin
        __f_if_data = f_if.data;
        __f_if_arr  = f_if.arr ;
    end
    always_comb f_if.data = 0;
    always_comb f_if.arr  = '{0, 0, 0};
endmodule
module prj_ModuleB (
    prj___ReqIf__PkgA.slave p_if
);
    prj_FixIf f_if      ();
    always_comb begin
        f_if.data = prj_PkgB::data_t'(p_if.data);
        f_if.arr  = p_if.arr;
    end
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn mixin_interface_default_args_and_array_connect() {
    // An omitted `mixin` argument takes its default, and an array member is
    // connected without a cast to its element type.
    let code = r#"
proto package ProtoPkg {
    type data_t;
}
package PkgA for ProtoPkg {
    type data_t = logic<8>;
}
package PkgB for ProtoPkg {
    type data_t = logic<8>;
}
interface ReqIf::<PKG: ProtoPkg = PkgB> {
    var data: PKG::data_t [2];
    modport master {
        data: output,
    }
    modport slave {
        data: input,
    }
}
interface FixIf {
    mixin ReqIf;
}
#[expand(modport)]
module ModuleA (
    f_if: modport FixIf::master,
) {
    assign f_if.data = '{0, 0};
}
module ModuleB (
    p_if: modport ReqIf::<PkgA>::slave,
) {
    inst f_if: FixIf;
    connect f_if.master <> p_if;
}
"#;

    let expect = r#"

package prj_PkgA;
    typedef logic [8-1:0] data_t;
endpackage
package prj_PkgB;
    typedef logic [8-1:0] data_t;
endpackage
interface prj___ReqIf__PkgB;
    prj_PkgB::data_t data [2];
    modport master (
        output data
    );
    modport slave (
        input data
    );
endinterface
interface prj___ReqIf__PkgA;
    prj_PkgA::data_t data [2];
    modport master (
        output data
    );
    modport slave (
        input data
    );
endinterface
interface prj_FixIf;
    prj_PkgB::data_t data [2];
    modport master (
        output data
    );
    modport slave (
        input data
    );

endinterface

module prj_ModuleA (
    output var prj_PkgB::data_t __f_if_data [2]
);
    prj_FixIf f_if ();
    always_comb begin
        __f_if_data = f_if.data;
    end
    always_comb f_if.data = '{0, 0};
endmodule
module prj_ModuleB (
    prj___ReqIf__PkgA.slave p_if
);
    prj_FixIf f_if      ();
    always_comb begin
        f_if.data = p_if.data;
    end
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn hoisted_declaration_keeps_ifdef_guard() {
    // Statement-block declarations are hoisted to the top of the begin/end
    // block; the hoist used to flatten the groups and drop their
    // `ifdef/`else guards, emitting both arms' declarations unguarded into
    // the same scope (duplicate declaration, rejected by every SV tool).
    let metadata = Metadata::create_default("prj").unwrap();

    let code = r#"module M {
    var x: logic;
    always_comb {
        #[ifdef(DEFINE_E)]
        let e: logic<8> = 1;
        #[else]
        let e: logic<16> = 3;
        x = e[0];
    }
}
"#;
    let ret = emit(&metadata, code);
    let hoist = ret.find("logic [8-1:0] e;").unwrap();
    let guarded = &ret[..hoist];
    assert!(
        guarded.trim_end().ends_with("`ifdef DEFINE_E"),
        "hoisted declaration must sit inside its ifdef guard:\n{ret}"
    );
    assert!(
        ret.contains("`else\n        logic [16-1:0] e;\n        `endif"),
        "else-arm declaration must sit inside the guard:\n{ret}"
    );
}

#[test]
fn struct_member_ifdef_keeps_semicolon_inside_guard() {
    // The member-separating ';' used to be emitted after `endif, so with
    // the define off the preprocessor kept a stray ';' inside the struct
    // body — invalid SV.
    let metadata = Metadata::create_default("prj").unwrap();

    let code = r#"module M {
    struct S {
        a: logic<8>,
        #[ifdef(DEF_A)]
        b: logic<8>,
        c: logic<8>,
    }
    var s: S;
    var o: logic<8>;
    always_comb {
        s.a = 1;
        s.c = 2;
        #[ifdef(DEF_A)]
        s.b = 3;
    }
    assign o = s.a + s.c;
}
"#;
    let ret = emit(&metadata, code);
    assert!(
        ret.contains("logic [8-1:0] b;\n        `endif"),
        "member ';' must land inside the ifdef guard:\n{ret}"
    );
    assert!(
        !ret.contains("`endif;"),
        "no stray ';' after `endif:\n{ret}"
    );
}

#[test]
fn attribute_in_ifdef_blocks() {
    let code = r#"
module ByteWriteDualPortRAM(
    i_clk  : input  clock             ,
    i_rst  : input  reset             ,
    i_wen0 : input  logic<4>          ,
    i_din0 : input  logic<4, 8>       ,
    i_addr0: input  logic<$clog2(128)>,
    o_dout0: output logic<4, 8>       ,
    i_wen1 : input  logic<4>          ,
    i_din1 : input  logic<4, 8>       ,
    i_addr1: input  logic<$clog2(128)>,
    o_dout1: output logic<4, 8>       ,
) {
    #[ifdef(FOO)]
    {
        for b in 0..4 :BYTE_MEMORY {
            #[allow(multiple_assign)]
            var memory: logic<8> [128];

            always_ff {
                if (i_wen0[b]) {
                    memory[i_addr0] = i_din0[b];
                }
                o_dout0[b] = memory[i_addr0];
            }
            always_ff {
                if (i_wen1[b]) {
                    memory[i_addr1] = i_din1[b];
                }
                o_dout1[b] = memory[i_addr1];
            }
        }
    }
    #[else]
    {
        #[allow(multiple_assign)]
        var memory: logic<4 * 8> [128];

        always_ff {
            for b in 0..4 {
                if (i_wen0[b]) {
                    memory[i_addr0][b * 8+:8] = i_din0[b];
                }
            }
            o_dout0 = memory[i_addr0];
        }
        always_ff {
            for b in 0..4 {
                if (i_wen1[b]) {
                    memory[i_addr1][b * 8+:8] = i_din1[b];
                }
            }
            o_dout1 = memory[i_addr1];
        }
    }
}
"#;

    let expect = r#"module prj_ByteWriteDualPortRAM (
    input  var logic                   i_clk  ,
    input  var logic                   i_rst  ,
    input  var logic [4-1:0]           i_wen0 ,
    input  var logic [4-1:0][8-1:0]    i_din0 ,
    input  var logic [$clog2(128)-1:0] i_addr0,
    output var logic [4-1:0][8-1:0]    o_dout0,
    input  var logic [4-1:0]           i_wen1 ,
    input  var logic [4-1:0][8-1:0]    i_din1 ,
    input  var logic [$clog2(128)-1:0] i_addr1,
    output var logic [4-1:0][8-1:0]    o_dout1
);
    `ifdef FOO
    for (genvar b = 0; b < 4; b++) begin :BYTE_MEMORY

        logic [8-1:0] memory [128];

        always @ (posedge i_clk) begin
            if ((i_wen0[b])) begin
                memory[i_addr0] <= i_din0[b];
            end
            o_dout0[b] <= memory[i_addr0];
        end
        always @ (posedge i_clk) begin
            if ((i_wen1[b])) begin
                memory[i_addr1] <= i_din1[b];
            end
            o_dout1[b] <= memory[i_addr1];
        end
    end

    `else
    logic [(4 * 8)-1:0] memory [128];

    always @ (posedge i_clk) begin
        for (int b = 0; b < 4; b++) begin
            if ((i_wen0[b])) begin
                memory[i_addr0][b * 8+:8] <= i_din0[b];
            end
        end
        o_dout0 <= memory[i_addr0];
    end
    always @ (posedge i_clk) begin
        for (int b = 0; b < 4; b++) begin
            if ((i_wen1[b])) begin
                memory[i_addr1][b * 8+:8] <= i_din1[b];
            end
        end
        o_dout1 <= memory[i_addr1];
    end
    `endif

endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn non_portable_variable_lowers_always_ff_to_always() {
    // SystemVerilog forbids another process from writing a variable an
    // `always_ff` writes, so the opt-in has to drop the `_ff`.
    let metadata = Metadata::create_default("prj").unwrap();

    let code = r#"module M (
    clk0: input clock,
    clk1: input clock,
    en0 : input logic,
    en1 : input logic,
) {
    #[allow(multiple_assign)]
    var ram: logic<32> [32];
    var other: logic;

    always_ff (clk0) {
        if en0 {
            ram[0] = 0;
        }
    }
    always_ff (clk1) {
        if en1 {
            ram[1] = 1;
        }
    }
    always_ff (clk0) {
        other = ram[0];
    }
}
"#;
    let ret = emit(&metadata, code);
    assert_eq!(
        ret.matches("always @").count(),
        2,
        "both writers must be plain always:\n{ret}"
    );
    assert_eq!(
        ret.matches("always_ff @").count(),
        1,
        "a reader-only block keeps always_ff:\n{ret}"
    );

    let code = code.replace("    #[allow(multiple_assign)]\n", "");
    let ret = emit(&metadata, &code);
    assert_eq!(ret.matches("always_ff @").count(), 3, "{ret}");
}

#[test]
fn generic_argument_sharing_name_with_generic_parameter() {
    let code = r#"
function func_a::<V0: u32, V1: u32> -> u32 {
    return V0 + V1;
}
function func_b::<V0: u32, V1: u32> -> u32 {
    return func_a::<V0, V1>();
}
module ModuleA::<V0: u32> #(
    param V1: u32 = 1,
) {
    const A: u32 = func_b::<V0, 5>();
    const B: u32 = func_b::<V1, 6>();
}
module ModuleB {
    inst u0: ModuleA::<1> #(V1: 2);
}
"#;

    let expect = r#"


module prj___ModuleA__1 #(
    parameter int unsigned V1 = 1
);
    localparam int unsigned A = __func_b__1__5();
    localparam int unsigned B = __func_b__V1__6();

    function automatic int unsigned __func_a__V1__6;
        return V1 + 6;
    endfunction
    function automatic int unsigned __func_a__1__5;
        return 1 + 5;
    endfunction
    function automatic int unsigned __func_b__V1__6;
        return __func_a__V1__6();
    endfunction
    function automatic int unsigned __func_b__1__5;
        return __func_a__1__5();
    endfunction
endmodule
module prj_ModuleB;
    prj___ModuleA__1 #( .V1 (2) ) u0 ();
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn unlabeled_else_generate_takes_if_label() {
    // A block nested in an earlier branch must not lend its label to a later
    // unlabeled branch; only an explicit label overrides the `if` label.
    let code = r#"module ModuleA #(
    param P: u32 = 0,
) {
    if P == 0 :g /* label */ {
        for i in 0..1 :g_for {
            let _a: logic = i;
        }
    } else if P == 1 {
        :g_named {
            let _b: logic = 1;
        }
    } else if P == 2 :g_override {
        let _c: logic = 1;
    } else {
        let _d: logic = 1;
    }
}
"#;

    let expect = r#"module prj_ModuleA #(
    parameter int unsigned P = 0
);
    if (P == 0) begin :g /* label */
        for (genvar i = 0; i < 1; i++) begin :g_for
            logic _a; always_comb _a = i;
        end
    end else if (P == 1) begin :g
        if (1) begin :g_named
            logic _b; always_comb _b = 1;
        end
    end else if (P == 2) begin :g_override
        logic _c; always_comb _c = 1;
    end else begin :g
        logic _d; always_comb _d = 1;
    end
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();
    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn generate_block_label_and_leading_comment() {
    // A label written on an earlier line must not widen the gap below it.
    let code = r#"module ModuleA {
    :label_a {
        // on the same line as the label
        let _a: logic = 1;
    }

    :label_b


    {
        // three lines below the label
        let _b: logic = 1;
    }
}
"#;

    let expect = r#"module prj_ModuleA;
    if (1) begin :label_a
        // on the same line as the label
        logic _a; always_comb _a = 1;
    end

    if (1) begin :label_b
        // three lines below the label
        logic _b; always_comb _b = 1;
    end
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();
    let ret = emit(&metadata, code);

    assert_eq!(ret, expect);
}

#[test]
fn generate_block_leading_comment_is_stripped() {
    let code = r#"module ModuleA {
    :label_a {
        // stripped with every other comment
        let _a: logic = 1;
    }
}
"#;

    let mut metadata = Metadata::create_default("prj").unwrap();
    metadata.build.strip_comments = true;

    let ret = emit(&metadata, code);

    assert!(!ret.contains("stripped with every other comment"));
    assert!(ret.contains("begin :label_a"));
}

/// A `gen` declaration bound with `type` has no name in the generated SV, so a
/// cast through it used to expand into `logic [5-1:0]'(0)`, which is not a legal
/// SystemVerilog cast. The declaration must produce a `typedef` instead, and the
/// cast must name it. Every other position keeps the expanded type.
/// (refs: veryl-lang/veryl#3479)
#[test]
fn gen_type_declaration_is_emitted_as_typedef() {
    let metadata = Metadata::create_default("prj").unwrap();

    let code = r#"module ModuleA {
    gen T: type = logic<5>;
    let _a: T = 0 as T;
}
"#;

    let expect = r#"module prj_ModuleA;
    typedef logic [5-1:0] T;
    logic [5-1:0] _a; always_comb _a = T'(0);
endmodule
//# sourceMappingURL=test.sv.map
"#;

    assert_eq!(emit(&metadata, code), expect);

    // A `gen` declaration inside a generate block belongs to that block's scope,
    // so its `typedef` is emitted there too.
    let code = r#"module ModuleA {
    for i in 0..2 :g {
        gen T: type = logic<5>;
        let _a: T = 0 as T;
    }
}
"#;

    let expect = r#"module prj_ModuleA;
    for (genvar i = 0; i < 2; i++) begin :g
        typedef logic [5-1:0] T;
        logic [5-1:0] _a; always_comb _a = T'(0);
    end
endmodule
//# sourceMappingURL=test.sv.map
"#;

    assert_eq!(emit(&metadata, code), expect);

    // A `gen` declaration passed as a generic argument is resolved to the type
    // itself at the instantiation, so the generic instance carries no name for
    // it either. Each instance needs its own `typedef` at the head of its body.
    let code = r#"module ModuleA {
    gen T: type = logic<5>;

    inst u: ModuleB::<T>;
    let _a: logic = FuncA::<T>(0);
}
module ModuleB::<T: type> {
    let _b: T = 0 as T;
}
function FuncA::<T: type> (a: input logic) -> logic {
    let b: T = a as T;
    return b[0];
}
"#;

    let expect = r#"module prj_ModuleA;
    typedef logic [5-1:0] T;

    prj___ModuleB__logic_5 u  ();
    logic                  _a; always_comb _a = __FuncA__logic_5(0);

    function automatic logic __FuncA__logic_5(
        input var logic a
    ) ;
        typedef logic [5-1:0] T;
        logic [5-1:0] b;
        b = T'(a);
        return b[0];
    endfunction
endmodule
module prj___ModuleB__logic_5;
    typedef logic [5-1:0] T;
    logic [5-1:0] _b; always_comb _b = T'(0);
endmodule

//# sourceMappingURL=test.sv.map
"#;

    assert_eq!(emit(&metadata, code), expect);

    // A generic argument that is already a named type needs no `typedef`; the
    // cast keeps naming the type directly.
    let code = r#"package PkgA {
    enum EnumA: logic<2> {
        A,
        B,
    }
}
module ModuleA {
    inst u: ModuleB::<PkgA::EnumA>;
}
module ModuleB::<T: type> {
    let _a: T = 0 as T;
}
"#;

    let expect = r#"package prj_PkgA;
    typedef enum logic [2-1:0] {
        EnumA_A,
        EnumA_B
    } EnumA;
endpackage
module prj_ModuleA;
    prj___ModuleB__PkgA_EnumA u ();
endmodule
module prj___ModuleB__PkgA_EnumA;
    prj_PkgA::EnumA _a; always_comb _a = prj_PkgA::EnumA'(0);
endmodule
//# sourceMappingURL=test.sv.map
"#;

    assert_eq!(emit(&metadata, code), expect);
}

#[test]
fn reset_value_literal_polarity() {
    let code = r#"module ModuleA (
    i_rst0: input reset_async_high,
    i_rst1: input reset_async_low,
    i_rst2: input reset_sync_high,
    i_rst3: input reset_sync_low,
) {}

module ModuleB {
    inst u0: ModuleA (
        i_rst0: reset_active,
        i_rst1: reset_active,
        i_rst2: reset_active,
        i_rst3: reset_active,
    );
    inst u1: ModuleA (
        i_rst0: reset_inactive,
        i_rst1: reset_inactive,
        i_rst2: reset_inactive,
        i_rst3: reset_inactive,
    );
}
"#;

    let expect = r#"module prj_ModuleA (
    input var logic i_rst0,
    input var logic i_rst1,
    input var logic i_rst2,
    input var logic i_rst3
);
endmodule

module prj_ModuleB;
    prj_ModuleA u0 (
        .i_rst0 (1'b1),
        .i_rst1 (1'b0),
        .i_rst2 (1'b1),
        .i_rst3 (1'b0)
    );
    prj_ModuleA u1 (
        .i_rst0 (1'b0),
        .i_rst1 (1'b1),
        .i_rst2 (1'b0),
        .i_rst3 (1'b1)
    );
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();
    let ret = emit(&metadata, code);

    assert_eq!(ret, expect);
}

#[test]
fn reset_value_literal_reset_type() {
    let code = r#"module ModuleA (
    i_rst0: input reset,
    i_rst1: input reset,
) {}

module ModuleB {
    inst u: ModuleA (
        i_rst0: reset_active,
        i_rst1: reset_inactive,
    );
}
"#;

    for (reset_type, hold, release) in [
        (ResetType::AsyncHigh, "1'b1", "1'b0"),
        (ResetType::AsyncLow, "1'b0", "1'b1"),
        (ResetType::SyncHigh, "1'b1", "1'b0"),
        (ResetType::SyncLow, "1'b0", "1'b1"),
    ] {
        let expect = format!(
            r#"module prj_ModuleA (
    input var logic i_rst0,
    input var logic i_rst1
);
endmodule

module prj_ModuleB;
    prj_ModuleA u (
        .i_rst0 ({hold}),
        .i_rst1 ({release})
    );
endmodule
//# sourceMappingURL=test.sv.map
"#
        );

        let mut metadata = Metadata::create_default("prj").unwrap();
        metadata.build.reset_type = reset_type;
        let ret = emit(&metadata, code);

        assert_eq!(ret, expect);
    }
}

#[test]
fn reset_value_literal_context() {
    let code = r#"interface InterfaceA {
    var rst: reset_async_low;
    modport mp {
        rst: output,
    }
}

module ModuleA (
    i_rst : input  reset_sync_low,
    i_rsts: input  reset_async_high[2],
    if_a  : modport InterfaceA::mp,
    o_rst0: output reset_async_low,
    o_rst1: output reset_sync_high,
    o_a   : output logic<4>,
) {
    struct StructA {
        rst: reset_sync_high,
    }

    let a: reset_async_high = reset_active;
    var b: StructA;

    assign b.rst    = reset_inactive;
    assign if_a.rst = (reset_active);
    assign o_rst0   = reset_inactive;

    always_comb {
        o_rst1 = reset_active;
    }

    assign o_a[0] = a == reset_active;
    assign o_a[1] = reset_inactive != i_rst;
    assign o_a[2] = i_rsts[1] == reset_inactive;
    assign o_a[3] = b.rst != reset_active;
}
"#;

    let expect = r#"interface prj_InterfaceA;
    logic rst;
    modport mp (
        output rst
    );
endinterface

module prj_ModuleA (
    input var logic                 i_rst     ,
    input var logic                 i_rsts [2],
    prj_InterfaceA.mp         if_a      ,
    output var logic                 o_rst0    ,
    output var logic                 o_rst1    ,
    output var logic         [4-1:0] o_a   
);
    typedef struct packed {
        logic rst;
    } StructA;

    logic   a; always_comb a = 1'b1;
    StructA b;

    always_comb b.rst    = 1'b0;
    always_comb if_a.rst = (1'b0);
    always_comb o_rst0   = 1'b1;

    always_comb begin
        o_rst1 = 1'b1;
    end

    always_comb o_a[0] = a == 1'b1;
    always_comb o_a[1] = 1'b1 != i_rst;
    always_comb o_a[2] = i_rsts[1] == 1'b0;
    always_comb o_a[3] = b.rst != 1'b1;
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();
    let ret = emit(&metadata, code);

    assert_eq!(ret, expect);
}

#[test]
fn inline_function() {
    let code = r#"package PkgA {
    const C: u32 = 1;
}

interface InterfaceA {
    var ready: logic   ;
    var valid: logic   ;
    var data : logic<8>;

    #[inline]
    function ack() -> logic {
        return ready && valid;
    }

    function f() -> logic {
        return ready;
    }

    #[inline]
    function g() -> logic {
        return ack() && f() && data[0];
    }

    #[inline]
    function sum() -> logic<8> {
        return data + PkgA::C;
    }

    modport mp {
        ready: output,
        valid: input ,
        data : input ,
        ack  : import,
        f    : import,
        g    : import,
        sum  : import,
    }

    let _a: logic = ack();
}

module ModuleA (
    a_if: modport InterfaceA::mp,
) {
    inst b_if: InterfaceA [2];

    let _a: logic    = a_if.ack();
    let _b: logic    = a_if.g();
    let _c: logic<8> = b_if[1].sum() + 1;
}
"#;

    let expect = r#"package prj_PkgA;
    localparam int unsigned C = 1;
endpackage

package prj___InterfaceA__inline_types;
    typedef logic ack_ret_t;
    typedef logic g_ret_t;
    typedef logic [8-1:0] sum_ret_t;
endpackage
interface prj_InterfaceA;
    logic         ready;
    logic         valid;
    logic [8-1:0] data ;

    function automatic logic ack() ;
        return ready && valid;
    endfunction

    function automatic logic f() ;
        return ready;
    endfunction

    function automatic logic g() ;
        return prj___InterfaceA__inline_types::ack_ret_t'(ready && valid) && f() && data[0];
    endfunction

    function automatic logic [8-1:0] sum() ;
        return data + prj_PkgA::C;
    endfunction

    modport mp (
        output ready,
        input  valid,
        input  data ,
        import ack  ,
        import f    ,
        import g    ,
        import sum  
    );

    logic _a; always_comb _a = prj___InterfaceA__inline_types::ack_ret_t'(ready && valid);
endinterface

module prj_ModuleA (
    prj_InterfaceA.mp a_if
);
    prj_InterfaceA b_if [2] ();

    logic         _a; always_comb _a = prj___InterfaceA__inline_types::ack_ret_t'(a_if.ready && a_if.valid);
    logic         _b; always_comb _b = prj___InterfaceA__inline_types::g_ret_t'(prj___InterfaceA__inline_types::ack_ret_t'(a_if.ready
            && a_if.valid) && a_if.f() && a_if.data[0]);
    logic [8-1:0] _c; always_comb _c = prj___InterfaceA__inline_types::sum_ret_t'(b_if[1].data + prj_PkgA::C) + 1;
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn inline_function_generic_interface() {
    let code = r#"proto package ProtoPkgA {
    type T;
}

package PkgA::<W: u32> for ProtoPkgA {
    type T = logic<W>;
}

alias package PkgA8 = PkgA::<8>;

interface InterfaceA::<PKG: ProtoPkgA> {
    var ready: logic ;
    var valid: logic ;
    var data : PKG::T;

    #[inline]
    function ack() -> logic {
        return ready && valid;
    }

    #[inline]
    function get() -> PKG::T {
        return data;
    }

    #[inline]
    function ack_get() -> logic {
        return ack() && get() == 0;
    }

    modport mp {
        ready  : output,
        valid  : input ,
        data   : input ,
        ack    : import,
        get    : import,
        ack_get: import,
    }
}

#[expand(modport)]
module ModuleA (
    a_if: modport InterfaceA::<PkgA8>::mp [2],
) {
    let _a: logic = a_if[0].ack();
}

module ModuleB::<P: ProtoPkgA> (
    a_if: modport InterfaceA::<P>::mp,
) {
    let _b: P::T = a_if.get();
}

module ModuleC {
    inst a_if: InterfaceA::<PkgA8>;
    inst u   : ModuleB::<PkgA8> (
        a_if: a_if,
    );
}
"#;

    let expect = r#"

package prj___PkgA__8;
    typedef logic [8-1:0] T;
endpackage


package prj___InterfaceA____PkgA__8__inline_types;
    typedef logic ack_ret_t;
    typedef prj___PkgA__8::T get_ret_t;
    typedef logic ack_get_ret_t;
endpackage
interface prj___InterfaceA____PkgA__8;
    logic            ready;
    logic            valid;
    prj___PkgA__8::T data ;

    function automatic logic ack() ;
        return ready && valid;
    endfunction

    function automatic prj___PkgA__8::T get() ;
        return data;
    endfunction

    function automatic logic ack_get() ;
        return prj___InterfaceA____PkgA__8__inline_types::ack_ret_t'(ready && valid)
            && prj___InterfaceA____PkgA__8__inline_types::get_ret_t'(data) == 0;
    endfunction

    modport mp (
        output ready  ,
        input  valid  ,
        input  data   ,
        import ack    ,
        import get    ,
        import ack_get
    );
endinterface

module prj_ModuleA (
    output var logic            __a_if_0_ready,
    input  var logic            __a_if_0_valid,
    input  var prj___PkgA__8::T __a_if_0_data ,
    output var logic            __a_if_1_ready,
    input  var logic            __a_if_1_valid,
    input  var prj___PkgA__8::T __a_if_1_data 
);
    prj___InterfaceA____PkgA__8 a_if [2] ();
    always_comb begin
        __a_if_0_ready = a_if[0].ready ;
        a_if[0].valid  = __a_if_0_valid;
        a_if[0].data   = __a_if_0_data ;
    end
    always_comb begin
        __a_if_1_ready = a_if[1].ready ;
        a_if[1].valid  = __a_if_1_valid;
        a_if[1].data   = __a_if_1_data ;
    end
    logic _a; always_comb _a = prj___InterfaceA____PkgA__8__inline_types::ack_ret_t'(a_if[0].ready && a_if[0].valid);
endmodule

module prj___ModuleB____PkgA__8 (
    prj___InterfaceA____PkgA__8.mp a_if
);
    prj___PkgA__8::T _b; always_comb _b = prj___InterfaceA____PkgA__8__inline_types::get_ret_t'(a_if.data);
endmodule

module prj_ModuleC;
    prj___InterfaceA____PkgA__8 a_if ();
    prj___ModuleB____PkgA__8 u (
        .a_if (a_if)
    );
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn inline_function_mixin_interface() {
    let code = r#"proto package ProtoPkgA {
    const W: u32;
}

package PkgA::<V: u32> for ProtoPkgA {
    const W: u32 = V;
}

alias package PkgA8 = PkgA::<8>;

interface InterfaceA {
    var a_ready: logic;
    var a_valid: logic;

    #[inline]
    function a_ack() -> logic {
        return a_ready && a_valid;
    }

    #[inline]
    function a_ack_valid() -> logic {
        return a_ack() && a_valid;
    }
}

interface InterfaceB::<PKG: ProtoPkgA> {
    var ready: logic        ;
    var valid: logic        ;
    var data : logic<PKG::W>;

    #[inline]
    function ack() -> logic {
        return ready && valid;
    }

    #[inline]
    function ack_zero() -> logic {
        return ack() && data == 0;
    }
}

interface InterfaceC::<PKG: ProtoPkgA> {
    mixin InterfaceA;
    mixin InterfaceB::<PKG>;

    #[inline]
    function c_ack() -> logic {
        return a_ack() && ack_zero();
    }
}

module ModuleA {
    inst b_if: InterfaceB::<PkgA8>;
    inst c_if: InterfaceC::<PkgA8>;

    let _c: logic = c_if.c_ack();
}
"#;

    let expect = r#"

package prj___PkgA__8;
    localparam int unsigned W = 8;
endpackage


package prj___InterfaceA__inline_types;
    typedef logic a_ack_ret_t;
    typedef logic a_ack_valid_ret_t;
endpackage
interface prj_InterfaceA;
    logic a_ready;
    logic a_valid;

    function automatic logic a_ack() ;
        return a_ready && a_valid;
    endfunction

    function automatic logic a_ack_valid() ;
        return prj___InterfaceA__inline_types::a_ack_ret_t'(a_ready && a_valid) && a_valid;
    endfunction
endinterface

package prj___InterfaceB____PkgA__8__inline_types;
    typedef logic ack_ret_t;
    typedef logic ack_zero_ret_t;
endpackage
interface prj___InterfaceB____PkgA__8;
    logic                        ready;
    logic                        valid;
    logic [prj___PkgA__8::W-1:0] data ;

    function automatic logic ack() ;
        return ready && valid;
    endfunction

    function automatic logic ack_zero() ;
        return prj___InterfaceB____PkgA__8__inline_types::ack_ret_t'(ready && valid) && data == 0;
    endfunction
endinterface

package prj___InterfaceC____PkgA__8__inline_types;
    typedef logic c_ack_ret_t;
endpackage
interface prj___InterfaceC____PkgA__8;
    logic a_ready;
    logic a_valid;

    function automatic logic a_ack() ;
        return a_ready && a_valid;
    endfunction

    function automatic logic a_ack_valid() ;
        return prj___InterfaceA__inline_types::a_ack_ret_t'(a_ready && a_valid) && a_valid;
    endfunction
    logic                        ready;
    logic                        valid;
    logic [prj___PkgA__8::W-1:0] data ;

    function automatic logic ack() ;
        return ready && valid;
    endfunction

    function automatic logic ack_zero() ;
        return prj___InterfaceB____PkgA__8__inline_types::ack_ret_t'(ready && valid) && data == 0;
    endfunction

    function automatic logic c_ack() ;
        return prj___InterfaceA__inline_types::a_ack_ret_t'(a_ready && a_valid)
            && prj___InterfaceB____PkgA__8__inline_types::ack_zero_ret_t'(prj___InterfaceB____PkgA__8__inline_types::ack_ret_t'(ready
                    && valid) && data == 0);
    endfunction
endinterface

module prj_ModuleA;
    prj___InterfaceB____PkgA__8 b_if ();
    prj___InterfaceC____PkgA__8 c_if ();

    logic _c; always_comb _c = prj___InterfaceC____PkgA__8__inline_types::c_ack_ret_t'(prj___InterfaceA__inline_types::a_ack_ret_t'(c_if.a_ready
            && c_if.a_valid)
        && prj___InterfaceB____PkgA__8__inline_types::ack_zero_ret_t'(prj___InterfaceB____PkgA__8__inline_types::ack_ret_t'(c_if.ready
                && c_if.valid) && c_if.data == 0));
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn inline_function_call_via_mixin_interface() {
    let code = r#"proto package ProtoPkgA {
    const W: u32;
}

package PkgA::<V: u32> for ProtoPkgA {
    const W: u32 = V;
}

alias package PkgA8 = PkgA::<8>;

interface InterfaceA::<PKG: ProtoPkgA> {
    var ready: logic        ;
    var valid: logic        ;
    var data : logic<PKG::W>;

    #[inline]
    function ack() -> logic {
        return ready && valid;
    }

    #[inline]
    function ack_zero() -> logic {
        return ack() && data == 0;
    }
}

interface InterfaceB::<PKG: ProtoPkgA> {
    mixin InterfaceA::<PKG>;

    modport mp {
        ready   : input ,
        valid   : input ,
        data    : input ,
        ack     : import,
        ack_zero: import,
    }
}

module ModuleA (
    b_if: modport InterfaceB::<PkgA8>::mp,
) {
    let _a: logic = b_if.ack();
    let _b: logic = b_if.ack_zero();
}

module ModuleB {
    inst b_if: InterfaceB::<PkgA8>;

    let _a: logic = b_if.ack();
    let _b: logic = b_if.ack_zero();
}
"#;

    let expect = r#"

package prj___PkgA__8;
    localparam int unsigned W = 8;
endpackage


package prj___InterfaceA____PkgA__8__inline_types;
    typedef logic ack_ret_t;
    typedef logic ack_zero_ret_t;
endpackage
interface prj___InterfaceA____PkgA__8;
    logic                        ready;
    logic                        valid;
    logic [prj___PkgA__8::W-1:0] data ;

    function automatic logic ack() ;
        return ready && valid;
    endfunction

    function automatic logic ack_zero() ;
        return prj___InterfaceA____PkgA__8__inline_types::ack_ret_t'(ready && valid) && data == 0;
    endfunction
endinterface

interface prj___InterfaceB____PkgA__8;
    logic                        ready;
    logic                        valid;
    logic [prj___PkgA__8::W-1:0] data ;

    function automatic logic ack() ;
        return ready && valid;
    endfunction

    function automatic logic ack_zero() ;
        return prj___InterfaceA____PkgA__8__inline_types::ack_ret_t'(ready && valid) && data == 0;
    endfunction

    modport mp (
        input  ready   ,
        input  valid   ,
        input  data    ,
        import ack     ,
        import ack_zero
    );
endinterface

module prj_ModuleA (
    prj___InterfaceB____PkgA__8.mp b_if
);
    logic _a; always_comb _a = prj___InterfaceA____PkgA__8__inline_types::ack_ret_t'(b_if.ready && b_if.valid);
    logic _b; always_comb _b = prj___InterfaceA____PkgA__8__inline_types::ack_zero_ret_t'(prj___InterfaceA____PkgA__8__inline_types::ack_ret_t'(b_if.ready
            && b_if.valid) && b_if.data == 0);
endmodule

module prj_ModuleB;
    prj___InterfaceB____PkgA__8 b_if ();

    logic _a; always_comb _a = prj___InterfaceA____PkgA__8__inline_types::ack_ret_t'(b_if.ready && b_if.valid);
    logic _b; always_comb _b = prj___InterfaceA____PkgA__8__inline_types::ack_zero_ret_t'(prj___InterfaceA____PkgA__8__inline_types::ack_ret_t'(b_if.ready
            && b_if.valid) && b_if.data == 0);
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let metadata = Metadata::create_default("prj").unwrap();

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn inline_function_flatten_array_interface() {
    let code = r#"interface InterfaceA {
    var ready: logic;
    var valid: logic;

    #[inline]
    function ack() -> logic {
        return ready && valid;
    }
}

module ModuleA {
    inst a_if: InterfaceA [2, 3];

    let _a: logic = a_if[1][2].ack();
}
"#;

    let expect = r#"package prj___InterfaceA__inline_types;
    typedef logic ack_ret_t;
endpackage
interface prj_InterfaceA;
    logic ready;
    logic valid;

    function automatic logic ack() ;
        return ready && valid;
    endfunction
endinterface

module prj_ModuleA;
    prj_InterfaceA a_if [2*3] ();

    logic _a; always_comb _a = prj___InterfaceA__inline_types::ack_ret_t'(a_if[(1)*(3)+(2)].ready
        && a_if[(1)*(3)+(2)].valid);
endmodule
//# sourceMappingURL=test.sv.map
"#;

    let mut metadata = Metadata::create_default("prj").unwrap();

    metadata.build.flatten_array_interface = true;

    let ret = emit(&metadata, code);

    println!("ret\n{}exp\n{}", ret, expect);
    assert_eq!(ret, expect);
}

#[test]
fn testbench_module_is_not_emitted() {
    let metadata = Metadata::create_default("prj").unwrap();

    let code = r#"module ModuleTop (
    o_cnt: output logic<8>,
) {
    assign o_cnt = 0;
}

#[testbench]
module ModuleTb (
    o_cnt: output logic<8>,
) {
    inst clk: $tb::clock_gen;
    var cnt: logic<8>;
    always_ff (clk) {
        cnt = cnt + 1;
    }
    assign o_cnt = cnt;
    initial {
        clk.next(5);
    }
}
"#;

    let ret = emit(&metadata, code);

    assert!(ret.contains("module prj_ModuleTop"));
    assert!(!ret.contains("module prj_ModuleTb"));
    assert!(!ret.contains("clock_gen"));
}

#[test]
fn other_project_generic_default_argument() {
    let dependency = r#"pub package lib_pkg {
    const WIDTH: u32 = 8;
}
pub module gen_module::<W: u32 = lib_pkg::WIDTH> (
    o: output logic<W>,
) {
    assign o = 0;
}
"#;
    // `lib_pkg` of the referring project is not what the default value names.
    let root = r#"package lib_pkg {
    const WIDTH: u32 = 4;
}
module Top (
    a: output logic<8>,
    b: output logic<8>,
) {
    inst u0: dep::gen_module::<> (o: a);
    inst u1: dep::gen_module::<dep::lib_pkg::WIDTH> (o: b);
}
"#;

    let metadata = Metadata::create_default("root").unwrap();
    let ret = emit_projects(&metadata, &[("dep", dependency), ("root", root)]);
    let name = |inst: &str| {
        let line = ret.lines().find(|x| x.contains(inst)).unwrap();
        line.split_whitespace().next().unwrap().to_string()
    };
    assert_eq!(name(" u0 "), name(" u1 "), "{ret}");
}
