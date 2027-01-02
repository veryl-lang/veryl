mod function_return;

use crate::conv::Context;
use crate::ir::{Component, Ir};
use crate::{Analyzer, attribute_table, symbol_table};
use similar::{ChangeTag, TextDiff};
use veryl_metadata::Metadata;
use veryl_parser::{Parser, resource_table};

#[test]
fn folding_preserves_elaboration_constness() {
    use crate::ir::{Comptime, Expression, Op};
    use crate::value::Value;
    use veryl_parser::token_range::TokenRange;

    for runtime_dependent in [false, true] {
        let token = TokenRange::default();
        let mut lhs = Expression::create_value(Value::new(1, 32, false), token);
        // A procedural induction variable can have exactly the same known
        // value as a genvar, but only the latter is an elaboration constant.
        lhs.comptime_mut().runtime_dependent = runtime_dependent;
        let rhs = Expression::create_value(Value::new(2, 32, false), token);
        let mut expression = Expression::Binary(
            Box::new(lhs),
            Op::Add,
            Box::new(rhs),
            Box::new(Comptime::create_unknown(token)),
        );
        let mut context = Context::default();
        for _ in 0..2 {
            let comptime = expression.eval_comptime(&mut context, None);
            assert_eq!(comptime.get_value().unwrap().to_u64(), Some(3));
            assert!(comptime.is_const);
            assert_eq!(comptime.is_elaboration_const(), !runtime_dependent);
            assert_eq!(
                expression.eval_elaboration_const(&context),
                !runtime_dependent
            );
        }
        assert!(matches!(expression, Expression::Term(_)));
    }
}

#[test]
fn elaboration_constness_does_not_require_a_known_value() {
    use crate::ir::{Comptime, Expression, Factor};
    use veryl_parser::token_range::TokenRange;

    let mut comptime = Comptime::create_unknown(TokenRange::default());
    // External SV constants are eligible even though Veryl has no value.
    comptime.is_const = true;
    let mut expression = Expression::Term(Box::new(Factor::Value(comptime)));
    let mut context = Context::default();
    let comptime = expression.eval_comptime(&mut context, None);
    assert!(comptime.value.is_unknown());
    assert!(comptime.is_elaboration_const());
}

fn opaque_constant_tree(depth: usize) -> super::Expression {
    use super::{Comptime, Expression, Factor, Op};
    use veryl_parser::token_range::TokenRange;

    let token = TokenRange::default();
    if depth == 0 {
        let mut comptime = Comptime::create_unknown(token);
        comptime.is_const = true;
        Expression::Term(Box::new(Factor::Value(comptime)))
    } else {
        Expression::Binary(
            Box::new(opaque_constant_tree(depth - 1)),
            Op::Add,
            Box::new(opaque_constant_tree(depth - 1)),
            Box::new(Comptime::create_unknown(token)),
        )
    }
}

#[test]
fn elaboration_constness_reuses_evaluated_unknown_trees() {
    use super::expression::ELABORATION_CLASSIFICATIONS;

    for depth in [4, 8] {
        let mut expression = opaque_constant_tree(depth);
        let mut context = Context::default();
        expression.eval_comptime(&mut context, None);
        assert!(expression.comptime().evaluated);
        assert!(expression.comptime().is_elaboration_const());
        assert!(expression.comptime().value.is_unknown());

        ELABORATION_CLASSIFICATIONS.set(0);
        for _ in 0..100 {
            assert!(expression.eval_elaboration_const(&context));
            assert!(
                expression
                    .eval_comptime(&mut context, None)
                    .is_elaboration_const()
            );
        }
        assert_eq!(ELABORATION_CLASSIFICATIONS.get(), 0);
    }
}

#[test]
fn elaboration_constness_reuses_unevaluated_subtrees() {
    use super::expression::ELABORATION_CLASSIFICATIONS;
    use super::{Comptime, Expression, Op};
    use veryl_parser::token_range::TokenRange;

    let context = Context::default();
    let mut expression = opaque_constant_tree(0);
    ELABORATION_CLASSIFICATIONS.set(0);
    assert!(expression.eval_elaboration_const(&context));
    for _ in 0..128 {
        expression = Expression::Binary(
            Box::new(expression),
            Op::Add,
            Box::new(opaque_constant_tree(0)),
            Box::new(Comptime::create_unknown(TokenRange::default())),
        );
        assert!(expression.eval_elaboration_const(&context));
    }
    assert_eq!(ELABORATION_CLASSIFICATIONS.get(), 257);
}

#[test]
fn elaboration_constness_cache_does_not_follow_reused_metadata() {
    use super::{Expression, Op};

    let context = Context::default();
    let mut source = opaque_constant_tree(1);
    assert!(source.eval_elaboration_const(&context));
    let mut runtime = opaque_constant_tree(0);
    runtime.comptime_mut().is_const = false;
    let mut expression = Expression::Binary(
        Box::new(runtime),
        Op::Add,
        Box::new(opaque_constant_tree(0)),
        Box::new(source.comptime().clone()),
    );
    assert!(!expression.eval_elaboration_const(&context));
    // Updating a leaf through the metadata accessor also invalidates its cache.
    let mut leaf = opaque_constant_tree(0);
    assert!(leaf.eval_elaboration_const(&context));
    leaf.comptime_mut().is_const = false;
    assert!(!leaf.eval_elaboration_const(&context));
}

#[test]
fn elaboration_constness_if_chain_work_is_linear() {
    use super::expression::ELABORATION_CLASSIFICATIONS;

    let mut previous = None;
    for arms in [16, 32, 64] {
        let expression = format!("{}32'd0", "if $sv::pkg::COND ? 32'd1 : ".repeat(arms));
        let code = format!("module Top(o: output logic<32>) {{ assign o = {expression}; }}");
        ELABORATION_CLASSIFICATIONS.set(0);
        analyzed_ir(&code, false);
        let visits = ELABORATION_CLASSIFICATIONS.get();
        if let Some(previous) = previous {
            assert!(
                visits <= 2 * previous + 8,
                "{arms} arms: {visits} visits, previous: {previous}"
            );
        }
        previous = Some(visits);
    }
}

#[track_caller]
fn check_ir(code: &str, exp: &str) {
    check_ir_with(code, exp, false);
}

/// Checks the IR the native simulator builds from, with its decided loops
/// peeled.
#[track_caller]
fn check_peeled_ir(code: &str, exp: &str) {
    check_ir_with(code, exp, true);
}

#[track_caller]
fn check_ir_with(code: &str, exp: &str, peel: bool) {
    let ir = analyzed_ir(code, peel).to_string();
    let diff = TextDiff::from_lines(ir.as_str(), exp);
    for change in diff.iter_all_changes() {
        if matches!(change.tag(), ChangeTag::Insert | ChangeTag::Delete) {
            let text = &format!("{}{}", change.tag(), change);
            dbg!(text);
        }
    }

    println!("ir\n{}exp\n{}", ir, exp);

    assert!(ir.as_str() == exp);
}

fn analyzed_ir(code: &str, peel: bool) -> Ir {
    symbol_table::clear();
    attribute_table::clear();

    let metadata = Metadata::create_default("prj").unwrap();
    let parser = Parser::parse(code, &"").unwrap();
    let analyzer = Analyzer::new(&metadata);
    let mut context = Context::default();

    let mut ir = Ir::default();

    let mut errors = vec![];
    errors.append(&mut analyzer.analyze_pass1("prj", &parser.veryl));
    errors.append(&mut Analyzer::analyze_post_pass1());
    errors.append(&mut analyzer.analyze_pass2(&parser.veryl, &mut context, Some(&mut ir)));
    errors.append(&mut Analyzer::analyze_post_pass2(&ir));

    dbg!(&errors);

    if peel {
        for component in &mut ir.components {
            if let Component::Module(module) = component {
                let mut context = Context::default();
                context.variables = module.variables.clone();
                let mut declarations = module.declarations.clone();
                crate::ir::peel::peel_decided_loops(&mut context, module, &mut declarations);
                module.declarations = declarations;
            }
        }
    }

    ir
}

#[test]
fn constant_type_contexts() {
    let code = r#"
module ModuleA {
    const P: signed logic<8> = 64'd255;
    const UNSIGNED: logic<8> = 64'd511;
    const NEGATIVE: signed logic<8> = 64'd384;
    const POSITIVE: signed logic<8> = 64'd383;
    const ONE: bit = 64'd3;

    let _value: logic<64> = P;
    const WIDENED: logic<64> = P;
    const UNSIGNED_VALUE: logic<64> = UNSIGNED;
    const NEGATIVE_VALUE: logic<128> = NEGATIVE;
    const POSITIVE_VALUE: logic<64> = POSITIVE;
    const MIXED_VALUE: logic<64> = NEGATIVE + 64'd0;
    const MASK: logic<64> = {ONE repeat 64};
}
"#;

    let exp = r#"module ModuleA {
  const var0(P): signed logic<8> = 8'shff;
  const var1(UNSIGNED): logic<8> = 8'hff;
  const var2(NEGATIVE): signed logic<8> = 8'sh80;
  const var3(POSITIVE): signed logic<8> = 8'sh7f;
  const var4(ONE): bit = 1'h1;
  let var5(_value): logic<64> = 64'hxxxxxxxxxxxxxxxx;
  const var6(WIDENED): logic<64> = 64'hffffffffffffffff;
  const var7(UNSIGNED_VALUE): logic<64> = 64'h00000000000000ff;
  const var8(NEGATIVE_VALUE): logic<128> = 128'hffffffffffffffffffffffffffffff80;
  const var9(POSITIVE_VALUE): logic<64> = 64'h000000000000007f;
  const var10(MIXED_VALUE): logic<64> = 64'h0000000000000080;
  const var11(MASK): logic<64> = 64'hffffffffffffffff;

  comb {
    var5 = 8'shff;
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn basic() {
    let code = r#"
    module ModuleA (
        clk: input  clock    ,
        rst: input  reset    ,
        a  : output logic    ,
        b  : output logic<32>,
    ) {
        let c: logic = a;
        var d: logic<32>;
        var e: logic;
        var f: logic;
        always_ff {
            if_reset {
                a = 0;
                b = 0;
            } else {
                a = ~a;
                b = b + 1;
            }
        }
        always_comb {
            d = b * 3;
            if f {
                e = 0;
            } else {
                e = 1;
            }
        }
    }
    "#;

    let exp = r#"module ModuleA {
  input var0(clk): clock = 1'hx;
  input var1(rst): reset = 1'hx;
  output var2(a): logic = 1'hx;
  output var3(b): logic<32> = 32'hxxxxxxxx;
  let var4(c): logic = 1'hx;
  var var5(d): logic<32> = 32'hxxxxxxxx;
  var var6(e): logic = 1'hx;
  var var7(f): logic = 1'hx;

  comb {
    var4 = var2;
  }
  ff (var0, var1) {
    if_reset {
      var2 = 32'sh00000000;
      var3 = 32'sh00000000;
    } else {
      var2 = (~ var2);
      var3 = (var3 + 32'sh00000001);
    }
  }
  comb {
    var5 = (var3 * 32'sh00000003);
    if var7 {
      var6 = 32'sh00000000;
    } else {
      var6 = 32'sh00000001;
    }
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn branch() {
    let code = r#"
    module ModuleA (
        clk: input  clock    ,
        rst: input  reset    ,
        a  : output logic<32>,
        b  : output logic<32>,
        c  : input  logic<32>,
        d  : output logic<32>,
        e  : input  logic<32>,
        f  : output logic<32>,
    ) {
        var g: logic;
        var h: logic;
        var i: logic;
        always_ff {
            if_reset {
                a = 0;
            } else if g {
                a = 1;
            } else if h {
                a = 2;
            } else {
                a = 3;
            }
        }
        always_comb {
            if g {
                b = 0;
            } else if h {
                b = 1;
            } else if i {
                b = 2;
            } else {
                b = 3;
            }
            case c {
                0: d = 0;
                1: d = 1;
                2: d = 2;
                3: d = 3;
                default: d = 4;
            }
            switch {
                e == 0: f = 0;
                e >= 1: f = 1;
                e >: 2: f = 2;
                e <= 3: f = 3;
                default: f = 4;
            }
        }
    }
    "#;

    let exp = r#"module ModuleA {
  input var0(clk): clock = 1'hx;
  input var1(rst): reset = 1'hx;
  output var2(a): logic<32> = 32'hxxxxxxxx;
  output var3(b): logic<32> = 32'hxxxxxxxx;
  input var4(c): logic<32> = 32'hxxxxxxxx;
  output var5(d): logic<32> = 32'hxxxxxxxx;
  input var6(e): logic<32> = 32'hxxxxxxxx;
  output var7(f): logic<32> = 32'hxxxxxxxx;
  var var8(g): logic = 1'hx;
  var var9(h): logic = 1'hx;
  var var10(i): logic = 1'hx;

  ff (var0, var1) {
    if_reset {
      var2 = 32'sh00000000;
    } else {
      if var8 {
        var2 = 32'sh00000001;
      } else {
        if var9 {
          var2 = 32'sh00000002;
        } else {
          var2 = 32'sh00000003;
        }
      }
    }
  }
  comb {
    if var8 {
      var3 = 32'sh00000000;
    } else {
      if var9 {
        var3 = 32'sh00000001;
      } else {
        if var10 {
          var3 = 32'sh00000002;
        } else {
          var3 = 32'sh00000003;
        }
      }
    }
    case var4 {
      32'sh00000000: {
        var5 = 32'sh00000000;
      }
      32'sh00000001: {
        var5 = 32'sh00000001;
      }
      32'sh00000002: {
        var5 = 32'sh00000002;
      }
      32'sh00000003: {
        var5 = 32'sh00000003;
      }
      default: {
        var5 = 32'sh00000004;
      }
    }
    if (var6 == 32'sh00000000) {
      var7 = 32'sh00000000;
    } else {
      if (var6 >= 32'sh00000001) {
        var7 = 32'sh00000001;
      } else {
        if (var6 >: 32'sh00000002) {
          var7 = 32'sh00000002;
        } else {
          if (var6 <= 32'sh00000003) {
            var7 = 32'sh00000003;
          } else {
            var7 = 32'sh00000004;
          }
        }
      }
    }
  }
}
"#;

    check_ir(code, exp);
}

// Regression for `Ir::clone()` stack overflow on deeply chained case
// statements: when case was lowered to a nested-If chain, derived Clone
// recursed linearly in arm count and overflowed at N ≈ 2048.  The
// structural assertion catches a regression cheaply before the
// stack-bound clone runs.
#[test]
fn large_case_no_stack_overflow_on_clone() {
    symbol_table::clear();
    attribute_table::clear();

    const N: usize = 1024;
    let mut code = String::from(
        "module ModuleA (a: input logic<11>, o: output logic<32>) {\n  always_comb {\n    case a {\n",
    );
    for i in 0..N {
        code.push_str(&format!("      11'h{:03x}: o = 32'h{:08x};\n", i, i));
    }
    code.push_str("      default: o = 32'hffffffff;\n    }\n  }\n}\n");

    let metadata = Metadata::create_default("prj").unwrap();
    let parser = Parser::parse(&code, &"").unwrap();
    let analyzer = Analyzer::new(&metadata);
    let mut context = Context::default();
    let mut ir = Ir::default();

    let mut errors = vec![];
    errors.append(&mut analyzer.analyze_pass1("prj", &parser.veryl));
    errors.append(&mut Analyzer::analyze_post_pass1());
    errors.append(&mut analyzer.analyze_pass2(&parser.veryl, &mut context, Some(&mut ir)));
    errors.append(&mut Analyzer::analyze_post_pass2(&ir));
    assert!(
        errors.is_empty(),
        "analyzer must accept a {N}-arm case without errors, got: {errors:?}"
    );

    // Pre-flight check: panic here on regression so the stack-bound
    // clone below doesn't overflow and abort the whole test process.
    let text = ir.to_string();
    assert!(
        text.contains("case var0 {"),
        "expected Statement::Case rendering in IR — lowering may have regressed to nested If"
    );
    assert!(
        !text.contains("if (var0 ==?"),
        "found nested-If from case lowering — Statement::Case must be the only form"
    );
    assert!(
        !text.contains("(var0 ==?"),
        "found `(var0 ==?` in arm rendering — patterns should be rendered directly"
    );

    let cloned: Ir = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(move || ir.clone())
        .unwrap()
        .join()
        .expect("Statement::Case clone must not overflow 256 KB stack");

    assert_eq!(text, cloned.to_string(), "clone must preserve IR rendering");
}

#[test]
fn generate_if() {
    let code = r#"
    module ModuleA #(
        param N: u32 = 1,
    ) {
        if N == 0 :g {
            let a: logic = 1;
        } else {
            let b: logic = 2;
        }
    }
    module ModuleB #(
        param N: u32 = 0,
    ) {
        if N == 0 :g {
            let a: logic = 1;
        } else {
            let b: logic = 2;
        }
    }
    "#;

    let exp = r#"module ModuleA {
  param var0(N): bit<32> = 32'h00000001;
  let var1(g.b): logic = 1'hx;

  comb {
    var1 = 32'sh00000002;
  }
}
module ModuleB {
  param var0(N): bit<32> = 32'h00000000;
  let var1(g.a): logic = 1'hx;

  comb {
    var1 = 32'sh00000001;
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn generate_for() {
    let code = r#"
    module ModuleA #(
        param N: u32 = 4,
    ) {
        for i in 0..N :g {
            let a: logic = i;
        }
    }
    "#;

    let exp = r#"module ModuleA {
  param var0(N): bit<32> = 32'h00000004;
  const var1(g[0].i): bit<32> = 32'h00000000;
  let var2(g[0].a): logic = 1'hx;
  const var3(g[1].i): bit<32> = 32'h00000001;
  let var4(g[1].a): logic = 1'hx;
  const var5(g[2].i): bit<32> = 32'h00000002;
  let var6(g[2].a): logic = 1'hx;
  const var7(g[3].i): bit<32> = 32'h00000003;
  let var8(g[3].a): logic = 1'hx;

  comb {
    var2 = 32'h00000000;
  }
  comb {
    var4 = 32'h00000001;
  }
  comb {
    var6 = 32'h00000002;
  }
  comb {
    var8 = 32'h00000003;
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn inst() {
    let code = r#"
    module ModuleA (
        i_clk: input  clock,
        i_rst: input  reset,
        i_dat: input  logic,
        o_dat: output logic,
    ) {
    }
    module ModuleB (
        i_clk: input  clock,
        i_rst: input  reset,
        i_dat: input  logic,
        o_dat: output logic,
    ) {
        inst u: ModuleA (
            i_clk,
            i_rst,
            i_dat,
            o_dat,
        );
    }
    "#;

    let exp = r#"module ModuleA {
  input var0(i_clk): clock = 1'hx;
  input var1(i_rst): reset = 1'hx;
  input var2(i_dat): logic = 1'hx;
  output var3(o_dat): logic = 1'hx;

}
module ModuleB {
  input var0(i_clk): clock = 1'hx;
  input var1(i_rst): reset = 1'hx;
  input var2(i_dat): logic = 1'hx;
  output var3(o_dat): logic = 1'hx;

  inst u (
    var0 <- var0;
    var1 <- var1;
    var2 <- var2;
    var3 -> var3;
  ) {
    module ModuleA {
      input var0(i_clk): clock = 1'hx;
      input var1(i_rst): reset = 1'hx;
      input var2(i_dat): logic = 1'hx;
      output var3(o_dat): logic = 1'hx;

    }
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn system_function() {
    let code = r#"
    module ModuleA {
        let a0: logic = $clog2(0);
        let a1: logic = $clog2(1);
        let a2: logic = $clog2(2);
        let a3: logic = $clog2(3);
        let a4: logic = $clog2(4);
        let a5: logic = $clog2(5);
        const b0: u32 = $clog2(0);
        const b1: u32 = $clog2(1);
        const b2: u32 = $clog2(2);
        const b3: u32 = $clog2(3);
        const b4: u32 = $clog2(4);
        const b5: u32 = $clog2(5);
    }
    "#;

    let exp = r#"module ModuleA {
  let var0(a0): logic = 1'hx;
  let var1(a1): logic = 1'hx;
  let var2(a2): logic = 1'hx;
  let var3(a3): logic = 1'hx;
  let var4(a4): logic = 1'hx;
  let var5(a5): logic = 1'hx;
  const var6(b0): bit<32> = 32'h00000000;
  const var7(b1): bit<32> = 32'h00000000;
  const var8(b2): bit<32> = 32'h00000001;
  const var9(b3): bit<32> = 32'h00000002;
  const var10(b4): bit<32> = 32'h00000002;
  const var11(b5): bit<32> = 32'h00000003;

  comb {
    var0 = 32'sh00000000;
  }
  comb {
    var1 = 32'sh00000000;
  }
  comb {
    var2 = 32'sh00000001;
  }
  comb {
    var3 = 32'sh00000002;
  }
  comb {
    var4 = 32'sh00000002;
  }
  comb {
    var5 = 32'sh00000003;
  }
}
"#;

    check_ir(code, exp);

    let code = r#"
module ModuleA {
    const A: bit<65> = 65'h00000000000000000;
    const B: bit<65> = 65'h00000000000000001;
    const C: bit<65> = $signed(A + B);

    const D: bit<64> = 64'h0000000000000000;
    const E: bit<65> = 65'h00000000000000001;
    const F: bit<65> = $signed(D + E);

    const G: bit<64> = 64'h0000000000000000;
    const H: bit<64> = 64'h0000000000000001;
    const I: bit<65> = $signed(D + E);

    const J: bit<65> = 65'h00000000000000000;
    const K: bit<65> = 65'h00000000000000001;
    const L: bit<64> = $signed(A + B);
}
"#;

    let exp = r#"module ModuleA {
  const var0(A): bit<65> = 65'h00000000000000000;
  const var1(B): bit<65> = 65'h00000000000000001;
  const var2(C): bit<65> = 65'h00000000000000001;
  const var3(D): bit<64> = 64'h0000000000000000;
  const var4(E): bit<65> = 65'h00000000000000001;
  const var5(F): bit<65> = 65'h00000000000000001;
  const var6(G): bit<64> = 64'h0000000000000000;
  const var7(H): bit<64> = 64'h0000000000000001;
  const var8(I): bit<65> = 65'h00000000000000001;
  const var9(J): bit<65> = 65'h00000000000000000;
  const var10(K): bit<65> = 65'h00000000000000001;
  const var11(L): bit<64> = 64'h0000000000000001;

}
"#;

    check_ir(code, exp);
}

#[test]
fn testbench_initial_for_not_unrolled() {
    let code = r#"
    #[test(tb_sample)]
    module tb_sample {
        var a: logic<32> [4];
        initial {
            for i in 0..4 {
                a[i] = i;
            }
        }
    }
    "#;

    let exp = r#"module tb_sample {
  var var0[0](a): logic<32> = 32'hxxxxxxxx;
  var var0[1](a): logic<32> = 32'hxxxxxxxx;
  var var0[2](a): logic<32> = 32'hxxxxxxxx;
  var var0[3](a): logic<32> = 32'hxxxxxxxx;
  const var1(i): signed bit<32> = 32'shxxxxxxxx;

  initial {
    for i in 0..4 {
      var0[var1] = var1;
    }
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn comb_for() {
    let code = r#"
    module ModuleA {
        var a: logic<4>;

        always_comb {
            for i in 0..4 {
                a[i] = i + 1;
            }
        }
    }
    "#;

    let exp = r#"module ModuleA {
  var var0(a): logic<4> = 4'hx;
  const var1(i): signed bit<32> = 32'shxxxxxxxx;

  comb {
    for i in 0..4 {
      var0[var1] = (var1 + 32'sh00000001);
    }
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn const_function_with_static_for() {
    let code = r#"
    module ModuleA {
        function sum() -> u32 {
            var acc: u32;
            acc = 0;
            for i in 0..5 {
                acc += i;
            }
            return acc;
        }
        const A: u32 = sum();
    }
    "#;

    symbol_table::clear();
    attribute_table::clear();
    let metadata = Metadata::create_default("prj").unwrap();
    let parser = Parser::parse(code, &"").unwrap();
    let analyzer = Analyzer::new(&metadata);
    let mut context = Context::default();
    let mut ir = Ir::default();
    analyzer.analyze_pass1("prj", &parser.veryl);
    Analyzer::analyze_post_pass1();
    analyzer.analyze_pass2(&parser.veryl, &mut context, Some(&mut ir));
    Analyzer::analyze_post_pass2(&ir);
    let ir = ir.to_string();
    // sum() = 0+1+2+3+4 = 10 = 0xa
    assert!(
        ir.contains("0000000a"),
        "const A should be evaluated to 10 (0xa):\n{}",
        ir,
    );

    let code = r#"
    module ModuleA {
        function sum(n: input u32) -> u32 {
            var acc: u32;
            acc = 0;
            for i in 0..n {
                acc += i;
            }
            return acc;
        }
        const B: u32 = sum(5);
    }
    "#;

    symbol_table::clear();
    attribute_table::clear();
    let metadata = Metadata::create_default("prj").unwrap();
    let parser = Parser::parse(code, &"").unwrap();
    let analyzer = Analyzer::new(&metadata);
    let mut context = Context::default();
    let mut ir = Ir::default();
    analyzer.analyze_pass1("prj", &parser.veryl);
    Analyzer::analyze_post_pass1();
    analyzer.analyze_pass2(&parser.veryl, &mut context, Some(&mut ir));
    Analyzer::analyze_post_pass2(&ir);
    let ir = ir.to_string();
    // sum(5) = 0+1+2+3+4 = 10 = 0xa
    assert!(
        ir.contains("0000000a"),
        "const B should be evaluated to 10 (0xa):\n{}",
        ir,
    );
}

#[test]
fn const_function_ternary_untaken_arm_out_of_range() {
    let code = r#"
    module ModuleA {
        const T: logic<8> [2] = '{8'd3, 8'd5};
        function pick(w: input u32) -> logic<8> {
            return if w <: 2 ? T[w] : 8'd40;
        }
        const A: logic<8> = pick(2);
        const B: logic<8> = pick(1);
    }
    "#;

    let exp = r#"module ModuleA {
  const var0[0](T): logic<8> = 8'h03;
  const var0[1](T): logic<8> = 8'h05;
  var var2(pick.return): logic<8> = 8'h05;
  input var3(pick.w): bit<32> = 32'sh00000001;
  const var4(A): logic<8> = 8'h28;
  const var5(B): logic<8> = 8'h05;
  func var1(pick) -> var2 {
    var2 = ((var3 <: 32'sh00000002) ? var0[var3] : 8'h28);
  }

}
"#;

    check_ir(code, exp);
}

#[test]
fn const_function_ternary_untaken_arm_sizes_result() {
    // The unevaluable `T[w]` is 16 bits wide, so `8'd1` lands in a 16-bit
    // field of the concatenation.
    let code = r#"
    module ModuleA {
        const T: logic<16> [2] = '{16'd3, 16'd5};
        function pick(w: input u32) -> logic<24> {
            return {8'd2, if w <: 2 ? T[w] : 8'd1};
        }
        const A: logic<24> = pick(2);
    }
    "#;

    let exp = r#"module ModuleA {
  const var0[0](T): logic<16> = 16'h0003;
  const var0[1](T): logic<16> = 16'h0005;
  var var2(pick.return): logic<24> = 24'h020001;
  input var3(pick.w): bit<32> = 32'sh00000002;
  const var4(A): logic<24> = 24'h020001;
  func var1(pick) -> var2 {
    var2 = {8'h02, ((var3 <: 32'sh00000002) ? var0[var3] : 8'h01)};
  }

}
"#;

    check_ir(code, exp);
}

#[test]
fn msb_lsb() {
    let code = r#"
    module ModuleA {
        var a: logic<4>;
        let b: logic = a[msb];
        let c: logic = a[lsb];
    }
    "#;

    let exp = r#"module ModuleA {
  var var0(a): logic<4> = 4'hx;
  let var1(b): logic = 1'hx;
  let var2(c): logic = 1'hx;

  comb {
    var1 = var0[32'h00000003];
  }
  comb {
    var2 = var0[32'h00000000];
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn r#struct() {
    let code = r#"
    package PackageA {
        struct StructA {
            x: logic,
            y: logic,
            z: StructB,
        }
        struct StructB {
            x: logic,
            y: logic,
        }
    }
    module ModuleA (
        x: input PackageA::StructA = 4'b0101,
    ) {
        var a: PackageA::StructA;
        let b: PackageA::StructA = 1;

        assign a.x = 1;
        assign a.y = 1;
        assign a.z = 1;
    }
    "#;

    let exp = r#"module ModuleA {
  input var0(x): struct {x: logic<1>, y: logic<1>, z: struct {x: logic<1>, y: logic<1>}} = 4'h5;
  var var1(a): struct {x: logic<1>, y: logic<1>, z: struct {x: logic<1>, y: logic<1>}} = 4'hx;
  let var2(b): struct {x: logic<1>, y: logic<1>, z: struct {x: logic<1>, y: logic<1>}} = 4'hx;

  comb {
    var2 = 32'sh00000001;
  }
  comb {
    var1[32'h00000003] = 32'sh00000001;
  }
  comb {
    var1[32'h00000002] = 32'sh00000001;
  }
  comb {
    var1[32'h00000000+:32'h00000002] = 32'sh00000001;
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn interface() {
    let code = r#"
    interface InterfaceA {
        var x: logic;
        var y: logic;
        function FuncB (
        ) -> logic {
            return x;
        }
    }
    module ModuleA {
        inst u0: InterfaceA;
        inst u1: InterfaceA;
        var a: logic;
        var b: logic;

        always_comb {
            a = u0.FuncB();
            b = u1.FuncB();
        }
    }
    "#;

    let exp = r#"module ModuleA {
  var var0(u0.x): logic = 1'hx;
  var var1(u0.y): logic = 1'hx;
  var var3(u1.x): logic = 1'hx;
  var var4(u1.y): logic = 1'hx;
  var var6(a): logic = 1'hx;
  var var7(b): logic = 1'hx;
  var var9(u0.FuncB.return): logic = 1'hx;
  var var11(u1.FuncB.return): logic = 1'hx;
  func var8(u0.FuncB) -> var9 {
    var9 = var0;
  }
  func var10(u1.FuncB) -> var11 {
    var11 = var3;
  }

  comb {
    var6 = var8();
    var7 = var10();
  }
}
"#;

    check_ir(code, exp);

    let code = r#"
    interface InterfaceA #(
        param WIDTH: u32 = 8,
    ) {
        var a: logic<WIDTH>;
        modport mp_i {
            a: input,
        }
        modport mp_o {
            a: output,
        }
    }
    module ModuleA #(
        param WIDTH: u32 = 8,
    ) (
        a: modport InterfaceA::mp_i,
        b: modport InterfaceA::mp_o,
    ) {
        always_comb {
            for i in 0..(WIDTH / 32) {
                b.a[i step 32] = a.a[i step 32];
            }
        }
    }
    module ModuleB {
        inst a: InterfaceA #(WIDTH: 128);
        inst b: InterfaceA #(WIDTH: 128);

        assign a.a = '0;

        inst u: ModuleA #(
            WIDTH: 128,
        )(
            a: a,
            b: b,
        );
    }
    "#;

    let exp = r#"module ModuleA {
  param var0(WIDTH): bit<32> = 32'h00000008;
  input var1(a.a): logic<8> = 8'hxx;
  output var6(b.a): logic<8> = 8'hxx;
  const var11(i): signed bit<32> = 32'shxxxxxxxx;

  comb {
    for i in 0..0 {
      var6[var11 step 32'sh00000020] = var1[var11 step 32'sh00000020];
    }
  }
}
module ModuleB {
  param var0(a.WIDTH): bit<32> = 32'h00000080;
  var var1(a.a): logic<128> = 128'hxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx;
  param var5(b.WIDTH): bit<32> = 32'h00000080;
  var var6(b.a): logic<128> = 128'hxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx;

  comb {
    var1 = '0;
  }
  inst u (
    var1 <- var1;
    var6 -> var6;
  ) {
    module ModuleA {
      param var0(WIDTH): bit<32> = 32'h00000080;
      input var1(a.a): logic<128> = 128'hxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx;
      output var6(b.a): logic<128> = 128'hxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx;
      const var11(i): signed bit<32> = 32'shxxxxxxxx;

      comb {
        for i in 0..4 {
          var6[var11 step 32'sh00000020] = var1[var11 step 32'sh00000020];
        }
      }
    }
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn mixin_interface() {
    let code = r#"
    interface a_if::<W: u32> {
        var a: logic<W>;
        modport mp_a {
            a: input,
        }
    }
    interface ab_if::<W1: u32, W2: u32> {
        mixin a_if::<W1>;

        var b: logic<W2>;
        modport mp_ab {
            b: input,
            ..same(mp_a)
        }
    }
    module ModuleA::<W1: u32, W2: u32> (
        ab: modport ab_if::<W1, W2>::mp_ab,
    ) {}
    module ModuleB {
        inst ab: ab_if::<16, 32>;
        always_comb {
            ab.a = '0;
            ab.b = '1;
        }
        inst u: ModuleA::<16, 32> (ab);
    }
    "#;

    let exp = r#"module ModuleA {



}
module ModuleB {
  var var0(ab.a): logic<16> = 16'hxxxx;
  var var1(ab.b): logic<32> = 32'hxxxxxxxx;

  comb {
    var0 = '0;
    var1 = '1;
  }
  inst u (
    var0 <- var0;
    var1 <- var1;
  ) {
    module ModuleA {
      input var0(ab.a): logic<16> = 16'hxxxx;
      input var1(ab.b): logic<32> = 32'hxxxxxxxx;

    }
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn array() {
    let code = r#"
    package PackageA {
        struct StructA {
            x: logic<1>,
            y: logic,
        }
    }
    module ModuleA {
        var a: logic<2>[3];
        var b: PackageA::StructA<2>[3];
        var c: logic;
        var d: logic;

        always_comb {
            c = a[2][1];
            d = b[2][1].x[0];
        }
    }
    "#;

    let exp = r#"module ModuleA {
  var var0[0](a): logic<2> = 2'hx;
  var var0[1](a): logic<2> = 2'hx;
  var var0[2](a): logic<2> = 2'hx;
  var var1[0](b): struct {x: logic<1>, y: logic<1>}<2> = 4'hx;
  var var1[1](b): struct {x: logic<1>, y: logic<1>}<2> = 4'hx;
  var var1[2](b): struct {x: logic<1>, y: logic<1>}<2> = 4'hx;
  var var2(c): logic = 1'hx;
  var var3(d): logic = 1'hx;

  comb {
    var2 = var0[32'sh00000002][32'sh00000001];
    var3 = var1[32'sh00000002][32'h00000003];
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn function() {
    let code = r#"
    module ModuleA {
        struct StructA {
            x: logic,
            y: logic,
        }

        function FuncA (
            a: input logic,
            b: input logic,
        ) -> logic {
            var c: logic;
            c = a | b;
            return a & c;
        }

        function FuncB (
            a: input  logic,
            b: output logic,
        ) {
            b = a;
        }

        function FuncC (
            a: input StructA,
        ) -> StructA {
            return a;
        }

        var a: logic;
        var b: logic;
        var c: logic;
        var d: logic;
        var e: logic;
        var f: StructA;
        var g: StructA;

        always_comb {
            c = FuncA(a, b);
            FuncB(d, e);
            g = FuncC(f);
        }
    }
    "#;

    let exp = r#"module ModuleA {
  var var1(FuncA.return): logic = 1'hx;
  input var2(FuncA.a): logic = 1'hx;
  input var3(FuncA.b): logic = 1'hx;
  var var4(FuncA.c): logic = 1'hx;
  input var6(FuncB.a): logic = 1'hx;
  output var7(FuncB.b): logic = 1'hx;
  var var9(FuncC.return): logic<2> = 2'hx;
  input var10(FuncC.a): struct {x: logic<1>, y: logic<1>} = 2'hx;
  var var11(a): logic = 1'hx;
  var var12(b): logic = 1'hx;
  var var13(c): logic = 1'hx;
  var var14(d): logic = 1'hx;
  var var15(e): logic = 1'hx;
  var var16(f): struct {x: logic<1>, y: logic<1>} = 2'hx;
  var var17(g): struct {x: logic<1>, y: logic<1>} = 2'hx;
  func var0(FuncA) -> var1 {
    var4 = (var2 | var3);
    var1 = (var2 & var4);
  }
  func var5(FuncB) {
    var7 = var6;
  }
  func var8(FuncC) -> var9 {
    var9 = var10;
  }

  comb {
    var13 = var0(a: var11, b: var12);
    var5(a: var14, b: var15);
    var17 = var8(a: var16);
  }
}
"#;

    check_ir(code, exp);

    let code = r#"
    package Pkg {
        const A: u32 = 8;
        function func_a(a: input u32) -> u32 {
            return a + A;
        }
        function func_b(b: input u32) -> u32 {
            return func_a(b);
        }
    }
    module ModuleA {
        const A: u32 = Pkg::func_b(8);
    }
    "#;

    let exp = r#"module ModuleA {
  var var1(Pkg.func_b.return): bit<32> = 32'h00000010;
  input var2(Pkg.func_b.b): bit<32> = 32'sh00000008;
  var var4(Pkg.func_a.return): bit<32> = 32'h00000010;
  input var5(Pkg.func_a.a): bit<32> = 32'sh00000008;
  const var6(A): bit<32> = 32'h00000010;
  func var0(Pkg.func_b) -> var1 {
    var1 = var3(a: var2);
  }
  func var3(Pkg.func_a) -> var4 {
    var4 = (var5 + 32'sh00000008);
  }

}
"#;

    check_ir(code, exp);

    let code = r#"
    package PkgA {
        const A: u32 = 8;
        function func_a() -> u32 {
            return A;
        }
    }
    package PkgB {
        function func_b() -> u32 {
            return PkgA::func_a();
        }
    }
    module ModuleA {
        const A: u32 = PkgB::func_b();
    }
    "#;

    let exp = r#"module ModuleA {
  var var1(PkgB.func_b.return): bit<32> = 32'h00000008;
  var var3(PkgB.PkgA.func_a.return): bit<32> = 32'h00000008;
  const var4(A): bit<32> = 32'h00000008;
  func var0(PkgB.func_b) -> var1 {
    var1 = var2();
  }
  func var2(PkgB.PkgA.func_a) -> var3 {
    var3 = 32'sh00000008;
  }

}
"#;

    check_ir(code, exp);

    let code = r#"
    module ModuleA {
        const A: u32 = 8;
        const B: u32 = func();
        function func() -> u32 {
            return A;
        }
    }
    "#;

    let exp = r#"module ModuleA {
  const var0(A): bit<32> = 32'h00000008;
  var var2(func.return): bit<32> = 32'h00000008;
  const var3(B): bit<32> = 32'h00000008;
  func var1(func) -> var2 {
    var2 = var0;
  }

}
"#;

    check_ir(code, exp);

    let code = r#"
    module ModuleA (
        a: input logic<64>,
        b: input logic    ,
    ) {
        function func(
            a: input logic<64>,
            b: input logic    ,
        ) -> logic<65> {
            var ab: logic<65>;
            ab[0+:64] = a;
            ab[64]    = b;
            return ab;
        }
        let _ab: logic<65> = func(a, b);
    }
    "#;

    let exp = r#"module ModuleA {
  input var0(a): logic<64> = 64'hxxxxxxxxxxxxxxxx;
  input var1(b): logic = 1'hx;
  var var3(func.return): logic<65> = 65'hxxxxxxxxxxxxxxxxx;
  input var4(func.a): logic<64> = 64'hxxxxxxxxxxxxxxxx;
  input var5(func.b): logic = 1'hx;
  var var6(func.ab): logic<65> = 65'hxxxxxxxxxxxxxxxxx;
  let var7(_ab): logic<65> = 65'hxxxxxxxxxxxxxxxxx;
  func var2(func) -> var3 {
    var6[32'sh00000000+:32'sh00000040] = var4;
    var6[32'sh00000040] = var5;
    var3 = var6;
  }

  comb {
    var7 = var2(a: var0, b: var1);
  }
}
"#;

    check_ir(code, exp);

    let code = r#"
    function func_ab::<W: u32>(
        a: input logic<W>,
        b: input logic<W>,
    ) -> logic<W> {
        return a + b;
    }
    function func_abc::<W: u32> (
        a: input logic<W>,
        b: input logic<W>,
        c: input logic<W>,
    ) -> logic<W> {
        return func_ab::<W>(a, b) + c;
    }
    module ModuleA #(
        param W: u32 = 8,
    )(
        a: input  logic<W>,
        b: input  logic<W>,
        c: input  logic<W>,
        d: output logic<W>,
    ) {
        assign d = func_abc::<W>(a, b, c);
    }
    "#;

    let exp = r#"module ModuleA {
  param var0(W): bit<32> = 32'h00000008;
  input var1(a): logic<8> = 8'hxx;
  input var2(b): logic<8> = 8'hxx;
  input var3(c): logic<8> = 8'hxx;
  output var4(d): logic<8> = 8'hxx;
  var var6(func_abc::<W>.return): logic<8> = 8'hxx;
  input var7(func_abc::<W>.a): logic<8> = 8'hxx;
  input var8(func_abc::<W>.b): logic<8> = 8'hxx;
  input var9(func_abc::<W>.c): logic<8> = 8'hxx;
  var var11(func_ab::<W>.return): logic<8> = 8'hxx;
  input var12(func_ab::<W>.a): logic<8> = 8'hxx;
  input var13(func_ab::<W>.b): logic<8> = 8'hxx;
  func var5(func_abc::<W>) -> var6 {
    var6 = (var10(a: var7, b: var8) + var9);
  }
  func var10(func_ab::<W>) -> var11 {
    var11 = (var12 + var13);
  }

  comb {
    var4 = var5(c: var3, a: var1, b: var2);
  }
}
"#;

    check_ir(code, exp);

    let code = r#"
    module ModuleA {
        function f(a: input u32) -> u32 {
            var b: u32;
            b = $clog2(a);
            return b;
        }
        const A: u32 = f(1);
        const B: u32 = f(2);
        const C: u32 = f(3);
    }
    "#;

    let exp = r#"module ModuleA {
  var var1(f.return): bit<32> = 32'h00000002;
  input var2(f.a): bit<32> = 32'sh00000003;
  var var3(f.b): bit<32> = 32'h00000002;
  const var4(A): bit<32> = 32'h00000000;
  const var5(B): bit<32> = 32'h00000001;
  const var6(C): bit<32> = 32'h00000002;
  func var0(f) -> var1 {
    var3 = $clog2(var2);
    var1 = var3;
  }

}
"#;

    check_ir(code, exp);
}

#[test]
fn array_literal() {
    let code = r#"
    module ModuleA {
        let a: logic[2] = '{0, 1};
        var b: logic[2, 3];
        var c: logic<2, 3, 4>;

        always_comb {
            b = '{'{1, 2, 3}, '{4, 5, 6}};
            c = '{'{1, 2, 3}, 10};
        }

        const X: u32[3, 4] = '{10, 11, 12};
        const Y: bit<3, 4> = '{10, 11, 12};
    }
    "#;

    let exp = r#"module ModuleA {
  let var0[0](a): logic = 1'hx;
  let var0[1](a): logic = 1'hx;
  var var1[0](b): logic = 1'hx;
  var var1[1](b): logic = 1'hx;
  var var1[2](b): logic = 1'hx;
  var var1[3](b): logic = 1'hx;
  var var1[4](b): logic = 1'hx;
  var var1[5](b): logic = 1'hx;
  var var2(c): logic<2, 3, 4> = 24'hxxxxxx;
  const var3[0](X): bit<32> = 32'h0000000a;
  const var3[1](X): bit<32> = 32'h0000000b;
  const var3[2](X): bit<32> = 32'h0000000c;
  const var4(Y): bit<3, 4> = 12'habc;

  comb {
    var0[32'h00000000] = 32'sh00000000;
    var0[32'h00000001] = 32'sh00000001;
  }
  comb {
    var1[32'h00000000][32'h00000000] = 32'sh00000001;
    var1[32'h00000000][32'h00000001] = 32'sh00000002;
    var1[32'h00000000][32'h00000002] = 32'sh00000003;
    var1[32'h00000001][32'h00000000] = 32'sh00000004;
    var1[32'h00000001][32'h00000001] = 32'sh00000005;
    var1[32'h00000001][32'h00000002] = 32'sh00000006;
    var2[32'h00000001][32'h00000002] = 32'sh00000001;
    var2[32'h00000001][32'h00000001] = 32'sh00000002;
    var2[32'h00000001][32'h00000000] = 32'sh00000003;
    var2[32'h00000000] = 32'sh0000000a;
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn connect() {
    let code = r#"
    package PackageA {
        struct StructA {
            z: logic,
        }
    }
    interface InterfaceA {
        var x: logic;
        var y: PackageA::StructA;
        modport master {
            x: output,
            y: input,
        }
        modport slave {
            ..converse(master)
        }
    }
    module ModuleA {
        inst u0: InterfaceA;
        inst u1: InterfaceA;
        inst u2: InterfaceA;
        inst u3: InterfaceA;

        always_comb {
            u0.master <> u1.slave;
        }

        connect u2.master <> u3.slave;
    }
    interface InterfaceB {
        var c: logic;
        var d: logic;
        var x: logic;
        var y: logic;
        modport master {
            c: input,
            d: output,
            x: output,
            y: input,
        }
        modport slave {
            c: input,
            d: output,
            x: input,
            y: output,
        }
    }
    module ModuleB {
        inst u0: InterfaceB;
        inst u1: InterfaceB;
        inst u2: InterfaceB;
        inst u3: InterfaceB;

        // "c" is input and "d" is output in both modports:
        // only these members are left out.
        always_comb {
            u0.master <> u1.slave;
        }

        connect u2.master <> u3.slave;
    }
    "#;

    let exp = r#"module ModuleA {
  var var0(u0.x): logic = 1'hx;
  var var1(u0.y): struct {z: logic<1>} = 1'hx;
  var var5(u1.x): logic = 1'hx;
  var var6(u1.y): struct {z: logic<1>} = 1'hx;
  var var10(u2.x): logic = 1'hx;
  var var11(u2.y): struct {z: logic<1>} = 1'hx;
  var var15(u3.x): logic = 1'hx;
  var var16(u3.y): struct {z: logic<1>} = 1'hx;

  comb {
    var0 = var5;
    var6 = var1;
  }
  comb {
    var10 = var15;
    var16 = var11;
  }
}
module ModuleB {
  var var0(u0.c): logic = 1'hx;
  var var1(u0.x): logic = 1'hx;
  var var2(u0.d): logic = 1'hx;
  var var3(u0.y): logic = 1'hx;
  var var7(u1.c): logic = 1'hx;
  var var8(u1.x): logic = 1'hx;
  var var9(u1.d): logic = 1'hx;
  var var10(u1.y): logic = 1'hx;
  var var14(u2.c): logic = 1'hx;
  var var15(u2.x): logic = 1'hx;
  var var16(u2.d): logic = 1'hx;
  var var17(u2.y): logic = 1'hx;
  var var21(u3.c): logic = 1'hx;
  var var22(u3.x): logic = 1'hx;
  var var23(u3.d): logic = 1'hx;
  var var24(u3.y): logic = 1'hx;

  comb {
    var1 = var8;
    var10 = var3;
  }
  comb {
    var15 = var22;
    var24 = var17;
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn assignment_operator() {
    let code = r#"
    module ModuleA {
        var a: logic;

        always_comb {
            a += 0;
            a -= 0;
            a *= 0;
            a /= 0;
            a %= 0;
            a &= 0;
            a |= 0;
            a ^= 0;
            a <<= 0;
            a >>= 0;
            a <<<= 0;
            a >>>= 0;
        }
    }
    "#;

    let exp = r#"module ModuleA {
  var var0(a): logic = 1'hx;

  comb {
    var0 = (var0 + 32'sh00000000);
    var0 = (var0 - 32'sh00000000);
    var0 = (var0 * 32'sh00000000);
    var0 = (var0 / 32'sh00000000);
    var0 = (var0 % 32'sh00000000);
    var0 = (var0 & 32'sh00000000);
    var0 = (var0 | 32'sh00000000);
    var0 = (var0 ^ 32'sh00000000);
    var0 = (var0 << 32'sh00000000);
    var0 = (var0 >> 32'sh00000000);
    var0 = (var0 <<< 32'sh00000000);
    var0 = (var0 >>> 32'sh00000000);
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn generic_module() {
    let code = r#"
    module ModuleA {
        inst u: ModuleB::<ModuleC>;
    }

    module ModuleB::<T: Proto> {
        inst u: T;
    }

    proto module Proto;

    module ModuleC for Proto {
        var a: logic;
    }
    "#;

    let exp = r#"module ModuleA {

  inst u (
  ) {
    module ModuleB {

      inst u (
      ) {
        module ModuleC {
          var var0(a): logic = 1'hx;

        }
      }
    }
  }
}
module ModuleB {

  inst u (
  ) {
    module Proto {

    }
  }
}
module ModuleC {
  var var0(a): logic = 1'hx;

}
"#;

    check_ir(code, exp);
}

#[test]
fn interface_function() {
    let code = r#"
    interface InterfaceA {
        var a: logic;

        function FuncA (
            x: output logic,
        ) -> logic {
            x = a;
            return a;
        }

        modport mp {
            FuncA: import,
        }
    }
    module ModuleA (
        if_a: modport InterfaceA::mp,
    ){
        inst u: InterfaceA;
        var a: logic;
        var b: logic;
        var c: logic;
        var d: logic;

        always_comb {
            a = u.FuncA(b);
            d = if_a.FuncA(c);
        }
    }
    "#;

    let exp = r#"module ModuleA {
  var var3(u.a): logic = 1'hx;
  var var6(a): logic = 1'hx;
  var var7(b): logic = 1'hx;
  var var8(c): logic = 1'hx;
  var var9(d): logic = 1'hx;
  var var11(u.FuncA.return): logic = 1'hx;
  output var12(u.FuncA.x): logic = 1'hx;
  var var14(if_a.FuncA.return): logic = 1'hx;
  output var15(if_a.FuncA.x): logic = 1'hx;
  func var10(u.FuncA) -> var11 {
    var12 = var3;
    var11 = var3;
  }
  func var13(if_a.FuncA) -> var14 {
    var15 = var1;
    var14 = var1;
  }

  comb {
    var6 = var10(x: var7);
    var9 = var13(x: var8);
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn package_function() {
    let code = r#"
    package PackageA {
        function FuncA (
            a: input logic,
            b: input logic,
        ) -> logic {
            return a & b;
        }
    }
    module ModuleA {
        let a: logic = 1;
        let b: logic = 1;
        var c: logic;

        always_comb {
            c = PackageA::FuncA(a, b);
        }
    }
    "#;

    let exp = r#"module ModuleA {
  let var0(a): logic = 1'hx;
  let var1(b): logic = 1'hx;
  var var2(c): logic = 1'hx;
  var var4(PackageA.FuncA.return): logic = 1'hx;
  input var5(PackageA.FuncA.a): logic = 1'hx;
  input var6(PackageA.FuncA.b): logic = 1'hx;
  func var3(PackageA.FuncA) -> var4 {
    var4 = (var5 & var6);
  }

  comb {
    var0 = 32'sh00000001;
  }
  comb {
    var1 = 32'sh00000001;
  }
  comb {
    var2 = var3(a: var0, b: var1);
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn interface_array() {
    let code = r#"
    interface InterfaceA {
        var a: logic;
        var b: logic;

        function FuncA (
        ) -> logic {
            return a;
        }

        modport mp {
            a: input,
            b: output,
            FuncA: import,
        }
    }
    module ModuleA (
        if_a: modport InterfaceA::mp[2],
    ){
        inst u: InterfaceA[2];
        var a: logic<4>;

        always_comb {
            u[0].a = if_a[0].a;
            u[1].a = if_a[1].a;
            if_a[0].b = u[0].b;
            if_a[1].b = u[1].b;
            a[0] = u[0].FuncA();
            a[1] = u[1].FuncA();
            a[2] = if_a[0].FuncA();
            a[3] = if_a[1].FuncA();
        }
    }
    "#;

    let exp = r#"module ModuleA {
  input var0[0](if_a.a): logic = 1'hx;
  input var0[1](if_a.a): logic = 1'hx;
  output var1[0](if_a.b): logic = 1'hx;
  output var1[1](if_a.b): logic = 1'hx;
  var var4[0](u.a): logic = 1'hx;
  var var4[1](u.a): logic = 1'hx;
  var var5[0](u.b): logic = 1'hx;
  var var5[1](u.b): logic = 1'hx;
  var var8(a): logic<4> = 4'hx;
  var var10(u.FuncA.return): logic = 1'hx;
  var var12(if_a.FuncA.return): logic = 1'hx;
  func var9[0](u.FuncA) -> var10 {
    var10 = var4[32'h00000000];
  }
  func var9[1](u.FuncA) -> var10 {
    var10 = var4[32'h00000001];
  }
  func var11[0](if_a.FuncA) -> var12 {
    var12 = var0[32'h00000000];
  }
  func var11[1](if_a.FuncA) -> var12 {
    var12 = var0[32'h00000001];
  }

  comb {
    var4[32'sh00000000] = var0[32'sh00000000];
    var4[32'sh00000001] = var0[32'sh00000001];
    var1[32'sh00000000] = var5[32'sh00000000];
    var1[32'sh00000001] = var5[32'sh00000001];
    var8[32'sh00000000] = var9[0]();
    var8[32'sh00000001] = var9[1]();
    var8[32'sh00000002] = var11[0]();
    var8[32'sh00000003] = var11[1]();
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn enum_test() {
    let code = r#"
    module ModuleA {
        enum EnumA {
            X,
            Y,
            Z,
            W,
        }

        enum EnumB {
            X = 7,
            Y = 2,
            Z = 1,
            W = 0,
        }

        var a: EnumA;
        var b: EnumA;
        var c: EnumB;
        var d: EnumB;

        always_comb {
            a = EnumA::X;
            b = EnumA::Y;
            c = EnumB::X;
            d = EnumB::Y;
        }
    }
    "#;

    let exp = r#"module ModuleA {
  var var0(a): enum {logic<2>} = 2'hx;
  var var1(b): enum {logic<2>} = 2'hx;
  var var2(c): enum {logic<3>} = 3'hx;
  var var3(d): enum {logic<3>} = 3'hx;

  comb {
    var0 = 2'h0;
    var1 = 2'h1;
    var2 = 3'h7;
    var3 = 3'h2;
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn generic_function() {
    let code = r#"
    module ModuleA {
        function FuncA::<N: u32> (
            x: input logic<N>,
        ) -> logic<N> {
            return x + 1;
        }

        let a: logic<10> = 1;
        var b: logic<10>;

        always_comb {
            b = FuncA::<10>(a);
        }
    }
    "#;

    let exp = r#"module ModuleA {
  let var2(a): logic<10> = 10'hxxx;
  var var3(b): logic<10> = 10'hxxx;
  var var5(FuncA::<10>.return): logic<10> = 10'hxxx;
  input var6(FuncA::<10>.x): logic<10> = 10'hxxx;
  func var4(FuncA::<10>) -> var5 {
    var5 = (var6 + 32'sh00000001);
  }

  comb {
    var2 = 32'sh00000001;
  }
  comb {
    var3 = var4(x: var2);
  }
}
"#;

    check_ir(code, exp);

    let code = r#"
    module ModuleA {
        function func_a::<W: u32>(a: input bit<W>) -> bit<W> {
            return a;
        }
        function func_b(a: input bit<32>, b: input bit<32>) -> bit<32> {
            return func_a::<32>(a) + b;
        }
        function func_c(a: input bit<32>, c: input bit<32>) -> bit<32> {
            return func_a::<32>(a) + c;
        }
        function func_d(a: input bit<16>, d: input bit<16>) -> bit<16> {
            return func_a::<16>(a) + d;
        }
    }
    "#;

    let exp = r#"module ModuleA {
  var var3(func_b.return): bit<32> = 32'hxxxxxxxx;
  input var4(func_b.a): bit<32> = 32'hxxxxxxxx;
  input var5(func_b.b): bit<32> = 32'hxxxxxxxx;
  var var7(func_a::<32>.return): bit<32> = 32'hxxxxxxxx;
  input var8(func_a::<32>.a): bit<32> = 32'hxxxxxxxx;
  var var10(func_c.return): bit<32> = 32'hxxxxxxxx;
  input var11(func_c.a): bit<32> = 32'hxxxxxxxx;
  input var12(func_c.c): bit<32> = 32'hxxxxxxxx;
  var var14(func_d.return): bit<16> = 16'hxxxx;
  input var15(func_d.a): bit<16> = 16'hxxxx;
  input var16(func_d.d): bit<16> = 16'hxxxx;
  var var18(func_a::<16>.return): bit<16> = 16'hxxxx;
  input var19(func_a::<16>.a): bit<16> = 16'hxxxx;
  func var2(func_b) -> var3 {
    var3 = (var6(a: var4) + var5);
  }
  func var6(func_a::<32>) -> var7 {
    var7 = var8;
  }
  func var9(func_c) -> var10 {
    var10 = (var6(a: var11) + var12);
  }
  func var13(func_d) -> var14 {
    var14 = (var17(a: var15) + var16);
  }
  func var17(func_a::<16>) -> var18 {
    var18 = var19;
  }

}
"#;

    check_ir(code, exp);
}

#[test]
fn complex_function_arg() {
    let code = r#"
    package PackageA {
        struct StructA {
            x: logic,
            y: logic,
        }
    }
    interface InterfaceA {
        var a: logic;
        var b: PackageA::StructA;

        modport mp {
            a: input,
            b: output,
        }
    }
    module ModuleA {
        function FuncA (
            x: modport InterfaceA::mp,
        ) -> logic {
            x.b = 0;
            return x.a;
        }

        inst u: InterfaceA;
        var a: logic;

        always_comb {
            a = FuncA(u);
        }
    }
    "#;

    let exp = r#"module ModuleA {
  var var1(FuncA.return): logic = 1'hx;
  input var2(FuncA.x.a): logic = 1'hx;
  output var3(FuncA.x.b): struct {x: logic<1>, y: logic<1>} = 2'h0;
  var var6(u.a): logic = 1'hx;
  var var7(u.b): struct {x: logic<1>, y: logic<1>} = 2'hx;
  var var10(a): logic = 1'hx;
  func var0(FuncA) -> var1 {
    var3 = 32'sh00000000;
    var1 = var2;
  }

  comb {
    var10 = var0(x.a: var6, x.b: var7);
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn struct_constructor() {
    let code = r#"
    package PackageA {
        struct StructA {
            x: logic<32>,
            y: logic<32>,
        }
        struct StructB {
            v: StructA,
            w: StructA,
        }
    }
    module ModuleA {
        var a: PackageA::StructB;
        var b: PackageA::StructB;
        var c: PackageA::StructA;

        always_comb {
            a = PackageA::StructB'{
                v: PackageA::StructA'{ x: 1, y: 2 },
                w: PackageA::StructA'{ x: 3, y: 4 },
            };
            b = PackageA::StructB'{
                v: PackageA::StructA'{ x: 1, y: 64'hffffffffffff },
                ..default('0)
            };
            c = PackageA::StructA'{ ..default(5) };
        }
    }
    "#;

    let exp = r#"module ModuleA {
  var var0(a): struct {v: struct {x: logic<32>, y: logic<32>}, w: struct {x: logic<32>, y: logic<32>}} = 128'hxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx;
  var var1(b): struct {v: struct {x: logic<32>, y: logic<32>}, w: struct {x: logic<32>, y: logic<32>}} = 128'hxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx;
  var var2(c): struct {x: logic<32>, y: logic<32>} = 64'hxxxxxxxxxxxxxxxx;

  comb {
    var0 = 128'h00000001000000020000000300000004;
    var1 = 128'h00000001ffffffff0000000000000000;
    var2 = 64'h0000000500000005;
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn width_on_type_parameter() {
    let code = r#"
    module ModuleA #(
        const A: type = logic<8>,
        const B: type = A<4>,
        const C: type = B<2, 3>,
    ) (
        a: input A,
        b: input B,
        c: input C,
    ) {
        let _b: logic = b[3][7];
    }
    "#;

    let exp = r#"module ModuleA {
  input var3(a): logic<8> = 8'hxx;
  input var4(b): logic<4, 8> = 32'hxxxxxxxx;
  input var5(c): logic<2, 3, 4, 8> = 192'hxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx;
  let var6(_b): logic = 1'hx;

  comb {
    var6 = var4[32'sh00000003][32'sh00000007];
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn struct_port() {
    let code = r#"
    module ModuleA #(
        param A: type = logic,
    ) (
        o: output A,
    ) {
        assign o = '0;
    }

    module ModuleB {
        struct StructA {
            x: logic,
            y: logic,
        }

        var a: StructA [2];
        var c: StructA    ;
        var d: StructA <2>;

        assign c    = 0;
        assign a[1] = c;
        assign d[1] = d[0];

        inst u0: ModuleA #(
            A: StructA,
        ) (
            o: a[0],
        );

        inst u1: ModuleA #(
            A: StructA,
        ) (
            o: d[0],
        );
    }
    "#;

    let exp = r#"module ModuleA {
  output var1(o): logic = 1'hx;

  comb {
    var1 = '0;
  }
}
module ModuleB {
  var var0[0](a): struct {x: logic<1>, y: logic<1>} = 2'hx;
  var var0[1](a): struct {x: logic<1>, y: logic<1>} = 2'hx;
  var var1(c): struct {x: logic<1>, y: logic<1>} = 2'hx;
  var var2(d): struct {x: logic<1>, y: logic<1>}<2> = 4'hx;

  comb {
    var1 = 32'sh00000000;
  }
  comb {
    var0[32'sh00000001] = var1;
  }
  comb {
    var2[32'h00000002+:32'h00000002] = var2[32'h00000000+:32'h00000002];
  }
  inst u0 (
    var1 -> var0[32'sh00000000];
  ) {
    module ModuleA {
      output var1(o): struct {x: logic<1>, y: logic<1>} = 2'hx;

      comb {
        var1 = '0;
      }
    }
  }
  inst u1 (
    var1 -> var2[32'h00000000+:32'h00000002];
  ) {
    module ModuleA {
      output var1(o): struct {x: logic<1>, y: logic<1>} = 2'hx;

      comb {
        var1 = '0;
      }
    }
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn string() {
    let code = r#"
    module ModuleA {
        const S: string = "X";
        const T: string = "Y";

        if S == "X" :g1 {
            var _a: logic;
        } else {
            var _b: logic;
        }

        if S != "X" :g2 {
            var _c: logic;
        } else {
            var _d: logic;
        }

        if S == T :g3 {
            var _e: logic;
        } else {
            var _f: logic;
        }

        if S != T :g4 {
            var _g: logic;
        } else {
            var _h: logic;
        }

        if S == "X" || T == "Y" :g5 {
            var _i: logic;
        } else {
            var _j: logic;
        }
    }
    "#;

    let exp = r#"module ModuleA {
  const var0(S): string = 8'h58;
  const var1(T): string = 8'h59;
  var var2(g1._a): logic = 1'hx;
  var var3(g2._d): logic = 1'hx;
  var var4(g3._f): logic = 1'hx;
  var var5(g4._g): logic = 1'hx;
  var var6(g5._i): logic = 1'hx;

}
"#;

    check_ir(code, exp);
}

#[test]
fn union() {
    let code = r#"
    module ModuleA {
        union UnionA {
            x: StructA<2>,
            y: StructB,
            z: logic<2, 4>,
        }

        struct StructA {
            v: logic<1>,
            w: logic<3>,
        }

        struct StructB {
            s: logic<6>,
            t: logic<2>,
        }

        var a: UnionA;
        var b: UnionA<2>;
        var c: UnionA<2>[2];

        always_comb {
            a.x[0].w         = a.x[0].w        ;
            a.x[0].v         = a.x[0].v        ;
            a.x[1].w         = a.x[1].w        ;
            a.x[1].v         = a.x[1].v        ;
            a.y.t            = a.y.t           ;
            a.y.s            = a.y.s           ;
            a.z              = a.z             ;
            a.x[0].w[0]      = a.x[0].w[0]     ;
            a.x[0].v[0]      = a.x[0].v[0]     ;
            a.x[1].w[0]      = a.x[1].w[0]     ;
            a.x[1].v[0]      = a.x[1].v[0]     ;
            a.y.t   [0]      = a.y.t   [0]     ;
            a.y.s   [0]      = a.y.s   [0]     ;
            a.z     [0]      = a.z     [0]     ;
            a.z     [0][0]   = a.z     [0][0]  ;
            a.x[0].w[1:0]    = a.x[0].w[1:0]   ;
            a.x[0].v[0:0]    = a.x[0].v[0:0]   ;
            a.x[1].w[1:0]    = a.x[1].w[1:0]   ;
            a.x[1].v[0:0]    = a.x[1].v[0:0]   ;
            a.y.t   [1:0]    = a.y.t   [1:0]   ;
            a.y.s   [1:0]    = a.y.s   [1:0]   ;
            a.z     [1:0]    = a.z     [1:0]   ;
            a.z     [0][1:0] = a.z     [0][1:0];
        }
    }
    "#;

    let exp = r#"module ModuleA {
  var var0(a): union {x: struct {v: logic<1>, w: logic<3>}<2>, y: struct {s: logic<6>, t: logic<2>}, z: logic<2, 4>} = 8'hxx;
  var var1(b): union {x: struct {v: logic<1>, w: logic<3>}<2>, y: struct {s: logic<6>, t: logic<2>}, z: logic<2, 4>}<2> = 16'hxxxx;
  var var2[0](c): union {x: struct {v: logic<1>, w: logic<3>}<2>, y: struct {s: logic<6>, t: logic<2>}, z: logic<2, 4>}<2> = 16'hxxxx;
  var var2[1](c): union {x: struct {v: logic<1>, w: logic<3>}<2>, y: struct {s: logic<6>, t: logic<2>}, z: logic<2, 4>}<2> = 16'hxxxx;

  comb {
    var0[32'h00000000+:32'h00000003] = var0[32'h00000000+:32'h00000003];
    var0[32'h00000003] = var0[32'h00000003];
    var0[32'h00000004+:32'h00000003] = var0[32'h00000004+:32'h00000003];
    var0[32'h00000007] = var0[32'h00000007];
    var0[32'h00000000+:32'h00000002] = var0[32'h00000000+:32'h00000002];
    var0[32'h00000002+:32'h00000006] = var0[32'h00000002+:32'h00000006];
    var0[32'h00000000+:32'h00000008] = var0[32'h00000000+:32'h00000008];
    var0[32'h00000000] = var0[32'h00000000];
    var0[32'h00000003] = var0[32'h00000003];
    var0[32'h00000004] = var0[32'h00000004];
    var0[32'h00000007] = var0[32'h00000007];
    var0[32'h00000000] = var0[32'h00000000];
    var0[32'h00000002] = var0[32'h00000002];
    var0[32'h00000000+:32'h00000004] = var0[32'h00000000+:32'h00000004];
    var0[32'h00000000] = var0[32'h00000000];
    var0[32'h00000001:32'h00000000] = var0[32'h00000001:32'h00000000];
    var0[32'h00000003] = var0[32'h00000003];
    var0[32'h00000005:32'h00000004] = var0[32'h00000005:32'h00000004];
    var0[32'h00000007] = var0[32'h00000007];
    var0[32'h00000001:32'h00000000] = var0[32'h00000001:32'h00000000];
    var0[32'h00000003:32'h00000002] = var0[32'h00000003:32'h00000002];
    var0[32'h00000007:32'h00000000] = var0[32'h00000007:32'h00000000];
    var0[32'h00000001:32'h00000000] = var0[32'h00000001:32'h00000000];
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn generics_resolve() {
    let code = r#"
    pub proto package ProtoPkg {
        const WIDTH: u32;
        type Type = logic<WIDTH>;
    }

    pub package Pkg::<X: u32> for ProtoPkg {
        const WIDTH: u32 = X;
        type Type = logic<WIDTH>;
    }

    module ModuleA::<PKG: ProtoPkg> (
        i_clk   : input clock,
        i_rst   : input reset,
    ) {
        import PKG::*;

        struct StructA {
            a: logic,
            b: Type ,
        }

        var a: logic<1>;
        var b: StructA;

        always_ff {
            if_reset {
                b = '0;
            } else {
                b.a = a[msb];
                b.b = 0;
            }
        }
    }

    module ModuleB {
        inst u: ModuleA::<Pkg::<32>> (
            i_clk: '0,
            i_rst: '0,
        );
    }
"#;

    let exp = r#"module ModuleA {
  input var0(i_clk): clock = 1'hx;
  input var1(i_rst): reset = 1'hx;
  var var2(a): logic = 1'hx;


  ff (var0, var1) {
    if_reset {
      var3 = '0;
    }
  }
}
module ModuleB {

  inst u (
    var0 <- '0;
    var1 <- '0;
  ) {
    module ModuleA {
      input var0(i_clk): clock = 1'hx;
      input var1(i_rst): reset = 1'hx;
      var var2(a): logic = 1'hx;
      var var3(b): struct {a: logic<1>, b: logic<32>} = 33'hxxxxxxxxx;

      ff (var0, var1) {
        if_reset {
          var3 = '0;
        } else {
          var3[32'h00000020] = var2[32'h00000000];
          var3[32'h00000000+:32'h00000020] = 32'sh00000000;
        }
      }
    }
  }
}
"#;

    check_ir(code, exp);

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
        const A: u32 = Pkg::<1>::func_b();
    }
    "#;

    let exp = r#"module ModuleA {
  var var1(Pkg.func_b::<1>.return): bit<32> = 32'h00000001;
  var var3(Pkg.func_a::<__Pkg__1 B>.return): bit<32> = 32'h00000001;
  const var4(A): bit<32> = 32'h00000001;
  func var0(Pkg.func_b::<1>) -> var1 {
    var1 = var2();
  }
  func var2(Pkg.func_a::<__Pkg__1 B>) -> var3 {
    var3 = 32'sh00000001;
  }

}
"#;

    check_ir(code, exp);

    let code = r#"
    package PkgA::<W: u32> {
        type T = logic<W>;
    }
    module ModuleB::<W: u32> {
        gen WW: u32 = 2 * W;
        let _a: PkgA::<WW>::T = '0;
    }
    module ModuleC {
        inst u: ModuleB::<1>;
    }
    "#;

    let exp = r#"module ModuleB {


  comb {
    var0 = '0;
  }
}
module ModuleC {

  inst u (
  ) {
    module ModuleB {
      let var0(_a): logic<2> = 2'hx;

      comb {
        var0 = '0;
      }
    }
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn generics_resolve2() {
    let code = r#"
    proto package ProtoPkg {
        const TYPE: type;
    }

    package PackageA::<X: type = lbool,> for ProtoPkg {
        const TYPE: type = X;
    }

    module ModuleA::<PKG: ProtoPkg> () {
        import PKG::*;
        let a : TYPE  = 1;
        let _b: logic = a;
    }

    module ModuleB {
        inst u0: ModuleA::<PackageA::<>>;
        inst u1: ModuleA::<PackageA::<bbool>>;
    }
    "#;

    let exp = r#"module ModuleA {
  let var0(a): unknown = 1'hx;
  let var1(_b): logic = 1'hx;

  comb {
    var0 = 32'sh00000001;
  }
  comb {
    var1 = var0;
  }
}
module ModuleB {

  inst u0 (
  ) {
    module ModuleA {
      let var0(a): logic = 1'hx;
      let var1(_b): logic = 1'hx;

      comb {
        var0 = 32'sh00000001;
      }
      comb {
        var1 = var0;
      }
    }
  }
  inst u1 (
  ) {
    module ModuleA {
      let var0(a): bit = 1'hx;
      let var1(_b): logic = 1'hx;

      comb {
        var0 = 32'sh00000001;
      }
      comb {
        var1 = var0;
      }
    }
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn type_param_preserves_width() {
    let code = r#"
    module Inner::<T: type> () {
        var a: T;
        assign a = '0;
    }

    module Outer #(
        param T: type = logic<8>,
    ) () {
        inst u: Inner::<T>;
    }

    module Top {
        inst u: Outer;
    }
    "#;

    let exp = r#"module Inner {
  var var0(a): unknown = 1'hx;

  comb {
    var0 = '0;
  }
}
module Outer {

  inst u (
  ) {
    module Inner {
      var var0(a): logic<8> = 8'hxx;

      comb {
        var0 = '0;
      }
    }
  }
}
module Top {

  inst u (
  ) {
    module Outer {

      inst u (
      ) {
        module Inner {
          var var0(a): logic<8> = 8'hxx;

          comb {
            var0 = '0;
          }
        }
      }
    }
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn concat() {
    let code = r#"
  module Top (
    o: output logic<16>,
    o2: output logic<16>,
) {
    assign o = {8'hff + 8'h1};
    assign o2 = {8'hf0, 8'hff + 8'h1};
}
    "#;
    let exp = r#"module Top {
  output var0(o): logic<16> = 16'hxxxx;
  output var1(o2): logic<16> = 16'hxxxx;

  comb {
    var0 = 8'h00;
  }
  comb {
    var1 = 16'hf000;
  }
}
"#;
    check_ir(code, exp);
}

#[test]
fn proto_function() {
    let code = r#"
    proto package Element {
        type data;
        function gt(a: input data, b: input data) -> logic;
    }
    package IntElement for Element {
        type data = logic<8>;
        function gt(a: input data, b: input data) -> logic {
            return a >: b;
        }
    }
    module ModuleA::<E: Element> (
        a: input  E::data,
        b: input  E::data,
        r: output logic,
    ) {
        always_comb {
            r = E::gt(a, b);
        }
    }
    module Top (
        a: input  logic<8>,
        b: input  logic<8>,
        r: output logic,
    ) {
        inst inner: ModuleA::<IntElement> (a, b, r);
    }
    "#;
    let exp = r#"module ModuleA {
  input var0(a): unknown = 1'hx;
  input var1(b): unknown = 1'hx;
  output var2(r): logic = 1'hx;
  var var4(E.gt.return): logic = 1'hx;
  input var5(E.gt.a): unknown = 1'hx;
  input var6(E.gt.b): unknown = 1'hx;


  comb {
    var2 = var3(a: var0, b: var1);
  }
}
module Top {
  input var0(a): logic<8> = 8'hxx;
  input var1(b): logic<8> = 8'hxx;
  output var2(r): logic = 1'hx;

  inst inner (
    var0 <- var0;
    var1 <- var1;
    var2 -> var2;
  ) {
    module ModuleA {
      input var0(a): logic<8> = 8'hxx;
      input var1(b): logic<8> = 8'hxx;
      output var2(r): logic = 1'hx;
      var var4(E.gt.return): logic = 1'hx;
      input var5(E.gt.a): logic<8> = 8'hxx;
      input var6(E.gt.b): logic<8> = 8'hxx;
      func var3(E.gt) -> var4 {
        var4 = (var5 >: var6);
      }

      comb {
        var2 = var3(a: var0, b: var1);
      }
    }
  }
}
"#;
    check_ir(code, exp);
}

#[test]
fn binary_operation_with_large_width_variable() {
    let code = r#"
module Top (
  a: input  logic<65>,
  b: output logic    ,
) {
  always_comb {
    b = a == '0;
  }
}
"#;

    let exp = r#"module Top {
  input var0(a): logic<65> = 65'hxxxxxxxxxxxxxxxxx;
  output var1(b): logic = 1'hx;

  comb {
    var1 = (var0 == '0);
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn assignment_operator_with_array_index() {
    let code = r#"
    module Top #(
        param N: u32 = 4,
    ) (
        a: input  logic [N],
        b: output logic<32> [N],
    ) {
        var score: logic<32> [N];
        always_comb {
            for i in 0..N {
                score[i] = 0;
                for j in 0..N {
                    score[i] += a[j];
                }
            }
            for i in 0..N {
                b[i] = score[i];
            }
        }
    }
    "#;

    let exp = r#"module Top {
  param var0(N): bit<32> = 32'h00000004;
  input var1[0](a): logic = 1'hx;
  input var1[1](a): logic = 1'hx;
  input var1[2](a): logic = 1'hx;
  input var1[3](a): logic = 1'hx;
  output var2[0](b): logic<32> = 32'hxxxxxxxx;
  output var2[1](b): logic<32> = 32'hxxxxxxxx;
  output var2[2](b): logic<32> = 32'hxxxxxxxx;
  output var2[3](b): logic<32> = 32'hxxxxxxxx;
  var var3[0](score): logic<32> = 32'hxxxxxxxx;
  var var3[1](score): logic<32> = 32'hxxxxxxxx;
  var var3[2](score): logic<32> = 32'hxxxxxxxx;
  var var3[3](score): logic<32> = 32'hxxxxxxxx;
  const var4(i): signed bit<32> = 32'shxxxxxxxx;
  const var5(j): signed bit<32> = 32'shxxxxxxxx;
  const var6(i): signed bit<32> = 32'shxxxxxxxx;

  comb {
    for i in 0..4 {
      var3[var4] = 32'sh00000000;
      for j in 0..4 {
      var3[var4] = (var3[var4] + var1[var5]);
    }
    }
    for i in 0..4 {
      var2[var6] = var3[var6];
    }
  }
}
"#;

    check_ir(code, exp);

    let code = r#"
    module ModuleA {
        var a: logic<2*4>[2];

        for i in 0..8 :g {
            always_comb {
                a[i[2]][2*i[1:0]+:2] = '0;
            }
        }
    }
    "#;

    let exp = r#"module ModuleA {
  var var0[0](a): logic<8> = 8'hxx;
  var var0[1](a): logic<8> = 8'hxx;
  const var1(g[0].i): bit<32> = 32'h00000000;
  const var2(g[1].i): bit<32> = 32'h00000001;
  const var3(g[2].i): bit<32> = 32'h00000002;
  const var4(g[3].i): bit<32> = 32'h00000003;
  const var5(g[4].i): bit<32> = 32'h00000004;
  const var6(g[5].i): bit<32> = 32'h00000005;
  const var7(g[6].i): bit<32> = 32'h00000006;
  const var8(g[7].i): bit<32> = 32'h00000007;

  comb {
    var0[1'h0][32'h00000000+:32'sh00000002] = '0;
  }
  comb {
    var0[1'h0][32'h00000002+:32'sh00000002] = '0;
  }
  comb {
    var0[1'h0][32'h00000004+:32'sh00000002] = '0;
  }
  comb {
    var0[1'h0][32'h00000006+:32'sh00000002] = '0;
  }
  comb {
    var0[1'h1][32'h00000000+:32'sh00000002] = '0;
  }
  comb {
    var0[1'h1][32'h00000002+:32'sh00000002] = '0;
  }
  comb {
    var0[1'h1][32'h00000004+:32'sh00000002] = '0;
  }
  comb {
    var0[1'h1][32'h00000006+:32'sh00000002] = '0;
  }
}
"#;

    check_ir(code, exp);

    let code = r#"
    module ModuleA {
        var a: logic<2*4>[2];
        always_comb {
            for i in 0..8 {
                a[i[2]][2*i[1:0]+:2] = '0;
            }
        }
    }
    "#;

    let exp = r#"module ModuleA {
  var var0[0](a): logic<8> = 8'hxx;
  var var0[1](a): logic<8> = 8'hxx;
  const var1(i): signed bit<32> = 32'shxxxxxxxx;

  comb {
    for i in 0..8 {
      var0[var1[32'sh00000002]][(32'sh00000002 * var1[32'sh00000001:32'sh00000000])+:32'sh00000002] = '0;
    }
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn operator_precedence() {
    let code = r#"
    module ModuleA (
        a: input  logic<32>,
        b: input  logic<32>,
        c: input  logic<32>,
        d: output logic<32>,
        e: output logic<32>,
        f: output logic<32>,
        g: output logic<32>,
        h: output logic,
        i: output logic,
        j: output logic<32>,
        k: output logic<32>,
    ) {
        // mul binds tighter than add: a + b * c => a + (b * c)
        always_comb { d = a + b * c; }
        // add binds tighter than shift: a << b + c => a << (b + c)
        always_comb { e = a << b + c; }
        // add binds tighter than compare: a + b <: c => (a + b) <: c
        always_comb { f = a + b <: c; }
        // power binds tightest: a * b ** c => a * (b ** c)
        always_comb { g = a * b ** c; }
        // logical: a || b && c => a || (b && c)
        always_comb { h = a || b && c; }
        // bitwise: a | b & c => a | (b & c)
        always_comb { i = a | b & c; }
        // left-associativity: a - b - c => (a - b) - c
        always_comb { j = a - b - c; }
        // mixed compare and equality: a + b == c => (a + b) == c
        always_comb { k = a + b == c; }
    }
    "#;

    let exp = r#"module ModuleA {
  input var0(a): logic<32> = 32'hxxxxxxxx;
  input var1(b): logic<32> = 32'hxxxxxxxx;
  input var2(c): logic<32> = 32'hxxxxxxxx;
  output var3(d): logic<32> = 32'hxxxxxxxx;
  output var4(e): logic<32> = 32'hxxxxxxxx;
  output var5(f): logic<32> = 32'hxxxxxxxx;
  output var6(g): logic<32> = 32'hxxxxxxxx;
  output var7(h): logic = 1'hx;
  output var8(i): logic = 1'hx;
  output var9(j): logic<32> = 32'hxxxxxxxx;
  output var10(k): logic<32> = 32'hxxxxxxxx;

  comb {
    var3 = (var0 + (var1 * var2));
  }
  comb {
    var4 = (var0 << (var1 + var2));
  }
  comb {
    var5 = ((var0 + var1) <: var2);
  }
  comb {
    var6 = (var0 * (var1 ** var2));
  }
  comb {
    var7 = (var0 || (var1 && var2));
  }
  comb {
    var8 = (var0 | (var1 & var2));
  }
  comb {
    var9 = ((var0 - var1) - var2);
  }
  comb {
    var10 = ((var0 + var1) == var2);
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn cast_operation() {
    let code = r#"
    module ModuleA {
        const W: u32  = 32;
        const T: type = bit<W>;

        const A: u32 = 33'h1_FFFF_FFFF as 32;
        const B: u32 = 33'h1_FFFF_FFFF as u32;
        const C: u32 = 33'h1_FFFF_FFFF as W;
        const D: u32 = 33'h1_FFFF_FFFF as T;
    }
    "#;

    let exp = r#"module ModuleA {
  const var0(W): bit<32> = 32'h00000020;
  const var2(A): bit<32> = 32'hffffffff;
  const var3(B): bit<32> = 32'hffffffff;
  const var4(C): bit<32> = 32'hffffffff;
  const var5(D): bit<32> = 32'hffffffff;

}
"#;

    check_ir(code, exp);

    let code = r#"
    module ModuleA {
        const W: u32  = 8;
        const T: type = bit<W>;

        const A: u32 = 33'h1_FFFF_FFFF as 8;
        const B: u32 = 33'h1_FFFF_FFFF as u8;
        const C: u32 = 33'h1_FFFF_FFFF as W;
        const D: u32 = 33'h1_FFFF_FFFF as T;
    }
    "#;

    let exp = r#"module ModuleA {
  const var0(W): bit<32> = 32'h00000008;
  const var2(A): bit<32> = 32'h000000ff;
  const var3(B): bit<32> = 32'h000000ff;
  const var4(C): bit<32> = 32'h000000ff;
  const var5(D): bit<32> = 32'h000000ff;

}
"#;

    check_ir(code, exp);

    let code = r#"
    module ModuleA {
        const W: u32  = 64;
        const T: type = bit<W>;

        const A: u64 = 32'hFFFF_FFFF as 64;
        const B: u64 = 32'hFFFF_FFFF as u64;
        const C: u64 = 32'hFFFF_FFFF as W;
        const D: u64 = 32'hFFFF_FFFF as T;
    }
    "#;

    let exp = r#"module ModuleA {
  const var0(W): bit<32> = 32'h00000040;
  const var2(A): bit<64> = 64'h00000000ffffffff;
  const var3(B): bit<64> = 64'h00000000ffffffff;
  const var4(C): bit<64> = 64'h00000000ffffffff;
  const var5(D): bit<64> = 64'h00000000ffffffff;

}
"#;

    check_ir(code, exp);

    let code = r#"
    module top (
        i_x: input logic<32>,
    ) {
        enum Enum: logic<8> {
            A = 8'b0,
        }
        let _: logic<32> = (Enum::A as 32) + i_x;
    }
    "#;

    let exp = r#"module top {
  input var0(i_x): logic<32> = 32'hxxxxxxxx;
  let var1(_): logic<32> = 32'hxxxxxxxx;

  comb {
    var1 = ((8'h00 as 32'sh00000020) + var0);
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn array_literal_default_only() {
    // Regression: '{default: expr} must produce exactly target_len elements,
    // not target_len + 1 (the old code computed remaining as target_len - (x.len()-1)
    // which was off-by-one when x.len() == 1).
    let code = r#"
    module ModuleA {
        let a: logic[4] = '{default: 0};
    }
    "#;

    let exp = r#"module ModuleA {
  let var0[0](a): logic = 1'hx;
  let var0[1](a): logic = 1'hx;
  let var0[2](a): logic = 1'hx;
  let var0[3](a): logic = 1'hx;

  comb {
    var0[32'h00000000] = 32'sh00000000;
    var0[32'h00000001] = 32'sh00000000;
    var0[32'h00000002] = 32'sh00000000;
    var0[32'h00000003] = 32'sh00000000;
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn array_literal_default_with_explicit() {
    // When mixing explicit elements with default, the explicit count must be subtracted.
    let code = r#"
    module ModuleA {
        let a: logic[4] = '{42, default: 0};
    }
    "#;

    let exp = r#"module ModuleA {
  let var0[0](a): logic = 1'hx;
  let var0[1](a): logic = 1'hx;
  let var0[2](a): logic = 1'hx;
  let var0[3](a): logic = 1'hx;

  comb {
    var0[32'h00000000] = 32'sh0000002a;
    var0[32'h00000001] = 32'sh00000000;
    var0[32'h00000002] = 32'sh00000000;
    var0[32'h00000003] = 32'sh00000000;
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn generic_function_inference() {
    let code = r#"
    module ModuleA {
        function FuncId::<T: u32> (
            x: input logic<T>,
        ) -> logic<T> {
            return x;
        }

        function FuncWide::<T: u32> (
            x: input logic<T>,
        ) -> logic<T + 1> {
            return {1'b0, x};
        }

        let _a: logic<8>  = 0;
        let _b: logic<16> = 0;

        let _r1: logic<8>  = FuncId(_a);
        let _r2: logic<16> = FuncId(_b);

        let _rw: logic<9> = FuncWide(_a);
    }
    "#;

    let exp = r#"module ModuleA {
  let var4(_a): logic<8> = 8'hxx;
  let var5(_b): logic<16> = 16'hxxxx;
  let var6(_r1): logic<8> = 8'hxx;
  var var8(FuncId::<8>.return): logic<8> = 8'hxx;
  input var9(FuncId::<8>.x): logic<8> = 8'hxx;
  let var10(_r2): logic<16> = 16'hxxxx;
  var var12(FuncId::<16>.return): logic<16> = 16'hxxxx;
  input var13(FuncId::<16>.x): logic<16> = 16'hxxxx;
  let var14(_rw): logic<9> = 9'hxxx;
  var var16(FuncWide::<8>.return): logic<9> = 9'h0xx;
  input var17(FuncWide::<8>.x): logic<8> = 8'hxx;
  func var7(FuncId::<8>) -> var8 {
    var8 = var9;
  }
  func var11(FuncId::<16>) -> var12 {
    var12 = var13;
  }
  func var15(FuncWide::<8>) -> var16 {
    var16 = {1'h0, var17};
  }

  comb {
    var4 = 32'sh00000000;
  }
  comb {
    var5 = 32'sh00000000;
  }
  comb {
    var6 = var7(x: var4);
  }
  comb {
    var10 = var11(x: var5);
  }
  comb {
    var14 = var15(x: var4);
  }
}
"#;

    check_ir(code, exp);
}

#[track_caller]
fn build_ir_with_defines(code: &str, defines: &[&str]) -> String {
    symbol_table::clear();
    attribute_table::clear();
    let metadata = Metadata::create_default("prj").unwrap();
    let parser = Parser::parse(code, &"").unwrap();
    let analyzer = Analyzer::new(&metadata);
    let mut context = Context::default();
    context.config.set_defines(defines);
    let mut ir = Ir::default();
    analyzer.analyze_pass1("prj", &parser.veryl);
    Analyzer::analyze_post_pass1();
    analyzer.analyze_pass2(&parser.veryl, &mut context, Some(&mut ir));
    Analyzer::analyze_post_pass2(&ir);
    ir.to_string()
}

#[test]
fn defines_select_ifdef_branch() {
    let code = r#"
    module ModuleA {
        #[ifdef(DEBUG)]
        const A: u32 = 1;
        #[ifndef(DEBUG)]
        const A: u32 = 2;
    }
    "#;

    let ir = build_ir_with_defines(code, &[]);
    assert!(
        ir.contains("00000002"),
        "expected ifndef(DEBUG) branch (=2) in IR:\n{ir}"
    );
    assert!(
        !ir.contains("00000001"),
        "did not expect ifdef(DEBUG) branch (=1) in IR:\n{ir}"
    );

    let ir = build_ir_with_defines(code, &["DEBUG"]);
    assert!(
        ir.contains("00000001"),
        "expected ifdef(DEBUG) branch (=1) in IR:\n{ir}"
    );
    assert!(
        !ir.contains("00000002"),
        "did not expect ifndef(DEBUG) branch (=2) in IR:\n{ir}"
    );
}

#[test]
fn define_value_folds_define_namespace() {
    let code = r#"
    module ModuleA {
        #[ifdef(WIDTH)]
        const A: u32 = $define::WIDTH + 1;
        #[ifdef(WIDTH)]
        const B: u32 = 7;
    }
    "#;

    let ir = build_ir_with_defines(code, &["WIDTH=8'h2a"]);
    assert!(
        ir.contains("0000002b"),
        "expected the define value in IR:\n{ir}"
    );
    assert!(
        ir.contains("00000007"),
        "expected ifdef(WIDTH) active:\n{ir}"
    );

    let ir = build_ir_with_defines(code, &["WIDTH=FOO"]);
    assert!(!ir.contains("0000002b"), "expected no folded value:\n{ir}");
    assert!(
        ir.contains("00000007"),
        "expected ifdef(WIDTH) active:\n{ir}"
    );
}

#[test]
fn package_const_select() {
    // A const declared in another package, selected at the reference site: an
    // element for a full index, a sub-array for a partial one.
    let code = r#"
    package a_pkg {
        const A: bit<16>    = 16'habcd;
        const B: u32[2]     = '{0, 1};
        const C: u32 [2, 2] = '{'{1, 2}, '{3, 4}};
    }
    module b_module {
        const A: bit<8>  = a_pkg::A[0+:8];
        const B: u32     = a_pkg::B[1];
        const C: u32 [2] = a_pkg::C[0];
        const D: u32     = a_pkg::C[1][1];
    }
    "#;

    let exp = r#"module b_module {
  const var0(A): bit<8> = 8'hcd;
  const var1(B): bit<32> = 32'h00000001;
  const var2[0](C): bit<32> = 32'h00000001;
  const var2[1](C): bit<32> = 32'h00000002;
  const var3(D): bit<32> = 32'h00000004;

}
"#;

    check_ir(code, exp);
}

#[test]
fn package_const_dynamic_select() {
    // A run-time select reads the const as a materialized variable, shared by
    // both references.
    let code = r#"
    package a_pkg {
        const A: bit<8> [4] = '{8'h11, 8'h22, 8'h33, 8'h44};
    }
    module b_module (
        i: input  logic<2>,
        o: output logic<8>,
        p: output logic   ,
    ) {
        assign o = a_pkg::A[i];
        assign p = a_pkg::A[i][0];
    }
    "#;

    let exp = r#"module b_module {
  input var0(i): logic<2> = 2'hx;
  output var1(o): logic<8> = 8'hxx;
  output var2(p): logic = 1'hx;
  const var3[0](__const_prj__a_pkg_A): bit<8> = 8'h11;
  const var3[1](__const_prj__a_pkg_A): bit<8> = 8'h22;
  const var3[2](__const_prj__a_pkg_A): bit<8> = 8'h33;
  const var3[3](__const_prj__a_pkg_A): bit<8> = 8'h44;

  comb {
    var1 = var3[var0];
  }
  comb {
    var2 = var3[var0][32'sh00000000];
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn package_const_whole_array() {
    // A const declared in another package has no whole-array form: every array
    // context takes it element-wise.
    let code = r#"
    package a_pkg {
        const A: u32 [2]    = '{0, 1};
        const B: u32 [2, 2] = '{'{1, 2}, '{3, 4}};
    }
    module b_module {
        const C: u32 [2, 2] = '{a_pkg::A, a_pkg::A};
        var d: u32 [2];
        var e: u32 [2, 2];
        assign d = a_pkg::A;
        assign e = a_pkg::B;
    }
    "#;

    let exp = r#"module b_module {
  const var0[0](C): bit<32> = 32'h00000000;
  const var0[1](C): bit<32> = 32'h00000001;
  const var0[2](C): bit<32> = 32'h00000000;
  const var0[3](C): bit<32> = 32'h00000001;
  var var1[0](d): bit<32> = 32'hxxxxxxxx;
  var var1[1](d): bit<32> = 32'hxxxxxxxx;
  var var2[0](e): bit<32> = 32'hxxxxxxxx;
  var var2[1](e): bit<32> = 32'hxxxxxxxx;
  var var2[2](e): bit<32> = 32'hxxxxxxxx;
  var var2[3](e): bit<32> = 32'hxxxxxxxx;

  comb {
    var1[32'h00000000] = 32'sh00000000;
    var1[32'h00000001] = 32'sh00000001;
  }
  comb {
    var2[32'h00000000][32'h00000000] = 32'sh00000001;
    var2[32'h00000000][32'h00000001] = 32'sh00000002;
    var2[32'h00000001][32'h00000000] = 32'sh00000003;
    var2[32'h00000001][32'h00000001] = 32'sh00000004;
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn const_select_multi_dim_width() {
    // `M[2]` on a multi-dimensional packed type is the third 8 bit element,
    // not bit 2.
    let code = r#"
    package a_pkg {
        const M: logic<4, 8> = 32'h11223344;
    }
    module b_module {
        const M: logic<4, 8> = 32'h11223344;
        const L0: logic<8> = M[2];
        const L1: logic    = M[2][1];
        const P0: logic<8> = a_pkg::M[2];
        const P1: logic    = a_pkg::M[2][1];
    }
    "#;

    let exp = r#"module b_module {
  const var0(M): logic<4, 8> = 32'h11223344;
  const var1(L0): logic<8> = 8'h22;
  const var2(L1): logic = 1'h1;
  const var3(P0): logic<8> = 8'h22;
  const var4(P1): logic = 1'h1;

}
"#;

    check_ir(code, exp);
}

#[test]
fn const_fold_else_if() {
    let code = r#"
    module ModuleA (
        clk: input  clock,
        rst: input  reset,
        a  : input  logic,
        b  : output logic,
        c  : output logic,
    ) {
        const T: bit = 1;
        always_ff {
            if_reset {
                b = 0;
            } else if a {
                b = 1;
            } else if T {
                b = 0;
            } else {
                b = 1;
            }
        }
        always_comb {
            if a {
                c = 0;
            } else if T {
                c = 1;
            } else {
                c = 0;
            }
        }
    }
    "#;

    let exp = r#"module ModuleA {
  input var0(clk): clock = 1'hx;
  input var1(rst): reset = 1'hx;
  input var2(a): logic = 1'hx;
  output var3(b): logic = 1'hx;
  output var4(c): logic = 1'hx;
  const var5(T): bit = 1'h1;

  ff (var0, var1) {
    if_reset {
      var3 = 32'sh00000000;
    } else {
      if var2 {
        var3 = 32'sh00000001;
      } else {
        var3 = 32'sh00000000;
      }
    }
  }
  comb {
    if var2 {
      var4 = 32'sh00000000;
    } else {
      var4 = 32'sh00000001;
    }
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn const_fold_switch_arm() {
    let code = r#"
    module ModuleA (
        a: input  logic   ,
        o: output logic<4>,
    ) {
        always_comb {
            for i in 0..4 {
                switch {
                    i >: 3  : o[i] = 0;
                    a       : o[i] = 1;
                    i <: 4  : o[i] = 0;
                    default : o[i] = 1;
                }
            }
        }
    }
    "#;

    let exp = r#"module ModuleA {
  input var0(a): logic = 1'hx;
  output var1(o): logic<4> = 4'hx;
  const var2(i): signed bit<32> = 32'shxxxxxxxx;

  comb {
    for i in 0..4 {
      if var0 {
      var1[var2] = 32'sh00000001;
    } else {
      var1[var2] = 32'sh00000000;
    }
    }
  }
}
"#;

    check_ir(code, exp);
}

#[track_caller]
fn ff_flags(code: &str) -> Vec<(String, bool)> {
    ff_flags_and_table_len(code).0
}

#[track_caller]
fn analyzed_module(code: &str) -> (crate::ir::Module, Context) {
    symbol_table::clear();
    attribute_table::clear();

    let metadata = Metadata::create_default("prj").unwrap();
    let parser = Parser::parse(code, &"").unwrap();
    let analyzer = Analyzer::new(&metadata);
    let mut context = Context::default();

    let mut ir = Ir::default();
    let _ = analyzer.analyze_pass1("prj", &parser.veryl);
    let _ = Analyzer::analyze_post_pass1();
    let _ = analyzer.analyze_pass2(&parser.veryl, &mut context, Some(&mut ir));

    let module = ir
        .components
        .iter()
        .find_map(|x| match x {
            crate::ir::Component::Module(m) => Some(m.clone()),
            _ => None,
        })
        .expect("module");
    (module, context)
}

/// Every element the table records, with those only a write through an
/// unevaluated index reaches listed one by one.
fn ff_table_elements(table: &crate::ir::FfTable) -> Vec<(crate::ir::VarId, usize)> {
    let mut keys: Vec<_> = table.table.keys().copied().collect();
    for (id, w) in &table.whole_assigned {
        keys.extend(
            (0..w.len)
                .filter(|i| !table.table.contains_key(&(*id, *i)))
                .map(|i| (*id, i)),
        );
    }
    keys
}

#[track_caller]
fn ff_flags_and_table_len(code: &str) -> (Vec<(String, bool)>, usize) {
    let (module, _) = analyzed_module(code);
    let table = &module.ff_table;
    let mut ret: Vec<(String, bool)> = ff_table_elements(table)
        .into_iter()
        .filter(|(id, i)| table.writers(*id, *i).0.is_some())
        .map(|(id, i)| {
            let name = module
                .variables
                .get(&id)
                .map(|v| v.path.to_string())
                .unwrap_or_default();
            (name, table.is_ff(id, i))
        })
        .collect();
    ret.sort();
    (ret, table.table.len())
}

/// The compact FF table answers every per-element query the way the table
/// with one entry per element written does.
#[track_caller]
fn assert_ff_table_matches_per_element(code: &str) {
    use crate::ir::FfTable;

    let (module, mut context) = analyzed_module(code);
    let compact = module.build_ff_table(&mut context, FfTable::default());
    let reference = module.build_ff_table(&mut context, FfTable::per_element());
    assert!(!compact.whole_assigned.is_empty(), "nothing to compare");

    let saved_vars = std::mem::replace(&mut context.variables, module.variables.clone());
    let saved_funcs = std::mem::replace(&mut context.functions, module.functions.clone());
    let unsafe_compact =
        crate::ir::write_count::unsafe_self_reads(&module.declarations, &mut context, false);
    let unsafe_reference =
        crate::ir::write_count::unsafe_self_reads(&module.declarations, &mut context, true);
    context.variables = saved_vars;
    context.functions = saved_funcs;

    let mut forced_compact = compact.clone();
    forced_compact.force_all_ff();
    let mut forced_reference = reference.clone();
    forced_reference.force_all_ff();

    let mut checked = 0;
    for (id, variable) in &module.variables {
        let name = variable.path.to_string();
        assert_eq!(
            compact.has_ff_writer(*id),
            reference.has_ff_writer(*id),
            "{name}"
        );
        let Some(total) = variable.r#type.total_array() else {
            continue;
        };
        for i in 0..total {
            let at = format!("{name}[{i}]");
            assert_eq!(compact.writers(*id, i), reference.writers(*id, i), "{at}");
            assert_eq!(compact.is_ff(*id, i), reference.is_ff(*id, i), "{at}");
            assert_eq!(
                forced_compact.is_ff(*id, i),
                forced_reference.is_ff(*id, i),
                "{at}"
            );
            let refered = |table: &FfTable| {
                let mut x: Vec<_> = table.refered(*id, i).map(|r| format!("{r:?}")).collect();
                x.sort();
                x
            };
            assert_eq!(refered(&compact), refered(&reference), "{at}");
            for decl in 0..module.declarations.len() {
                assert_eq!(
                    unsafe_compact.contains(decl, *id, i),
                    unsafe_reference.contains(decl, *id, i),
                    "{at} in declaration {decl}"
                );
            }
            checked += 1;
        }
    }
    assert!(checked > 0);
    assert!(compact.table.len() < reference.table.len());

    let plans = |table: &FfTable| {
        let mut x: Vec<_> = crate::ir::comb_to_ff_hoist::plan_hoists(
            &module.declarations,
            table,
            &module.variables,
        )
        .into_iter()
        .map(|p| (p.var_id, p.var_index, p.comb_decl_idx, p.ff_decl_idx))
        .collect();
        x.sort();
        x
    };
    assert_eq!(plans(&compact), plans(&reference));
}

#[test]
fn comb_function_output_is_a_comb_write() {
    // A call in an always_comb expression writes its output there, not in
    // the always_ff that reads it.
    let code = r#"
    module ModuleA (
        i_clk: input  clock   ,
        i_rst: input  reset   ,
        a    : input  logic<4>,
        o    : output logic<4>,
    ) {
        function bump (
            x: input  logic<4>,
            y: output logic<4>,
        ) -> logic<4> {
            y = x + 1;
            return x;
        }
        var c: logic<4>;
        var r: logic<4>;
        var q: logic<4>;
        always_comb {
            r = bump(a, c);
        }
        always_ff {
            if_reset {
                q = 0;
            } else {
                q = c;
            }
        }
        assign o = q;
    }
    "#;

    assert_eq!(ff_flags(code), vec![("q".to_string(), false)]);
}

#[test]
fn ff_opt_counts_branches_by_max() {
    // Mutually exclusive arms and a reset arm each write the element once, so
    // the comb form survives; a sequential second write or an unrolled loop
    // does not.
    let code = r#"
    module ModuleA (
        i_clk: input clock,
        i_rst: input reset,
        up   : input logic,
    ) {
        var branchy : logic<8>;
        var enabled : logic<8>;
        var twice   : logic<8>;
        var looped  : logic<8>;

        always_ff {
            if_reset {
                branchy = 0;
                enabled = 0;
                twice   = 0;
                looped  = 0;
            } else {
                if up {
                    branchy = branchy + 1;
                } else {
                    branchy = branchy - 1;
                }
                if up {
                    enabled = enabled + 1;
                }
                twice = twice + 1;
                twice = twice + 1;
                for i in 0..4 {
                    looped = looped + 1 + i - i;
                }
            }
        }
    }
    "#;

    assert_eq!(
        ff_flags(code),
        vec![
            ("branchy".to_string(), false),
            ("enabled".to_string(), false),
            ("looped".to_string(), true),
            ("twice".to_string(), true),
        ]
    );
}

#[test]
fn ff_table_keeps_a_runtime_indexed_read_once_per_array() {
    // `i_idx[1]` does not evaluate, so the read reaches every element of
    // `mem`: it must still make the element written by the other block a
    // register, without an entry per element per read.
    let code = r#"
    module ModuleA (
        i_clk: input  clock         ,
        i_rst: input  reset         ,
        i_idx: input  logic<12> [2] ,
        i_d  : input  logic<8>      ,
        o_q  : output logic<8>  [4] ,
    ) {
        var mem: logic<8> [4096];
        var q  : logic<8> [4];
        always_ff {
            mem[3] = i_d;
        }
        always_ff {
            for k in 0..4 {
                q[k] = mem[i_idx[1] + k];
            }
        }
        assign o_q = q;
    }
    "#;

    let (flags, table_len) = ff_flags_and_table_len(code);
    assert!(flags.contains(&("mem".to_string(), true)), "{flags:?}");
    assert!(table_len < 64, "{table_len} entries");
}

#[test]
fn ff_table_keeps_a_runtime_indexed_write_once_per_array() {
    // Each write and the self-read reach every element of `mem` through an
    // index that does not evaluate: none of them may cost an entry per
    // element, in the table or in the self-read analysis.
    let code = r#"
    module ModuleA (
        i_clk: input  clock         ,
        i_rst: input  reset         ,
        i_idx: input  logic<12> [4] ,
        i_d  : input  logic<8>      ,
        o_q  : output logic<8>      ,
    ) {
        var mem: logic<8> [4096];
        always_ff {
            mem[i_idx[0]] = i_d;
            mem[i_idx[1]] = i_d + 1;
            mem[i_idx[2]] = mem[i_idx[3]] + 1;
        }
        assign o_q = mem[i_idx[0]];
    }
    "#;

    let (module, mut context) = analyzed_module(code);
    let table = &module.ff_table;
    assert!(table.table.len() < 64, "{} entries", table.table.len());
    let id = *table.whole_assigned.keys().next().expect("a whole write");
    assert!((0..4096).all(|i| table.is_ff(id, i)));

    let saved_vars = std::mem::replace(&mut context.variables, module.variables.clone());
    let unsafe_reads =
        crate::ir::write_count::unsafe_self_reads(&module.declarations, &mut context, false);
    context.variables = saved_vars;
    assert!(unsafe_reads.contains(0, id, 4095));
    assert!(
        unsafe_reads.stored() < 64,
        "{} stored",
        unsafe_reads.stored()
    );
}

#[test]
fn ff_table_compact_writes_keep_the_order_of_writes() {
    // `assigned` is the last writer in gather order: interleave writes
    // through an unevaluated index with per-element ones and references in
    // every order, including elements first seen after a whole write.
    use crate::ir::{FfTable, VarId};

    let id = VarId::from_raw(1);
    let len = 6;
    let mut seed: u64 = 1;
    let mut next = |n: u64| {
        seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((seed >> 33) % n) as usize
    };
    for _ in 0..500 {
        let mut compact = FfTable::default();
        let mut reference = FfTable::per_element();
        for _ in 0..next(12) {
            let (op, index, decl) = (next(5), next(len as u64), next(3));
            for table in [&mut compact, &mut reference] {
                match op {
                    0 => table.insert_assigned(id, index, decl),
                    1 => table.insert_assigned_whole(id, len, decl),
                    2 => table.insert_assigned_comb(id, index, decl),
                    3 => table.insert_assigned_comb_whole(id, len, decl),
                    _ => table.insert_refered(id, index, decl, None, 1u32.into(), true),
                }
            }
        }
        assert_eq!(compact.has_ff_writer(id), reference.has_ff_writer(id));
        for i in 0..len {
            assert_eq!(compact.writers(id, i), reference.writers(id, i));
            assert_eq!(
                compact.refered(id, i).count(),
                reference.refered(id, i).count()
            );
        }
    }
}

#[test]
fn ff_table_compact_form_matches_per_element() {
    // Runtime-indexed writes mixed with const-indexed ones, self-reads that
    // name one element or all of them, bit selects, branches, reads from
    // a second block, a runtime loop bound, and comb writes, one through a
    // function output: every per-element answer must equal the per-element
    // table's.
    let code = r#"
    module ModuleA (
        i_clk: input  clock        ,
        i_rst: input  reset        ,
        i_i  : input  logic<4> [3] ,
        i_c  : input  logic        ,
        i_d  : input  logic<8>     ,
        o_q  : output logic<8>     ,
        o_r  : output logic<8>     ,
        o_s  : output logic<8>     ,
    ) {
        var mem : logic<8> [16];
        var cnt : logic<8> [16];
        var pair: logic<8> [16];
        var lut : logic<8> [16];
        var q   : logic<8>;
        var r   : logic<8>;

        function put (
            v: input  logic<8>,
            o: output logic<8>,
        ) {
            o = v;
        }

        always_ff {
            if_reset {
                mem[0] = 0;
            } else {
                if i_c {
                    mem[i_i[0]] = i_d;
                } else {
                    mem[3] = mem[i_i[1]] + 1;
                }
                mem[5]           = mem[5] + mem[i_i[0]];
                mem[i_i[1]][3:0] = mem[i_i[1]][7:4];
                cnt[i_i[0]]      = cnt[i_i[0]] + 1;
                cnt[2]           = cnt[2] + 1;
                pair[i_i[1]]     = i_d;
                for k in 0..i_i[2] {
                    cnt[i_i[1]] = cnt[i_i[1]] + 1;
                }
            }
        }
        always_ff {
            q = mem[i_i[1]] ^ cnt[i_i[1]];
            r = cnt[4] ^ pair[7];
        }
        always_comb {
            for k in 0..16 {
                lut[k] = 0;
            }
            lut[i_i[0]] = i_d;
            put(i_d, lut[i_i[1]]);
        }
        assign o_q = q;
        assign o_r = r ^ pair[i_i[1]];
        assign o_s = lut[i_i[1]];
    }
    "#;

    assert_ff_table_matches_per_element(code);
}

#[test]
fn ff_opt_keeps_a_shift_that_reads_before_it_writes() {
    // A pipeline shifted from the far end reads each bit before the loop
    // reaches it, so no read observes a write and the comb form survives;
    // running the same shift from the near end does observe one.
    let code = r#"
    module ModuleA (
        i_clk: input clock,
        i_rst: input reset,
        d    : input logic,
    ) {
        var down : logic<5>;
        var up   : logic<5>;

        always_ff {
            if_reset {
                down = 0;
                up   = 0;
            } else {
                for i in rev 0..4 {
                    down[i + 1] = down[i];
                }
                for i in 0..4 {
                    up[i + 1] = up[i];
                }
                down[0] = d;
                up[0]   = d;
            }
        }
    }
    "#;

    assert_eq!(
        ff_flags(code),
        vec![("down".to_string(), false), ("up".to_string(), true)]
    );
}

/// A `break` decided by a local initialised before the loop: the loop peels
/// into its three iterations in the simulator's IR only.
#[test]
fn comb_for_break_decided_by_local_peels() {
    let code = r#"
    module ModuleA (
        d: input  logic<8>,
        o: output logic<8>,
        q: output logic<32>,
    ) {
        var n: u32;
        always_comb {
            n = 6;
            o = 0;
            for _s in 0..6 {
                if n <= 2 {
                    break;
                }
                n = n - n / 3;
                o = o + d;
            }
            q = n;
        }
    }
    "#;

    let exp = r#"module ModuleA {
  input var0(d): logic<8> = 8'hxx;
  output var1(o): logic<8> = 8'hxx;
  output var2(q): logic<32> = 32'hxxxxxxxx;
  var var3(n): bit<32> = 32'hxxxxxxxx;
  const var4(_s): signed bit<32> = 32'shxxxxxxxx;

  comb {
    var3 = 32'sh00000006;
    var1 = 32'sh00000000;
    var3 = (var3 - (var3 / 32'sh00000003));
    var1 = (var1 + var0);
    var3 = (var3 - (var3 / 32'sh00000003));
    var1 = (var1 + var0);
    var3 = (var3 - (var3 / 32'sh00000003));
    var1 = (var1 + var0);
    var2 = var3;
  }
}
"#;

    check_peeled_ir(code, exp);

    // The analyzer's own IR, which its checks and the emitter read, keeps
    // the runtime loop.
    let exp = r#"module ModuleA {
  input var0(d): logic<8> = 8'hxx;
  output var1(o): logic<8> = 8'hxx;
  output var2(q): logic<32> = 32'hxxxxxxxx;
  var var3(n): bit<32> = 32'hxxxxxxxx;
  const var4(_s): signed bit<32> = 32'shxxxxxxxx;

  comb {
    var3 = 32'sh00000006;
    var1 = 32'sh00000000;
    for _s in 0..6 {
      if (var3 <= 32'sh00000002) {
      break;
    }
      var3 = (var3 - (var3 / 32'sh00000003));
      var1 = (var1 + var0);
    }
    var2 = var3;
  }
}
"#;
    check_ir(code, exp);
}

/// Every read of the iterator becomes its value, as in an ordinary unrolled
/// loop, and nothing else in the body changes.
#[test]
fn peeled_iterator_reads_are_its_value() {
    let code = r#"
    module ModuleA (
        d: input  logic<32>,
        o: output logic<8>,
        p: output logic<32>,
    ) {
        var ia: logic<8> [4];
        var ta: logic<8> [8];
        var n : u32;
        var st: u32;
        always_comb {
            for i in 0..4 {
                ia[i] = d[i * 8+:8];
            }
            for i in 0..8 {
                ta[i] = 0;
            }
            n  = 4;
            st = 0;
            o  = 0;
            for s in 0..4 {
                if n <= 1 {
                    break;
                }
                ta[s] = ia[s];
                o[s]  = ia[s][s];
                n     = n - 1;
                st    = st + s;
            }
            p = st;
        }
    }
    "#;

    let exp = r#"module ModuleA {
  input var0(d): logic<32> = 32'hxxxxxxxx;
  output var1(o): logic<8> = 8'hxx;
  output var2(p): logic<32> = 32'hxxxxxxxx;
  var var3[0](ia): logic<8> = 8'hxx;
  var var3[1](ia): logic<8> = 8'hxx;
  var var3[2](ia): logic<8> = 8'hxx;
  var var3[3](ia): logic<8> = 8'hxx;
  var var4[0](ta): logic<8> = 8'hxx;
  var var4[1](ta): logic<8> = 8'hxx;
  var var4[2](ta): logic<8> = 8'hxx;
  var var4[3](ta): logic<8> = 8'hxx;
  var var4[4](ta): logic<8> = 8'hxx;
  var var4[5](ta): logic<8> = 8'hxx;
  var var4[6](ta): logic<8> = 8'hxx;
  var var4[7](ta): logic<8> = 8'hxx;
  var var5(n): bit<32> = 32'hxxxxxxxx;
  var var6(st): bit<32> = 32'hxxxxxxxx;
  const var7(i): signed bit<32> = 32'shxxxxxxxx;
  const var8(i): signed bit<32> = 32'shxxxxxxxx;
  const var9(s): signed bit<32> = 32'shxxxxxxxx;

  comb {
    for i in 0..4 {
      var3[var7] = var0[(var7 * 32'sh00000008)+:32'sh00000008];
    }
    for i in 0..8 {
      var4[var8] = 32'sh00000000;
    }
    var5 = 32'sh00000004;
    var6 = 32'sh00000000;
    var1 = 32'sh00000000;
    var4[32'sh00000000] = var3[32'sh00000000];
    var1[32'sh00000000] = var3[32'sh00000000][32'sh00000000];
    var5 = (var5 - 32'sh00000001);
    var6 = (var6 + 32'sh00000000);
    var4[32'sh00000001] = var3[32'sh00000001];
    var1[32'sh00000001] = var3[32'sh00000001][32'sh00000001];
    var5 = (var5 - 32'sh00000001);
    var6 = (var6 + 32'sh00000001);
    var4[32'sh00000002] = var3[32'sh00000002];
    var1[32'sh00000002] = var3[32'sh00000002][32'sh00000002];
    var5 = (var5 - 32'sh00000001);
    var6 = (var6 + 32'sh00000002);
    var2 = var6;
  }
}
"#;

    check_peeled_ir(code, exp);
}

/// Native peeling agrees with per-iteration analysis specialization on
/// the values and types of iterator reads, indices and selects.
#[test]
fn peeled_copy_matches_iteration_specialization() {
    use crate::ir::{Declaration, Expression, Factor, Statement, VarIndex, VarSelect};

    fn selector(index: &VarIndex, select: &VarSelect) -> String {
        let mut ret: Vec<String> = index.indices.iter().chain(&select.0).map(expr).collect();
        if let Some((op, x)) = &select.1 {
            ret.push(format!("{op:?} {}", expr(x)));
        }
        ret.join(", ")
    }

    fn expr(x: &Expression) -> String {
        match x {
            Expression::Term(x) => match x.as_ref() {
                Factor::Variable(id, index, select, _) => {
                    format!("{id}[{}]", selector(index, select))
                }
                Factor::Value(x) => {
                    format!("{:?} {:?} {}", x.get_value(), x.r#type, x.is_const)
                }
                _ => unreachable!(),
            },
            Expression::Binary(x, op, y, _) => format!("({} {op} {})", expr(x), expr(y)),
            _ => unreachable!(),
        }
    }

    let code = r#"
    module ModuleA (
        d: input  logic<8>,
        m: input  logic<8>,
        x: output logic<8>,
        y: output logic<8>,
    ) {
        var a: logic<8> [8];
        var b: logic<8> [8];
        var n: u32;
        always_comb {
            n = 0;
            for i in 0..8 {
                if n == 1 {
                    break;
                }
                a[i] = d & m;
                x[i] = d[i] ^ m[i];
            }
        }
        always_comb {
            for i in 0..8 {
                b[i] = d & m;
                y[i] = d[i] ^ m[i];
            }
        }
    }
    "#;

    let ir = analyzed_ir(code, true);
    let Some(Component::Module(module)) = ir.components.first() else {
        unreachable!();
    };
    let combs: Vec<&[Statement]> = module
        .declarations
        .iter()
        .filter_map(|x| match x {
            Declaration::Comb(x) => Some(x.statements.as_slice()),
            _ => None,
        })
        .collect();
    let [peeled, unrolled] = combs.as_slice() else {
        unreachable!();
    };
    let stmt = |x: &Statement| match x {
        Statement::Assign(x) => {
            let dst: Vec<String> = x
                .dst
                .iter()
                .map(|x| selector(&x.index, &x.select))
                .collect();
            format!("[{}] = {}", dst.join(", "), expr(&x.expr))
        }
        _ => unreachable!(),
    };
    let peeled: Vec<String> = peeled[1..].iter().map(stmt).collect();
    let [Statement::For(looped)] = *unrolled else {
        unreachable!();
    };
    let mut context = crate::conv::Context::default();
    context.variables = module.variables.clone();
    let unrolled: Vec<String> = (0..8)
        .flat_map(|iteration| {
            crate::ir::peel::specialize_iteration(&mut context, looped, iteration).unwrap()
        })
        .map(|statement| stmt(&statement))
        .collect();
    assert_eq!(peeled.len(), 16);
    assert_eq!(peeled, unrolled);
}

/// Each copy reads the iterator as its constant, in an `if` it decides and
/// in an assignment alike.
#[test]
fn peeled_iterator_reads_are_constants() {
    let code = r#"
    module ModuleA (
        d: input  logic<8>,
        o: output logic<32>,
    ) {
        var n: u32;
        always_comb {
            n = 0;
            o = 0;
            for s in 0..4 {
                if n == 2 {
                    break;
                }
                if s == 0 {
                    o = o + d;
                }
                o = o + s;
                n = n + 1;
            }
        }
    }
    "#;

    let exp = r#"module ModuleA {
  input var0(d): logic<8> = 8'hxx;
  output var1(o): logic<32> = 32'hxxxxxxxx;
  var var2(n): bit<32> = 32'hxxxxxxxx;
  const var3(s): signed bit<32> = 32'shxxxxxxxx;

  comb {
    var2 = 32'sh00000000;
    var1 = 32'sh00000000;
    var1 = (var1 + var0);
    var1 = (var1 + 32'sh00000000);
    var2 = (var2 + 32'sh00000001);
    var1 = (var1 + 32'sh00000001);
    var2 = (var2 + 32'sh00000001);
  }
}
"#;

    check_peeled_ir(code, exp);
}

/// A select of the iterator is read as the select of its constant.
#[test]
fn peeled_iterator_select_is_constant() {
    let code = r#"
    module ModuleA (
        o: output logic<32>,
    ) {
        var n: u32;
        always_comb {
            n = 0;
            o = 0;
            for s in 0..4 {
                if n == 2 {
                    break;
                }
                o = o + s[1:0];
                n = n + 1;
            }
        }
    }
    "#;

    let exp = r#"module ModuleA {
  output var0(o): logic<32> = 32'hxxxxxxxx;
  var var1(n): bit<32> = 32'hxxxxxxxx;
  const var2(s): signed bit<32> = 32'shxxxxxxxx;

  comb {
    var1 = 32'sh00000000;
    var0 = 32'sh00000000;
    var0 = (var0 + 2'h0);
    var1 = (var1 + 32'sh00000001);
    var0 = (var0 + 2'h1);
    var1 = (var1 + 32'sh00000001);
  }
}
"#;

    check_peeled_ir(code, exp);
}

/// The outer `break` sits in a `case` arm and the inner loop's in an
/// `if` chain whose other arms read the outer local: every copy of both
/// decides.
#[test]
fn comb_for_break_in_case_and_nested_for_peels() {
    let code = r#"
    module ModuleA (
        d: input  logic<8>,
        o: output logic<8>,
        q: output logic<8>,
    ) {
        var k: logic<8>;
        always_comb {
            k = 0;
            o = 0;
            for _i in 0..3 {
                case k {
                    2      : break;
                    default: o = o + d;
                }
                for j in 0..4 {
                    if j == 2 {
                        break;
                    } else if k == 1 {
                        o = o + 2;
                    } else {
                        o = o + 1;
                    }
                }
                k = k + 1;
            }
            q = k;
        }
    }
    "#;

    let exp = r#"module ModuleA {
  input var0(d): logic<8> = 8'hxx;
  output var1(o): logic<8> = 8'hxx;
  output var2(q): logic<8> = 8'hxx;
  var var3(k): logic<8> = 8'hxx;
  const var4(_i): signed bit<32> = 32'shxxxxxxxx;
  const var5(j): signed bit<32> = 32'shxxxxxxxx;

  comb {
    var3 = 32'sh00000000;
    var1 = 32'sh00000000;
    var1 = (var1 + var0);
    var1 = (var1 + 32'sh00000001);
    var1 = (var1 + 32'sh00000001);
    var3 = (var3 + 32'sh00000001);
    var1 = (var1 + var0);
    var1 = (var1 + 32'sh00000002);
    var1 = (var1 + 32'sh00000002);
    var3 = (var3 + 32'sh00000001);
    var2 = var3;
  }
}
"#;

    check_peeled_ir(code, exp);
}

/// A runtime loop inside a peeled one is kept as converted: nothing its
/// body writes folds its conditions, and after it that write is unknown.
/// Its two copies are no more runtime loops than the two loops they replace.
#[test]
fn runtime_loop_inside_peeled_loop_is_kept() {
    let code = r#"
    module ModuleA (
        m: input  logic<4>,
        d: input  logic<8>,
        o: output logic<8>,
    ) {
        var t: logic<8>;
        var n: u32;
        always_comb {
            n = 2;
            o = 0;
            t = 0;
            for _s in 0..4 {
                if n == 0 {
                    break;
                }
                for _j in 0..m {
                    t = 1;
                    if t == 1 {
                        o = o + d;
                    } else {
                        o = o + 1;
                    }
                }
                if t == 1 {
                    o = o + 4;
                }
                n = n - 1;
            }
        }
    }
    "#;

    let exp = r#"module ModuleA {
  input var0(m): logic<4> = 4'hx;
  input var1(d): logic<8> = 8'hxx;
  output var2(o): logic<8> = 8'hxx;
  var var3(t): logic<8> = 8'hxx;
  var var4(n): bit<32> = 32'hxxxxxxxx;
  const var5(_s): signed bit<32> = 32'shxxxxxxxx;
  const var6(_j): signed bit<32> = 32'shxxxxxxxx;

  comb {
    var4 = 32'sh00000002;
    var2 = 32'sh00000000;
    var3 = 32'sh00000000;
    for _j in 0..var0 {
      var3 = 32'sh00000001;
      if (var3 == 32'sh00000001) {
      var2 = (var2 + var1);
    } else {
      var2 = (var2 + 32'sh00000001);
    }
    }
    if (var3 == 32'sh00000001) {
      var2 = (var2 + 32'sh00000004);
    }
    var4 = (var4 - 32'sh00000001);
    for _j in 0..var0 {
      var3 = 32'sh00000001;
      if (var3 == 32'sh00000001) {
      var2 = (var2 + var1);
    } else {
      var2 = (var2 + 32'sh00000001);
    }
    }
    if (var3 == 32'sh00000001) {
      var2 = (var2 + 32'sh00000004);
    }
    var4 = (var4 - 32'sh00000001);
  }
}
"#;

    check_peeled_ir(code, exp);
}

/// Loops that stay exactly as converted: a `break` on data, on a local only
/// conditionally written, on a local after a call that writes it, on a local
/// holding X, and in an `always_ff`.
#[test]
fn undecided_break_loops_are_kept_as_converted() {
    let code = r#"
    module ModuleA (
        i_clk: input  clock,
        i_rst: input  reset,
        a    : input  logic<8>,
        o    : output logic<8>,
        p    : output logic<8>,
        q    : output logic<8>,
        r    : output logic<8>,
        f    : output logic<8>,
    ) {
        function bump (
            x: input  logic<8>,
            y: output logic<8>,
        ) -> logic<8> {
            y = x + 1;
            return x + 2;
        }
        var k: logic<8>;
        var c: logic<8>;
        var m: logic<8>;
        always_comb {
            o = 4'hf;
            for i in 0..8 {
                if a[i] {
                    o = i[7:0];
                    break;
                }
            }
        }
        always_comb {
            if a[0] {
                c = 1;
            } else {
                c = 2;
            }
            p = 0;
            for _i in 0..8 {
                if c == 3 {
                    break;
                }
                p = p + 1;
                c = c + 1;
            }
        }
        always_comb {
            k = 0;
            q = a;
            for _i in 0..8 {
                if k >= 3 {
                    break;
                }
                q = bump(q, k);
            }
        }
        always_comb {
            m = 'x;
            r = 0;
            for _i in 0..8 {
                if m == 0 {
                    break;
                }
                r = r + 1;
            }
        }
        always_ff {
            if_reset {
                f = 0;
            } else {
                for i in 0..8 {
                    if i == 3 {
                        break;
                    }
                    f = f + a;
                }
            }
        }
    }
    "#;

    let exp = r#"module ModuleA {
  input var0(i_clk): clock = 1'hx;
  input var1(i_rst): reset = 1'hx;
  input var2(a): logic<8> = 8'hxx;
  output var3(o): logic<8> = 8'hxx;
  output var4(p): logic<8> = 8'hxx;
  output var5(q): logic<8> = 8'hxx;
  output var6(r): logic<8> = 8'hxx;
  output var7(f): logic<8> = 8'hxx;
  var var9(bump.return): logic<8> = 8'hxx;
  input var10(bump.x): logic<8> = 8'hxx;
  output var11(bump.y): logic<8> = 8'hxx;
  var var12(k): logic<8> = 8'hxx;
  var var13(c): logic<8> = 8'hxx;
  var var14(m): logic<8> = 8'hxx;
  const var15(i): signed bit<32> = 32'shxxxxxxxx;
  const var16(_i): signed bit<32> = 32'shxxxxxxxx;
  const var17(_i): signed bit<32> = 32'shxxxxxxxx;
  const var18(_i): signed bit<32> = 32'shxxxxxxxx;
  const var19(i): signed bit<32> = 32'shxxxxxxxx;
  func var8(bump) -> var9 {
    var11 = (var10 + 32'sh00000001);
    var9 = (var10 + 32'sh00000002);
  }

  comb {
    var3 = 4'hf;
    for i in 0..8 {
      if var2[var15] {
      var3 = var15[32'sh00000007:32'sh00000000];
      break;
    }
    }
  }
  comb {
    if var2[32'sh00000000] {
      var13 = 32'sh00000001;
    } else {
      var13 = 32'sh00000002;
    }
    var4 = 32'sh00000000;
    for _i in 0..8 {
      if (var13 == 32'sh00000003) {
      break;
    }
      var4 = (var4 + 32'sh00000001);
      var13 = (var13 + 32'sh00000001);
    }
  }
  comb {
    var12 = 32'sh00000000;
    var5 = var2;
    for _i in 0..8 {
      if (var12 >= 32'sh00000003) {
      break;
    }
      var5 = var8(x: var5, y: var12);
    }
  }
  comb {
    var14 = 'x;
    var6 = 32'sh00000000;
    for _i in 0..8 {
      if (var14 == 32'sh00000000) {
      break;
    }
      var6 = (var6 + 32'sh00000001);
    }
  }
  ff (var0, var1) {
    if_reset {
      var7 = 32'sh00000000;
    } else {
      for i in 0..8 {
        if (var19 == 32'sh00000003) {
        break;
      }
        var7 = (var7 + var2);
      }
    }
  }
}
"#;

    check_peeled_ir(code, exp);
}

/// A loop that would flatten into more nodes than a peel may emit stays as
/// converted, here 3000 copies of its body.
#[test]
fn break_loop_over_emit_limit_is_kept_as_converted() {
    let code = r#"
    module ModuleA (
        d: input  logic<8>,
        o: output logic<8>,
    ) {
        var n: u32;
        always_comb {
            n = 0;
            o = 0;
            for _i in 0..5000 {
                if n == 3000 {
                    break;
                }
                n = n + 1;
                o = o + (d ^ 8'd1) + (d ^ 8'd2) + (d ^ 8'd3) + (d ^ 8'd4);
            }
        }
    }
    "#;

    let exp = r#"module ModuleA {
  input var0(d): logic<8> = 8'hxx;
  output var1(o): logic<8> = 8'hxx;
  var var2(n): bit<32> = 32'hxxxxxxxx;
  const var3(_i): signed bit<32> = 32'shxxxxxxxx;

  comb {
    var2 = 32'sh00000000;
    var1 = 32'sh00000000;
    for _i in 0..5000 {
      if (var2 == 32'sh00000bb8) {
      break;
    }
      var2 = (var2 + 32'sh00000001);
      var1 = ((((var1 + (var0 ^ 8'h01)) + (var0 ^ 8'h02)) + (var0 ^ 8'h03)) + (var0 ^ 8'h04));
    }
  }
}
"#;

    check_peeled_ir(code, exp);
}

#[test]
fn ff_table_array_slice_reads_match_per_element() {
    assert_ff_table_matches_per_element(
        r#"
    module ModuleA(clk: input clock, idx: input logic<3>[1], d: input logic<8>, o: output logic<16>) {
        var mem: logic<8>[8];
        var selected: logic<8>[2];
        always_ff { mem[idx[0]] = d; }
        always_ff { selected = mem[2+:2]; }
        assign o = {selected[1], selected[0]};
    }
    "#,
    );
    assert_ff_table_matches_per_element(
        r#"
    module ModuleA(clk: input clock, idx: input logic<3>[1], d: input logic<8>, o: output logic<8>) {
        var mem: logic<8>[8];
        function first(pair: input logic<8>[2]) -> logic<8> { return pair[0]; }
        always_ff {
            mem[idx[0]] = d;
            mem[idx[0]] = first(mem[2+:2]);
            mem[0] = mem[0] + 1;
        }
        assign o = mem[0];
    }
    "#,
    );
}

#[test]
fn constant_procedural_loops_keep_one_body_and_one_iterator() {
    for count in [4, 16_384] {
        let code = format!(
            "module Top(o: output logic<32>) {{ always_comb {{ for i in 0..{count} {{ o = i; }} }} }}"
        );
        let ir = analyzed_ir(&code, false);
        let [Component::Module(module)] = ir.components.as_slice() else {
            panic!("expected one module");
        };
        assert_eq!(module.variables.len(), 2, "count={count}");
        let [crate::ir::Declaration::Comb(comb)] = module.declarations.as_slice() else {
            panic!("expected one process");
        };
        let [crate::ir::Statement::For(statement)] = comb.statements.as_slice() else {
            panic!("expected a retained loop");
        };
        assert_eq!(statement.body.len(), 1, "count={count}");
        assert!(matches!(statement.body[0], crate::ir::Statement::Assign(_)));
    }
}

#[test]
fn modport_keeps_interface_constants_for_imported_functions() {
    // `y` imports no function, and the loop iterator `i` is no constant.
    let code = r#"
    interface InterfaceA #(
        param P: u32 = 2,
    ) {
        const C: u32 = 3;
        var a: logic<8>;
        var o: logic<2>;
        always_comb {
            for i in 0..2 {
                o[i] = a[i];
            }
        }
        function FuncA () -> logic<8> {
            return a + C + P;
        }
        modport mp_f {
            a    : input ,
            FuncA: import,
        }
        modport mp_s {
            a: input,
        }
    }
    module ModuleA (
        x: modport InterfaceA::mp_f,
        y: modport InterfaceA::mp_s,
    ) {
        var d: logic<8>;
        var e: logic<8>;
        always_comb {
            d = x.FuncA();
            e = y.a;
        }
    }
    "#;

    let exp = r#"module ModuleA {
  param var0(x.P): bit<32> = 32'h00000002;
  input var1(x.a): logic<8> = 8'hxx;
  const var2(x.C): bit<32> = 32'h00000003;
  input var8(y.a): logic<8> = 8'hxx;
  var var16(d): logic<8> = 8'hxx;
  var var17(e): logic<8> = 8'hxx;
  var var19(x.FuncA.return): logic<8> = 8'hxx;
  func var18(x.FuncA) -> var19 {
    var19 = ((var1 + var2) + var0);
  }

  comb {
    var16 = var18();
    var17 = var8;
  }
}
"#;

    check_ir(code, exp);
}

#[test]
fn package_type_width_names_the_package_constant() {
    let code = r#"
    package Pkg {
        const A: u32 = 8;
        struct S {
            x: logic<A>,
        }
        type T = logic<A>;
    }
    module ModuleA {
        const A: u32 = 3;
        var s: Pkg::S;
        var t: Pkg::T;
        let w: u32 = $bits(s) + $bits(t);
    }
    "#;

    let exp = r#"module ModuleA {
  const var0(A): bit<32> = 32'h00000003;
  var var1(s): struct {x: logic<8>} = 8'hxx;
  var var2(t): logic<8> = 8'hxx;
  let var3(w): bit<32> = 32'hxxxxxxxx;

  comb {
    var3 = 32'sh00000010;
  }
}
"#;

    check_ir(code, exp);
}
