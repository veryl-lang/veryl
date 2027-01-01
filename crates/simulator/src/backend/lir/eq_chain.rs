//! Recognizing a chain of equality tests against one selector, the shape that
//! lets the comparisons become an index.

use crate::ir::Value;
use crate::ir::sir;

/// The `sel == const` halves of an equality test, either way round.
fn extract_eq_const(cond: &sir::Expression) -> Option<(&sir::Expression, u64)> {
    let (x, op, y) = match cond {
        sir::Expression::Binary { x, op, y, .. } => (x.as_ref(), *op, y.as_ref()),
        _ => return None,
    };
    if !matches!(
        op,
        veryl_analyzer::ir::Op::Eq | veryl_analyzer::ir::Op::EqWildcard
    ) {
        return None;
    }
    // A signed operand is sign-extended before the comparison, so which values
    // match depends on both operands' widths and not on the payload alone —
    // an index built from the payload would dispatch to the wrong arm.
    if cond.expr_context().signed || x.expr_context().signed || y.expr_context().signed {
        return None;
    }
    fn try_extract<'b>(
        val_side: &'b sir::Expression,
        var_side: &'b sir::Expression,
    ) -> Option<(&'b sir::Expression, u64)> {
        match val_side {
            sir::Expression::Value {
                value,
                width,
                expr_context,
            } => {
                // xz constants would match any value under wildcard
                // semantics and cannot be encoded as a table index.
                if value.is_xz() {
                    return None;
                }
                // The unsized all-ones literal (`'1`) is encoded as a 1-bit
                // payload that each backend replicates across the surrounding
                // context width; its payload is not the value compared.
                if let Value::U64(v) = value
                    && v.width == 0
                    && v.payload != 0
                {
                    return None;
                }
                // Likewise a payload carrying bits above the width it is
                // emitted at: the comparison sees the truncation, we would not.
                let w = (*width).max(expr_context.width);
                let payload = value.to_u64()?;
                if w < 64 && payload >= (1u64 << w) {
                    return None;
                }
                Some((var_side, payload))
            }
            _ => None,
        }
    }
    if let Some(r) = try_extract(y, x) {
        return Some(r);
    }
    // The x and z bits of a wildcard match's right side match anything, so
    // there the selector's value alone does not tell the arm.
    if op == veryl_analyzer::ir::Op::EqWildcard {
        return None;
    }
    try_extract(x, y)
}

/// Whether two reads name the same bits of the same variable, so one hoisted
/// value can drive every comparison in a chain.
fn same_var_read(a: &sir::Expression, b: &sir::Expression) -> bool {
    match (a, b) {
        (
            sir::Expression::Variable {
                var_offset: oa,
                select: sa,
                dynamic_select: dsa,
                ..
            },
            sir::Expression::Variable {
                var_offset: ob,
                select: sb,
                dynamic_select: dsb,
                ..
            },
        ) => oa == ob && sa == sb && dsa.is_none() && dsb.is_none(),
        _ => false,
    }
}

/// The constants an `if / else if` cascade tests one selector against, for as
/// long as it does.  `min_arms` is the shortest chain worth reporting.
pub fn eq_chain_keys(start: &sir::IfStatement, min_arms: usize) -> Option<Vec<u64>> {
    let mut keys = Vec::new();
    let mut selector: Option<&sir::Expression> = None;
    let mut current = start;
    while let Some((var_expr, key)) = extract_eq_const(current.cond.as_ref()?) {
        // Dynamic-indexed reads cannot share a single hoisted dispatch
        // value across arms, so they break the chain.
        if let sir::Expression::Variable {
            dynamic_select: Some(_),
            ..
        } = var_expr
        {
            break;
        }
        if !same_var_read(selector.get_or_insert(var_expr), var_expr) {
            break;
        }
        keys.push(key);
        let [sir::Statement::If(next)] = &current.false_side[..] else {
            break;
        };
        current = next;
    }
    (keys.len() >= min_arms).then_some(keys)
}

#[cfg(test)]
mod eq_chain_tests {
    use super::*;
    use crate::ir::{Value, VarOffset};
    use veryl_analyzer::ir::Op;
    use veryl_analyzer::value::ValueU64;

    fn ctx(width: usize) -> sir::ExpressionContext {
        sir::ExpressionContext {
            width,
            signed: false,
        }
    }
    fn var_expr(off: isize, width: usize) -> sir::Expression {
        sir::Expression::Variable {
            var_offset: VarOffset::Comb(off),
            select: None,
            dynamic_select: None,
            width,
            var_full_width: width,
            expr_context: ctx(width),
        }
    }
    fn const_expr(payload: u64) -> sir::Expression {
        sir::Expression::Value {
            value: Value::U64(ValueU64 {
                payload,
                mask_xz: 0,
                width: 8,
                signed: false,
            }),
            width: 8,
            expr_context: ctx(8),
        }
    }
    fn cmp(off: isize, op: Op, val: u64) -> sir::Expression {
        sir::Expression::Binary {
            x: Box::new(var_expr(off, 8)),
            op,
            y: Box::new(const_expr(val)),
            width: 1,
            expr_context: ctx(1),
        }
    }
    fn if_node(
        cond: sir::Expression,
        t: Vec<sir::Statement>,
        f: Vec<sir::Statement>,
    ) -> sir::IfStatement {
        sir::IfStatement {
            cond: Some(cond),
            true_side: t,
            false_side: f,
        }
    }
    fn eq_prefix(sel: isize, tail: Vec<sir::Statement>) -> sir::IfStatement {
        let mut chain = tail;
        for v in (0..4u64).rev() {
            chain = vec![sir::Statement::If(if_node(
                cmp(sel, Op::Eq, v),
                vec![sir::Statement::Break],
                chain,
            ))];
        }
        match chain.into_iter().next().unwrap() {
            sir::Statement::If(x) => x,
            _ => unreachable!(),
        }
    }

    #[test]
    fn the_chain_ends_where_the_test_changes() {
        for (sel, op) in [(0x20, Op::Eq), (0x10, Op::Less)] {
            let other = sir::Statement::If(if_node(
                cmp(sel, op, 5),
                vec![sir::Statement::Break],
                vec![sir::Statement::Break],
            ));
            let head = eq_prefix(0x10, vec![other]);
            assert_eq!(eq_chain_keys(&head, 2), Some(vec![0, 1, 2, 3]));
            assert_eq!(eq_chain_keys(&head, 5), None);
        }
    }

    #[test]
    fn the_chain_ends_at_plain_statements() {
        let head = eq_prefix(0x10, vec![sir::Statement::Break]);
        assert_eq!(eq_chain_keys(&head, 2), Some(vec![0, 1, 2, 3]));
    }

    fn eq_against(value: sir::Expression) -> sir::Expression {
        sir::Expression::Binary {
            x: Box::new(var_expr(0x10, 8)),
            op: Op::Eq,
            y: Box::new(value),
            width: 1,
            expr_context: ctx(1),
        }
    }

    // `x == '1` compares against the context filled with ones, not against the
    // 1-bit payload the analyzer stores.
    #[test]
    fn unsized_all_ones_literal_is_not_its_payload() {
        let all_ones = sir::Expression::Value {
            value: Value::U64(ValueU64 {
                payload: 1,
                mask_xz: 0,
                width: 0,
                signed: false,
            }),
            width: 0,
            expr_context: ctx(8),
        };
        assert!(extract_eq_const(&eq_against(all_ones)).is_none());
    }

    // A payload wider than the width it is emitted at compares against the
    // truncation, so it cannot key an arm at the untruncated value.
    #[test]
    fn payload_above_the_emitted_width_declines() {
        let over = sir::Expression::Value {
            value: Value::U64(ValueU64 {
                payload: 0x1ff,
                mask_xz: 0,
                width: 8,
                signed: false,
            }),
            width: 8,
            expr_context: ctx(8),
        };
        assert!(extract_eq_const(&eq_against(over)).is_none());
    }

    // A signed operand is sign-extended first, so equal payloads need not
    // compare equal (and unequal ones may).
    #[test]
    fn signed_comparison_declines() {
        let signed_const = sir::Expression::Value {
            value: Value::U64(ValueU64 {
                payload: 0xf,
                mask_xz: 0,
                width: 8,
                signed: true,
            }),
            width: 8,
            expr_context: sir::ExpressionContext {
                width: 8,
                signed: true,
            },
        };
        assert!(extract_eq_const(&eq_against(signed_const)).is_none());
    }
}
