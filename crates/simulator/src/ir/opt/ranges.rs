//! The bytes statements read and write, taken from the expressions
//! themselves (a variable's full width, an array's whole extent), so storage
//! the variable tables do not describe (split fields, temps) is covered too.

use crate::ir::sir;
use crate::ir::variable::{VarOffset, native_bytes};

/// `(is_ff, start, end)`: a byte range in one value buffer.
pub(crate) type Range = (bool, usize, usize);

fn range_of(off: VarOffset, bytes: usize) -> Option<Range> {
    let raw = off.raw();
    (raw >= 0).then(|| (off.is_ff(), raw as usize, raw as usize + bytes.max(1)))
}

pub(crate) fn expr_reads(e: &sir::Expression, planes: usize, out: &mut Vec<Range>) {
    match e {
        sir::Expression::Variable {
            var_offset,
            dynamic_select,
            var_full_width,
            ..
        } => {
            out.extend(range_of(
                *var_offset,
                native_bytes(*var_full_width) * planes,
            ));
            if let Some(d) = dynamic_select {
                expr_reads(&d.index_expr, planes, out);
            }
        }
        sir::Expression::Value { .. } => {}
        sir::Expression::Unary { x, .. } | sir::Expression::Resize { x, .. } => {
            expr_reads(x, planes, out)
        }
        sir::Expression::StringBytes {
            x, dynamic_select, ..
        } => {
            expr_reads(x, planes, out);
            if let Some(d) = dynamic_select {
                expr_reads(&d.index_expr, planes, out);
            }
        }
        sir::Expression::String { op, .. } => {
            for x in op.children() {
                expr_reads(x, planes, out);
            }
        }
        sir::Expression::Binary { x, y, .. } => {
            expr_reads(x, planes, out);
            expr_reads(y, planes, out);
        }
        sir::Expression::Concatenation { elements, .. } => {
            for (x, _, _) in elements {
                expr_reads(x, planes, out);
            }
        }
        sir::Expression::Ternary {
            cond,
            true_expr,
            false_expr,
            ..
        } => {
            expr_reads(cond, planes, out);
            expr_reads(true_expr, planes, out);
            expr_reads(false_expr, planes, out);
        }
        sir::Expression::DynamicVariable {
            base_offset,
            stride,
            element_native_bytes,
            index_expr,
            num_elements,
            dynamic_select,
            ..
        } => {
            expr_reads(index_expr, planes, out);
            if let Some(d) = dynamic_select {
                expr_reads(&d.index_expr, planes, out);
            }
            let span = stride.unsigned_abs() * num_elements.saturating_sub(1)
                + element_native_bytes * planes;
            out.extend(range_of(*base_offset, span));
        }
        sir::Expression::HierVariable(_) => {}
    }
}

/// Every byte range a statement may read (`reads`) or write (`writes`).
/// A dual-slot FF write names both slots, so a read of the current one
/// counts as the writer's own.  `planes` is 2 where values carry a mask.
pub(crate) fn stmt_ranges(
    s: &sir::Statement,
    planes: usize,
    reads: &mut Vec<Range>,
    writes: &mut Vec<Range>,
) {
    match s {
        sir::Statement::Assign(a) => {
            expr_reads(&a.expr, planes, reads);
            if let Some(d) = &a.dynamic_select {
                expr_reads(&d.index_expr, planes, reads);
            }
            let nb = native_bytes(a.dst_width) * planes;
            writes.extend(range_of(a.dst, nb));
            if a.dst.is_ff() && a.dst_ff_current_offset >= 0 {
                writes.push((
                    true,
                    a.dst_ff_current_offset as usize,
                    a.dst_ff_current_offset as usize + nb,
                ));
            }
        }
        sir::Statement::AssignDynamic(a) => {
            expr_reads(&a.expr, planes, reads);
            expr_reads(&a.dst_index_expr, planes, reads);
            if let Some(d) = &a.dynamic_select {
                expr_reads(&d.index_expr, planes, reads);
            }
            let nb = native_bytes(a.dst_width) * planes;
            let span = a.dst_stride.unsigned_abs() * a.dst_num_elements.saturating_sub(1) + nb;
            writes.extend(range_of(a.dst_base, span));
            if a.dst_base.is_ff() && a.dst_ff_current_base_offset >= 0 {
                let b = a.dst_ff_current_base_offset as usize;
                writes.push((true, b, b + span));
            }
        }
        sir::Statement::If(x) => {
            if let Some(c) = &x.cond {
                expr_reads(c, planes, reads);
            }
            for t in x.true_side.iter().chain(x.false_side.iter()) {
                stmt_ranges(t, planes, reads, writes);
            }
        }
        sir::Statement::Case(x) => {
            for arm in &x.arms {
                expr_reads(&arm.cond, planes, reads);
                for t in &arm.body {
                    stmt_ranges(t, planes, reads, writes);
                }
            }
            for t in &x.default {
                stmt_ranges(t, planes, reads, writes);
            }
        }
        sir::Statement::For(x) => {
            for e in x.range.dynamic_bounds() {
                expr_reads(e, planes, reads);
            }
            writes.extend(range_of(x.var_offset, x.var_native_bytes * planes));
            reads.extend(range_of(x.var_offset, x.var_native_bytes * planes));
            for t in &x.body {
                stmt_ranges(t, planes, reads, writes);
            }
        }
        sir::Statement::SequentialBlock(b) | sir::Statement::Gated(_, b) => {
            for t in b {
                stmt_ranges(t, planes, reads, writes);
            }
        }
        sir::Statement::TemplateCall(cb) => cb.hier.summary.ranges(cb, reads, writes),
        sir::Statement::SystemFunctionCall(_)
        | sir::Statement::TbMethodCall { .. }
        | sir::Statement::Break => {}
        sir::Statement::HierAssign(_) => {
            unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
        }
        sir::Statement::HierEvents(h) => {
            for t in &h.expand() {
                stmt_ranges(t, planes, reads, writes);
            }
        }
    }
}
