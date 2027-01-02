//! Single-reader comb def inlining.
//!
//! A comb def read exactly once by later comb logic is folded into its
//! reader's expression, and the def statement disappears; the freed storage
//! becomes ghost bytes the relayout pass drops.  The interpreter and the
//! native backend both see the contracted statements, so they stay comparable.
//!
//! The inlined expression is wrapped in `expr & ((1<<w)-1)`: storage is
//! canonical (every store masks to the declared width), so the reader used
//! to observe a masked value, and the wrapper preserves exactly that.  The
//! code generator elides the mask where the value is already within it.
//!
//! A def is inlined only when ALL of:
//! - the def is a top-level bare `Assign` (no select / dynamic_select /
//!   rhs_select), `0 < dst_width <= 64`, RHS width <= 64, and the RHS does
//!   not read the def's own offset (a settle back-edge reads the PREVIOUS
//!   pass's value);
//! - the offset has exactly one comb read, appearing in a LATER top-level
//!   statement that is a plain Assign / AssignDynamic / If / Case (never
//!   inside For bodies — per-iteration re-evaluation — nor TemplateCalls,
//!   system calls, or TB methods, whose expressions we cannot or must not
//!   rewrite);
//! - the single read is a full-width scalar load (no select, no
//!   dynamic_select);
//! - the offset is invisible externally: not read by any event statement,
//!   not in the DCE protect set, not referenced by external-component
//!   connects or derived-clock candidates;
//! - no statement between the def and the reader rewrites any input of the
//!   def's RHS, or the def's own offset (the value must be position
//!   independent over that span).
//!
//! A def of one static bit-field follows the same rules, except that its
//! single reader loads exactly that field, and no other read of the variable
//! overlaps it, loads it whole or indexes it at runtime.

use crate::ir::analysis::big_array::BigArrayFold;
use crate::ir::event::Event;
use crate::ir::sir;
use crate::ir::variable::VarOffset;
use crate::switches::Off;
use crate::{HashMap, HashSet};
use veryl_analyzer::ir::Op;
use veryl_analyzer::value::Value;

/// Default-on for 2-state storage; `VERYL_SIM_OFF=comb-fusion` opts out.
pub fn enabled(use_4state: bool) -> bool {
    !use_4state
        && !FORCE_DISABLED.load(std::sync::atomic::Ordering::Relaxed)
        && !Off::CombFusion.on()
}

/// Set by [`force_disable`]; latches on and is never cleared, so the answer
/// [`enabled`] gives cannot change once the pipeline has acted on it.
static FORCE_DISABLED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// A fused def's storage is never written, so a dump would show it stale
/// while the run still passes.  Must be called before analysis.
pub fn force_disable() {
    FORCE_DISABLED.store(true, std::sync::atomic::Ordering::Relaxed);
}

/// Every comb read in an expression and the bits it takes.  `Whole` is an
/// unselected load; `Dyn` a runtime index or a dynamic base, which may touch
/// any field.  A `Range` is `plain` when it loads the field unsigned at its
/// own width, the only form the substitution matches.
enum ReadSel {
    Whole,
    Range(usize, usize, bool),
    Dyn,
}

fn collect_reads_expr(e: &sir::Expression, out: &mut Vec<(isize, ReadSel)>) {
    match e {
        sir::Expression::Variable {
            var_offset,
            select,
            dynamic_select,
            width,
            expr_context,
            ..
        } => {
            if let VarOffset::Comb(o) = var_offset {
                out.push((
                    *o,
                    if dynamic_select.is_some() {
                        ReadSel::Dyn
                    } else {
                        match select {
                            Some((msb, lsb)) => ReadSel::Range(
                                *msb,
                                *lsb,
                                !expr_context.signed && *width == msb - lsb + 1,
                            ),
                            None => ReadSel::Whole,
                        }
                    },
                ));
            }
            if let Some(ds) = dynamic_select {
                collect_reads_expr(&ds.index_expr, out);
            }
        }
        sir::Expression::Value { .. } => {}
        sir::Expression::Unary { x, .. } | sir::Expression::Resize { x, .. } => {
            collect_reads_expr(x, out)
        }
        sir::Expression::StringBytes {
            x, dynamic_select, ..
        } => {
            collect_reads_expr(x, out);
            if let Some(d) = dynamic_select {
                collect_reads_expr(&d.index_expr, out);
            }
        }
        sir::Expression::String { op, .. } => {
            for x in op.children() {
                collect_reads_expr(x, out);
            }
        }
        sir::Expression::Binary { x, y, .. } => {
            collect_reads_expr(x, out);
            collect_reads_expr(y, out);
        }
        sir::Expression::Concatenation { elements, .. } => {
            for (x, _, _) in elements {
                collect_reads_expr(x, out);
            }
        }
        sir::Expression::Ternary {
            cond,
            true_expr,
            false_expr,
            ..
        } => {
            collect_reads_expr(cond, out);
            collect_reads_expr(true_expr, out);
            collect_reads_expr(false_expr, out);
        }
        sir::Expression::DynamicVariable {
            base_offset,
            index_expr,
            dynamic_select,
            ..
        } => {
            if let VarOffset::Comb(o) = base_offset {
                out.push((*o, ReadSel::Dyn));
            }
            collect_reads_expr(index_expr, out);
            if let Some(ds) = dynamic_select {
                collect_reads_expr(&ds.index_expr, out);
            }
        }
        sir::Expression::HierVariable(_) => {}
    }
}

/// The reads of a top-level statement.  `None` for a shape this census does
/// not model, which disqualifies the candidate.
fn collect_reads_stmt(s: &sir::Statement) -> Option<Vec<(isize, ReadSel)>> {
    let mut out = Vec::new();
    match s {
        sir::Statement::Assign(a) => {
            collect_reads_expr(&a.expr, &mut out);
            if let Some(ds) = &a.dynamic_select {
                collect_reads_expr(&ds.index_expr, &mut out);
            }
        }
        sir::Statement::If(x) => {
            if let Some(c) = &x.cond {
                collect_reads_expr(c, &mut out);
            }
            for b in x.true_side.iter().chain(x.false_side.iter()) {
                out.extend(collect_reads_stmt(b)?);
            }
        }
        _ => return None,
    }
    Some(out)
}

/// A static bit-field range `(msb, lsb)`.
type Range = (usize, usize);
/// Every static-range read of one comb offset.
type RangeReads = HashMap<isize, Vec<Range>>;
/// Every write of one comb offset: the statement, and the range when the
/// statement itself is the write (`None` = it may touch any field).
type RangeWrites = HashMap<isize, Vec<(usize, Option<Range>)>>;

/// Reads of `off` taking exactly `sel` inside one statement, and reads of
/// `off` that overlap `sel` without being it (which disqualify the def).
fn count_sel_reads(
    e: &sir::Expression,
    off: isize,
    sel: (usize, usize),
    exact: &mut usize,
    bad: &mut usize,
) {
    let mut rs = Vec::new();
    collect_reads_expr(e, &mut rs);
    for (o, s) in rs {
        if o != off {
            continue;
        }
        match s {
            ReadSel::Range(msb, lsb, true) if (msb, lsb) == sel => *exact += 1,
            ReadSel::Range(msb, lsb, _) if msb >= sel.1 && sel.0 >= lsb => *bad += 1,
            ReadSel::Range(..) => {}
            ReadSel::Whole | ReadSel::Dyn => *bad += 1,
        }
    }
}

/// Substitute the first read of `off[sel]`.  Mirrors `replace_read`, matching
/// a static bit-field load of exactly `sel` instead of a full-width one.
fn replace_sel_read(
    e: &mut sir::Expression,
    off: isize,
    sel: (usize, usize),
    repl: &mut Option<sir::Expression>,
) -> bool {
    if repl.is_none() {
        return true;
    }
    let w = sel.0 - sel.1 + 1;
    let is_target = matches!(
        e,
        sir::Expression::Variable {
            var_offset,
            select: Some(r),
            dynamic_select: None,
            width,
            expr_context,
            ..
        } if *var_offset == VarOffset::Comb(off)
            && *r == sel
            && !expr_context.signed
            && *width == w
    );
    if is_target {
        *e = repl.take().unwrap();
        return true;
    }
    match e {
        sir::Expression::Variable { dynamic_select, .. } => {
            if let Some(d) = dynamic_select {
                replace_sel_read(&mut d.index_expr, off, sel, repl);
            }
        }
        sir::Expression::DynamicVariable {
            index_expr,
            dynamic_select,
            ..
        } => {
            replace_sel_read(index_expr, off, sel, repl);
            if let Some(d) = dynamic_select {
                replace_sel_read(&mut d.index_expr, off, sel, repl);
            }
        }
        sir::Expression::Unary { x, .. } | sir::Expression::Resize { x, .. } => {
            replace_sel_read(x, off, sel, repl);
        }
        sir::Expression::StringBytes {
            x, dynamic_select, ..
        } => {
            replace_sel_read(x, off, sel, repl);
            if let Some(d) = dynamic_select {
                replace_sel_read(&mut d.index_expr, off, sel, repl);
            }
        }
        sir::Expression::String { op, .. } => {
            for x in op.children_mut() {
                replace_sel_read(x, off, sel, repl);
            }
        }
        sir::Expression::Binary { x, y, .. } => {
            replace_sel_read(x, off, sel, repl);
            replace_sel_read(y, off, sel, repl);
        }
        sir::Expression::Concatenation { elements, .. } => {
            for (x, _, _) in elements {
                replace_sel_read(x, off, sel, repl);
            }
        }
        sir::Expression::Ternary {
            cond,
            true_expr,
            false_expr,
            ..
        } => {
            replace_sel_read(cond, off, sel, repl);
            replace_sel_read(true_expr, off, sel, repl);
            replace_sel_read(false_expr, off, sel, repl);
        }
        sir::Expression::Value { .. } | sir::Expression::HierVariable(_) => {}
    }
    repl.is_none()
}

fn count_sel_reads_stmt(
    s: &sir::Statement,
    off: isize,
    sel: (usize, usize),
    exact: &mut usize,
    bad: &mut usize,
) {
    match s {
        sir::Statement::Assign(a) => {
            count_sel_reads(&a.expr, off, sel, exact, bad);
            if let Some(d) = &a.dynamic_select {
                count_sel_reads(&d.index_expr, off, sel, exact, bad);
            }
        }
        sir::Statement::If(x) => {
            if let Some(c) = &x.cond {
                count_sel_reads(c, off, sel, exact, bad);
            }
            for b in x.true_side.iter().chain(x.false_side.iter()) {
                count_sel_reads_stmt(b, off, sel, exact, bad);
            }
        }
        _ => *bad += 1,
    }
}

fn replace_sel_read_stmt(
    s: &mut sir::Statement,
    off: isize,
    sel: (usize, usize),
    repl: &mut Option<sir::Expression>,
) -> bool {
    match s {
        sir::Statement::Assign(a) => {
            replace_sel_read(&mut a.expr, off, sel, repl);
            if let Some(d) = &mut a.dynamic_select {
                replace_sel_read(&mut d.index_expr, off, sel, repl);
            }
        }
        sir::Statement::If(x) => {
            if let Some(c) = &mut x.cond {
                replace_sel_read(c, off, sel, repl);
            }
            for b in x.true_side.iter_mut().chain(x.false_side.iter_mut()) {
                replace_sel_read_stmt(b, off, sel, repl);
            }
        }
        _ => {}
    }
    repl.is_none()
}

/// A reader statement whose expressions we may rewrite.  `For` is excluded
/// (the body re-evaluates per iteration), and everything opaque
/// (TemplateCall, system calls, TB methods, sequential blocks) is too.
fn rewritable_reader(s: &sir::Statement) -> bool {
    matches!(
        s,
        sir::Statement::Assign(_)
            | sir::Statement::AssignDynamic(_)
            | sir::Statement::If(_)
            | sir::Statement::Case(_)
    )
}

/// Count full-width scalar reads of `off` in the expression tree, and reads
/// of any other shape (selected / dynamic-selected / index positions all
/// count as `other`, which vetoes inlining).
fn count_reads(e: &sir::Expression, off: isize, full: &mut usize, other: &mut usize) {
    match e {
        sir::Expression::Variable {
            var_offset,
            select,
            dynamic_select,
            width,
            var_full_width,
            expr_context,
        } => {
            if *var_offset == VarOffset::Comb(off) {
                // A replaceable read is a bare unsigned full-width load: a
                // signed-context node sign-extends the canonical storage
                // value at evaluation time, and a width-mismatched load
                // reinterprets it — substituting the (unsigned) producer
                // expression would change the value the parent sees.
                if select.is_none()
                    && dynamic_select.is_none()
                    && !expr_context.signed
                    && width == var_full_width
                {
                    *full += 1;
                } else {
                    *other += 1;
                }
            }
            if let Some(d) = dynamic_select {
                count_reads(&d.index_expr, off, full, other);
            }
        }
        sir::Expression::DynamicVariable {
            base_offset,
            index_expr,
            dynamic_select,
            ..
        } => {
            if *base_offset == VarOffset::Comb(off) {
                *other += 1;
            }
            count_reads(index_expr, off, full, other);
            if let Some(d) = dynamic_select {
                count_reads(&d.index_expr, off, full, other);
            }
        }
        sir::Expression::Unary { x, .. } | sir::Expression::Resize { x, .. } => {
            count_reads(x, off, full, other)
        }
        sir::Expression::StringBytes {
            x, dynamic_select, ..
        } => {
            count_reads(x, off, full, other);
            if let Some(d) = dynamic_select {
                count_reads(&d.index_expr, off, full, other);
            }
        }
        sir::Expression::String { op, .. } => {
            for x in op.children() {
                count_reads(x, off, full, other);
            }
        }
        sir::Expression::Binary { x, y, .. } => {
            count_reads(x, off, full, other);
            count_reads(y, off, full, other);
        }
        sir::Expression::Ternary {
            cond,
            true_expr,
            false_expr,
            ..
        } => {
            count_reads(cond, off, full, other);
            count_reads(true_expr, off, full, other);
            count_reads(false_expr, off, full, other);
        }
        sir::Expression::Concatenation { elements, .. } => {
            for (x, _, _) in elements {
                count_reads(x, off, full, other);
            }
        }
        sir::Expression::Value { .. } | sir::Expression::HierVariable(_) => {}
    }
}

fn count_reads_stmt(s: &sir::Statement, off: isize, full: &mut usize, other: &mut usize) {
    match s {
        sir::Statement::Assign(a) => {
            count_reads(&a.expr, off, full, other);
            if let Some(d) = &a.dynamic_select {
                count_reads(&d.index_expr, off, full, other);
            }
        }
        sir::Statement::AssignDynamic(a) => {
            count_reads(&a.dst_index_expr, off, full, other);
            count_reads(&a.expr, off, full, other);
            if let Some(d) = &a.dynamic_select {
                count_reads(&d.index_expr, off, full, other);
            }
        }
        sir::Statement::If(x) => {
            if let Some(c) = &x.cond {
                count_reads(c, off, full, other);
            }
            for t in x.true_side.iter().chain(x.false_side.iter()) {
                count_reads_stmt(t, off, full, other);
            }
        }
        sir::Statement::Case(x) => {
            for arm in &x.arms {
                count_reads(&arm.cond, off, full, other);
                for t in &arm.body {
                    count_reads_stmt(t, off, full, other);
                }
            }
            for t in &x.default {
                count_reads_stmt(t, off, full, other);
            }
        }
        // Non-rewritable readers never reach here (vetoed earlier).
        _ => {}
    }
}

/// Replace the single full-width read of `off` with `repl`.  Returns true
/// when the substitution happened (exactly one is expected by construction).
fn replace_read(e: &mut sir::Expression, off: isize, repl: &mut Option<sir::Expression>) -> bool {
    if repl.is_none() {
        return true;
    }
    let is_target = matches!(
        e,
        sir::Expression::Variable {
            var_offset,
            select: None,
            dynamic_select: None,
            width,
            var_full_width,
            expr_context,
        } if *var_offset == VarOffset::Comb(off)
            && !expr_context.signed
            && width == var_full_width
    );
    if is_target {
        *e = repl.take().unwrap();
        return true;
    }
    match e {
        sir::Expression::Variable { dynamic_select, .. } => {
            if let Some(d) = dynamic_select {
                replace_read(&mut d.index_expr, off, repl);
            }
        }
        sir::Expression::DynamicVariable {
            index_expr,
            dynamic_select,
            ..
        } => {
            replace_read(index_expr, off, repl);
            if let Some(d) = dynamic_select {
                replace_read(&mut d.index_expr, off, repl);
            }
        }
        sir::Expression::Unary { x, .. } | sir::Expression::Resize { x, .. } => {
            replace_read(x, off, repl);
        }
        sir::Expression::StringBytes {
            x, dynamic_select, ..
        } => {
            replace_read(x, off, repl);
            if let Some(d) = dynamic_select {
                replace_read(&mut d.index_expr, off, repl);
            }
        }
        sir::Expression::String { op, .. } => {
            for x in op.children_mut() {
                replace_read(x, off, repl);
            }
        }
        sir::Expression::Binary { x, y, .. } => {
            replace_read(x, off, repl);
            replace_read(y, off, repl);
        }
        sir::Expression::Ternary {
            cond,
            true_expr,
            false_expr,
            ..
        } => {
            replace_read(cond, off, repl);
            replace_read(true_expr, off, repl);
            replace_read(false_expr, off, repl);
        }
        sir::Expression::Concatenation { elements, .. } => {
            for (x, _, _) in elements {
                replace_read(x, off, repl);
            }
        }
        sir::Expression::Value { .. } | sir::Expression::HierVariable(_) => {}
    }
    repl.is_none()
}

fn replace_read_stmt(
    s: &mut sir::Statement,
    off: isize,
    repl: &mut Option<sir::Expression>,
) -> bool {
    match s {
        sir::Statement::Assign(a) => {
            replace_read(&mut a.expr, off, repl);
            if let Some(d) = &mut a.dynamic_select {
                replace_read(&mut d.index_expr, off, repl);
            }
        }
        sir::Statement::AssignDynamic(a) => {
            replace_read(&mut a.dst_index_expr, off, repl);
            replace_read(&mut a.expr, off, repl);
            if let Some(d) = &mut a.dynamic_select {
                replace_read(&mut d.index_expr, off, repl);
            }
        }
        sir::Statement::If(x) => {
            if let Some(c) = &mut x.cond {
                replace_read(c, off, repl);
            }
            for t in x.true_side.iter_mut().chain(x.false_side.iter_mut()) {
                replace_read_stmt(t, off, repl);
            }
        }
        sir::Statement::Case(x) => {
            for arm in &mut x.arms {
                replace_read(&mut arm.cond, off, repl);
                for t in &mut arm.body {
                    replace_read_stmt(t, off, repl);
                }
            }
            for t in &mut x.default {
                replace_read_stmt(t, off, repl);
            }
        }
        _ => {}
    }
    repl.is_none()
}

/// Wrap the moved RHS so the reader observes exactly the canonical value the
/// store used to produce: `expr & ((1<<w)-1)`.  A 64-bit RHS of a 64-bit def
/// needs no wrapper (the store never masked either), but a narrower one does:
/// a concatenation places the parts above it by the width it has itself.
fn canonical_wrap(expr: sir::Expression, w: usize) -> sir::Expression {
    if w > 64 || (w == 64 && expr.width() >= w) {
        return expr;
    }
    let mask = u64::MAX >> (64 - w);
    sir::Expression::Binary {
        x: Box::new(expr),
        op: Op::BitAnd,
        y: Box::new(sir::Expression::Value {
            value: Value::new(mask, w, false),
            width: w,
            expr_context: sir::ExpressionContext {
                width: w,
                signed: false,
            },
        }),
        width: w,
        expr_context: sir::ExpressionContext {
            width: w,
            signed: false,
        },
    }
}

/// A multi-reader RHS worth recomputing at every use instead of storing and
/// loading: constants, canonical full variable loads, and static selects
/// (one load+shift+mask, at most what the retired load cost).  Everything
/// here is canonical, so no wrap is needed when it is as wide as the def.
fn cheap_rhs(e: &sir::Expression) -> bool {
    match e {
        // A signed leaf is not portable: the store sign-extends it (or the
        // reader's wider context would re-sign what was an unsigned read).
        sir::Expression::Value { value, .. } => !value.signed(),
        sir::Expression::Variable {
            dynamic_select: None,
            select,
            width,
            var_full_width,
            expr_context,
            ..
        } => !expr_context.signed && (select.is_some() || width == var_full_width),
        _ => widened(e).is_some_and(cheap_rhs),
    }
}

/// The narrower value `e` only makes wider, as `canonical_wrap` writes it.
fn widened(e: &sir::Expression) -> Option<&sir::Expression> {
    let sir::Expression::Binary {
        x,
        op: Op::BitAnd,
        y,
        width,
        ..
    } = e
    else {
        return None;
    };
    let sir::Expression::Value { value, .. } = &**y else {
        return None;
    };
    let ones = (1..=64).contains(width) && value.to_u64() == Some(u64::MAX >> (64 - width));
    (ones && x.width() < *width).then_some(x)
}

/// A cheap `e` as a value `w` bits wide.
fn cheap_template(e: &sir::Expression, w: usize) -> sir::Expression {
    match e {
        _ if e.width() == w => e.clone(),
        sir::Expression::Value { value, .. } if e.width() < w => sir::Expression::Value {
            value: value.expand(w, false).into_owned(),
            width: w,
            expr_context: sir::ExpressionContext {
                width: w,
                signed: false,
            },
        },
        _ => canonical_wrap(widened(e).unwrap_or(e).clone(), w),
    }
}

/// Replace EVERY full-width read of `off` with a clone of `template`.
/// Returns the number of replacements.
fn replace_all_reads(e: &mut sir::Expression, off: isize, template: &sir::Expression) -> usize {
    let is_target = matches!(
        e,
        sir::Expression::Variable {
            var_offset,
            select: None,
            dynamic_select: None,
            width,
            var_full_width,
            expr_context,
        } if *var_offset == VarOffset::Comb(off)
            && !expr_context.signed
            && width == var_full_width
    );
    if is_target {
        *e = template.clone();
        return 1;
    }
    let mut nrep = 0;
    match e {
        sir::Expression::Variable { dynamic_select, .. } => {
            if let Some(d) = dynamic_select {
                nrep += replace_all_reads(&mut d.index_expr, off, template);
            }
        }
        sir::Expression::DynamicVariable {
            index_expr,
            dynamic_select,
            ..
        } => {
            nrep += replace_all_reads(index_expr, off, template);
            if let Some(d) = dynamic_select {
                nrep += replace_all_reads(&mut d.index_expr, off, template);
            }
        }
        sir::Expression::Unary { x, .. } | sir::Expression::Resize { x, .. } => {
            nrep += replace_all_reads(x, off, template)
        }
        sir::Expression::StringBytes {
            x, dynamic_select, ..
        } => {
            nrep += replace_all_reads(x, off, template);
            if let Some(d) = dynamic_select {
                nrep += replace_all_reads(&mut d.index_expr, off, template);
            }
        }
        sir::Expression::String { op, .. } => {
            for x in op.children_mut() {
                nrep += replace_all_reads(x, off, template);
            }
        }
        sir::Expression::Binary { x, y, .. } => {
            nrep += replace_all_reads(x, off, template);
            nrep += replace_all_reads(y, off, template);
        }
        sir::Expression::Ternary {
            cond,
            true_expr,
            false_expr,
            ..
        } => {
            nrep += replace_all_reads(cond, off, template);
            nrep += replace_all_reads(true_expr, off, template);
            nrep += replace_all_reads(false_expr, off, template);
        }
        sir::Expression::Concatenation { elements, .. } => {
            for (x, _, _) in elements {
                nrep += replace_all_reads(x, off, template);
            }
        }
        sir::Expression::Value { .. } | sir::Expression::HierVariable(_) => {}
    }
    nrep
}

fn replace_all_reads_stmt(s: &mut sir::Statement, off: isize, template: &sir::Expression) -> usize {
    let mut nrep = 0;
    match s {
        sir::Statement::Assign(a) => {
            nrep += replace_all_reads(&mut a.expr, off, template);
            if let Some(d) = &mut a.dynamic_select {
                nrep += replace_all_reads(&mut d.index_expr, off, template);
            }
        }
        sir::Statement::AssignDynamic(a) => {
            nrep += replace_all_reads(&mut a.dst_index_expr, off, template);
            nrep += replace_all_reads(&mut a.expr, off, template);
            if let Some(d) = &mut a.dynamic_select {
                nrep += replace_all_reads(&mut d.index_expr, off, template);
            }
        }
        sir::Statement::If(x) => {
            if let Some(c) = &mut x.cond {
                nrep += replace_all_reads(c, off, template);
            }
            for t in x.true_side.iter_mut().chain(x.false_side.iter_mut()) {
                nrep += replace_all_reads_stmt(t, off, template);
            }
        }
        sir::Statement::Case(x) => {
            for arm in &mut x.arms {
                nrep += replace_all_reads(&mut arm.cond, off, template);
                for t in &mut arm.body {
                    nrep += replace_all_reads_stmt(t, off, template);
                }
            }
            for t in &mut x.default {
                nrep += replace_all_reads_stmt(t, off, template);
            }
        }
        _ => {}
    }
    nrep
}

/// Coalesce disjoint static field stores that fully define a destination
/// word into one whole-width concat assignment.
///
///   `x[3:0] = a; x[7:4] = b;`  →  `x = {b, a};`
///
/// Unlike the single-reader inlining, the destination's storage keeps its
/// exact value (full coverage means the old word contributes nothing), so
/// external visibility poses no constraint.
fn coalesce_field_stores(mut stmts: Vec<sir::Statement>) -> (Vec<sir::Statement>, usize) {
    let n = stmts.len();
    let fold = BigArrayFold::from_statements(stmts.iter());
    // Group top-level static-select stores by destination offset.
    struct Group {
        idxs: Vec<usize>,
        w: usize,
        bad: bool,
    }
    let mut groups: HashMap<isize, Group> = HashMap::default();
    for (i, s) in stmts.iter().enumerate() {
        if let sir::Statement::Assign(a) = s
            && let VarOffset::Comb(o) = a.dst
        {
            let g = groups.entry(o).or_insert(Group {
                idxs: Vec::new(),
                w: a.dst_width,
                bad: false,
            });
            // A field STRADDLING a word boundary is fine — the assembly
            // below clips it into a per-word part.  The `< 64` bound is what
            // keeps every part narrower than a word, so `canonical_wrap`
            // always masks it, which is what stops a dirty RHS from leaking
            // past the part's own width.
            let word_ok = a.dst_width <= 64
                || a.select
                    .is_some_and(|(hi, lo)| hi.max(lo) - hi.min(lo) < 64);
            if a.select.is_some()
                && a.dynamic_select.is_none()
                && a.rhs_select.is_none()
                && a.dst_width > 0
                && word_ok
                && a.dst_width == g.w
                // Array-wide `read_idxs` / `write_idxs` cannot license moving
                // a folded element's stores.
                && !fold.covers(a.dst)
            {
                g.idxs.push(i);
            } else {
                // A full store / dynamic store / width mismatch on the same
                // offset disqualifies the whole group (mixed-driver word).
                g.bad = true;
            }
        }
    }

    // Reads and writes index lists for the legality window.
    let mut read_idxs: HashMap<isize, Vec<usize>> = HashMap::default();
    let mut write_idxs: HashMap<isize, Vec<usize>> = HashMap::default();
    {
        let mut ins: Vec<VarOffset> = vec![];
        let mut outs: Vec<VarOffset> = vec![];
        for (i, s) in stmts.iter().enumerate() {
            ins.clear();
            outs.clear();
            s.gather_variable_offsets_expanded(&fold, &mut ins, &mut outs);
            for off in ins.drain(..) {
                if let VarOffset::Comb(o) = off {
                    read_idxs.entry(o).or_default().push(i);
                }
            }
            for off in outs.drain(..) {
                if let VarOffset::Comb(o) = off {
                    write_idxs.entry(o).or_default().push(i);
                }
            }
        }
    }
    let any_in_window = |v: Option<&Vec<usize>>, lo: usize, hi: usize| -> bool {
        v.is_some_and(|v| {
            let p = v.partition_point(|&x| x < lo);
            v.get(p).is_some_and(|&x| x <= hi)
        })
    };

    let mut fused = 0usize;
    let mut deleted = vec![false; n];
    // Keyed by the group's last statement index, whose place they take —
    // a wide destination lands several.
    let mut extra: HashMap<usize, Vec<sir::Statement>> = HashMap::default();
    let mut e_ins: Vec<VarOffset> = vec![];
    let mut e_outs: Vec<VarOffset> = vec![];
    let mut group_offs: Vec<isize> = groups.keys().copied().collect();
    group_offs.sort_unstable();
    for o in group_offs {
        let g = &groups[&o];
        if g.bad || g.idxs.len() < 2 {
            continue;
        }
        // Disjoint ranges covering [0, w) exactly.
        let mut ranges: Vec<(usize, usize, usize)> = Vec::with_capacity(g.idxs.len());
        for &i in &g.idxs {
            let sir::Statement::Assign(a) = &stmts[i] else {
                unreachable!()
            };
            let (hi, lo) = a.select.unwrap();
            // The select store sign-extends this RHS shape to dst_width
            // before inserting the field; a concat element is used
            // unextended.
            if hi < lo || a.expr.store_sign_extend_from(a.dst_width).is_some() {
                ranges.clear();
                break;
            }
            ranges.push((lo, hi, i));
        }
        if ranges.is_empty() {
            continue;
        }
        ranges.sort_unstable();
        // Overlapping stores never fuse (last-writer-wins semantics would
        // need ordering the concat by statement position, not bit position).
        if ranges.windows(2).any(|p| p[1].0 <= p[0].1) {
            continue;
        }
        let first = *g.idxs.iter().min().unwrap();
        let last = *g.idxs.iter().max().unwrap();
        // Every RHS is evaluated at `last`, so nothing in [first, last] may
        // read the destination (the stores' own RHS included) or rewrite an
        // input.
        if any_in_window(read_idxs.get(&o), first, last) {
            continue;
        }
        let writers = write_idxs.get(&o).map(|v| {
            let p = v.partition_point(|&x| x < first);
            v[p..].iter().take_while(|&&x| x <= last).count()
        });
        if writers != Some(g.idxs.len()) {
            continue;
        }
        let mut input_rewritten = false;
        'legality: for &i in &g.idxs {
            e_ins.clear();
            e_outs.clear();
            stmts[i].gather_variable_offsets_expanded(&fold, &mut e_ins, &mut e_outs);
            for off in &e_ins {
                if let VarOffset::Comb(io) = off
                    && any_in_window(write_idxs.get(io), first, last)
                {
                    input_rewritten = true;
                    break 'legality;
                }
            }
        }
        if input_rewritten {
            continue;
        }

        // A bit-select store CLIPS its RHS to the field, but the interpreter
        // inserts a concat element as-is — an unmasked dirty RHS would leak
        // into neighbouring fields.
        //
        // Partial coverage fuses too: every uncovered bit range becomes a
        // static select read of the destination itself — the fused statement
        // is then a whole-word RMW (`x = {x[15:10], b, a}`), one load and one
        // store instead of one read-modify-write per field.  The window
        // checks above guarantee nothing else touches the destination across
        // the group, so the self-read observes the pre-group value exactly
        // like each original store's RMW did.
        let old_bits = |hi: usize, lo: usize| -> (Box<sir::Expression>, usize, usize) {
            let ew = hi - lo + 1;
            (
                Box::new(sir::Expression::Variable {
                    var_offset: VarOffset::Comb(o),
                    select: Some((hi, lo)),
                    dynamic_select: None,
                    width: ew,
                    var_full_width: g.w,
                    expr_context: sir::ExpressionContext {
                        width: ew,
                        signed: false,
                    },
                }),
                1,
                ew,
            )
        };
        // Fusing one field would reproduce that same field store, and a word
        // no field touches keeps its value by not being stored at all.
        //
        // With a straddling field in the group the per-word membership is no
        // longer free to choose: a field must fuse in EVERY word it touches
        // or in none (its store is deleted whole), so take all touched words.
        let has_straddler = g.w > 64 && ranges.iter().any(|&(lo, hi, _)| lo / 64 != hi / 64);
        let slices: Vec<(usize, usize)> = if g.w <= 64 {
            vec![(g.w - 1, 0)]
        } else if has_straddler {
            (0..g.w.div_ceil(64))
                .map(|word| (((word + 1) * 64).min(g.w) - 1, word * 64))
                .filter(|&(whi, wlo)| ranges.iter().any(|&(lo, hi, _)| lo <= whi && hi >= wlo))
                .collect()
        } else {
            (0..g.w.div_ceil(64))
                .map(|word| (((word + 1) * 64).min(g.w) - 1, word * 64))
                .filter(|&(whi, wlo)| {
                    ranges
                        .iter()
                        .filter(|&&(lo, _, _)| lo >= wlo && lo <= whi)
                        .count()
                        > 1
                })
                .collect()
        };
        if slices.is_empty() {
            continue;
        }
        let sir::Statement::Assign(last_a) = &stmts[last] else {
            unreachable!()
        };
        let (dst, ff_cur, comb_direct, token) = (
            last_a.dst,
            last_a.dst_ff_current_offset,
            last_a.comb_direct,
            last_a.token,
        );
        let mut stores: Vec<sir::Statement> = Vec::with_capacity(slices.len());
        for &(shi, slo) in &slices {
            let sw = shi - slo + 1;
            let mut elements: Vec<(Box<sir::Expression>, usize, usize)> = Vec::new();
            let mut cursor = shi + 1; // exclusive upper edge of the uncovered scan
            for &(lo, hi, i) in ranges
                .iter()
                .rev()
                .filter(|&&(lo, hi, _)| lo <= shi && hi >= slo)
            {
                // A straddler contributes one part per word it touches.
                let phi = hi.min(shi);
                let plo = lo.max(slo);
                if phi + 1 < cursor {
                    elements.push(old_bits(cursor - 1, phi + 1));
                }
                let sir::Statement::Assign(a) = &mut stmts[i] else {
                    unreachable!()
                };
                // A straddler's RHS is consumed by two slices — clone it and
                // leave the (deleted) statement's expression in place.
                let straddles = lo / 64 != hi / 64;
                let expr = if straddles {
                    a.expr.clone()
                } else {
                    std::mem::replace(
                        &mut a.expr,
                        sir::Expression::Value {
                            value: Value::new(0, 1, false),
                            width: 1,
                            expr_context: sir::ExpressionContext {
                                width: 1,
                                signed: false,
                            },
                        },
                    )
                };
                let ew = hi - lo + 1;
                let pw = phi - plo + 1;
                let elem = if plo == lo && phi == hi {
                    canonical_wrap(expr, ew)
                } else {
                    // Part of a straddling field: `(expr >> (plo-lo)) & mask(pw)`.
                    // `(plo-lo) + pw <= ew`, so bits of a dirty RHS at or above
                    // `ew` never pass the mask — the part stays canonical.
                    let shifted = if plo > lo {
                        sir::Expression::Binary {
                            x: Box::new(expr),
                            op: Op::LogicShiftR,
                            y: Box::new(sir::Expression::Value {
                                value: Value::new((plo - lo) as u64, 32, false),
                                width: 32,
                                expr_context: sir::ExpressionContext {
                                    width: 32,
                                    signed: false,
                                },
                            }),
                            width: ew,
                            expr_context: sir::ExpressionContext {
                                width: ew,
                                signed: false,
                            },
                        }
                    } else {
                        expr
                    };
                    canonical_wrap(shifted, pw)
                };
                elements.push((Box::new(elem), 1, pw));
                cursor = plo;
            }
            if cursor > slo {
                elements.push(old_bits(cursor - 1, slo));
            }
            stores.push(sir::Statement::Assign(sir::AssignStatement {
                dst,
                dst_width: g.w,
                select: (g.w > 64).then_some((shi, slo)),
                dynamic_select: None,
                rhs_select: None,
                expr: sir::Expression::Concatenation {
                    elements,
                    width: sw,
                    expr_context: sir::ExpressionContext {
                        width: sw,
                        signed: false,
                    },
                },
                dst_ff_current_offset: ff_cur,
                comb_direct,
                token,
            }));
        }
        extra.insert(last, stores);
        for &(lo, _, i) in &ranges {
            if slices.iter().any(|&(shi, slo)| lo >= slo && lo <= shi) {
                deleted[i] = true;
            }
        }
        fused += 1;
    }

    if fused == 0 {
        return (stmts, 0);
    }
    let mut out = Vec::with_capacity(n);
    for (i, s) in stmts.into_iter().enumerate() {
        if !deleted[i] {
            out.push(s);
        }
        if let Some(v) = extra.remove(&i) {
            out.extend(v);
        }
    }
    (out, fused)
}

/// Inline single-reader comb defs into their readers.  `externals` must hold
/// every comb offset visible outside the comb statement list (event reads,
/// DCE protect, external connects, derived-clock candidates).
///
/// Returns the contracted statements plus the offsets whose defs were
/// consumed: their storage is not written again, or a field of it is not, so
/// anything comparing raw buffer contents (the dual-run checker) must skip
/// them.  Last come the
/// offsets whose value readers hold though a def of them stays.
pub fn inline_single_readers(
    mut stmts: Vec<sir::Statement>,
    events: &HashMap<Event, Vec<sir::Statement>>,
    externals_extra: &HashSet<VarOffset>,
) -> (Vec<sir::Statement>, Vec<isize>, Vec<isize>) {
    // Folds this pass's own view of the very large arrays; the event walk
    // below sees the same offsets the comb statements do.
    let fold = BigArrayFold::from_statements(stmts.iter().chain(events.values().flatten()));

    // -- externals: offsets we must never make disappear.
    let mut externals: HashSet<isize> = HashSet::default();
    for off in externals_extra {
        if let VarOffset::Comb(o) = fold.canon(*off) {
            externals.insert(o);
        }
    }
    {
        let mut ins: Vec<VarOffset> = vec![];
        let mut outs: Vec<VarOffset> = vec![];
        for stmts in events.values() {
            for s in stmts {
                ins.clear();
                outs.clear();
                // EXPANDED: the compact form names base + last element only,
                // so an event reading `arr[idx]` would leave a MIDDLE
                // element's def retirable — the event then reads frozen
                // storage.  (Same hole class as the comb-side census.)
                s.gather_variable_offsets_expanded(&fold, &mut ins, &mut outs);
                for off in ins.drain(..) {
                    if let VarOffset::Comb(o) = off {
                        externals.insert(o);
                    }
                }
                // Event WRITES to comb space (misclassified-FF: ICG enables
                // and other event-written comb) matter too: a comb def of
                // such an offset re-establishes the settled value ON TOP of
                // the event's write, so retiring it lets the event's value
                // survive a settle it must not survive.
                for off in outs.drain(..) {
                    if let VarOffset::Comb(o) = off {
                        externals.insert(o);
                    }
                }
            }
        }
    }

    let mut fused_offsets: Vec<isize> = Vec::new();
    let mut copied: Vec<isize> = Vec::new();
    let (out, _) = coalesce_field_stores(stmts);
    stmts = out;

    // -- pass 1: reads / writes / opacity over the top-level statements.
    struct ReadInfo {
        count: usize,
        last_reader: usize,
        /// Reader statement indices, deduplicated, ascending.
        readers: Vec<usize>,
    }
    let mut reads: HashMap<isize, ReadInfo> = HashMap::default();
    let mut writes: HashMap<isize, Vec<usize>> = HashMap::default();
    let mut opaque_read: HashSet<isize> = HashSet::default();
    {
        let mut ins: Vec<VarOffset> = vec![];
        let mut outs: Vec<VarOffset> = vec![];
        for (i, s) in stmts.iter().enumerate() {
            ins.clear();
            outs.clear();
            s.gather_variable_offsets_expanded(&fold, &mut ins, &mut outs);
            let opaque = !rewritable_reader(s);
            for off in ins.drain(..) {
                if let VarOffset::Comb(o) = off {
                    let e = reads.entry(o).or_insert(ReadInfo {
                        count: 0,
                        last_reader: 0,
                        readers: Vec::new(),
                    });
                    e.count += 1;
                    e.last_reader = i;
                    if e.readers.last() != Some(&i) {
                        e.readers.push(i);
                    }
                    if opaque {
                        opaque_read.insert(o);
                    }
                }
            }
            for off in outs.drain(..) {
                if let VarOffset::Comb(o) = off {
                    writes.entry(o).or_default().push(i);
                }
            }
        }
    }

    let n = stmts.len();
    let mut deleted = vec![false; n];
    let mut e_ins: Vec<VarOffset> = vec![];
    let mut e_outs: Vec<VarOffset> = vec![];

    // -- pass 2a: cheap multi-reader duplication — every reader recomputes
    //    the RHS (see `cheap_rhs`) and the def retires when externally
    //    invisible.  All readers must qualify (no partial application),
    //    each windowed like the single-reader path, READER ITSELF INCLUDED.
    {
        let window_has_write =
            |writes: &HashMap<isize, Vec<usize>>, o: isize, lo: usize, hi: usize| -> bool {
                writes.get(&o).is_some_and(|v| {
                    let p = v.partition_point(|&x| x <= lo);
                    v.get(p).is_some_and(|&x| x < hi)
                })
            };
        for i in 0..n {
            let Some((o, w)) = (match &stmts[i] {
                sir::Statement::Assign(a)
                    if a.select.is_none()
                        && a.dynamic_select.is_none()
                        && a.rhs_select.is_none()
                        && a.dst_width > 0
                        && a.dst_width <= 64
                        && a.expr.width() > 0
                        && a.expr.width() <= 64
                        && cheap_rhs(&a.expr)
                        // Array-wide map entries make neither the reader set
                        // nor the redefinition window precise enough to retire
                        // a folded element's def.
                        && !fold.covers(a.dst) =>
                {
                    match a.dst {
                        VarOffset::Comb(o) if reads.get(&o).is_some_and(|ri| ri.count >= 2) => {
                            Some((o, a.dst_width))
                        }
                        _ => None,
                    }
                }
                _ => None,
            }) else {
                continue;
            };
            let readers = reads[&o].readers.clone();
            if readers.first().is_none_or(|&f| f <= i) {
                continue; // backward reader (settle back-edge) or none
            }
            e_ins.clear();
            e_outs.clear();
            stmts[i].gather_variable_offsets_expanded(&fold, &mut e_ins, &mut e_outs);
            if e_ins.contains(&VarOffset::Comb(o)) {
                continue; // self-read
            }
            let all_ok = readers.iter().all(|&r| {
                !deleted[r]
                    && rewritable_reader(&stmts[r])
                    && !window_has_write(&writes, o, i, r + 1)
                    && e_ins.iter().all(|off| match off {
                        VarOffset::Comb(io) => !window_has_write(&writes, *io, i, r + 1),
                        VarOffset::Ff(_) => true,
                    })
            });
            if !all_ok {
                continue;
            }
            // The full-load count must equal the gather-based read count:
            // a mismatch means some reader reaches this offset through a
            // dynamic index `count_reads` cannot see, and would silently
            // keep reading the retired storage.
            let (mut tf, mut to) = (0usize, 0usize);
            for &r in &readers {
                count_reads_stmt(&stmts[r], o, &mut tf, &mut to);
            }
            if to != 0 || tf == 0 || tf != reads[&o].count {
                continue;
            }
            let sir::Statement::Assign(a) = &stmts[i] else {
                unreachable!()
            };
            let template = cheap_template(&a.expr, w);
            let mut total = 0usize;
            for &r in &readers {
                total += replace_all_reads_stmt(&mut stmts[r], o, &template);
            }
            debug_assert_eq!(
                total, tf,
                "cheap duplication replaced a different read count"
            );
            if !externals.contains(&o) && !opaque_read.contains(&o) {
                deleted[i] = true;
                fused_offsets.push(o);
            } else {
                copied.push(o);
            }
            // The template's reads now occur at every reader's position.
            let last = readers.last().copied().unwrap_or(0);
            for off in &e_ins {
                if let VarOffset::Comb(io) = off
                    && let Some(ri) = reads.get_mut(io)
                {
                    ri.count += total;
                    if ri.last_reader < last {
                        ri.last_reader = last;
                    }
                    let tail = ri.readers.last().copied();
                    ri.readers.extend(
                        readers
                            .iter()
                            .copied()
                            .filter(|&r| tail.is_none_or(|l| r > l)),
                    );
                }
            }
        }
    }

    // -- pass 2b: greedy front-to-back single-reader inlining.  Chains
    //    compose naturally: an earlier def folded into its reader travels
    //    with it when the reader is itself inlined later (its RHS is
    //    re-gathered fresh).
    for i in 0..n {
        // Candidate shape.
        let Some((o, w, r_idx)) = (match &stmts[i] {
            sir::Statement::Assign(a)
                if a.select.is_none()
                    && a.dynamic_select.is_none()
                    && a.rhs_select.is_none()
                    && a.dst_width > 0
                    && a.dst_width <= 64
                    && a.expr.width() > 0
                    && a.expr.width() <= 64
                    // Inlining retires an unsigned variable load, so a signed
                    // leaf put in its place would be sign-extended by a wider
                    // reader.
                    && !a.expr.is_signed_store_leaf()
                    // See the duplication pass: a folded element cannot be
                    // told apart from its neighbours in `reads` / `writes`.
                    && !fold.covers(a.dst) =>
            {
                match a.dst {
                    VarOffset::Comb(o) => {
                        if externals.contains(&o) || opaque_read.contains(&o) {
                            None
                        } else {
                            match reads.get(&o) {
                                Some(ri) if ri.count == 1 && ri.last_reader > i => {
                                    Some((o, a.dst_width, ri.last_reader))
                                }
                                _ => None,
                            }
                        }
                    }
                    VarOffset::Ff(_) => None,
                }
            }
            _ => None,
        }) else {
            continue;
        };
        if deleted[r_idx] || !rewritable_reader(&stmts[r_idx]) {
            continue;
        }
        // The single read must be a full-width scalar load.
        let (mut full, mut other) = (0usize, 0usize);
        count_reads_stmt(&stmts[r_idx], o, &mut full, &mut other);
        if full != 1 || other != 0 {
            continue;
        }
        // Position independence: nothing between def and reader — nor the
        // READER ITSELF — may rewrite an RHS input or the def's own offset,
        // and the RHS must not read its own previous-pass value.  The
        // reader-itself case is load-bearing: `x = 0; case (s) { arm: x =
        // x | a; }` reads x once, but deleting the init would leave x
        // holding its previous-cycle value on the arms that do not write it
        // (and a reader writing an RHS input makes the evaluation order
        // within the statement significant).  (Deleted defs keep their
        // entries in `writes`; that only vetoes conservatively.)
        e_ins.clear();
        e_outs.clear();
        stmts[i].gather_variable_offsets_expanded(&fold, &mut e_ins, &mut e_outs);
        let window_has_write = |o: isize, lo: usize, hi: usize| -> bool {
            writes.get(&o).is_some_and(|v| {
                let p = v.partition_point(|&x| x <= lo);
                v.get(p).is_some_and(|&x| x < hi)
            })
        };
        let mut self_read = false;
        let mut redef = false;
        for off in &e_ins {
            if let VarOffset::Comb(io) = off {
                if *io == o {
                    self_read = true;
                    break;
                }
                if window_has_write(*io, i, r_idx + 1) {
                    redef = true;
                    break;
                }
            }
        }
        if self_read || redef || window_has_write(o, i, r_idx + 1) {
            continue;
        }

        // Commit: move the RHS into the reader, canonically masked.
        let sir::Statement::Assign(a) = &mut stmts[i] else {
            unreachable!()
        };
        let expr = std::mem::replace(
            &mut a.expr,
            sir::Expression::Value {
                value: Value::new(0, 1, false),
                width: 1,
                expr_context: sir::ExpressionContext {
                    width: 1,
                    signed: false,
                },
            },
        );
        let mut repl = Some(canonical_wrap(expr, w));
        let (l, r) = stmts.split_at_mut(r_idx);
        let _ = l; // reader is strictly later
        let done = replace_read_stmt(&mut r[0], o, &mut repl);
        debug_assert!(done, "single-reader read not found at substitution time");
        deleted[i] = true;
        fused_offsets.push(o);
        // The moved expression's reads now occur at the reader's position;
        // keep `last_reader` fresh for later single-reader decisions.
        for off in &e_ins {
            if let VarOffset::Comb(io) = off
                && let Some(ri) = reads.get_mut(io)
                && ri.last_reader < r_idx
            {
                ri.last_reader = r_idx;
            }
        }
    }

    // -- pass 2c: the same single-reader inlining for a def that writes one
    //    static bit-field (`y[i] = e`).  The scalar path requires
    //    `select.is_none()`, so a net assigned field by field stays
    //    materialised as a read-modify-write into its packed word.
    {
        // A read that is not a static range (a whole load, a runtime index, a
        // shape this census does not model) poisons the offset: it may consume
        // any field.  So does a read the expanded gather sees and the census
        // does not, such as an array element reached through a runtime index.
        let mut sel_reads: HashMap<(isize, Range), Vec<usize>> = HashMap::default();
        let mut sel_ranges: RangeReads = HashMap::default();
        let mut sel_poison: HashSet<isize> = HashSet::default();
        let mut sel_writes: RangeWrites = HashMap::default();
        let mut seen: HashMap<isize, isize> = HashMap::default();
        for (i, st) in stmts.iter().enumerate() {
            e_ins.clear();
            e_outs.clear();
            st.gather_variable_offsets_expanded(&fold, &mut e_ins, &mut e_outs);
            seen.clear();
            for off in e_ins.drain(..) {
                if let VarOffset::Comb(o) = off {
                    *seen.entry(o).or_default() += 1;
                }
            }
            match collect_reads_stmt(st) {
                Some(rs) => {
                    for (o, sel) in rs {
                        *seen.entry(o).or_default() -= 1;
                        match sel {
                            ReadSel::Range(msb, lsb, _) => {
                                sel_reads.entry((o, (msb, lsb))).or_default().push(i);
                                sel_ranges.entry(o).or_default().push((msb, lsb));
                            }
                            _ => {
                                sel_poison.insert(o);
                            }
                        }
                    }
                    sel_poison.extend(seen.iter().filter(|&(_, &d)| d != 0).map(|(&o, _)| o));
                }
                None => sel_poison.extend(seen.keys().copied()),
            }
        }
        // A writer carries a range only where the statement is the write
        // itself; any other writer blocks every field, as the scalar path's
        // offset-level window does.
        for (o, idxs) in &writes {
            let v = sel_writes.entry(*o).or_default();
            for &j in idxs {
                let r = match &stmts[j] {
                    sir::Statement::Assign(a)
                        if a.dst == VarOffset::Comb(*o) && a.dynamic_select.is_none() =>
                    {
                        a.select
                    }
                    _ => None,
                };
                v.push((j, r));
            }
        }
        let overlaps = |a: (usize, usize), b: (usize, usize)| a.1 <= b.0 && b.1 <= a.0;
        for i in 0..n {
            if deleted[i] {
                continue;
            }
            let sir::Statement::Assign(a) = &stmts[i] else {
                continue;
            };
            let (Some(r), None, None) = (a.select, a.dynamic_select.as_ref(), a.rhs_select) else {
                continue;
            };
            let VarOffset::Comb(o) = a.dst else { continue };
            let w = r.0 - r.1 + 1;
            if w == 0
                || w > 64
                || a.expr.width() == 0
                || a.expr.width() > 64
                || a.expr.is_signed_store_leaf()
                || fold.covers(a.dst)
                || externals.contains(&o)
                || opaque_read.contains(&o)
                || sel_poison.contains(&o)
            {
                continue;
            }
            let Some(cs) = sel_reads.get(&(o, r)) else {
                continue;
            };
            if cs.len() != 1 {
                continue;
            }
            let r_idx = cs[0];
            if r_idx <= i || deleted[r_idx] || !rewritable_reader(&stmts[r_idx]) {
                continue;
            }
            if sel_ranges
                .get(&o)
                .is_some_and(|v| v.iter().any(|&q| q != r && overlaps(r, q)))
            {
                continue;
            }
            let (mut exact, mut bad) = (0usize, 0usize);
            count_sel_reads_stmt(&stmts[r_idx], o, r, &mut exact, &mut bad);
            if exact != 1 || bad != 0 {
                continue;
            }
            // Position independence, as the scalar path: nothing between the
            // def and its reader, the reader included, may rewrite an RHS
            // input or this field, and the RHS must not read the field.
            e_ins.clear();
            e_outs.clear();
            stmts[i].gather_variable_offsets_expanded(&fold, &mut e_ins, &mut e_outs);
            let sel_window_write = |o: isize, sel: Option<(usize, usize)>, lo: usize, hi: usize| {
                sel_writes.get(&o).is_some_and(|v| {
                    v.iter().any(|&(j, q)| {
                        j > lo
                            && j < hi
                            && match (sel, q) {
                                (Some(x), Some(y)) => overlaps(x, y),
                                _ => true,
                            }
                    })
                })
            };
            let mut blocked = e_ins.iter().any(|off| match off {
                VarOffset::Comb(io) => *io == o || sel_window_write(*io, None, i, r_idx + 1),
                VarOffset::Ff(_) => false,
            });
            blocked |= sel_window_write(o, Some(r), i, r_idx + 1);
            if blocked {
                continue;
            }
            let sir::Statement::Assign(a) = &mut stmts[i] else {
                unreachable!()
            };
            let expr = std::mem::replace(
                &mut a.expr,
                sir::Expression::Value {
                    value: Value::new(0, 1, false),
                    width: 1,
                    expr_context: sir::ExpressionContext {
                        width: 1,
                        signed: false,
                    },
                },
            );
            let mut repl = Some(canonical_wrap(expr, w));
            if !replace_sel_read_stmt(&mut stmts[r_idx], o, r, &mut repl) {
                debug_assert!(
                    false,
                    "single-reader field read not found at substitution time"
                );
                let sir::Statement::Assign(a) = &mut stmts[i] else {
                    unreachable!()
                };
                a.expr = repl.take().unwrap();
                continue;
            }
            deleted[i] = true;
            fused_offsets.push(o);
        }
    }

    let out = if deleted.iter().any(|&d| d) {
        let mut out = Vec::with_capacity(n);
        for (i, s) in stmts.into_iter().enumerate() {
            if !deleted[i] {
                out.push(s);
            }
        }
        out
    } else {
        stmts
    };
    (out, fused_offsets, copied)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ctx(width: usize) -> sir::ExpressionContext {
        sir::ExpressionContext {
            width,
            signed: false,
        }
    }

    fn var(off: isize, w: usize) -> sir::Expression {
        sir::Expression::Variable {
            var_offset: VarOffset::Comb(off),
            select: None,
            dynamic_select: None,
            width: w,
            var_full_width: w,
            expr_context: ctx(w),
        }
    }

    fn assign(dst: isize, w: usize, expr: sir::Expression) -> sir::Statement {
        sir::Statement::Assign(sir::AssignStatement {
            dst: VarOffset::Comb(dst),
            dst_width: w,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr,
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: Default::default(),
        })
    }

    fn binary(op: Op, x: sir::Expression, y: sir::Expression, w: usize) -> sir::Expression {
        sir::Expression::Binary {
            x: Box::new(x),
            op,
            y: Box::new(y),
            width: w,
            expr_context: ctx(w),
        }
    }

    fn run(stmts: Vec<sir::Statement>) -> Vec<sir::Statement> {
        inline_single_readers(stmts, &HashMap::default(), &HashSet::default()).0
    }

    fn reads_of(s: &sir::Statement, off: isize) -> (usize, usize) {
        let (mut f, mut o) = (0, 0);
        count_reads_stmt(s, off, &mut f, &mut o);
        (f, o)
    }

    #[test]
    fn inlines_a_single_reader_def() {
        // 0x0 = 0x100 & 0x108;  0x8 = 0x0 | 0x110  =>  one statement.
        let stmts = vec![
            assign(0x0, 8, binary(Op::BitAnd, var(0x100, 8), var(0x108, 8), 8)),
            assign(0x8, 8, binary(Op::BitOr, var(0x0, 8), var(0x110, 8), 8)),
        ];
        let out = run(stmts);
        assert_eq!(out.len(), 1);
        // The survivor no longer reads 0x0 but reads both original inputs.
        assert_eq!(reads_of(&out[0], 0x0), (0, 0));
        assert_eq!(reads_of(&out[0], 0x100), (1, 0));
        assert_eq!(reads_of(&out[0], 0x108), (1, 0));
    }

    #[test]
    fn keeps_a_def_with_a_signed_reader() {
        // The reader loads 0x0 in a signed context (sign-extends the
        // canonical storage); substituting the unsigned producer expression
        // would drop the extension.
        let signed_read = sir::Expression::Variable {
            var_offset: VarOffset::Comb(0x0),
            select: None,
            dynamic_select: None,
            width: 8,
            var_full_width: 8,
            expr_context: sir::ExpressionContext {
                width: 8,
                signed: true,
            },
        };
        let stmts = vec![
            assign(0x0, 8, binary(Op::Sub, var(0x100, 8), var(0x108, 8), 8)),
            assign(0x8, 8, signed_read),
        ];
        assert_eq!(run(stmts).len(), 2);
    }

    #[test]
    fn keeps_a_def_with_a_width_mismatched_reader() {
        // A narrower bare load reinterprets the storage; it is not a
        // substitutable full-width read.
        let narrow_read = sir::Expression::Variable {
            var_offset: VarOffset::Comb(0x0),
            select: None,
            dynamic_select: None,
            width: 4,
            var_full_width: 8,
            expr_context: ctx(4),
        };
        let stmts = vec![assign(0x0, 8, var(0x100, 8)), assign(0x8, 8, narrow_read)];
        assert_eq!(run(stmts).len(), 2);
    }

    #[test]
    fn keeps_a_def_read_through_a_dynamic_index() {
        // 0x8 is the MIDDLE element of a 3-element array read via a runtime
        // index — invisible to the compact base+last gather; the expanded
        // gather must count that reader so the def survives (a retired def
        // would leave the dynamic read on stale storage).
        let dyn_read = sir::Expression::DynamicVariable {
            base_offset: VarOffset::Comb(0x0),
            stride: 8,
            element_native_bytes: 8,
            index_expr: Box::new(var(0x110, 8)),
            num_elements: 3,
            select: None,
            dynamic_select: None,
            width: 8,
            expr_context: ctx(8),
        };
        let stmts = vec![
            assign(0x8, 8, var(0x100, 8)), // def of the middle element
            assign(0x200, 8, var(0x8, 8)), // the visible direct reader
            assign(0x208, 8, dyn_read),    // the hidden dynamic reader
        ];
        assert_eq!(
            run(stmts).len(),
            3,
            "the def must not fuse into the direct reader"
        );
    }

    #[test]
    fn keeps_a_def_an_event_writes() {
        // An event also writes 0x0: the comb def re-establishes the settled
        // value on top of the event's write, so it must not retire.
        let stmts = vec![assign(0x0, 8, var(0x100, 8)), assign(0x8, 8, var(0x0, 8))];
        let mut events: HashMap<Event, Vec<sir::Statement>> = HashMap::default();
        events.insert(Event::Initial, vec![assign(0x0, 8, var(0x200, 8))]);
        let out = inline_single_readers(stmts, &events, &HashSet::default()).0;
        assert_eq!(out.len(), 2);
    }

    #[test]
    fn cheap_two_reader_copy_now_duplicates() {
        // Under the cheap-duplication policy a two-reader COPY retires (both
        // readers read the source directly); an expensive two-reader def is
        // covered by `expensive_multi_reader_def_is_kept`.
        let stmts = vec![
            assign(0x0, 8, var(0x100, 8)),
            assign(0x8, 8, var(0x0, 8)),
            assign(0x10, 8, var(0x0, 8)),
        ];
        let out = run(stmts);
        assert_eq!(out.len(), 2);
        for s in &out {
            assert_eq!(reads_of(s, 0x0), (0, 0));
        }
    }

    #[test]
    fn a_narrower_rhs_keeps_the_width_of_the_def() {
        // A concatenation reads the def, so its replacement has to be as wide.
        for w in [8, 64] {
            for readers in [1, 2] {
                let mut stmts = vec![assign(0x0, w, var(0x100, 3))];
                for i in 0..readers {
                    let concat = sir::Expression::Concatenation {
                        elements: vec![
                            (Box::new(var(0x108 + 8 * i, 8)), 1, 8),
                            (Box::new(var(0x0, w)), 1, w),
                        ],
                        width: 8 + w,
                        expr_context: ctx(8 + w),
                    };
                    stmts.push(assign(0x10 * (i + 1), 8 + w, concat));
                }
                let out = run(stmts);
                assert_eq!(out.len(), readers as usize, "the def is duplicated");
                for s in &out {
                    let sir::Statement::Assign(a) = s else {
                        unreachable!()
                    };
                    let sir::Expression::Concatenation { elements, .. } = &a.expr else {
                        unreachable!()
                    };
                    assert_eq!(elements[1].0.width(), w);
                }
            }
        }
    }

    #[test]
    fn a_chain_of_widening_copies_collapses() {
        let five = sir::Expression::Value {
            value: Value::new(5, 3, false),
            width: 3,
            expr_context: ctx(3),
        };
        for source in [var(0x100, 3), five] {
            let out = run(vec![
                assign(0x0, 8, source),
                assign(0x8, 16, var(0x0, 8)),
                assign(0x10, 8, var(0x0, 8)),
                assign(0x18, 32, var(0x8, 16)),
                assign(0x20, 32, var(0x8, 16)),
            ]);
            assert_eq!(out.len(), 3, "both copies are duplicated");
        }
    }

    #[test]
    fn keeps_an_event_read_def() {
        let stmts = vec![assign(0x0, 8, var(0x100, 8)), assign(0x8, 8, var(0x0, 8))];
        let mut events: HashMap<Event, Vec<sir::Statement>> = HashMap::default();
        events.insert(Event::Initial, vec![assign(0x200, 8, var(0x0, 8))]);
        let out = inline_single_readers(stmts, &events, &HashSet::default()).0;
        assert_eq!(out.len(), 2);
    }

    #[test]
    fn keeps_a_protected_def() {
        let stmts = vec![assign(0x0, 8, var(0x100, 8)), assign(0x8, 8, var(0x0, 8))];
        let mut protect: HashSet<VarOffset> = HashSet::default();
        protect.insert(VarOffset::Comb(0x0));
        let out = inline_single_readers(stmts, &HashMap::default(), &protect).0;
        assert_eq!(out.len(), 2);
    }

    #[test]
    fn vetoes_when_an_input_is_rewritten_between() {
        // 0x0 reads 0x100; 0x100 is rewritten before the reader runs.
        let stmts = vec![
            assign(0x0, 8, var(0x100, 8)),
            assign(0x100, 8, var(0x108, 8)),
            assign(0x8, 8, var(0x0, 8)),
        ];
        assert_eq!(run(stmts).len(), 3);
    }

    #[test]
    fn vetoes_a_self_reading_def() {
        // 0x0 = 0x0 + 1 reads its own previous-pass value.
        let stmts = vec![
            assign(0x0, 8, binary(Op::Add, var(0x0, 8), var(0x100, 8), 8)),
            assign(0x8, 8, var(0x0, 8)),
        ];
        assert_eq!(run(stmts).len(), 2);
    }

    #[test]
    fn vetoes_a_selected_read() {
        let sel_read = sir::Expression::Variable {
            var_offset: VarOffset::Comb(0x0),
            select: Some((3, 0)),
            dynamic_select: None,
            width: 4,
            var_full_width: 8,
            expr_context: ctx(4),
        };
        let stmts = vec![assign(0x0, 8, var(0x100, 8)), assign(0x8, 4, sel_read)];
        assert_eq!(run(stmts).len(), 2);
    }

    #[test]
    fn vetoes_a_for_reader() {
        let stmts = vec![
            assign(0x0, 8, var(0x100, 8)),
            sir::Statement::For(Box::new(sir::ForStatement {
                var_offset: VarOffset::Comb(0x50),
                var_width: 32,
                var_native_bytes: 4,
                var_signed: false,
                token: veryl_parser::token_range::TokenRange::default(),
                range: sir::ForRange::Forward {
                    start: sir::ForBound::Const(0, true),
                    end: sir::ForBound::Const(4, true),
                    inclusive: false,
                    step: 1,
                },
                body: vec![assign(0x8, 8, var(0x0, 8))],
            })),
        ];
        assert_eq!(run(stmts).len(), 2);
    }

    #[test]
    fn vetoes_a_reader_that_also_writes_the_offset() {
        // `x = A; if (c) { x = x | B }` reads x exactly once, but deleting
        // the init would leave x stale on the not-taken path (the
        // case-default init pattern of a reference CPU core).
        let rmw = sir::Statement::If(sir::IfStatement {
            cond: Some(var(0x200, 1)),
            true_side: vec![assign(
                0x0,
                8,
                binary(Op::BitOr, var(0x0, 8), var(0x108, 8), 8),
            )],
            false_side: vec![],
        });
        let stmts = vec![assign(0x0, 8, var(0x100, 8)), rmw];
        assert_eq!(run(stmts).len(), 2);
    }

    #[test]
    fn vetoes_a_reader_that_writes_an_rhs_input() {
        // The reader writes 0x100 (an input of the def) inside itself; the
        // within-statement evaluation order would become significant.
        let reader = sir::Statement::If(sir::IfStatement {
            cond: Some(var(0x0, 8)),
            true_side: vec![assign(0x100, 8, var(0x108, 8))],
            false_side: vec![],
        });
        let stmts = vec![assign(0x0, 8, var(0x100, 8)), reader];
        assert_eq!(run(stmts).len(), 2);
    }

    fn assign_sel(
        dst: isize,
        w: usize,
        hi: usize,
        lo: usize,
        expr: sir::Expression,
    ) -> sir::Statement {
        sir::Statement::Assign(sir::AssignStatement {
            dst: VarOffset::Comb(dst),
            dst_width: w,
            select: Some((hi, lo)),
            dynamic_select: None,
            rhs_select: None,
            expr,
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: Default::default(),
        })
    }

    #[test]
    fn coalesces_full_coverage_field_stores() {
        // x[3:0] = a; x[7:4] = b  =>  x = {b, a} (one full store, read intact).
        let stmts = vec![
            assign_sel(0x0, 8, 3, 0, var(0x100, 4)),
            assign_sel(0x0, 8, 7, 4, var(0x108, 4)),
            assign(0x8, 8, var(0x0, 8)),
        ];
        let (out, fused) = coalesce_field_stores(stmts);
        assert_eq!(fused, 1);
        assert_eq!(out.len(), 2);
        let sir::Statement::Assign(a) = &out[0] else {
            panic!()
        };
        assert!(a.select.is_none());
        let sir::Expression::Concatenation {
            elements, width, ..
        } = &a.expr
        else {
            panic!("expected concat, got {:?}", a.expr)
        };
        assert_eq!(*width, 8);
        assert_eq!(elements.len(), 2);
        // High-to-low: first element is the [7:4] store's RHS (reads 0x108).
        let (mut f, mut o2) = (0, 0);
        count_reads(&elements[0].0, 0x108, &mut f, &mut o2);
        assert_eq!(f, 1);
    }

    #[test]
    fn coalesce_masks_a_dirty_element() {
        // x[3:0] = a + b (computed wider than the slot): the concat element
        // must carry the canonical mask, and both slots must hold their own
        // RHS at the declared width.
        let stmts = vec![
            assign_sel(
                0x0,
                8,
                3,
                0,
                binary(Op::Add, var(0x100, 4), var(0x108, 4), 4),
            ),
            assign_sel(0x0, 8, 7, 4, var(0x110, 4)),
        ];
        let (out, fused) = coalesce_field_stores(stmts);
        assert_eq!(fused, 1);
        let sir::Statement::Assign(a) = &out[0] else {
            panic!()
        };
        let sir::Expression::Concatenation { elements, .. } = &a.expr else {
            panic!()
        };
        assert_eq!(elements.len(), 2);
        assert_eq!((elements[0].1, elements[0].2), (1, 4));
        assert_eq!((elements[1].1, elements[1].2), (1, 4));
        // High slot = [7:4]'s RHS; low slot = the masked Add.
        let (mut f, mut o2) = (0, 0);
        count_reads(&elements[0].0, 0x110, &mut f, &mut o2);
        assert_eq!((f, o2), (1, 0));
        let sir::Expression::Binary {
            op: Op::BitAnd, y, ..
        } = &*elements[1].0
        else {
            panic!("low element must be masked: {:?}", elements[1].0)
        };
        let sir::Expression::Value { value, .. } = &**y else {
            panic!()
        };
        assert_eq!(value.payload_u64(), 0xf);
    }

    #[test]
    fn coalesce_rejects_a_sign_extending_element() {
        // s (signed, 2 bits) into [7:4]: the select store sign-extends it to
        // the destination width; a concat element would not.
        let signed_leaf = sir::Expression::Variable {
            var_offset: VarOffset::Comb(0x100),
            select: None,
            dynamic_select: None,
            width: 2,
            var_full_width: 2,
            expr_context: sir::ExpressionContext {
                width: 2,
                signed: true,
            },
        };
        let stmts = vec![
            assign_sel(0x0, 8, 3, 0, var(0x108, 4)),
            assign_sel(0x0, 8, 7, 4, signed_leaf),
        ];
        assert_eq!(coalesce_field_stores(stmts).1, 0);
    }

    #[test]
    fn inline_declines_a_sign_extending_def() {
        // The full store sign-extends the bare narrow signed RHS to the def
        // width; the substituted expression would be used unextended.
        let signed_leaf = sir::Expression::Variable {
            var_offset: VarOffset::Comb(0x100),
            select: None,
            dynamic_select: None,
            width: 2,
            var_full_width: 2,
            expr_context: sir::ExpressionContext {
                width: 2,
                signed: true,
            },
        };
        let stmts = vec![assign(0x0, 8, signed_leaf), assign(0x8, 8, var(0x0, 8))];
        assert_eq!(run(stmts).len(), 2);
    }

    #[test]
    fn coalesce_rejects_a_dynamic_reader_of_the_word_in_the_window() {
        // 0x108 is the middle element of a 3-element array; arr[idx] between
        // the two field stores reads it — invisible to the compact gather,
        // so the window index must be built from the expanded form.
        let dyn_read = sir::Expression::DynamicVariable {
            base_offset: VarOffset::Comb(0x100),
            stride: 8,
            element_native_bytes: 8,
            index_expr: Box::new(var(0x200, 8)),
            num_elements: 3,
            select: None,
            dynamic_select: None,
            width: 8,
            expr_context: ctx(8),
        };
        let stmts = vec![
            assign_sel(0x108, 8, 3, 0, var(0x210, 4)),
            assign(0x218, 8, dyn_read),
            assign_sel(0x108, 8, 7, 4, var(0x220, 4)),
        ];
        assert_eq!(coalesce_field_stores(stmts).1, 0);
    }

    #[test]
    fn coalesce_rejects_a_conditional_writer_in_the_window() {
        // An If writing the word between the stores is a foreign writer the
        // writers count must catch.
        let stmts = vec![
            assign_sel(0x0, 8, 3, 0, var(0x100, 4)),
            sir::Statement::If(sir::IfStatement {
                cond: Some(var(0x200, 1)),
                true_side: vec![assign(0x0, 8, var(0x208, 8))],
                false_side: vec![],
            }),
            assign_sel(0x0, 8, 7, 4, var(0x108, 4)),
        ];
        assert_eq!(coalesce_field_stores(stmts).1, 0);
    }

    #[test]
    fn coalesce_rejects_a_width_mismatched_group() {
        let stmts = vec![
            assign_sel(0x0, 8, 3, 0, var(0x100, 4)),
            assign_sel(0x0, 16, 7, 4, var(0x108, 4)),
        ];
        assert_eq!(coalesce_field_stores(stmts).1, 0);
    }

    #[test]
    fn coalesce_fuses_partial_coverage_with_self_select() {
        // Only [3:0] and [6:4]: bit 7 keeps the old value, read back as a
        // select of the destination itself — x = {x[7:7], b, a}.
        let stmts = vec![
            assign_sel(0x0, 8, 3, 0, var(0x100, 4)),
            assign_sel(0x0, 8, 6, 4, var(0x108, 3)),
        ];
        let (out, fused) = coalesce_field_stores(stmts);
        assert_eq!(fused, 1);
        assert_eq!(out.len(), 1);
        let sir::Statement::Assign(a) = &out[0] else {
            panic!()
        };
        assert!(a.select.is_none());
        let sir::Expression::Concatenation {
            elements, width, ..
        } = &a.expr
        else {
            panic!("expected concat, got {:?}", a.expr)
        };
        assert_eq!(*width, 8);
        assert_eq!(elements.len(), 3);
        // The top element is the old bit 7 of the destination itself.
        let sir::Expression::Variable {
            var_offset, select, ..
        } = &*elements[0].0
        else {
            panic!("top element must be the old-bits self select")
        };
        assert_eq!(*var_offset, VarOffset::Comb(0x0));
        assert_eq!(*select, Some((7, 7)));
    }

    #[test]
    fn coalesce_leaves_word_sized_fields_of_a_wide_destination_alone() {
        // Each field already is a whole word, so the fused store would be
        // that same store — nothing to gain.
        let stmts = vec![
            assign_sel(0x0, 192, 63, 0, var(0x100, 64)),
            assign_sel(0x0, 192, 127, 64, var(0x108, 64)),
            assign_sel(0x0, 192, 191, 128, var(0x110, 64)),
        ];
        let (out, fused) = coalesce_field_stores(stmts);
        assert_eq!(fused, 0);
        assert_eq!(out.len(), 3);
    }

    #[test]
    fn coalesce_packs_a_wide_destination_one_word_at_a_time() {
        // A vector written bit by bit becomes one store per word, not one
        // concat as wide as the vector.
        let w = 130;
        let stmts: Vec<sir::Statement> = (0..w)
            .map(|b| assign_sel(0x0, w, b, b, var(0x100 + b as isize * 8, 1)))
            .collect();
        let (out, fused) = coalesce_field_stores(stmts);
        assert_eq!(fused, 1);
        assert_eq!(out.len(), 3, "one store per written word");
        let mut seen: Vec<(Option<(usize, usize)>, usize)> = out
            .iter()
            .map(|s| {
                let sir::Statement::Assign(a) = s else {
                    panic!("expected an Assign")
                };
                let sir::Expression::Concatenation { elements, .. } = &a.expr else {
                    panic!("expected a concatenation")
                };
                assert_eq!(a.dst_width, w);
                (a.select, elements.len())
            })
            .collect();
        seen.sort();
        assert_eq!(
            seen,
            vec![
                (Some((63, 0)), 64),
                (Some((127, 64)), 64),
                (Some((129, 128)), 2),
            ]
        );
    }

    #[test]
    fn coalesce_stores_a_word_holding_only_a_straddler() {
        // `[95:60]` is the only field reaching word 1.  A per-word membership
        // rule keyed on where fields START would never store that word, while
        // the field's own store is deleted — leaving [95:64] undriven.
        let stmts = vec![
            assign_sel(0x0, 96, 59, 0, var(0x100, 60)),
            assign_sel(0x0, 96, 95, 60, var(0x108, 36)),
        ];
        let (out, fused) = coalesce_field_stores(stmts);
        assert_eq!(fused, 1);
        let mut words: Vec<Option<(usize, usize)>> = out
            .iter()
            .map(|s| match s {
                sir::Statement::Assign(a) => a.select,
                _ => panic!("expected an Assign"),
            })
            .collect();
        words.sort();
        assert_eq!(
            words,
            vec![Some((63, 0)), Some((95, 64))],
            "both words the straddler touches must be stored"
        );
    }

    #[test]
    fn coalesce_splits_a_word_straddling_field() {
        // [69:60] crosses the word boundary: its low 4 bits belong to word 0
        // and its high 6 bits to word 1.  The group fuses into one store per
        // word, with the straddler clipped into a shifted part on each side.
        let stmts = vec![
            assign_sel(0x0, 96, 59, 0, var(0x100, 60)),
            assign_sel(0x0, 96, 69, 60, var(0x108, 10)),
            assign_sel(0x0, 96, 95, 70, var(0x110, 26)),
        ];
        let (out, fused) = coalesce_field_stores(stmts);
        assert_eq!(fused, 1);
        assert_eq!(out.len(), 2, "one store per word, all field stores gone");
        type StoreShape = (Option<(usize, usize)>, Vec<usize>);
        let mut seen: Vec<StoreShape> = out
            .iter()
            .map(|s| {
                let sir::Statement::Assign(a) = s else {
                    panic!("expected an Assign")
                };
                let sir::Expression::Concatenation { elements, .. } = &a.expr else {
                    panic!("expected a concatenation")
                };
                assert_eq!(a.dst_width, 96);
                (a.select, elements.iter().map(|(_, _, w)| *w).collect())
            })
            .collect();
        seen.sort();
        assert_eq!(
            seen,
            vec![
                // word 0: straddler bits [63:60] then the [59:0] field
                (Some((63, 0)), vec![4, 60]),
                // word 1: the [95:70] field then straddler bits [69:64]
                (Some((95, 64)), vec![26, 6]),
            ]
        );
        // The high part must read the straddler's RHS shifted right by 4.
        let word1 = out
            .iter()
            .find_map(|s| match s {
                sir::Statement::Assign(a) if a.select == Some((95, 64)) => Some(a),
                _ => None,
            })
            .unwrap();
        let sir::Expression::Concatenation { elements, .. } = &word1.expr else {
            unreachable!()
        };
        // elements[1] is `(rhs >> 4) & 0x3f`
        let sir::Expression::Binary {
            op: Op::BitAnd, x, ..
        } = elements[1].0.as_ref()
        else {
            panic!("straddler part must be masked")
        };
        let sir::Expression::Binary {
            op: Op::LogicShiftR,
            y,
            ..
        } = x.as_ref()
        else {
            panic!("straddler high part must be shifted")
        };
        let sir::Expression::Value { value, .. } = y.as_ref() else {
            panic!("shift amount must be a constant")
        };
        assert_eq!(value.to_usize(), Some(4));
    }

    #[test]
    fn coalesce_rejects_a_single_partial_store() {
        // One lone field store never fuses (nothing to combine with).
        let stmts = vec![assign_sel(0x0, 8, 3, 0, var(0x100, 4))];
        let (out, fused) = coalesce_field_stores(stmts);
        assert_eq!(fused, 0);
        assert_eq!(out.len(), 1);
    }

    #[test]
    fn coalesce_rejects_a_read_between_stores() {
        // The intermediate read observes the half-written word.
        let stmts = vec![
            assign_sel(0x0, 8, 3, 0, var(0x100, 4)),
            assign(0x8, 8, var(0x0, 8)),
            assign_sel(0x0, 8, 7, 4, var(0x108, 4)),
        ];
        let (out, fused) = coalesce_field_stores(stmts);
        assert_eq!(fused, 0);
        assert_eq!(out.len(), 3);
    }

    #[test]
    fn coalesce_rejects_input_rewritten_between() {
        // 0x100 (input of the first store) is rewritten before the last
        // store, where the fused RHS would be evaluated.
        let stmts = vec![
            assign_sel(0x0, 8, 3, 0, var(0x100, 4)),
            assign(0x100, 8, var(0x110, 8)),
            assign_sel(0x0, 8, 7, 4, var(0x108, 4)),
        ];
        let (out, fused) = coalesce_field_stores(stmts);
        assert_eq!(fused, 0);
        assert_eq!(out.len(), 3);
    }

    #[test]
    fn coalesce_rejects_overlapping_or_mixed_drivers() {
        // Overlap [3:0]+[4:2] never fuses; a full store on the same word
        // disqualifies its group too.
        let stmts = vec![
            assign_sel(0x0, 8, 3, 0, var(0x100, 4)),
            assign_sel(0x0, 8, 4, 2, var(0x108, 3)),
            assign_sel(0x10, 8, 3, 0, var(0x100, 4)),
            assign(0x10, 8, var(0x110, 8)),
            assign_sel(0x10, 8, 7, 4, var(0x108, 4)),
        ];
        let (out, fused) = coalesce_field_stores(stmts);
        assert_eq!(fused, 0);
        assert_eq!(out.len(), 5);
    }

    #[test]
    fn coalesced_store_feeds_single_reader_inlining() {
        // After coalescing, the full-width def has one reader and inlines.
        let stmts = vec![
            assign_sel(0x0, 8, 3, 0, var(0x100, 4)),
            assign_sel(0x0, 8, 7, 4, var(0x108, 4)),
            assign(0x8, 8, var(0x0, 8)),
        ];
        let out = run(stmts);
        assert_eq!(out.len(), 1);
        assert_eq!(reads_of(&out[0], 0x0), (0, 0));
    }

    #[test]
    fn cheap_duplication_retires_a_multi_reader_copy() {
        // x = y (cheap); two readers both fold to y directly, x retires.
        let stmts = vec![
            assign(0x0, 8, var(0x100, 8)),
            assign(0x8, 8, binary(Op::BitAnd, var(0x0, 8), var(0x108, 8), 8)),
            assign(0x10, 8, binary(Op::BitOr, var(0x0, 8), var(0x110, 8), 8)),
        ];
        let out = run(stmts);
        assert_eq!(out.len(), 2);
        for s in &out {
            assert_eq!(reads_of(s, 0x0), (0, 0));
        }
    }

    #[test]
    fn cheap_duplication_keeps_an_external_def_but_rewrites_readers() {
        let stmts = vec![
            assign(0x0, 8, var(0x100, 8)),
            assign(0x8, 8, var(0x0, 8)),
            assign(0x10, 8, var(0x0, 8)),
        ];
        let mut protect: HashSet<VarOffset> = HashSet::default();
        protect.insert(VarOffset::Comb(0x0));
        let (out, ..) = inline_single_readers(stmts, &HashMap::default(), &protect);
        // The def survives (external), but both readers now read 0x100.
        assert_eq!(out.len(), 3);
        assert_eq!(reads_of(&out[1], 0x0), (0, 0));
        assert_eq!(reads_of(&out[2], 0x0), (0, 0));
        assert_eq!(reads_of(&out[1], 0x100), (1, 0));
    }

    #[test]
    fn cheap_duplication_vetoes_when_the_source_is_rewritten() {
        // y (=0x100) changes between the two readers: no duplication.
        let stmts = vec![
            assign(0x0, 8, var(0x100, 8)),
            assign(0x8, 8, var(0x0, 8)),
            assign(0x100, 8, var(0x110, 8)),
            assign(0x10, 8, var(0x0, 8)),
        ];
        let out = run(stmts);
        assert_eq!(out.len(), 4);
        assert_eq!(reads_of(&out[3], 0x0), (1, 0));
    }

    #[test]
    fn expensive_multi_reader_def_is_kept() {
        // An add is not cheap; two readers keep the store+loads.
        let stmts = vec![
            assign(0x0, 8, binary(Op::Add, var(0x100, 8), var(0x108, 8), 8)),
            assign(0x8, 8, var(0x0, 8)),
            assign(0x10, 8, var(0x0, 8)),
        ];
        // The two copy-readers duplicate off the def's DST (cheap copies of
        // 0x0), but the add def itself must survive with its store.
        let out = run(stmts);
        assert!(
            out.iter()
                .any(|s| matches!(s, sir::Statement::Assign(a) if a.dst == VarOffset::Comb(0x0))),
            "expensive def must keep its store"
        );
    }

    #[test]
    fn cheap_duplication_declines_a_signed_source() {
        // A bare signed leaf sign-extends at the store (or re-signs in the
        // reader's wider context); it must not be duplicated.
        let signed_leaf = sir::Expression::Variable {
            var_offset: VarOffset::Comb(0x100),
            select: None,
            dynamic_select: None,
            width: 8,
            var_full_width: 8,
            expr_context: sir::ExpressionContext {
                width: 8,
                signed: true,
            },
        };
        let stmts = vec![
            assign(0x0, 8, signed_leaf),
            assign(0x8, 8, var(0x0, 8)),
            assign(0x10, 8, var(0x0, 8)),
        ];
        assert_eq!(run(stmts).len(), 3);
    }

    #[test]
    fn cheap_duplication_takes_a_constant_and_a_static_select() {
        // The other two cheap shapes: an unsigned constant and a static
        // select both duplicate into their readers.
        let konst = sir::Expression::Value {
            value: Value::new(0x5a, 8, false),
            width: 8,
            expr_context: ctx(8),
        };
        let sel = sir::Expression::Variable {
            var_offset: VarOffset::Comb(0x100),
            select: Some((11, 4)),
            dynamic_select: None,
            width: 8,
            var_full_width: 16,
            expr_context: ctx(8),
        };
        let stmts = vec![
            assign(0x0, 8, konst),
            assign(0x20, 8, sel),
            assign(0x8, 8, binary(Op::Add, var(0x0, 8), var(0x20, 8), 8)),
            assign(0x10, 8, binary(Op::BitOr, var(0x0, 8), var(0x20, 8), 8)),
        ];
        let out = run(stmts);
        assert_eq!(out.len(), 2, "both cheap defs retire: {out:?}");
    }

    #[test]
    fn cheap_duplication_vetoes_a_dynamic_element_reader() {
        // 0x0 (w=8, one element of a 2-entry array based at 0x0 with
        // stride 8... modeled here as base 0x0) is read BOTH directly and
        // through a dynamic index.  The gather-based count sees the dynamic
        // element read; count_reads cannot.  The mismatch must veto, or the
        // retired def would leave the dynamic read on stale storage.
        let dyn_read = sir::Expression::DynamicVariable {
            base_offset: VarOffset::Comb(0x0),
            stride: 8,
            element_native_bytes: 4,
            index_expr: Box::new(var(0x200, 1)),
            num_elements: 2,
            select: None,
            dynamic_select: None,
            width: 8,
            expr_context: ctx(8),
        };
        let stmts = vec![
            assign(0x0, 8, var(0x100, 8)),
            assign(0x10, 8, var(0x0, 8)),
            assign(0x18, 8, dyn_read),
        ];
        let out = run(stmts);
        assert_eq!(out.len(), 3, "dynamic element reader must veto the dup");
        assert!(
            out.iter()
                .any(|s| matches!(s, sir::Statement::Assign(a) if a.dst == VarOffset::Comb(0x0))),
            "def must survive"
        );
    }

    #[test]
    fn chains_compose_front_to_back() {
        // a -> b -> c collapses to one statement.
        let stmts = vec![
            assign(0x0, 8, var(0x100, 8)),
            assign(0x8, 8, binary(Op::BitAnd, var(0x0, 8), var(0x108, 8), 8)),
            assign(0x10, 8, binary(Op::BitOr, var(0x8, 8), var(0x110, 8), 8)),
        ];
        let out = run(stmts);
        assert_eq!(out.len(), 1);
        assert_eq!(reads_of(&out[0], 0x100), (1, 0));
        assert_eq!(reads_of(&out[0], 0x108), (1, 0));
    }

    #[test]
    fn masks_the_moved_expression_to_the_def_width() {
        // A narrow def of a dirty producer (add) must arrive masked.
        let stmts = vec![
            assign(0x0, 4, binary(Op::Add, var(0x100, 4), var(0x108, 4), 4)),
            assign(0x8, 8, var(0x0, 4)),
        ];
        let out = run(stmts);
        assert_eq!(out.len(), 1);
        // The reader's RHS is now And(Add(...), 0xf).
        let sir::Statement::Assign(a) = &out[0] else {
            panic!()
        };
        let sir::Expression::Binary {
            op: Op::BitAnd, y, ..
        } = &a.expr
        else {
            panic!("expected canonical mask wrapper, got {:?}", a.expr)
        };
        let sir::Expression::Value { value, .. } = &**y else {
            panic!()
        };
        let Value::U64(v) = value else { panic!() };
        assert_eq!(v.payload, 0xf);
    }

    fn dyn_read(base: isize, num: usize) -> sir::Expression {
        sir::Expression::DynamicVariable {
            base_offset: VarOffset::Comb(base),
            stride: 8,
            element_native_bytes: 4,
            index_expr: Box::new(var(0x300, 1)),
            num_elements: num,
            select: None,
            dynamic_select: None,
            width: 8,
            expr_context: ctx(8),
        }
    }

    fn var_sel(off: isize, hi: usize, lo: usize, width: usize, signed: bool) -> sir::Expression {
        sir::Expression::Variable {
            var_offset: VarOffset::Comb(off),
            select: Some((hi, lo)),
            dynamic_select: None,
            width,
            var_full_width: 8,
            expr_context: sir::ExpressionContext { width, signed },
        }
    }

    fn field_def() -> sir::Statement {
        assign_sel(0x0, 8, 3, 0, var(0x100, 4))
    }

    fn field_reader() -> sir::Statement {
        assign(0x8, 4, var_sel(0x0, 3, 0, 4, false))
    }

    #[test]
    fn inlines_a_field_def_into_the_reader_of_that_field() {
        let (out, retired, _) = inline_single_readers(
            vec![field_def(), field_reader()],
            &HashMap::default(),
            &HashSet::default(),
        );
        assert_eq!(out.len(), 1);
        assert_eq!(reads_of(&out[0], 0x0), (0, 0));
        assert_eq!(retired, [0x0]);
    }

    #[test]
    fn keeps_a_field_def_another_read_overlaps() {
        let overlap = assign(0x10, 4, var_sel(0x0, 5, 2, 4, false));
        assert_eq!(run(vec![field_def(), field_reader(), overlap]).len(), 3);
        let whole = assign(0x10, 8, var(0x0, 8));
        assert_eq!(run(vec![field_def(), field_reader(), whole]).len(), 3);
    }

    #[test]
    fn keeps_a_field_def_whose_field_is_rewritten_before_the_reader() {
        let same = assign_sel(0x0, 8, 2, 1, var(0x110, 2));
        assert_eq!(run(vec![field_def(), same, field_reader()]).len(), 3);
        let other = assign_sel(0x0, 8, 7, 4, var(0x110, 4));
        assert_eq!(run(vec![field_def(), other, field_reader()]).len(), 2);
    }

    #[test]
    fn keeps_a_field_def_read_signed_or_at_another_width() {
        let signed = assign(0x8, 4, var_sel(0x0, 3, 0, 4, true));
        assert_eq!(run(vec![field_def(), signed]).len(), 2);
        let wide = assign(0x8, 8, var_sel(0x0, 3, 0, 8, false));
        assert_eq!(run(vec![field_def(), wide]).len(), 2);
    }

    #[test]
    fn keeps_a_field_def_of_an_element_read_through_a_runtime_index() {
        // Element 1 of a three-element array at 0x0 with stride 8.
        let stmts = vec![
            assign_sel(0x8, 8, 3, 0, var(0x100, 4)),
            assign(0x200, 4, var_sel(0x8, 3, 0, 4, false)),
            assign(0x208, 8, dyn_read(0x0, 3)),
        ];
        assert_eq!(run(stmts).len(), 3);
    }

    #[test]
    fn keeps_a_field_def_also_read_inside_a_runtime_bit_index() {
        let mut arr = dyn_read(0x110, 3);
        if let sir::Expression::DynamicVariable { dynamic_select, .. } = &mut arr {
            *dynamic_select = Some(Box::new(sir::DynamicBitSelect {
                low_adjust: 0,
                row_elements: None,
                index_expr: Box::new(var_sel(0x0, 3, 0, 4, false)),
                elem_width: 1,
                window: 1,
                num_elements: 8,
                limit: None,
            }));
        }
        let hidden = assign(0x10, 1, arr);
        assert_eq!(run(vec![field_def(), field_reader(), hidden]).len(), 3);
    }

    #[test]
    fn cheap_duplication_keeps_a_def_an_event_reads_dynamically() {
        // An event reads `arr[idx]` over a 3-element array: the MIDDLE
        // element's def must count as external (the compact base+last
        // event gather hid it, and the event read frozen storage forever).
        let stmts = vec![
            assign(0x8, 8, var(0x100, 8)),
            assign(0x20, 8, var(0x8, 8)),
            assign(0x28, 8, var(0x8, 8)),
        ];
        let mut events: HashMap<Event, Vec<sir::Statement>> = HashMap::default();
        events.insert(Event::Initial, vec![assign(0x200, 8, dyn_read(0x0, 3))]);
        let out = inline_single_readers(stmts, &events, &HashSet::default()).0;
        assert_eq!(out.len(), 3, "the event-read def must not retire");
        assert!(
            out.iter()
                .any(|s| matches!(s, sir::Statement::Assign(a) if a.dst == VarOffset::Comb(0x8))),
        );
    }

    #[test]
    fn single_reader_inline_keeps_a_def_an_event_reads_dynamically() {
        // Same hole through the single-reader path.
        let stmts = vec![assign(0x8, 8, var(0x100, 8)), assign(0x20, 8, var(0x8, 8))];
        let mut events: HashMap<Event, Vec<sir::Statement>> = HashMap::default();
        events.insert(Event::Initial, vec![assign(0x200, 8, dyn_read(0x0, 3))]);
        let out = inline_single_readers(stmts, &events, &HashSet::default()).0;
        assert_eq!(out.len(), 2);
    }

    #[test]
    fn cheap_duplication_keeps_a_def_an_event_writes_dynamically() {
        // An event dynamically writes the whole array: re-running the comb
        // def every settle is what clobbers the event's value, so the
        // middle element's def must stay.
        let ev_write = sir::Statement::AssignDynamic(Box::new(sir::AssignDynamicStatement {
            dst_base: VarOffset::Comb(0x0),
            dst_stride: 8,
            dst_num_elements: 3,
            dst_index_expr: var(0x300, 1),
            dst_width: 8,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: var(0x308, 8),
            dst_ff_current_base_offset: 0,
            comb_direct: false,
        }));
        let stmts = vec![
            assign(0x8, 8, var(0x100, 8)),
            assign(0x20, 8, var(0x8, 8)),
            assign(0x28, 8, var(0x8, 8)),
        ];
        let mut events: HashMap<Event, Vec<sir::Statement>> = HashMap::default();
        events.insert(Event::Initial, vec![ev_write]);
        let out = inline_single_readers(stmts, &events, &HashSet::default()).0;
        assert_eq!(out.len(), 3, "the event-written def must not retire");
    }

    #[test]
    fn cheap_duplication_vetoes_an_intervening_def_rewrite() {
        // `x = y; a = x; x = z; b = x`: duplicating y into b would skip the
        // rewrite b actually observes.
        let stmts = vec![
            assign(0x0, 8, var(0x100, 8)),
            assign(0x8, 8, var(0x0, 8)),
            assign(0x0, 8, var(0x108, 8)),
            assign(0x10, 8, var(0x0, 8)),
        ];
        let out = run(stmts);
        assert_eq!(out.len(), 4);
        for r in [1usize, 3] {
            assert!(
                matches!(&out[r], sir::Statement::Assign(a)
                    if matches!(&a.expr, sir::Expression::Variable { var_offset, .. }
                        if *var_offset == VarOffset::Comb(0x0))),
                "reader {r} must still read the storage"
            );
        }
    }

    #[test]
    fn cheap_duplication_declines_a_signed_constant() {
        let signed_const = sir::Expression::Value {
            value: Value::U64(veryl_analyzer::value::ValueU64 {
                payload: 0x7f,
                mask_xz: 0,
                width: 8,
                signed: true,
            }),
            width: 8,
            expr_context: ctx(8),
        };
        let stmts = vec![
            assign(0x0, 8, signed_const),
            assign(0x8, 8, var(0x0, 8)),
            assign(0x10, 8, var(0x0, 8)),
        ];
        assert_eq!(run(stmts).len(), 3);
    }
}
