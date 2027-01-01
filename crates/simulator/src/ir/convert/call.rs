//! Function calls, inlined where they are made.

use crate::HashMap;
use crate::ir::convert::context::{Context, Conv};
use crate::ir::sir;
use crate::ir::variable::{VarOffset, native_bytes as calc_native_bytes, value_size};
use crate::simulator_error::SimulatorError;
use veryl_analyzer::ir as air;
use veryl_parser::token_range::TokenRange;

/// Converts `expr`, returning the statements its conversion pushes (inlined
/// calls, argument snapshots) instead of leaving them in `pending_statements`.
///
/// Deferred statements that `is_scratch_only` accepts are left in
/// `pending_statements` to run unconditionally: skipping them is
/// unobservable, and a guard would only add a data-dependent branch.
pub(super) fn conv_deferred(
    context: &mut Context,
    expr: &air::Expression,
) -> Result<(sir::Expression, Vec<sir::Statement>), SimulatorError> {
    let outer = std::mem::take(&mut context.pending_statements);
    let fresh_from = context.comb_total_bytes as isize;
    let result = Conv::conv(context, expr);
    let deferred = std::mem::replace(&mut context.pending_statements, outer);
    let result = result?;
    if is_scratch_only(&deferred, &result, fresh_from) {
        context.pending_statements.extend(deferred);
        return Ok((result, Vec::new()));
    }
    Ok((result, deferred))
}

/// True when `stmts` only assign comb storage allocated at or past
/// `fresh_from`, and every bit of such storage they or `result` read was
/// written earlier on every path.  Their effect then lies wholly in storage nothing else
/// reads, and no value survives from a previous run.  Loops and dynamic
/// writes are refused: they could leave storage unwritten on some path or run
/// work the guard exists to exclude.
fn is_scratch_only(stmts: &[sir::Statement], result: &sir::Expression, fresh_from: isize) -> bool {
    let mut written = crate::HashMap::default();
    walk_scratch(stmts, fresh_from, &mut written) && reads_written(result, fresh_from, &written)
}

/// Written bit ranges per fresh variable, half-open, sorted and disjoint.
type Coverage = crate::HashMap<VarOffset, Vec<(usize, usize)>>;

fn walk_scratch(stmts: &[sir::Statement], fresh_from: isize, written: &mut Coverage) -> bool {
    for s in stmts {
        match s {
            sir::Statement::Assign(x) => {
                if x.dynamic_select.is_some()
                    || !is_fresh(&x.dst, fresh_from)
                    || !reads_written(&x.expr, fresh_from, written)
                {
                    return false;
                }
                let (lo, hi) = match x.select {
                    Some((beg, end)) => (end, (beg + 1).min(x.dst_width)),
                    None => (0, x.dst_width),
                };
                if lo < hi {
                    let ranges = written.entry(x.dst).or_default();
                    ranges.push((lo, hi));
                    normalize_ranges(ranges);
                }
            }
            sir::Statement::SequentialBlock(body) | sir::Statement::Gated(_, body) => {
                if !walk_scratch(body, fresh_from, written) {
                    return false;
                }
            }
            sir::Statement::If(x) => {
                let Some(cond) = &x.cond else {
                    return false;
                };
                if !reads_written(cond, fresh_from, written)
                    || !walk_branches(
                        [x.true_side.as_slice(), x.false_side.as_slice()],
                        fresh_from,
                        written,
                    )
                {
                    return false;
                }
            }
            sir::Statement::Case(x) => {
                if !x
                    .arms
                    .iter()
                    .all(|arm| reads_written(&arm.cond, fresh_from, written))
                    || !walk_branches(
                        x.arms
                            .iter()
                            .map(|arm| arm.body.as_slice())
                            .chain([x.default.as_slice()]),
                        fresh_from,
                        written,
                    )
                {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}

/// Walks each branch from the coverage before it; afterwards only what every
/// branch wrote counts as written.
fn walk_branches<'a>(
    branches: impl IntoIterator<Item = &'a [sir::Statement]>,
    fresh_from: isize,
    written: &mut Coverage,
) -> bool {
    let mut joined: Option<Coverage> = None;
    for branch in branches {
        let mut w = written.clone();
        if !walk_scratch(branch, fresh_from, &mut w) {
            return false;
        }
        joined = Some(match joined {
            None => w,
            Some(mut j) => {
                j.retain(|off, f| {
                    let Some(t) = w.get(off) else {
                        return false;
                    };
                    let mut both: Vec<(usize, usize)> = f
                        .iter()
                        .flat_map(|&(a, b)| {
                            t.iter()
                                .map(move |&(c, d)| (a.max(c), b.min(d)))
                                .filter(|(lo, hi)| lo < hi)
                        })
                        .collect();
                    normalize_ranges(&mut both);
                    *f = both;
                    !f.is_empty()
                });
                j
            }
        });
    }
    if let Some(j) = joined {
        *written = j;
    }
    true
}

fn is_fresh(off: &VarOffset, fresh_from: isize) -> bool {
    matches!(off, VarOffset::Comb(x) if *x >= fresh_from)
}

pub(super) fn normalize_ranges(ranges: &mut Vec<(usize, usize)>) {
    ranges.sort_unstable();
    let mut out: Vec<(usize, usize)> = Vec::with_capacity(ranges.len());
    for &(lo, hi) in ranges.iter() {
        match out.last_mut() {
            Some(last) if lo <= last.1 => last.1 = last.1.max(hi),
            _ => out.push((lo, hi)),
        }
    }
    *ranges = out;
}

/// True when every bit of fresh storage `expr` reads is in `written`.
/// Unresolved hierarchical references and runtime-indexed reads of fresh
/// storage are refused.
fn reads_written(expr: &sir::Expression, fresh_from: isize, written: &Coverage) -> bool {
    let rec = |x: &sir::Expression| reads_written(x, fresh_from, written);
    let dyn_ok =
        |d: &Option<Box<sir::DynamicBitSelect>>| d.as_ref().is_none_or(|d| rec(&d.index_expr));
    match expr {
        sir::Expression::HierVariable(_) => false,
        sir::Expression::Value { .. } => true,
        sir::Expression::Variable {
            var_offset,
            select,
            dynamic_select,
            var_full_width,
            ..
        } => {
            if !dyn_ok(dynamic_select) {
                return false;
            }
            if !is_fresh(var_offset, fresh_from) {
                return true;
            }
            let (lo, hi) = match select {
                Some((beg, end)) if dynamic_select.is_none() => {
                    (*end, (*beg + 1).min(*var_full_width))
                }
                _ => (0, *var_full_width),
            };
            lo >= hi
                || written
                    .get(var_offset)
                    .is_some_and(|r| r.iter().any(|&(a, b)| a <= lo && hi <= b))
        }
        sir::Expression::Unary { x, .. } | sir::Expression::Resize { x, .. } => rec(x),
        sir::Expression::StringBytes {
            x, dynamic_select, ..
        } => rec(x) && dyn_ok(dynamic_select),
        sir::Expression::String { op, .. } => op.children().all(rec),
        sir::Expression::Binary { x, y, .. } => rec(x) && rec(y),
        sir::Expression::Concatenation { elements, .. } => elements.iter().all(|(x, _, _)| rec(x)),
        sir::Expression::Ternary {
            cond,
            true_expr,
            false_expr,
            ..
        } => rec(cond) && rec(true_expr) && rec(false_expr),
        sir::Expression::DynamicVariable {
            index_expr,
            dynamic_select,
            ..
        } => {
            if !rec(index_expr) || !dyn_ok(dynamic_select) {
                return false;
            }
            let mut ranges = Vec::new();
            expr.gather_dynamic_read_ranges(&mut ranges);
            !ranges
                .iter()
                .any(|&(is_ff, base, _, _)| !is_ff && base >= fresh_from)
        }
    }
}

/// Runs the deferred statements of a short-circuited operand under `cond`,
/// sampling `guard` first: those statements may write what `guard` reads,
/// and both the branch and the returned expression must see the value from
/// before them.
pub(super) fn guard_deferred(
    context: &mut Context,
    guard: sir::Expression,
    cond: impl FnOnce(&sir::Expression) -> sir::Expression,
    true_side: Vec<sir::Statement>,
    false_side: Vec<sir::Statement>,
) -> sir::Expression {
    if true_side.is_empty() && false_side.is_empty() {
        return guard;
    }
    let guard = if matches!(guard, sir::Expression::Value { .. }) {
        guard
    } else {
        snapshot_expression(context, guard)
    };
    context
        .pending_statements
        .push(sir::Statement::If(sir::IfStatement {
            cond: Some(cond(&guard)),
            true_side,
            false_side,
        }));
    guard
}

/// Inlines a call into `context.pending_statements` and returns the offset of
/// every element of its return variable (one entry unless the return type is
/// an array).
pub(crate) fn inline_function_call(
    context: &mut Context,
    call: &air::FunctionCall,
) -> Result<Vec<VarOffset>, SimulatorError> {
    let mut stmts: Vec<sir::Statement> = Conv::conv(context, call)?;

    // Locate the function body and its return variable.
    let index = call.index.as_deref().unwrap_or(&[]);
    let body = context
        .scope()
        .analyzer_context
        .functions
        .get(&call.id)
        .unwrap()
        .get_function(index)
        .unwrap();
    let ret_id = body.ret.unwrap();

    let mut ret_offsets: Vec<VarOffset> = {
        let scope = context.scope();
        let meta = scope.variable_meta.get(&ret_id).unwrap();
        meta.elements.iter().map(|e| e.current).collect()
    };

    // Give this call site its own copy of the function body's comb scratch.
    // Without it, two inlines in independent comb blocks share the same
    // offsets and the compiled backends collapse them, returning one call's
    // result for both.
    //
    // Relocate only function-affiliated WRITTEN variables: a read-only var
    // keeps its value in its initial-value slot (e.g. an unrolled loop's
    // per-iteration index constants), which fresh zero-init storage would
    // drop. Whole variables move together so array stride survives dynamic
    // indexing.
    let mut written = Vec::new();
    for s in &stmts {
        s.collect_written_offsets(&mut written);
    }

    let mut relocate_vids: Vec<air::VarId> = Vec::new();
    {
        let mut seen = crate::HashSet::default();
        for off in &written {
            if off.is_ff() {
                continue;
            }
            if let Some(vid) = context.scope().func_offset_varid(off.raw())
                && seen.insert(vid)
            {
                relocate_vids.push(vid);
            }
        }
    }

    if !relocate_vids.is_empty() {
        let use_4state = context.config.use_4state;
        let mut map: HashMap<VarOffset, VarOffset> = HashMap::default();
        for vid in relocate_vids {
            let elems: Vec<(VarOffset, usize)> = {
                let scope = context.scope();
                let meta = scope.variable_meta.get(&vid).unwrap();
                meta.elements
                    .iter()
                    .map(|e| (e.current, value_size(e.native_bytes, use_4state)))
                    .collect()
            };
            for (old, vs) in elems {
                let new_off = context.comb_total_bytes as isize;
                context.comb_total_bytes += vs;
                // The copy has no `VariableMeta`; record it so the owner
                // table can inherit the original's owner (see
                // `Context::comb_reloc`).
                if let VarOffset::Comb(old_off) = old {
                    context.comb_reloc.push((old_off, new_off, vs));
                }
                map.insert(old, VarOffset::Comb(new_off));
            }
        }
        for s in &mut stmts {
            s.remap_offsets(&map);
        }
        for off in &mut ret_offsets {
            if let Some(&n) = map.get(off) {
                *off = n;
            }
        }
    }

    context.pending_statements.extend(stmts);
    Ok(ret_offsets)
}

/// Sample before any of an array assignment's destination elements change.
/// Function calls in selectors also pass through here, so each is evaluated once.
pub(crate) fn snapshot_expression(context: &mut Context, expr: sir::Expression) -> sir::Expression {
    let width = expr.width();
    let expr_context = *expr.expr_context();
    let bytes = value_size(calc_native_bytes(width), context.config.use_4state);
    let offset = crate::ir::variable::align_up_64(context.comb_total_bytes as isize);
    context.comb_total_bytes = offset as usize + bytes;
    let var_offset = VarOffset::Comb(offset);
    context
        .pending_statements
        .push(sir::Statement::Assign(sir::AssignStatement {
            dst: var_offset,
            dst_width: width,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr,
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: TokenRange::default(),
        }));
    sir::Expression::Variable {
        var_offset,
        select: None,
        dynamic_select: None,
        width,
        var_full_width: width,
        expr_context,
    }
}

/// Evaluate address expressions once before lowering an aggregate access.
pub(crate) fn snapshot_selectors(
    context: &mut Context,
    indices: &mut [air::Expression],
) -> Result<(), SimulatorError> {
    for index in indices {
        if index.comptime().is_const {
            continue;
        }
        let expr: sir::Expression = Conv::conv(context, &*index)?;
        let captured = snapshot_expression(context, expr);
        let sir::Expression::Variable {
            var_offset, width, ..
        } = captured
        else {
            unreachable!()
        };
        let mut comptime = index.comptime().clone();
        comptime.is_const = false;
        comptime.value = air::ValueVariant::Unknown;
        let scope = context.scope();
        while scope
            .variable_meta
            .contains_key(&scope.analyzer_context.var_id)
            || scope
                .analyzer_context
                .variables
                .contains_key(&scope.analyzer_context.var_id)
        {
            scope.analyzer_context.var_id.inc();
        }
        let id = scope.analyzer_context.var_id;
        scope.analyzer_context.var_id.inc();
        let native_bytes = calc_native_bytes(width);
        // Hierarchical references lower their AIR indices after elaboration,
        // so their sampled selector metadata must remain in this scope.
        scope.variable_meta.insert(
            id,
            crate::ir::variable::VariableMeta {
                shape: std::sync::Arc::new(crate::ir::variable::VariableShape {
                    path: air::VarPath::new(veryl_parser::resource_table::insert_str(&format!(
                        "slice.index.{id}"
                    ))),
                    r#type: comptime.r#type.clone(),
                    width,
                    native_bytes,
                    initial_values: vec![],
                    uniform_buffer: true,
                    string_width: None,
                    nodump: false,
                }),
                elements: vec![crate::ir::variable::VariableElement {
                    native_bytes,
                    current: var_offset,
                    next_offset: 0,
                }],
            },
        );
        *index = air::Expression::Term(Box::new(air::Factor::Variable(
            id,
            air::VarIndex::default(),
            air::VarSelect::default(),
            comptime,
        )));
    }
    Ok(())
}
