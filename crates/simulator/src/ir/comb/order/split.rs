//! Statements cut into parts, for an order that the whole ones do not have.

use crate::ir::analysis::access::{AccessOffsets, BitRange, gather_bit_aware_outputs};
use crate::ir::comb::order::{
    SPECULATIVE_MAX_PARTS, expand_in_place, group_by_write_set, group_emission_order,
};
use crate::ir::sir::dynamic_ranges_contain;
use crate::ir::variable::VarOffset;
use crate::ir::{Op, sir};
use crate::switches::Diag;
use crate::{HashMap, HashSet};

/// The statements as the dependency analysis's deep phase cuts them: blocks
/// unwrapped and conditionals split by write set.  Each piece is a valid
/// statement on its own.
pub(crate) fn split_for_analysis(stmts: Vec<sir::Statement>) -> Vec<sir::Statement> {
    let mut flat = Vec::with_capacity(stmts.len());
    for s in stmts {
        flatten_blocks(s, &mut flat);
    }
    let mut out = Vec::with_capacity(flat.len());
    for s in flat {
        split_nested(s, &mut out, true, false);
    }
    out
}

/// Reach a conditional nested inside a body, which the flat split does not.
///
/// Off unless the flat split already failed: every group re-evaluates the
/// guards it sits under, so the extra code is only worth emitting where it
/// buys a schedule.
fn split_body(body: Vec<sir::Statement>, deep: bool, cut: bool) -> Vec<sir::Statement> {
    if !deep {
        return body;
    }
    let mut out = Vec::with_capacity(body.len());
    for stmt in body {
        split_nested(stmt, &mut out, deep, cut);
    }
    out
}

/// One statement of a body, split by write set when it is a conditional, or
/// by concatenation element when it assigns a whole variable or a static
/// select.
///
/// `cut` also cuts the assigns of a conditional's arms at shared bounds (see
/// [`cut_at_shared_bounds`]).
pub(crate) fn split_nested(
    stmt: sir::Statement,
    out: &mut Vec<sir::Statement>,
    deep: bool,
    cut: bool,
) {
    match stmt {
        sir::Statement::If(x) => split_if_by_write_set(x, out, deep, cut),
        sir::Statement::Case(x) => split_case_by_write_set(x, out, deep, cut),
        sir::Statement::Assign(a) if deep => split_assign_by_concat(a, out, SPECULATIVE_MAX_PARTS),
        other => out.push(other),
    }
}

/// `v = {a, b, c}` is one node, so every bit of `v` reads as depending on all
/// three — false per element, and enough to weld a control vector to every
/// producer its block reads.  The per-element values are identical by
/// construction, so only the dependency model changes.
///
/// Only exact covers: the elements must tile the written window, so no
/// extension or truncation rule changes.  The window may be a static select:
/// `v[W-1:0] = {a, b}` is how Verilog spells a whole-port assign, and keeping
/// it whole welds a flop-driven element to a combinational one.
///
/// Lifting [`SPECULATIVE_MAX_PARTS`] to 256 for the 109..132-element
/// concatenations of real designs costs 0.2-0.9% of the run, and those
/// schedule without the split anyway.
pub(crate) fn split_assign_by_concat(
    a: sir::AssignStatement,
    out: &mut Vec<sir::Statement>,
    max_elements: usize,
) {
    let sir::Expression::Concatenation { elements, .. } = &a.expr else {
        out.push(sir::Statement::Assign(a));
        return;
    };
    let parts: usize = elements.iter().map(|(_, repeat, _)| *repeat).sum();
    let total: usize = elements
        .iter()
        .map(|(_, repeat, width)| repeat * width)
        .sum();
    let (base, width) = match a.select {
        None => (0, a.dst_width),
        Some((hi, lo)) if hi >= lo && hi < a.dst_width => (lo, hi - lo + 1),
        Some(_) => (0, 0),
    };
    if a.dynamic_select.is_some()
        || a.rhs_select.is_some()
        || width == 0
        || total != width
        || !(2..=max_elements).contains(&parts)
        || elements.iter().any(|(_, _, width)| *width == 0)
        || reads_written_window(&a, base, base + width - 1)
    {
        // Say when the bound is what stopped it: a design that needs this
        // split to schedule would otherwise fail with no trace of why.
        if parts > max_elements && Diag::Pass.on() {
            log::info!(
                "pass_diag: concatenation of {parts} elements left unsplit (bound {max_elements})"
            );
        }
        out.push(sir::Statement::Assign(a));
        return;
    }
    // Elements are most-significant first (the evaluator concatenates left
    // to right), so walk `hi` downwards.
    let mut hi = base + total;
    for (expr, repeat, width) in elements {
        for _ in 0..*repeat {
            let lo = hi - width;
            out.push(sir::Statement::Assign(sir::AssignStatement {
                dst: a.dst,
                dst_width: a.dst_width,
                select: Some((hi - 1, lo)),
                dynamic_select: None,
                rhs_select: None,
                expr: (**expr).clone(),
                dst_ff_current_offset: a.dst_ff_current_offset,
                comb_direct: a.comb_direct,
                token: a.token,
            }));
            hi = lo;
        }
    }
}

/// `dst = src` is one node, so every bit of `dst` reads as depending on every
/// bit of `src` — enough to weld a vector written field by field on one side
/// to one read field by field on the other, closing a cycle no bit takes.
///
/// Runs after the splits above, so a concatenation already counts per element;
/// a source written with unknown bits is left alone, no cut being finer.
///
/// `eligible`, when given, marks the statements that may be split; a part
/// inherits its statement's mark.  An ineligible copy stays whole but still
/// lends the cuts it would be split at, so a chain of copies keeps carrying
/// boundaries to an eligible one further down.
///
/// For `max_parts` see [`SPECULATIVE_MAX_PARTS`] and [`LAST_RESORT_MAX_PARTS`].
/// A copy chain carries boundaries one link per round.
pub(crate) fn split_copies_by_source_writes(
    stmts: &mut Vec<sir::Statement>,
    blocks: &mut Vec<usize>,
    groups: &mut Vec<usize>,
    mut eligible: Option<&mut Vec<bool>>,
    max_parts: usize,
    max_rounds: usize,
) {
    type Bounds = HashMap<VarOffset, Option<Vec<usize>>>;
    // Only a copy's sources are looked up, and only a top-level copy is split
    // or lends parts, so the rest is gathered once, for those sources alone:
    // a template instance's block writes its whole instance.
    let mut sources = Vec::new();
    let mut read: HashSet<VarOffset> = HashSet::default();
    for stmt in stmts.iter() {
        if let sir::Statement::Assign(a) = stmt {
            sources.clear();
            if bit_parallel_sources(&a.expr, 0, &mut sources) {
                read.extend(sources.iter().map(|s| s.var));
            }
        }
    }
    let add = |bounds: &mut Bounds, outs: &[(VarOffset, BitRange)]| {
        for (off, range) in outs {
            if !read.contains(off) {
                continue;
            }
            let entry = bounds.entry(*off).or_insert_with(|| Some(Vec::new()));
            match range {
                Some((hi, lo)) => {
                    if let Some(cuts) = entry {
                        cuts.push(*lo);
                        cuts.push(hi + 1);
                    }
                }
                None => *entry = None,
            }
        }
    };
    let mut fixed: Bounds = HashMap::default();
    let mut outs = Vec::new();
    for stmt in stmts.iter() {
        if !matches!(stmt, sir::Statement::Assign(_)) {
            outs.clear();
            gather_bit_aware_outputs(stmt, &mut outs);
            add(&mut fixed, &outs);
        }
    }
    // The parts an ineligible copy would split into, aligned with `stmts`.
    let mut lent: Vec<Option<Vec<sir::Statement>>> = vec![None; stmts.len()];
    for _ in 0..max_rounds {
        let mut bounds = fixed.clone();
        for (stmt, lent) in stmts.iter().zip(&lent) {
            if !matches!(stmt, sir::Statement::Assign(_)) {
                continue;
            }
            outs.clear();
            match lent {
                Some(parts) => parts
                    .iter()
                    .for_each(|p| gather_bit_aware_outputs(p, &mut outs)),
                None => gather_bit_aware_outputs(stmt, &mut outs),
            }
            add(&mut bounds, &outs);
        }

        // Decided on borrowed statements: a round that splits nothing ends the
        // loop without moving a statement, and the rebuild is sized exactly.
        let splits: Vec<(usize, Vec<sir::Statement>)> = stmts
            .iter()
            .enumerate()
            .filter(|(i, _)| eligible.as_ref().is_none_or(|e| e[*i]))
            .filter_map(|(i, stmt)| Some((i, split_one_copy(stmt, &bounds, max_parts)?)))
            .collect();
        let mut lent_more = false;
        if let Some(e) = &eligible {
            for (i, stmt) in stmts.iter().enumerate().filter(|(i, _)| !e[*i]) {
                let parts = split_one_copy(stmt, &bounds, max_parts);
                lent_more |= parts.as_ref().map(Vec::len) != lent[i].as_ref().map(Vec::len);
                lent[i] = parts;
            }
        }
        if splits.is_empty() {
            if lent_more {
                continue;
            }
            break;
        }
        let len = stmts.len() + splits.iter().map(|(_, p)| p.len() - 1).sum::<usize>();
        let mut out_blocks: Vec<usize> = Vec::with_capacity(len);
        let mut out_groups: Vec<usize> = Vec::with_capacity(len);
        let mut out_eligible: Vec<bool> = Vec::with_capacity(len);
        let mut out_lent: Vec<Option<Vec<sir::Statement>>> = Vec::with_capacity(len);
        let mut splits = splits.into_iter().peekable();
        let mut i = 0;
        expand_in_place(stmts, |stmt, out| {
            match splits.next_if(|(at, _)| *at == i) {
                Some((_, parts)) => out.extend(parts),
                None => out.push(stmt),
            }
            out_lent.push(lent[i].take());
            out_lent.resize_with(out_lent.len() + out.len() - 1, || None);
            out_blocks.resize(out_blocks.len() + out.len(), blocks[i]);
            // A part of a split piece is still that piece's branch.
            out_groups.resize(out_groups.len() + out.len(), groups[i]);
            if let Some(e) = &eligible {
                out_eligible.resize(out_eligible.len() + out.len(), e[i]);
            }
            i += 1;
        });
        *blocks = out_blocks;
        *groups = out_groups;
        lent = out_lent;
        if let Some(e) = eligible.as_mut() {
            **e = out_eligible;
        }
    }
}

/// Whether `a` reads its destination within `[lo, hi]`: split, a later part
/// would read what an earlier one just wrote.
pub(super) fn reads_written_window(a: &sir::AssignStatement, lo: usize, hi: usize) -> bool {
    let mut reads = Vec::new();
    a.expr.gather_reads_with_ranges(&mut reads);
    let mut ranges = Vec::new();
    a.expr.gather_dynamic_read_ranges(&mut ranges);
    dynamic_ranges_contain(&ranges, a.dst)
        || reads.iter().any(|&(off, range)| {
            off == a.dst && range.is_none_or(|(rhi, rlo)| rlo <= hi && lo <= rhi)
        })
}

/// A variable leaf of a bit-parallel expression.
pub(super) struct BitParallelSource {
    pub(super) var: VarOffset,
    /// Where bit 0 of the leaf sits in `var`: a leaf may be a SLICE.
    pub(super) base: usize,
    /// Where bit 0 of the leaf sits in the value: a leaf may be one element
    /// of a concatenation.
    pub(super) at: usize,
    pub(super) width: usize,
}

/// Every variable a bit-parallel expression reads, with where it sits in both
/// the variable and the value: its cuts need translating into the
/// expression's coordinates before they can be used.  Reading the same
/// windows [`sir::Expression::bit_parallel_window`] uses keeps the two in
/// step.
pub(super) fn bit_parallel_sources(
    expr: &sir::Expression,
    at: usize,
    out: &mut Vec<BitParallelSource>,
) -> bool {
    let width = expr.width();
    match expr {
        sir::Expression::Variable {
            var_offset,
            select,
            dynamic_select: None,
            width: w,
            var_full_width,
            ..
        } => {
            let base = match select {
                None if w == var_full_width => 0,
                Some((shi, slo)) if shi >= slo && *w == shi - slo + 1 => *slo,
                _ => return false,
            };
            out.push(BitParallelSource {
                var: *var_offset,
                base,
                at,
                width,
            });
            true
        }
        // A constant reads nothing, so it offers no cut and imposes none.
        sir::Expression::Value { value, .. } => value.width() == width,
        sir::Expression::Unary {
            op: Op::BitNot, x, ..
        } => x.width() == width && bit_parallel_sources(x, at, out),
        sir::Expression::Binary {
            x,
            op: Op::BitAnd | Op::BitOr | Op::BitXor | Op::BitXnor,
            y,
            ..
        } => {
            x.width() == width
                && y.width() == width
                && bit_parallel_sources(x, at, out)
                && bit_parallel_sources(y, at, out)
        }
        // A cast keeps the bits of its operand in place: a truncation drops
        // the ones above the result, a zero extension reads nothing above the
        // operand.  A sign extension reads the top bit of the operand into
        // every bit above it, so it is not bit-parallel.
        sir::Expression::Resize { x, sign_extend, .. } => {
            if *sign_extend && width > x.width() {
                return false;
            }
            let mut inner = Vec::new();
            if !bit_parallel_sources(x, at, &mut inner) {
                return false;
            }
            let top = at + width;
            out.extend(inner.into_iter().filter(|s| s.at < top).map(|mut s| {
                s.width = s.width.min(top - s.at);
                s
            }));
            true
        }
        // A child instance reads a variable split into parts as the
        // concatenation of them, so an operator over it sees one.
        sir::Expression::Concatenation { elements, .. } => {
            let total: usize = elements.iter().map(|(_, r, w)| r * w).sum();
            if total != width {
                return false;
            }
            // Elements are most-significant first.
            let mut hi = at + width;
            for (expr, repeat, w) in elements {
                for _ in 0..*repeat {
                    hi -= w;
                    if expr.width() != *w || !bit_parallel_sources(expr, hi, out) {
                        return false;
                    }
                }
            }
            true
        }
        // The condition is scalar: every window reads it whole, so it offers no
        // cut and imposes none.  Only the arms carry bits across.
        sir::Expression::Ternary {
            true_expr,
            false_expr,
            ..
        } => {
            true_expr.width() == width
                && false_expr.width() == width
                && bit_parallel_sources(true_expr, at, out)
                && bit_parallel_sources(false_expr, at, out)
        }
        _ => false,
    }
}

/// The parts one statement splits into per source write when it copies
/// bit-parallel data, or `None` to keep it whole: the parts tile the
/// destination window and each names the matching window of every operand, so
/// the value is identical.
///
/// The window need not be the whole variable on either side.  An instance in a
/// generate loop drives one ELEMENT of a bundle array, so its boundary copy is
/// a slice; refusing those left every bit of one bundle reading as if it
/// depended on every bit of the other, which closes a ring through a
/// request/response pair no wire connects.
fn split_one_copy(
    stmt: &sir::Statement,
    bounds: &HashMap<VarOffset, Option<Vec<usize>>>,
    max_parts: usize,
) -> Option<Vec<sir::Statement>> {
    let sir::Statement::Assign(a) = stmt else {
        return None;
    };
    // Where bit 0 of the value sits in the destination, and how wide it is.
    let (dst_base, width) = match a.select {
        None => (0, a.dst_width),
        Some((hi, lo)) if hi >= lo => (lo, hi - lo + 1),
        Some(_) => return None,
    };
    if a.dynamic_select.is_some() || a.rhs_select.is_some() || a.expr.width() != width {
        return None;
    }
    let mut sources: Vec<BitParallelSource> = Vec::new();
    if !bit_parallel_sources(&a.expr, 0, &mut sources) {
        return None;
    }
    // A move between disjoint parts of one variable welds them like any copy.
    if reads_written_window(a, dst_base, dst_base + width - 1) {
        return None;
    }
    // A written source cuts the value where it starts and ends, which is where
    // an element of a concatenation does.  One written with unknown bits
    // contributes no cut inside it, but it does not stop the others from
    // cutting: each part still reads it whole, so the dependency it carries
    // is unchanged.
    let mut cuts: Vec<usize> = vec![0, width];
    for src in &sources {
        let Some(known) = bounds.get(&src.var) else {
            continue;
        };
        cuts.push(src.at);
        cuts.push(src.at + src.width);
        if let Some(known) = known {
            // Boundaries are in the source variable's coordinates; a boundary
            // outside the window read is not a cut of this copy.
            cuts.extend(
                known
                    .iter()
                    .filter_map(|b| b.checked_sub(src.base))
                    .filter(|b| *b <= src.width)
                    .map(|b| b + src.at),
            );
        }
    }
    cuts.sort_unstable();
    cuts.dedup();
    if !(3..=max_parts.saturating_add(1)).contains(&cuts.len()) {
        return None;
    }
    let mut parts: Vec<sir::Statement> = Vec::with_capacity(cuts.len() - 1);
    for w in cuts.windows(2) {
        let (lo, hi) = (w[0], w[1] - 1);
        let Some(expr) = a.expr.bit_parallel_window(hi, lo) else {
            // `bit_parallel_sources` accepted it, so this cannot happen; keep
            // the statement whole rather than emit a partial tiling.
            return None;
        };
        parts.push(sir::Statement::Assign(sir::AssignStatement {
            dst: a.dst,
            dst_width: a.dst_width,
            select: Some((dst_base + hi, dst_base + lo)),
            dynamic_select: None,
            rhs_select: None,
            expr,
            dst_ff_current_offset: a.dst_ff_current_offset,
            comb_direct: a.comb_direct,
            token: a.token,
        }));
    }
    Some(parts)
}

/// Split one `if` into an `if` per independently-written variable set.
///
/// One node here, two independently scheduled assignments in SV: a feedback
/// through either closes a cycle the design does not have.  Write sets that
/// intersect stay together, and a split a read would be reordered across is
/// not taken.
fn split_if_by_write_set(
    x: sir::IfStatement,
    out: &mut Vec<sir::Statement>,
    deep: bool,
    cut: bool,
) {
    let mut x = sir::IfStatement {
        cond: x.cond,
        true_side: split_body(x.true_side, deep, cut),
        false_side: split_body(x.false_side, deep, cut),
    };
    let uncut = cut.then(|| (x.true_side.clone(), x.false_side.clone()));
    if cut {
        cut_at_shared_bounds(&mut [&mut x.true_side, &mut x.false_side]);
    }
    let arm_count = x.true_side.len() + x.false_side.len();
    if arm_count < 2 {
        out.push(sir::Statement::If(x));
        return;
    }
    let (ids, count) = group_by_write_set(x.true_side.iter().chain(x.false_side.iter()), deep);
    let guards: Vec<&sir::Expression> = x.cond.iter().collect();
    let order = (count > 1)
        .then(|| group_emission_order(&guards, &[&x.true_side, &x.false_side], &ids, count))
        .flatten();
    drop(guards);
    let Some(order) = order else {
        // One group: splitting would only duplicate the condition, and the
        // cut parts would only cost settles.
        if let Some((true_side, false_side)) = uncut {
            x.true_side = true_side;
            x.false_side = false_side;
        }
        out.push(sir::Statement::If(x));
        return;
    };

    let mut sides: Vec<(Vec<sir::Statement>, Vec<sir::Statement>)> =
        vec![Default::default(); count];
    let true_count = x.true_side.len();
    for (i, stmt) in x.true_side.into_iter().chain(x.false_side).enumerate() {
        if i < true_count {
            sides[ids[i]].0.push(stmt);
        } else {
            sides[ids[i]].1.push(stmt);
        }
    }
    for g in order {
        let (true_side, false_side) = std::mem::take(&mut sides[g]);
        out.push(sir::Statement::If(sir::IfStatement {
            cond: x.cond.clone(),
            true_side,
            false_side,
        }));
    }
}

/// Cut each top-level assign in `bodies` at the bounds of every other write of
/// its destination there: an arm writing a variable whole would otherwise put
/// the parts another arm writes into one write set.  A nested conditional is
/// not cut, so one writing the variable whole still welds them.
fn cut_at_shared_bounds(bodies: &mut [&mut Vec<sir::Statement>]) {
    let mut cuts: HashMap<VarOffset, Vec<usize>> = HashMap::default();
    let mut outs = Vec::new();
    for stmt in bodies.iter().flat_map(|b| b.iter()) {
        outs.clear();
        gather_bit_aware_outputs(stmt, &mut outs);
        for &(off, range) in &outs {
            if let Some((hi, lo)) = range {
                let c = cuts.entry(off).or_default();
                c.push(lo);
                c.push(hi + 1);
            }
        }
    }
    if cuts.is_empty() {
        return;
    }
    for c in cuts.values_mut() {
        c.sort_unstable();
        c.dedup();
    }
    for body in bodies.iter_mut() {
        expand_in_place(body, |stmt, out| match stmt {
            sir::Statement::Assign(a) => cut_assign(a, &cuts, out),
            other => out.push(other),
        });
    }
}

fn cut_assign(
    a: sir::AssignStatement,
    cuts: &HashMap<VarOffset, Vec<usize>>,
    out: &mut Vec<sir::Statement>,
) {
    let (base, width) = match a.select {
        None => (0, a.dst_width),
        Some((hi, lo)) if hi >= lo => (lo, hi - lo + 1),
        Some(_) => (0, 0),
    };
    let at: &[usize] = match cuts.get(&a.dst) {
        Some(c) if width > 0 => {
            let from = c.partition_point(|&x| x <= base);
            let to = c.partition_point(|&x| x < base + width);
            &c[from..to]
        }
        _ => &[],
    };
    if at.is_empty()
        || at.len() >= SPECULATIVE_MAX_PARTS
        || a.dynamic_select.is_some()
        || a.rhs_select.is_some()
        || reads_written_window(&a, base, base + width - 1)
    {
        out.push(sir::Statement::Assign(a));
        return;
    }
    // Only the store fits a literal to the destination; fit it here to slice
    // it, where the result is certain: the store keeps the low bits of a
    // wider literal and zero-extends an unsigned narrower one.
    let mut expr = a.expr.clone();
    sir::size_literal_rhs(&mut expr, a.select, None, a.dst_width);
    if let sir::Expression::Value {
        value,
        width: w,
        expr_context,
    } = &mut expr
        && (*w > width || (*w < width && !value.signed()))
        && value.width() == *w
    {
        *value = if *w > width {
            value.select(width - 1, 0)
        } else {
            value.expand(width, false).into_owned()
        };
        *w = width;
        *expr_context = sir::ExpressionContext {
            width,
            signed: false,
        };
    }
    if expr.width() != width {
        out.push(sir::Statement::Assign(a));
        return;
    }
    let bounds: Vec<usize> = std::iter::once(base)
        .chain(at.iter().copied())
        .chain(std::iter::once(base + width))
        .collect();
    let mut parts = Vec::with_capacity(bounds.len() - 1);
    for w in bounds.windows(2) {
        let (lo, hi) = (w[0], w[1] - 1);
        let Some(part) = expr.bit_parallel_window(hi - base, lo - base) else {
            out.push(sir::Statement::Assign(a));
            return;
        };
        parts.push(sir::Statement::Assign(sir::AssignStatement {
            select: Some((hi, lo)),
            expr: part,
            ..a.clone()
        }));
    }
    out.extend(parts);
}

/// `split_if_by_write_set` for a `case`; a whole `always_comb` lowered to one
/// of these is a single node, so the cycle it closes is per BLOCK.
///
/// Only the bodies are partitioned — every group keeps every arm and its
/// condition — so which arm fires and what an unwritten variable holds are
/// unchanged.
fn split_case_by_write_set(
    x: sir::CaseStatement,
    out: &mut Vec<sir::Statement>,
    deep: bool,
    cut: bool,
) {
    let mut x = sir::CaseStatement {
        arms: x
            .arms
            .into_iter()
            .map(|a| sir::CaseArm {
                cond: a.cond,
                body: split_body(a.body, deep, cut),
            })
            .collect(),
        default: split_body(x.default, deep, cut),
    };
    let uncut = cut.then(|| {
        (
            x.arms.iter().map(|a| a.body.clone()).collect::<Vec<_>>(),
            x.default.clone(),
        )
    });
    if cut {
        let mut bodies: Vec<&mut Vec<sir::Statement>> =
            x.arms.iter_mut().map(|a| &mut a.body).collect();
        bodies.push(&mut x.default);
        cut_at_shared_bounds(&mut bodies);
    }
    let stmt_count: usize = x.arms.iter().map(|a| a.body.len()).sum::<usize>() + x.default.len();
    if stmt_count < 2 {
        out.push(sir::Statement::Case(x));
        return;
    }
    let (ids, count) = group_by_write_set(
        x.arms
            .iter()
            .flat_map(|a| a.body.iter())
            .chain(x.default.iter()),
        deep,
    );
    let guards: Vec<&sir::Expression> = x.arms.iter().map(|a| &a.cond).collect();
    let bodies: Vec<&[sir::Statement]> = x
        .arms
        .iter()
        .map(|a| a.body.as_slice())
        .chain(std::iter::once(x.default.as_slice()))
        .collect();
    let order = (count > 1)
        .then(|| group_emission_order(&guards, &bodies, &ids, count))
        .flatten();
    drop((guards, bodies));
    let Some(order) = order else {
        if let Some((arms, default)) = uncut {
            for (arm, body) in x.arms.iter_mut().zip(arms) {
                arm.body = body;
            }
            x.default = default;
        }
        out.push(sir::Statement::Case(x));
        return;
    };

    let empty_arms: Vec<sir::CaseArm> = x
        .arms
        .iter()
        .map(|a| sir::CaseArm {
            cond: a.cond.clone(),
            body: Vec::new(),
        })
        .collect();
    let mut split: Vec<sir::CaseStatement> = (0..count)
        .map(|_| sir::CaseStatement {
            arms: empty_arms.clone(),
            default: Vec::new(),
        })
        .collect();
    let mut i = 0;
    for (a, arm) in x.arms.into_iter().enumerate() {
        for stmt in arm.body {
            split[ids[i]].arms[a].body.push(stmt);
            i += 1;
        }
    }
    for stmt in x.default {
        split[ids[i]].default.push(stmt);
        i += 1;
    }
    for g in order {
        out.push(sir::Statement::Case(std::mem::replace(
            &mut split[g],
            sir::CaseStatement {
                arms: Vec::new(),
                default: Vec::new(),
            },
        )));
    }
}

/// The elements a dynamic write covers but does not name: the dependency
/// model reports the first and last only, so an access to anything else in
/// `(lo, hi)` is invisible to every edge rule.
struct UnmodelledSpan {
    ff: bool,
    lo: isize,
    hi: isize,
    first: isize,
    last: isize,
}

impl UnmodelledSpan {
    fn covers(&self, key: &VarOffset) -> bool {
        let raw = key.raw();
        key.is_ff() == self.ff
            && self.lo < raw
            && raw < self.hi
            && raw != self.first
            && raw != self.last
    }
}

/// Every span in `stmt` a dynamic write covers over more elements than the two
/// the dependency model names.
fn unmodelled_spans(stmt: &sir::Statement, out: &mut Vec<UnmodelledSpan>) {
    match stmt {
        sir::Statement::AssignDynamic(x) if x.dst_num_elements > 2 => {
            let first = x.dst_base.raw();
            let last = first + x.dst_stride * (x.dst_num_elements as isize - 1);
            // The last element reaches past the offset that names it, and a
            // field inside it is an offset of its own; cover all of it.
            let width = x.dst_stride.unsigned_abs().max(x.dst_width.div_ceil(8)) as isize;
            out.push(UnmodelledSpan {
                ff: x.dst_base.is_ff(),
                lo: first.min(last),
                hi: first.max(last) + width,
                first,
                last,
            });
        }
        sir::Statement::If(x) => {
            for s in x.true_side.iter().chain(&x.false_side) {
                unmodelled_spans(s, out);
            }
        }
        sir::Statement::Case(x) => {
            for s in x
                .arms
                .iter()
                .flat_map(|arm| arm.body.iter())
                .chain(&x.default)
            {
                unmodelled_spans(s, out);
            }
        }
        sir::Statement::For(x) => {
            for s in &x.body {
                unmodelled_spans(s, out);
            }
        }
        sir::Statement::SequentialBlock(body) | sir::Statement::Gated(_, body) => {
            for s in body {
                unmodelled_spans(s, out);
            }
        }
        sir::Statement::TemplateCall(cb) => {
            for s in cb.originals().iter() {
                unmodelled_spans(s, out);
            }
        }
        _ => {}
    }
}

/// The blocks the per-branch phase must emit whole, or `None` when no set of
/// blocks covers the hazard.  A write from another block has nothing to bind
/// to -- hence `None`.
pub(crate) fn blocks_to_keep_in_source_order(unsplit: &[sir::Statement]) -> Option<HashSet<usize>> {
    // Sorted by `lo` with the running maximum of `hi`, so an offset visits
    // only the spans that can still reach it: one array with a dynamic write
    // must not make every offset in the scope walk the whole list.
    let mut spans: Vec<(usize, UnmodelledSpan)> = Vec::new();
    for (key, stmt) in unsplit.iter().enumerate() {
        let mut found = Vec::new();
        unmodelled_spans(stmt, &mut found);
        spans.extend(found.into_iter().map(|span| (key, span)));
    }
    if spans.is_empty() {
        return Some(HashSet::default());
    }
    spans.sort_unstable_by_key(|(_, span)| span.lo);
    let mut max_hi: Vec<isize> = Vec::with_capacity(spans.len());
    let mut running = isize::MIN;
    for (_, span) in &spans {
        running = running.max(span.hi);
        max_hi.push(running);
    }
    let covering = |key: &VarOffset, out: &mut Vec<usize>| {
        out.clear();
        let raw = key.raw();
        let mut i = spans.partition_point(|(_, span)| span.lo < raw);
        while i > 0 && max_hi[i - 1] > raw {
            i -= 1;
            if spans[i].1.covers(key) {
                out.push(i);
            }
        }
    };

    let mut whole: HashSet<usize> = HashSet::default();
    let mut covered_writes: HashSet<VarOffset> = HashSet::default();
    let mut inputs = vec![];
    let mut outputs = vec![];
    let mut hits = vec![];
    for (key, stmt) in unsplit.iter().enumerate() {
        inputs.clear();
        outputs.clear();
        stmt.gather_variable_offsets(&mut inputs, &mut outputs);
        for off in &outputs {
            covering(off, &mut hits);
            for &i in &hits {
                if spans[i].0 != key {
                    pass_diag_unmodelled_decline(off, "written outside the covering block");
                    return None;
                }
                whole.insert(spans[i].0);
                covered_writes.insert(*off);
            }
        }
    }
    for (key, stmt) in unsplit.iter().enumerate() {
        inputs.clear();
        outputs.clear();
        stmt.gather_variable_offsets(&mut inputs, &mut outputs);
        for off in &inputs {
            covering(off, &mut hits);
            for &i in &hits {
                if spans[i].0 != key && !covered_writes.contains(off) {
                    pass_diag_unmodelled_decline(off, "read with no writer to bind to");
                    return None;
                }
                whole.insert(spans[i].0);
            }
        }
    }
    Some(whole)
}

fn pass_diag_unmodelled_decline(key: &VarOffset, why: &str) {
    if Diag::Pass.on() {
        log::info!(
            "pass_diag: per-branch split declined: {key:?} sits between the elements a dynamic write names, {why}"
        );
    }
}

/// Unwrap compiled and sequential blocks into their own statements, leaving
/// the conditionals whole for [`split_by_branch`] to take apart per branch.
pub(crate) fn flatten_blocks(stmt: sir::Statement, out: &mut Vec<sir::Statement>) {
    match stmt {
        sir::Statement::SequentialBlock(body) | sir::Statement::Gated(_, body) => {
            for sub in body {
                flatten_blocks(sub, out);
            }
        }
        other => out.push(other),
    }
}

/// One node per branch (and per write set inside it).  Returns whether
/// anything split.  Each piece re-evaluates the guards it sits under, so
/// `guards_are_stable` must hold.
pub(crate) fn split_by_branch(stmt: sir::Statement, out: &mut Vec<sir::Statement>) -> bool {
    /// A piece keeps one guard per arm it sits behind, so the guards copied
    /// grow with the arm count times the statement count.  Bounded for the
    /// wide decoders where that product runs away; they schedule without this
    /// split anyway.
    const MAX_GUARD_COPIES: usize = 16384;

    // Whether the guards read the same values at every piece: absence from the
    // offset lists degrades to full width, so they are the coverage authority.
    fn guards_are_stable(guards: &[&sir::Expression], bodies: &[&[sir::Statement]]) -> bool {
        let accesses =
            AccessOffsets::collect_guarded(guards, bodies.iter().flat_map(|body| body.iter()));
        let mut guard_reads: HashSet<VarOffset> = HashSet::default();
        let mut ins = vec![];
        for guard in guards {
            ins.clear();
            guard.gather_variable_offsets(&mut ins);
            accesses.interior_guard_reads(guard, &mut ins);
            guard_reads.extend(ins.iter().copied().filter(|o| !o.is_ff()));
        }
        if guard_reads.is_empty() {
            return true;
        }
        let mut outs = vec![];
        for body in bodies {
            for stmt in *body {
                ins.clear();
                outs.clear();
                stmt.gather_variable_offsets(&mut ins, &mut outs);
                accesses.interior_writes(stmt, &mut outs);
                if outs.iter().any(|o| !o.is_ff() && guard_reads.contains(o)) {
                    return false;
                }
            }
        }
        true
    }

    // `stmts` grouped by write set and ordered by `group_emission_order`, or
    // `None` when no order over the groups honours the branch's own reads and
    // writes.
    fn grouped(
        guards: &[&sir::Expression],
        stmts: &[sir::Statement],
    ) -> Option<Vec<Vec<sir::Statement>>> {
        let (ids, count) = group_by_write_set(stmts.iter(), true);
        let order = (count > 1).then(|| group_emission_order(guards, &[stmts], &ids, count))??;
        let mut groups: Vec<Vec<sir::Statement>> = vec![Vec::new(); count];
        for (i, stmt) in stmts.iter().enumerate() {
            groups[ids[i]].push(stmt.clone());
        }
        Some(
            order
                .into_iter()
                .map(|g| std::mem::take(&mut groups[g]))
                .collect(),
        )
    }

    // One branch's statements as the pieces to emit for it: split further
    // where that is sound, otherwise the branch whole.
    fn branch_pieces(
        guards: &[&sir::Expression],
        body: &[sir::Statement],
    ) -> Vec<Vec<sir::Statement>> {
        if body.is_empty() {
            return Vec::new();
        }
        // Nested conditionals are pieces of their own before grouping, so a
        // loop running through one is reached too.
        let mut expanded: Vec<sir::Statement> = Vec::new();
        for stmt in body {
            split_by_branch(stmt.clone(), &mut expanded);
        }
        grouped(guards, &expanded).unwrap_or_else(|| vec![expanded])
    }

    match stmt {
        sir::Statement::Case(x) => {
            let guards: Vec<&sir::Expression> = x.arms.iter().map(|a| &a.cond).collect();
            let bodies: Vec<&[sir::Statement]> = x
                .arms
                .iter()
                .map(|a| a.body.as_slice())
                .chain(std::iter::once(x.default.as_slice()))
                .collect();
            if !guards_are_stable(&guards, &bodies) {
                drop((guards, bodies));
                out.push(sir::Statement::Case(x));
                return false;
            }
            drop(bodies);
            // Branch index `arms.len()` is the default.
            let pieces: Vec<(usize, Vec<sir::Statement>)> = x
                .arms
                .iter()
                .map(|a| a.body.as_slice())
                .chain(std::iter::once(x.default.as_slice()))
                .enumerate()
                .flat_map(|(b, body)| {
                    branch_pieces(&guards, body)
                        .into_iter()
                        .map(move |piece| (b, piece))
                })
                .collect();
            drop(guards);
            let guard_copies: usize = pieces.iter().map(|(b, _)| (*b + 1).min(x.arms.len())).sum();
            if pieces.len() < 2 || guard_copies > MAX_GUARD_COPIES {
                if guard_copies > MAX_GUARD_COPIES && Diag::Pass.on() {
                    log::info!(
                        "pass_diag: case of {} arms left unsplit ({guard_copies} guard copies, bound {MAX_GUARD_COPIES})",
                        x.arms.len()
                    );
                }
                out.push(sir::Statement::Case(x));
                return false;
            }
            for (b, body) in pieces {
                let is_default = b == x.arms.len();
                let kept = if is_default { x.arms.len() } else { b + 1 };
                let mut arms: Vec<sir::CaseArm> = x.arms[..kept]
                    .iter()
                    .map(|a| sir::CaseArm {
                        cond: a.cond.clone(),
                        body: Vec::new(),
                    })
                    .collect();
                let default = if is_default {
                    body
                } else {
                    arms[b].body = body;
                    Vec::new()
                };
                out.push(sir::Statement::Case(sir::CaseStatement { arms, default }));
            }
            true
        }
        sir::Statement::If(x) if x.cond.is_some() => {
            let guards: Vec<&sir::Expression> = x.cond.iter().collect();
            if !guards_are_stable(&guards, &[&x.true_side, &x.false_side]) {
                drop(guards);
                out.push(sir::Statement::If(x));
                return false;
            }
            let true_pieces = branch_pieces(&guards, &x.true_side);
            let false_pieces = branch_pieces(&guards, &x.false_side);
            drop(guards);
            if true_pieces.len() + false_pieces.len() < 2 {
                out.push(sir::Statement::If(x));
                return false;
            }
            for (true_side, false_side) in true_pieces
                .into_iter()
                .map(|piece| (piece, Vec::new()))
                .chain(false_pieces.into_iter().map(|piece| (Vec::new(), piece)))
            {
                out.push(sir::Statement::If(sir::IfStatement {
                    cond: x.cond.clone(),
                    true_side,
                    false_side,
                }));
            }
            true
        }
        // Not a conditional: apply the deep split anyway, since this phase
        // starts from the unsplit blocks.
        other => {
            split_nested(other, out, true, false);
            false
        }
    }
}

/// [`split_by_branch`] pieces of `stmt`, tagged with the branch each keeps
/// (`0` = not a branch).  Only tagged where the split really was per-branch.
pub(crate) fn split_tagged_by_branch(
    stmt: &sir::Statement,
    out: &mut Vec<sir::Statement>,
    tags: &mut Vec<usize>,
) {
    let first = out.len();
    let conditional = match stmt {
        sir::Statement::Case(_) => true,
        sir::Statement::If(x) => x.cond.is_some(),
        _ => false,
    };
    let split = split_by_branch(stmt.clone(), out);
    for piece in &out[first..] {
        tags.push(match piece {
            _ if !split || !conditional => 0,
            // Branch `arms.len()` is the default, as in `split_by_branch`.
            sir::Statement::Case(x) if !x.default.is_empty() => x.arms.len() + 1,
            sir::Statement::Case(x) => x
                .arms
                .iter()
                .position(|arm| !arm.body.is_empty())
                .map_or(0, |b| b + 1),
            sir::Statement::If(x) if !x.true_side.is_empty() => 1,
            sir::Statement::If(x) if !x.false_side.is_empty() => 2,
            _ => 0,
        });
    }
}
