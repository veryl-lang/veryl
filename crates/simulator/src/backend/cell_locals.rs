//! The comb variables a dataflow cell keeps in registers.
//!
//! A comb scalar written and read only within one cell need not go through
//! `comb_values`: only this analysis, which sees every reader, can tell, as
//! the cell's own code stores to a buffer anything may read.  It must be
//! written by one top-level unconditional full-width assignment of at most 64
//! bits, read in that cell alone, and not blocked: read by an event, part of
//! a runtime-indexed array, or visible outside (see `LocalizeInfo`).

use crate::ir::opt::dataflow::DataflowPlan;
use crate::ir::plan::planned::LocalizeInfo;
use crate::ir::{VarOffset, native_bytes, sir};
use crate::{HashMap, HashSet};
use std::sync::atomic::{AtomicBool, Ordering};
use veryl_analyzer::value::{Value, ValueU64};

/// Set by [`force_disable`], and never cleared.
static FORCED_OFF: AtomicBool = AtomicBool::new(false);

/// Whether cells keep variables in registers: on unless a caller turned it
/// off for the process.
pub fn enabled() -> bool {
    !FORCED_OFF.load(Ordering::Relaxed) && crate::backend::native::enabled()
}

/// Turns it off for this process, for good.
///
/// The `comb_values` bytes of a variable kept in a register hold a stale
/// value.  Nothing in the simulation reads them, but a waveform dump shows
/// them.  Call before analysis: the blocked bytes are computed during conv.
pub fn force_disable() {
    FORCED_OFF.store(true, Ordering::Relaxed);
}

#[derive(Default)]
struct LocalAnalysis {
    /// off -> Some(chunk) while every write so far is a clean top-level full
    /// scalar Assign in that one chunk; None once disqualified.
    write_chunk: HashMap<isize, Option<usize>>,
    /// Disqualified offsets (conditional / partial / wide / dynamic / array /
    /// TemplateCall-touched write).
    bad: HashSet<isize>,
    /// off -> Some(chunk) while read in one chunk only; None if read in 2+.
    read_chunk: HashMap<isize, Option<usize>>,
    /// Offsets read before their (only) write in schedule order: the reader
    /// consumes the PREVIOUS settle's value from `comb_values` (a certified
    /// backward edge), which a fresh zero-initialized local cannot supply.
    read_before_write: HashSet<isize>,
    /// off -> native storage byte width (for the array-range test and the
    /// stale bytes the dataflow CHECK skips).
    width: HashMap<isize, usize>,
}

impl LocalAnalysis {
    fn note_read(&mut self, off: isize, i: usize) {
        if !self.write_chunk.contains_key(&off) {
            self.read_before_write.insert(off);
        }
        match self.read_chunk.get(&off) {
            None => {
                self.read_chunk.insert(off, Some(i));
            }
            Some(Some(k)) if *k != i => {
                self.read_chunk.insert(off, None);
            }
            _ => {}
        }
    }

    fn walk_reads(&mut self, e: &sir::Expression, i: usize) {
        match e {
            sir::Expression::HierVariable(_) => {
                unreachable!("hierarchical reference must be resolved by resolve_hier_refs first")
            }
            sir::Expression::Variable {
                var_offset,
                dynamic_select,
                ..
            } => {
                if let VarOffset::Comb(o) = var_offset {
                    self.note_read(*o, i);
                }
                if let Some(ds) = dynamic_select {
                    self.walk_reads(&ds.index_expr, i);
                }
            }
            sir::Expression::Value { .. } => {}
            sir::Expression::Unary { x, .. } | sir::Expression::Resize { x, .. } => {
                self.walk_reads(x, i)
            }
            sir::Expression::StringBytes {
                x, dynamic_select, ..
            } => {
                self.walk_reads(x, i);
                if let Some(d) = dynamic_select {
                    self.walk_reads(&d.index_expr, i);
                }
            }
            sir::Expression::String { op, .. } => {
                for x in op.children() {
                    self.walk_reads(x, i);
                }
            }
            sir::Expression::Binary { x, y, .. } => {
                self.walk_reads(x, i);
                self.walk_reads(y, i);
            }
            sir::Expression::Concatenation { elements, .. } => {
                for (e, _, _) in elements {
                    self.walk_reads(e, i);
                }
            }
            sir::Expression::Ternary {
                cond,
                true_expr,
                false_expr,
                ..
            } => {
                self.walk_reads(cond, i);
                self.walk_reads(true_expr, i);
                self.walk_reads(false_expr, i);
            }
            sir::Expression::DynamicVariable {
                index_expr,
                dynamic_select,
                ..
            } => {
                // The array base/elements are covered by the blocklist (the
                // module-level pass records every runtime-indexed range); only
                // the index sub-expression carries localizable scalar reads.
                self.walk_reads(index_expr, i);
                if let Some(ds) = dynamic_select {
                    self.walk_reads(&ds.index_expr, i);
                }
            }
        }
    }

    fn disqualify(&mut self, off: isize) {
        self.bad.insert(off);
        self.write_chunk.insert(off, None);
    }

    /// Mark every comb offset mentioned (read or write) in a TemplateCall as
    /// unsafe: the template's code reads and writes comb_values directly,
    /// bypassing any local.
    fn poison(&mut self, s: &sir::Statement) {
        match s {
            sir::Statement::Assign(a) => {
                self.poison_expr(&a.expr);
                if let VarOffset::Comb(o) = a.dst {
                    self.bad.insert(o);
                }
            }
            sir::Statement::AssignDynamic(a) => {
                self.poison_expr(&a.dst_index_expr);
                self.poison_expr(&a.expr);
                if let VarOffset::Comb(o) = a.dst_base {
                    self.bad.insert(o);
                }
            }
            sir::Statement::If(x) => {
                if let Some(c) = &x.cond {
                    self.poison_expr(c);
                }
                for s in &x.true_side {
                    self.poison(s);
                }
                for s in &x.false_side {
                    self.poison(s);
                }
            }
            sir::Statement::Case(x) => {
                for arm in &x.arms {
                    self.poison_expr(&arm.cond);
                    for s in &arm.body {
                        self.poison(s);
                    }
                }
                for s in &x.default {
                    self.poison(s);
                }
            }
            sir::Statement::For(x) => {
                if let VarOffset::Comb(o) = x.var_offset {
                    self.bad.insert(o);
                }
                for s in &x.body {
                    self.poison(s);
                }
            }
            sir::Statement::SequentialBlock(b) | sir::Statement::Gated(_, b) => {
                for s in b {
                    self.poison(s);
                }
            }
            // A template class reaches the parent's comb only through its
            // ports; its body's other offsets belong to its own partition.
            sir::Statement::TemplateCall(x) => {
                for o in x.input_offsets.iter().chain(&x.output_offsets) {
                    if let VarOffset::Comb(o) = o {
                        self.bad.insert(*o);
                    }
                }
            }
            sir::Statement::SystemFunctionCall(_)
            | sir::Statement::TbMethodCall { .. }
            | sir::Statement::Break => {}
            &sir::Statement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            &sir::Statement::HierEvents(_) => {
                unreachable!("template events are expanded by expand_hier_events")
            }
        }
    }

    fn poison_expr(&mut self, e: &sir::Expression) {
        match e {
            sir::Expression::HierVariable(_) => {
                unreachable!("hierarchical reference must be resolved by resolve_hier_refs first")
            }
            sir::Expression::Variable { var_offset, .. } => {
                if let VarOffset::Comb(o) = var_offset {
                    self.bad.insert(*o);
                }
            }
            sir::Expression::Value { .. } => {}
            sir::Expression::Unary { x, .. } | sir::Expression::Resize { x, .. } => {
                self.poison_expr(x)
            }
            sir::Expression::StringBytes {
                x, dynamic_select, ..
            } => {
                self.poison_expr(x);
                if let Some(d) = dynamic_select {
                    self.poison_expr(&d.index_expr);
                }
            }
            sir::Expression::String { op, .. } => {
                for x in op.children() {
                    self.poison_expr(x);
                }
            }
            sir::Expression::Binary { x, y, .. } => {
                self.poison_expr(x);
                self.poison_expr(y);
            }
            sir::Expression::Concatenation { elements, .. } => {
                for (e, _, _) in elements {
                    self.poison_expr(e);
                }
            }
            sir::Expression::Ternary {
                cond,
                true_expr,
                false_expr,
                ..
            } => {
                self.poison_expr(cond);
                self.poison_expr(true_expr);
                self.poison_expr(false_expr);
            }
            sir::Expression::DynamicVariable {
                base_offset,
                index_expr,
                ..
            } => {
                if let VarOffset::Comb(o) = base_offset {
                    self.bad.insert(*o);
                }
                self.poison_expr(index_expr);
            }
        }
    }

    fn walk_stmt(&mut self, s: &sir::Statement, i: usize, top: bool) {
        match s {
            sir::Statement::Assign(a) => {
                self.walk_reads(&a.expr, i);
                if let Some(ds) = &a.dynamic_select {
                    self.walk_reads(&ds.index_expr, i);
                }
                if let VarOffset::Comb(o) = a.dst {
                    let clean = top
                        && a.select.is_none()
                        && a.dynamic_select.is_none()
                        && a.rhs_select.is_none()
                        && a.dst_width > 0
                        && a.dst_width <= 64;
                    if clean && !self.bad.contains(&o) {
                        self.width.insert(o, native_bytes(a.dst_width));
                        match self.write_chunk.get(&o) {
                            None => {
                                self.write_chunk.insert(o, Some(i));
                            }
                            Some(Some(k)) if *k == i => {}
                            Some(Some(_)) => {
                                self.disqualify(o);
                            }
                            Some(None) => {}
                        }
                    } else {
                        // Conditional (top == false), partial, wide, or dynamic
                        // write — never localize (latch / overlap hazard).
                        self.disqualify(o);
                    }
                }
            }
            sir::Statement::AssignDynamic(a) => {
                self.walk_reads(&a.dst_index_expr, i);
                self.walk_reads(&a.expr, i);
                if let Some(ds) = &a.dynamic_select {
                    self.walk_reads(&ds.index_expr, i);
                }
                if let VarOffset::Comb(o) = a.dst_base {
                    self.disqualify(o);
                }
            }
            sir::Statement::If(x) => {
                // A folded condition preserves the enclosing block's write guarantee.
                let taken = match &x.cond {
                    None => Some(false),
                    Some(sir::Expression::Value {
                        value: Value::U64(v),
                        width,
                        ..
                    }) if v.width > 0 && v.mask_xz == 0 && (1..=64).contains(width) => {
                        Some(v.payload & ValueU64::gen_mask(*width) != 0)
                    }
                    _ => None,
                };
                if let Some(taken) = taken {
                    for stmt in if taken { &x.true_side } else { &x.false_side } {
                        self.walk_stmt(stmt, i, top);
                    }
                    return;
                }
                if let Some(c) = &x.cond {
                    self.walk_reads(c, i);
                }
                for s in &x.true_side {
                    self.walk_stmt(s, i, false);
                }
                for s in &x.false_side {
                    self.walk_stmt(s, i, false);
                }
            }
            sir::Statement::Case(x) => {
                // Arm bodies / default run conditionally, like an `If` branch,
                // so their writes are never top-level localizable.
                for arm in &x.arms {
                    self.walk_reads(&arm.cond, i);
                    for s in &arm.body {
                        self.walk_stmt(s, i, false);
                    }
                }
                for s in &x.default {
                    self.walk_stmt(s, i, false);
                }
            }
            sir::Statement::For(x) => {
                if let VarOffset::Comb(o) = x.var_offset {
                    self.disqualify(o);
                }
                let (start, end) = match &x.range {
                    sir::ForRange::Forward { start, end, .. }
                    | sir::ForRange::Reverse { start, end, .. }
                    | sir::ForRange::Stepped { start, end, .. } => (start, end),
                };
                for b in [start, end] {
                    if let sir::ForBound::Dynamic(e) = b {
                        self.walk_reads(e, i);
                    }
                }
                for s in &x.body {
                    self.walk_stmt(s, i, false);
                }
            }
            sir::Statement::SequentialBlock(body) | sir::Statement::Gated(_, body) => {
                // Unconditional grouping — preserve the incoming `top`.
                for s in body {
                    self.walk_stmt(s, i, top);
                }
            }
            sir::Statement::SystemFunctionCall(x) => match x {
                sir::SystemFunctionCall::Display { args, .. }
                | sir::SystemFunctionCall::Write { args, .. } => {
                    for a in args {
                        self.walk_reads(a, i);
                    }
                }
                sir::SystemFunctionCall::Assert {
                    condition, args, ..
                } => {
                    self.walk_reads(condition, i);
                    for a in args {
                        self.walk_reads(a, i);
                    }
                }
                sir::SystemFunctionCall::Readmemh { .. } | sir::SystemFunctionCall::Finish => {}
            },
            sir::Statement::TemplateCall(_) => {
                self.poison(s);
            }
            sir::Statement::TbMethodCall { .. } | sir::Statement::Break => {}
            &sir::Statement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            &sir::Statement::HierEvents(_) => {
                unreachable!("template events are expanded by expand_hier_events")
            }
        }
    }
}

/// Whether the `w` bytes at comb offset `off` meet a localize range: an
/// element of a strided array, or with stride 1 any byte of a byte range.
fn range_hit((base, num, stride): (isize, usize, isize), off: isize, w: usize) -> bool {
    if stride == 0 || num == 0 {
        return false;
    }
    if stride == 1 {
        return off < base + num as isize && base < off + w.max(1) as isize;
    }
    let delta = off - base;
    delta >= 0 && delta % stride == 0 && (delta / stride) < num as isize
}

/// `range_hit` over many ranges: sorted by base, with the running
/// maximum end, so a query visits only the ranges whose span can meet it.
struct RangeIndex {
    ranges: Vec<(isize, usize, isize)>,
    max_end: Vec<isize>,
}

impl RangeIndex {
    fn new(ranges: &[(isize, usize, isize)]) -> Self {
        let mut ranges: Vec<_> = ranges
            .iter()
            .copied()
            .filter(|&(_, num, stride)| stride > 0 && num > 0)
            .collect();
        ranges.sort_unstable_by_key(|r| r.0);
        let mut end = isize::MIN;
        let max_end = ranges
            .iter()
            .map(|&(base, num, stride)| {
                end = end.max(base + num as isize * stride);
                end
            })
            .collect();
        Self { ranges, max_end }
    }

    fn hit(&self, off: isize, w: usize) -> bool {
        let upto = self
            .ranges
            .partition_point(|r| r.0 < off + w.max(1) as isize);
        (0..upto)
            .rev()
            .take_while(|&j| self.max_end[j] > off)
            .any(|j| range_hit(self.ranges[j], off, w))
    }
}

/// The comb offsets each unit may keep in locals, with their widths: written
/// in the unit and read nowhere else.
fn local_sets_of(
    units: &[&[&sir::Statement]],
    (blocked, ranges): &LocalizeInfo,
) -> Vec<HashSet<(isize, usize)>> {
    let mut sets: Vec<HashSet<(isize, usize)>> = vec![HashSet::default(); units.len()];
    let ranges = RangeIndex::new(ranges);
    let mut a = LocalAnalysis::default();
    for (i, unit) in units.iter().enumerate() {
        for s in unit.iter() {
            a.walk_stmt(s, i, true);
        }
    }
    for (off, wc) in &a.write_chunk {
        let Some(i) = wc else { continue };
        let w = *a.width.get(off).unwrap_or(&8);
        if a.bad.contains(off)
            || a.read_before_write.contains(off)
            || blocked.contains(off)
            || ranges.hit(*off, w)
        {
            continue;
        }
        match a.read_chunk.get(off) {
            Some(Some(k)) if k == i => {}
            None => {}
            _ => continue,
        }
        sets[*i].insert((*off, w));
    }
    sets
}

/// A large cell is analyzed as parts of at most this many statements, which
/// bounds the variables alive at once.
const PART_LEN: usize = 128;

/// `(cell, statements)` per part, in cell order.
fn cell_parts<'a>(cells: &'a [Vec<&'a sir::Statement>]) -> Vec<(usize, &'a [&'a sir::Statement])> {
    cells
        .iter()
        .enumerate()
        .flat_map(|(k, c)| {
            if c.is_empty() {
                vec![(k, &c[..])]
            } else {
                c.chunks(PART_LEN).map(|p| (k, p)).collect()
            }
        })
        .collect()
}

/// Per cell of `plan`, the comb ranges `(offset, bytes)` it keeps in registers.
pub fn cell_locals(
    stmts: &[sir::Statement],
    plan: &DataflowPlan,
    info: &LocalizeInfo,
) -> Vec<Vec<(isize, usize)>> {
    let cells: Vec<Vec<&sir::Statement>> = plan
        .cells
        .iter()
        .map(|c| c.iter().map(|&i| &stmts[i as usize]).collect())
        .collect();
    let parts = cell_parts(&cells);
    let sets = local_sets_of(&parts.iter().map(|p| p.1).collect::<Vec<_>>(), info);
    let mut out = vec![Vec::new(); cells.len()];
    for ((k, _), set) in parts.iter().zip(sets) {
        out[*k].extend(set);
    }
    for v in &mut out {
        v.sort_unstable();
    }
    out
}

#[cfg(test)]
mod tests {
    // A variable wrongly kept in a register is a silent miscompile, so each
    // reason not to has a test of its own.
    use super::*;
    use veryl_parser::token_range::TokenRange;

    fn ctx(width: usize, signed: bool) -> sir::ExpressionContext {
        sir::ExpressionContext { width, signed }
    }

    fn val_u64(payload: u64, width: usize) -> Value {
        Value::U64(ValueU64 {
            payload,
            mask_xz: 0,
            width: width as u32,
            signed: false,
        })
    }

    pub(super) fn const_expr(payload: u64, width: usize) -> sir::Expression {
        sir::Expression::Value {
            value: val_u64(payload, width),
            width,
            expr_context: ctx(width, false),
        }
    }

    fn var_expr(var_offset: VarOffset, width: usize) -> sir::Expression {
        sir::Expression::Variable {
            var_offset,
            select: None,
            dynamic_select: None,
            width,
            var_full_width: width,
            expr_context: ctx(width, false),
        }
    }

    fn comb_assign(
        off: isize,
        width: usize,
        select: Option<(usize, usize)>,
        rhs: sir::Expression,
    ) -> sir::Statement {
        sir::Statement::Assign(sir::AssignStatement {
            dst: VarOffset::Comb(off),
            dst_width: width,
            select,
            dynamic_select: None,
            rhs_select: None,
            expr: rhs,
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: TokenRange::default(),
        })
    }

    fn localize_sets(
        chunks: &[&[sir::Statement]],
        blocklist: &[isize],
        ranges: &[(isize, usize, isize)],
    ) -> Vec<HashSet<isize>> {
        let info = (blocklist.iter().copied().collect(), ranges.to_vec());
        let units: Vec<Vec<&sir::Statement>> = chunks.iter().map(|c| c.iter().collect()).collect();
        let refs: Vec<&[&sir::Statement]> = units.iter().map(Vec::as_slice).collect();
        let sets = local_sets_of(&refs, &info);
        sets.into_iter()
            .map(|s| s.into_iter().map(|(off, _)| off).collect())
            .collect()
    }

    #[test]
    fn range_index_matches_a_linear_scan() {
        let ranges = [
            (100, 4, 8),
            (0, 16, 1),
            (40, 3, 0),
            (64, 0, 4),
            (90, 5, 2),
            (200, 10, 1),
            (96, 2, 16),
        ];
        let index = RangeIndex::new(&ranges);
        for off in -8..260 {
            for w in 0..10 {
                let linear = ranges.iter().any(|&r| range_hit(r, off, w));
                assert_eq!(index.hit(off, w), linear, "off {off} w {w}");
            }
        }
    }

    #[test]
    fn localize_happy_path() {
        // O is written by a clean top-level scalar Assign and read only in the
        // same cell, so a register can hold it.
        let c0 = vec![
            comb_assign(0x10, 32, None, const_expr(0, 32)),
            comb_assign(0x20, 32, None, var_expr(VarOffset::Comb(0x10), 32)),
        ];
        let sets = localize_sets(&[&c0], &[], &[]);
        assert!(
            sets[0].contains(&0x10),
            "single-cell scalar should localize"
        );
    }

    #[test]
    fn localize_skips_conditional_write() {
        // A write inside an `if` is conditional: the persisted comb_values byte
        // carries the latch/hold value when the branch is not taken, so it must
        // not be kept in a register.
        let c0 = vec![sir::Statement::If(sir::IfStatement {
            cond: Some(var_expr(VarOffset::Comb(0x40), 1)),
            true_side: vec![comb_assign(0x10, 32, None, const_expr(0, 32))],
            false_side: vec![],
        })];
        let sets = localize_sets(&[&c0], &[], &[]);
        assert!(
            !sets[0].contains(&0x10),
            "conditional write must not localize"
        );
    }

    #[test]
    fn localize_only_the_taken_constant_branch() {
        for (cond, selected) in [
            (None, 0x20),
            (Some(const_expr(0, 8)), 0x20),
            (Some(const_expr(2, 8)), 0x10),
        ] {
            let stmt = sir::Statement::If(sir::IfStatement {
                cond,
                true_side: vec![comb_assign(0x10, 8, None, const_expr(7, 8))],
                false_side: vec![comb_assign(0x20, 8, None, const_expr(3, 8))],
            });
            let unit = vec![stmt.clone()];
            assert_eq!(
                localize_sets(&[&unit], &[], &[])[0],
                [selected].into_iter().collect()
            );
            let nested = vec![sir::Statement::If(sir::IfStatement {
                cond: Some(var_expr(VarOffset::Comb(0x40), 1)),
                true_side: vec![stmt],
                false_side: vec![],
            })];
            assert!(localize_sets(&[&nested], &[], &[])[0].is_empty());
        }
    }

    #[test]
    fn localize_skips_cross_cell_read() {
        // The function of cell 1 reads comb_values, where a register of cell
        // 0's is not seen.
        let c0 = vec![comb_assign(0x10, 32, None, const_expr(0, 32))];
        let c1 = vec![comb_assign(
            0x20,
            32,
            None,
            var_expr(VarOffset::Comb(0x10), 32),
        )];
        let sets = localize_sets(&[&c0, &c1], &[], &[]);
        assert!(
            !sets[0].contains(&0x10),
            "cross-cell read must not localize"
        );
    }

    #[test]
    fn localize_skips_blocklisted() {
        // Blocklisted = an event (or a port / user-var / clock) reads it from
        // comb_values.
        let c0 = vec![
            comb_assign(0x10, 32, None, const_expr(0, 32)),
            comb_assign(0x20, 32, None, var_expr(VarOffset::Comb(0x10), 32)),
        ];
        let sets = localize_sets(&[&c0], &[0x10], &[]);
        assert!(
            !sets[0].contains(&0x10),
            "blocklisted offset must not localize"
        );
    }

    #[test]
    fn localize_skips_dynamic_array_range() {
        // 0x108 is element 1 of a runtime-indexed array (base 0x100, 4 elems,
        // stride 8): a dynamic index elsewhere may read it, so exclude it.
        let c0 = vec![
            comb_assign(0x108, 32, None, const_expr(0, 32)),
            comb_assign(0x200, 32, None, var_expr(VarOffset::Comb(0x108), 32)),
        ];
        let sets = localize_sets(&[&c0], &[], &[(0x100, 4, 8)]);
        assert!(
            !sets[0].contains(&0x108),
            "offset inside a dynamic array range must not localize"
        );
    }

    #[test]
    fn localize_skips_read_before_write() {
        // `y = v` placed BEFORE `v = const` in the same chunk — see
        // `LocalAnalysis::read_before_write`.
        let c0 = vec![
            comb_assign(0x20, 32, None, var_expr(VarOffset::Comb(0x10), 32)),
            comb_assign(0x10, 32, None, const_expr(0, 32)),
        ];
        let sets = localize_sets(&[&c0], &[], &[]);
        assert!(
            !sets[0].contains(&0x10),
            "read-before-write (backward edge) must not localize"
        );
    }

    #[test]
    fn localize_skips_partial_write() {
        // A bit-select write only updates part of the word; the rest comes from
        // the persisted comb_values byte → not a full-scalar candidate.
        let c0 = vec![comb_assign(0x10, 32, Some((3, 0)), const_expr(0, 4))];
        let sets = localize_sets(&[&c0], &[], &[]);
        assert!(
            !sets[0].contains(&0x10),
            "partial (select) write must not localize"
        );
    }

    #[test]
    fn localize_skips_wide_write() {
        // >64-bit writes go through the wide path, not a uint64_t local.
        let c0 = vec![comb_assign(0x10, 128, None, const_expr(0, 128))];
        let sets = localize_sets(&[&c0], &[], &[]);
        assert!(
            !sets[0].contains(&0x10),
            "wide (>64-bit) write must not localize"
        );
    }

    #[test]
    fn localize_skips_multi_cell_write() {
        // The same offset written in two chunks: neither chunk's local can hold
        // the cross-chunk value, so it must stay in comb_values.
        let c0 = vec![comb_assign(0x10, 32, None, const_expr(0, 32))];
        let c1 = vec![comb_assign(0x10, 32, None, const_expr(1, 32))];
        let sets = localize_sets(&[&c0, &c1], &[], &[]);
        assert!(
            !sets[0].contains(&0x10),
            "multi-chunk write must not localize"
        );
        assert!(
            !sets[1].contains(&0x10),
            "multi-chunk write must not localize"
        );
    }
}
