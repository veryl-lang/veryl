//! Reads and writes of a statement down to the bit.

use crate::ir::sir;
use crate::ir::variable::VarOffset;
use crate::{HashMap, HashSet};

/// Bit range for a partial comb assignment. `None` = full-width write/read.
/// Pair is (high_bit_inclusive, low_bit_inclusive) matching Veryl's
/// `Assign.select` convention. Overlap: two ranges overlap if their
/// bit intervals intersect.
pub(crate) type BitRange = Option<(usize, usize)>;

/// Bit boundaries for the variables some single statement both writes and
/// reads. `starts[i]` opens atom `i`; the last atom is unbounded above, so the
/// atoms tile the whole variable however wide it turns out to be.
///
/// Only those variables are split: everywhere else the variable-granular
/// bipartite model is already exact, and splitting would cost nodes and edges
/// for nothing.
pub(crate) fn self_referenced_bit_atoms(
    table: &[&sir::Statement],
) -> HashMap<VarOffset, Vec<usize>> {
    let mut candidates: HashSet<VarOffset> = HashSet::default();
    let mut inputs = vec![];
    let mut outputs = vec![];
    for &x in table {
        inputs.clear();
        outputs.clear();
        x.gather_variable_offsets(&mut inputs, &mut outputs);
        let output_set: HashSet<VarOffset> = outputs.iter().copied().collect();
        for key in inputs.iter().filter(|key| output_set.contains(key)) {
            candidates.insert(*key);
        }
    }
    // The overwhelmingly common case: nothing to split, and the bit-level
    // scans below never run.
    if candidates.is_empty() {
        return HashMap::default();
    }

    // A variable whose writes or reads some statement cannot describe in bits
    // must stay whole: a missing edge here is a lost ordering constraint.
    let mut opaque: HashSet<VarOffset> = HashSet::default();
    let mut bit_reads = vec![];
    let mut bit_writes = vec![];
    for &x in table {
        inputs.clear();
        outputs.clear();
        x.gather_variable_offsets(&mut inputs, &mut outputs);
        if !inputs
            .iter()
            .chain(outputs.iter())
            .any(|key| candidates.contains(key))
        {
            continue;
        }
        bit_reads.clear();
        bit_writes.clear();
        x.gather_reads_with_ranges(&mut bit_reads);
        gather_bit_aware_outputs(x, &mut bit_writes);

        for key in outputs.iter().filter(|key| candidates.contains(key)) {
            if !bit_writes.iter().any(|(written, _)| written == key) {
                opaque.insert(*key);
            }
        }
        for key in inputs.iter().filter(|key| candidates.contains(key)) {
            if !bit_reads.iter().any(|(read, _)| read == key) {
                opaque.insert(*key);
            }
        }
    }

    let mut bounds: HashMap<VarOffset, HashSet<usize>> = HashMap::default();
    for &x in table {
        bit_writes.clear();
        gather_bit_aware_outputs(x, &mut bit_writes);
        for (key, write) in bit_writes.iter() {
            if !candidates.contains(key) || opaque.contains(key) {
                continue;
            }
            let entry = bounds.entry(*key).or_default();
            entry.insert(0);
            // A full-width write covers every atom, so it adds no boundary.
            if let Some((high, low)) = write {
                entry.insert(*low);
                entry.insert(high + 1);
            }
        }
    }

    bounds
        .into_iter()
        .filter_map(|(key, positions)| {
            // A single atom is the unsplit variable; keep it off the map so
            // the plain path stays plain.
            (positions.len() > 1).then(|| {
                let mut starts: Vec<usize> = positions.into_iter().collect();
                starts.sort_unstable();
                (key, starts)
            })
        })
        .collect()
}

/// Atoms a bit range touches. `None` (full width or runtime-selected) touches
/// every atom.
pub(crate) fn atom_indices(starts: &[usize], range: BitRange) -> std::ops::Range<usize> {
    match range {
        None => 0..starts.len(),
        Some((high, low)) => {
            let first = starts
                .partition_point(|start| *start <= low)
                .saturating_sub(1);
            let last = starts
                .partition_point(|start| *start <= high)
                .saturating_sub(1);
            first..last + 1
        }
    }
}

pub(crate) fn ranges_overlap(a: BitRange, b: BitRange) -> bool {
    match (a, b) {
        (None, _) | (_, None) => true,
        (Some((a_hi, a_lo)), Some((b_hi, b_lo))) => a_lo <= b_hi && b_lo <= a_hi,
    }
}

/// The offsets the statements of a scope access, and those they write,
/// indexed for span lookup.
///
/// A runtime-indexed access reports only its FIRST and LAST element
/// (`gather_variable_offsets`), so an ordering pass that binds readers to
/// writers by exact offset never binds an access to a middle element: a
/// reader of one runs BEFORE the loop that fills it, and a runtime-indexed
/// read runs before the constant-indexed write of one.
///
/// Materializing every element would be the O(N²) expansion the base+last
/// encoding exists to avoid, so only the middle elements another access
/// names are materialized, plus one element for two runtime indexes that
/// meet only between their ends, such as a row and a column of a matrix.
#[derive(Default)]
pub(crate) struct AccessOffsets {
    any: SortedOffsets,
    writes: SortedOffsets,
}

#[derive(Default)]
pub(crate) struct SortedOffsets {
    comb: Vec<isize>,
    ff: Vec<isize>,
}

impl SortedOffsets {
    pub(crate) fn push(&mut self, off: VarOffset) {
        if off.is_ff() {
            &mut self.ff
        } else {
            &mut self.comb
        }
        .push(off.raw());
    }

    pub(crate) fn finish(&mut self) {
        for v in [&mut self.comb, &mut self.ff] {
            v.sort_unstable();
            v.dedup();
        }
    }

    /// The elements of `(base, stride, num)` BETWEEN its endpoints that are
    /// in the set. The endpoints themselves are already reported by
    /// `gather_variable_offsets`.
    pub(crate) fn interior_of(
        &self,
        base: VarOffset,
        stride: isize,
        num: usize,
        out: &mut Vec<VarOffset>,
    ) {
        if num <= 2 || stride == 0 {
            return;
        }
        let sorted = if base.is_ff() { &self.ff } else { &self.comb };
        let last = base.raw() + stride * (num as isize - 1);
        let (lo, hi) = (base.raw().min(last), base.raw().max(last));
        let from = sorted.partition_point(|o| *o < lo);
        for &o in sorted[from..].iter().take_while(|o| **o <= hi) {
            // Strided, so an offset inside the range is not necessarily an
            // element of it.
            if o == base.raw() || o == last || (o - base.raw()) % stride != 0 {
                continue;
            }
            out.push(VarOffset::new(base.is_ff(), o));
        }
    }
}

impl AccessOffsets {
    pub(crate) fn collect<'a>(statements: impl IntoIterator<Item = &'a sir::Statement>) -> Self {
        Self::collect_guarded(&[], statements)
    }

    /// As [`Self::collect`], for statements that run under `guards`.
    pub(crate) fn collect_guarded<'a>(
        guards: &[&sir::Expression],
        statements: impl IntoIterator<Item = &'a sir::Statement>,
    ) -> Self {
        let statements: Vec<_> = statements.into_iter().collect();
        let mut ranges = Vec::new();
        let mut spans = Vec::new();
        for g in guards {
            g.gather_dynamic_read_ranges(&mut ranges);
        }
        for s in &statements {
            s.gather_dynamic_read_ranges(&mut ranges);
            s.gather_dynamic_write_spans(&mut spans);
        }
        if ranges.is_empty() && spans.is_empty() {
            return Self::default();
        }

        let mut ret = Self::default();
        let mut ins = Vec::new();
        let mut outs = Vec::new();
        let mut ranged = Vec::new();
        for g in guards {
            g.gather_variable_offsets(&mut ins);
        }
        for s in statements {
            s.gather_variable_offsets(&mut ins, &mut outs);
            s.gather_reads_with_ranges(&mut ranged);
            for off in ins.drain(..).chain(ranged.drain(..).map(|(o, _)| o)) {
                ret.any.push(off);
            }
            for off in outs.drain(..) {
                ret.any.push(off);
                ret.writes.push(off);
            }
        }
        for off in ins {
            ret.any.push(off);
        }
        let reads = ranges
            .into_iter()
            .map(|(is_ff, base, stride, num)| (RuntimeSpan::new(is_ff, base, stride, num), false));
        let writes = spans.into_iter().map(|(base, stride, num)| {
            let span = RuntimeSpan::new(base.is_ff(), base.raw(), stride, num);
            (span, true)
        });
        for off in hidden_meetings(reads.chain(writes).collect()) {
            ret.any.push(off);
            ret.writes.push(off);
        }
        ret.any.finish();
        ret.writes.finish();
        ret
    }

    /// Every interior element `stmt` writes through a runtime index that
    /// something else accesses. Appends; the caller clears.
    pub(crate) fn interior_writes(&self, stmt: &sir::Statement, out: &mut Vec<VarOffset>) {
        let mut spans = Vec::new();
        stmt.gather_dynamic_write_spans(&mut spans);
        for (base, stride, num) in spans {
            self.any.interior_of(base, stride, num, out);
        }
    }

    /// Every interior element `stmt` reads through a runtime index that
    /// something writes. Appends; the caller clears.
    pub(crate) fn interior_reads(&self, stmt: &sir::Statement, out: &mut Vec<VarOffset>) {
        let mut ranges = Vec::new();
        stmt.gather_dynamic_read_ranges(&mut ranges);
        self.written_interior(&ranges, out);
    }

    /// As [`Self::interior_reads`], for a guard.
    pub(crate) fn interior_guard_reads(&self, guard: &sir::Expression, out: &mut Vec<VarOffset>) {
        let mut ranges = Vec::new();
        guard.gather_dynamic_read_ranges(&mut ranges);
        self.written_interior(&ranges, out);
    }

    fn written_interior(&self, ranges: &[(bool, isize, isize, usize)], out: &mut Vec<VarOffset>) {
        for &(is_ff, base, stride, num) in ranges {
            let base = VarOffset::new(is_ff, base);
            self.writes.interior_of(base, stride, num, out);
        }
    }
}

/// The elements one runtime index reaches: every `stride` bytes from `lo` to
/// `hi`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct RuntimeSpan {
    is_ff: bool,
    lo: isize,
    hi: isize,
    stride: isize,
}

impl RuntimeSpan {
    fn new(is_ff: bool, base: isize, stride: isize, num: usize) -> Self {
        let last = base + stride * (num.max(1) as isize - 1);
        Self {
            is_ff,
            lo: base.min(last),
            hi: base.max(last),
            stride: stride.abs().max(1),
        }
    }

    fn contains(&self, raw: isize) -> bool {
        self.lo <= raw && raw <= self.hi && (raw - self.lo) % self.stride == 0
    }

    /// An element both reach, when neither reaches an end of the other.
    fn hidden_meeting(&self, other: &Self) -> Option<isize> {
        if [other.lo, other.hi].iter().any(|x| self.contains(*x))
            || [self.lo, self.hi].iter().any(|x| other.contains(*x))
        {
            return None;
        }
        let (wide, narrow) = if self.stride < other.stride {
            (other, self)
        } else {
            (self, other)
        };
        let from = wide.lo.max(narrow.lo);
        let first = from + (wide.lo - from).rem_euclid(wide.stride);
        // The distances to the narrow span's elements repeat after as many
        // steps as its stride.
        (0..narrow.stride)
            .map(|i| first + i * wide.stride)
            .take_while(|x| *x <= wide.hi.min(narrow.hi))
            .find(|x| narrow.contains(*x))
    }
}

/// One shared element for each written span and another one that meet where
/// the ends of neither show it. `true` marks a write.
fn hidden_meetings(mut spans: Vec<(RuntimeSpan, bool)>) -> Vec<VarOffset> {
    spans.sort_unstable();
    spans.dedup();
    let mut ret = Vec::new();
    for (i, (a, a_written)) in spans.iter().enumerate() {
        for (b, b_written) in spans[i + 1..]
            .iter()
            .take_while(|(b, _)| b.is_ff == a.is_ff && b.lo <= a.hi)
        {
            if (*a_written || *b_written)
                && let Some(raw) = a.hidden_meeting(b)
            {
                ret.push(VarOffset::new(a.is_ff, raw));
            }
        }
    }
    ret
}

/// Collect (offset, bit_range) outputs for bit-aware SCC analysis.
/// Only captures writes that are precisely bit-ranged (via Assign.select);
/// everything else falls back to full-width (None).
pub(crate) fn gather_bit_aware_outputs(
    stmt: &sir::Statement,
    out: &mut Vec<(VarOffset, BitRange)>,
) {
    match stmt {
        sir::Statement::Assign(x) => out.push((x.dst, x.select)),
        sir::Statement::AssignDynamic(x) => {
            out.push((x.dst_base, None));
            if x.dst_num_elements > 1 {
                let last = VarOffset::new(
                    x.dst_base.is_ff(),
                    x.dst_base.raw() + x.dst_stride * (x.dst_num_elements as isize - 1),
                );
                out.push((last, None));
            }
        }
        sir::Statement::If(x) => {
            for s in &x.true_side {
                gather_bit_aware_outputs(s, out);
            }
            for s in &x.false_side {
                gather_bit_aware_outputs(s, out);
            }
        }
        sir::Statement::Case(x) => {
            for arm in &x.arms {
                for s in &arm.body {
                    gather_bit_aware_outputs(s, out);
                }
            }
            for s in &x.default {
                gather_bit_aware_outputs(s, out);
            }
        }
        sir::Statement::For(x) => {
            out.push((x.var_offset, None));
            for s in &x.body {
                gather_bit_aware_outputs(s, out);
            }
        }
        sir::Statement::SequentialBlock(body) | sir::Statement::Gated(_, body) => {
            for s in body {
                gather_bit_aware_outputs(s, out);
            }
        }
        sir::Statement::TemplateCall(x) => {
            // Match gather_variable_offsets: FF offsets written inside a
            // template are event-time state, and keeping them here
            // would let `stable_topo_sort`'s RAW/WAR edges manufacture
            // false comb cycles through registers.
            let (stmts, ff_delta, comb_delta) = x.unshifted_originals();
            let mut inner = vec![];
            for s in stmts {
                gather_bit_aware_outputs(s, &mut inner);
            }
            out.extend(
                inner
                    .into_iter()
                    .filter(|(off, _)| !off.is_ff())
                    .map(|(off, range)| (off.adjust(ff_delta, comb_delta), range)),
            );
        }
        _ => {}
    }
}

/// Union the ranges reported for each offset.  `None` (full width) wins, and
/// two known ranges merge into the range that bounds them: both directions
/// keep an edge a finer answer might drop.
pub(crate) fn union_bit_ranges(items: Vec<(VarOffset, BitRange)>) -> HashMap<VarOffset, BitRange> {
    let mut out: HashMap<VarOffset, BitRange> = HashMap::default();
    for (off, br) in items {
        match out.entry(off) {
            std::collections::hash_map::Entry::Occupied(mut e) => {
                let merged = match (*e.get(), br) {
                    (None, _) | (_, None) => None,
                    (Some((ah, al)), Some((bh, bl))) => Some((ah.max(bh), al.min(bl))),
                };
                e.insert(merged);
            }
            std::collections::hash_map::Entry::Vacant(e) => {
                e.insert(br);
            }
        }
    }
    out
}

/// Collect (offset, bit_range) reads of one expression tree.
///
/// The reader side of the SCC graph: without it, the elements of a PACKED
/// array all share one `VarOffset`, so a chain that walks `a[0] -> a[1] ->
/// a[2]` reads as a cycle even though no bit ever reaches itself.  A dynamic
/// bit-select can land anywhere, so it reports full width.
fn gather_bit_aware_expr_reads(expr: &sir::Expression, out: &mut Vec<(VarOffset, BitRange)>) {
    match expr {
        sir::Expression::Value { .. } => {}
        sir::Expression::HierVariable(_) => {}
        sir::Expression::Variable {
            var_offset,
            select,
            dynamic_select,
            ..
        } => {
            if let Some(d) = dynamic_select {
                out.push((*var_offset, None));
                gather_bit_aware_expr_reads(&d.index_expr, out);
            } else {
                out.push((*var_offset, *select));
            }
        }
        sir::Expression::DynamicVariable {
            base_offset,
            stride,
            num_elements,
            index_expr,
            dynamic_select,
            ..
        } => {
            for i in 0..*num_elements {
                let off = VarOffset::new(
                    base_offset.is_ff(),
                    base_offset.raw() + *stride * (i as isize),
                );
                out.push((off, None));
            }
            gather_bit_aware_expr_reads(index_expr, out);
            if let Some(d) = dynamic_select {
                gather_bit_aware_expr_reads(&d.index_expr, out);
            }
        }
        sir::Expression::Unary { x, .. } | sir::Expression::Resize { x, .. } => {
            gather_bit_aware_expr_reads(x, out)
        }
        sir::Expression::StringBytes {
            x, dynamic_select, ..
        } => {
            gather_bit_aware_expr_reads(x, out);
            if let Some(d) = dynamic_select {
                gather_bit_aware_expr_reads(&d.index_expr, out);
            }
        }
        sir::Expression::String { op, .. } => {
            for x in op.children() {
                gather_bit_aware_expr_reads(x, out);
            }
        }
        sir::Expression::Binary { x, y, .. } => {
            gather_bit_aware_expr_reads(x, out);
            gather_bit_aware_expr_reads(y, out);
        }
        sir::Expression::Ternary {
            cond,
            true_expr,
            false_expr,
            ..
        } => {
            gather_bit_aware_expr_reads(cond, out);
            gather_bit_aware_expr_reads(true_expr, out);
            gather_bit_aware_expr_reads(false_expr, out);
        }
        sir::Expression::Concatenation { elements, .. } => {
            for (e, _, _) in elements {
                gather_bit_aware_expr_reads(e, out);
            }
        }
    }
}

/// Collect (offset, bit_range) reads for bit-aware SCC analysis.
///
/// Only the forms whose range is known precisely are narrowed; everything
/// else reports full width (`None`), which keeps an edge the precise answer
/// might have dropped.  Erring that way can only leave a false SCC standing,
/// never hide a real one.
pub(crate) fn gather_bit_aware_inputs(stmt: &sir::Statement, out: &mut Vec<(VarOffset, BitRange)>) {
    match stmt {
        sir::Statement::Assign(x) => {
            gather_bit_aware_expr_reads(&x.expr, out);
            if let Some(d) = &x.dynamic_select {
                gather_bit_aware_expr_reads(&d.index_expr, out);
            }
        }
        sir::Statement::AssignDynamic(x) => {
            gather_bit_aware_expr_reads(&x.expr, out);
            gather_bit_aware_expr_reads(&x.dst_index_expr, out);
            if let Some(d) = &x.dynamic_select {
                gather_bit_aware_expr_reads(&d.index_expr, out);
            }
        }
        sir::Statement::If(x) => {
            if let Some(cond) = &x.cond {
                gather_bit_aware_expr_reads(cond, out);
            }
            for s in x.true_side.iter().chain(&x.false_side) {
                gather_bit_aware_inputs(s, out);
            }
        }
        sir::Statement::Case(x) => {
            for arm in &x.arms {
                gather_bit_aware_expr_reads(&arm.cond, out);
                for s in &arm.body {
                    gather_bit_aware_inputs(s, out);
                }
            }
            for s in &x.default {
                gather_bit_aware_inputs(s, out);
            }
        }
        sir::Statement::For(x) => {
            for s in &x.body {
                gather_bit_aware_inputs(s, out);
            }
        }
        sir::Statement::SequentialBlock(body) | sir::Statement::Gated(_, body) => {
            for s in body {
                gather_bit_aware_inputs(s, out);
            }
        }
        _ => {}
    }
}
