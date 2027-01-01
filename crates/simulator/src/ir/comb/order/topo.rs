//! Sorts comb statements so that each runs after what it reads.

use crate::ir::analysis::access::{
    AccessOffsets, BitRange, gather_bit_aware_outputs, ranges_overlap,
};
use crate::ir::sir::{self, dynamic_ranges_contain};
use crate::ir::variable::VarOffset;
use crate::switches::Diag;
use crate::{HashMap, HashSet};
use std::collections::VecDeque;
use veryl_parser::token_range::TokenRange;

/// Which branch a piece kept (1-based; `0` = not a branch of a conditional).
/// Two pieces of one group with DIFFERENT nonzero tags never both run; the
/// SAME tag does not imply that -- one branch can yield several pieces.
pub(crate) fn branch_tag(stmt: &sir::Statement) -> usize {
    match stmt {
        sir::Statement::Case(x) if !x.default.is_empty() => x.arms.len() + 1,
        sir::Statement::Case(x) => x
            .arms
            .iter()
            .position(|arm| !arm.body.is_empty())
            .map_or(0, |b| b + 1),
        sir::Statement::If(x) if !x.true_side.is_empty() => 1,
        sir::Statement::If(x) if !x.false_side.is_empty() => 2,
        _ => 0,
    }
}

/// Result of the block-aware sort: the schedule, an exact required-pass
/// hint (`Some(1)` when one settle pass provably suffices), and whether
/// the sort fell back to source order (callers split and ask again, or
/// decline to use the order).
pub(crate) type SortOutcome = (Vec<sir::Statement>, Option<usize>, bool);

/// Block-aware variant: `blocks[i]` is the source block (always_comb /
/// assign declaration) statement `i` was flattened from.  A reader binds
/// its OWN block's prior version (sequential reassignment) and reads other
/// blocks' vars SETTLED.  The one-pass hint is exact on strict success: a
/// same-block prior version is re-produced THIS pass (a block's statements
/// execute as a unit), and every other read is ordered after its writers.
pub(crate) fn stable_topo_sort_with_blocks(
    statements: Vec<sir::Statement>,
    blocks: &[usize],
) -> SortOutcome {
    stable_topo_sort_impl(statements, Some(blocks), None, None)
}

/// As [`stable_topo_sort_with_blocks`]; on a cycle, `on_cycle[i]` also says
/// whether statement `i` sits in a nontrivial strongly connected component.
pub(crate) fn stable_topo_sort_with_blocks_on_cycle(
    statements: Vec<sir::Statement>,
    blocks: &[usize],
    on_cycle: &mut Vec<bool>,
) -> SortOutcome {
    stable_topo_sort_impl(statements, Some(blocks), None, Some(on_cycle))
}

/// As [`stable_topo_sort_with_blocks`], plus the conditional each statement is
/// a per-branch piece of (`0` = not a piece) -- see [`branch_tag`].
pub(crate) fn stable_topo_sort_with_pieces(
    statements: Vec<sir::Statement>,
    blocks: &[usize],
    groups: &[usize],
) -> SortOutcome {
    stable_topo_sort_impl(statements, Some(blocks), Some(groups), None)
}

/// First token anywhere in a statement tree.  Only `Assign` carries one, so a
/// conditional or a block reports `@generated` and a cycle through it cannot be
/// located in the source at all; the nearest assign inside it names the scope.
fn nested_token(stmt: &sir::Statement) -> Option<TokenRange> {
    if let Some(t) = stmt.token().filter(|t| *t != Default::default()) {
        return Some(t);
    }
    let kids: Vec<&sir::Statement> = match stmt {
        sir::Statement::If(x) => x.true_side.iter().chain(x.false_side.iter()).collect(),
        sir::Statement::Case(c) => c
            .arms
            .iter()
            .flat_map(|a| a.body.iter())
            .chain(c.default.iter())
            .collect(),
        sir::Statement::For(f) => f.body.iter().collect(),
        sir::Statement::SequentialBlock(b) | sir::Statement::Gated(_, b) => b.iter().collect(),
        _ => return None,
    };
    kids.into_iter().find_map(nested_token)
}

/// `file:line` of the nearest token, `~` marking one borrowed from a nested
/// statement rather than the statement's own.
fn nested_where(stmt: &sir::Statement) -> String {
    match nested_token(stmt) {
        Some(t) => {
            let src = t.beg.source.to_string();
            let file = src.rsplit('/').next().unwrap_or(&src).to_string();
            let own = stmt.token().is_some_and(|o| o != Default::default());
            format!("{file}:{}{}", t.beg.line, if own { "" } else { "~" })
        }
        None => "generated".to_string(),
    }
}

/// ` @file:line` for a diagnostic, empty when the statement carries no token.
fn where_stmt(stmt: &sir::Statement) -> String {
    match stmt.token() {
        Some(t) => {
            let src = t.beg.source.to_string();
            let file = src.rsplit('/').next().unwrap_or(&src).to_string();
            format!(" @{file}:{}", t.beg.line)
        }
        None => String::new(),
    }
}

/// ` [blk @file:line]` for a diagnostic: a generated statement carries no token
/// of its own, so name the source block it was flattened from through the
/// nearest sibling that does.
fn where_block(statements: &[sir::Statement], blocks: Option<&[usize]>, idx: usize) -> String {
    let Some(blocks) = blocks else {
        return String::new();
    };
    let block = blocks[idx];
    let sibling = (0..statements.len())
        .filter(|i| blocks[*i] == block)
        .find_map(|i| statements[i].token().filter(|t| *t != Default::default()));
    match sibling {
        Some(t) => {
            let src = t.beg.source.to_string();
            let file = src.rsplit('/').next().unwrap_or(&src).to_string();
            format!(" [blk @{file}:{}]", t.beg.line)
        }
        None => format!(" [blk {block}]"),
    }
}

/// ` <Kind tag=N/M>` for a diagnostic: the branch a per-branch piece kept, read
/// back off the piece the way [`crate::ir::comb::order::split::split_tagged_by_branch`]
/// does, and how many arms it carries.
fn where_branch(stmt: &sir::Statement) -> String {
    match stmt {
        sir::Statement::Case(x) if !x.default.is_empty() => {
            format!(" <Case tag=default/{}>", x.arms.len())
        }
        sir::Statement::Case(x) => format!(
            " <Case tag={:?}/{}>",
            x.arms.iter().position(|arm| !arm.body.is_empty()),
            x.arms.len()
        ),
        sir::Statement::If(x) if !x.true_side.is_empty() => " <If tag=true>".to_string(),
        sir::Statement::If(x) if !x.false_side.is_empty() => " <If tag=false>".to_string(),
        sir::Statement::If(_) => " <If tag=empty>".to_string(),
        sir::Statement::Assign(_) => " <Assign>".to_string(),
        sir::Statement::SequentialBlock(_) | sir::Statement::Gated(_, _) => {
            " <SeqBlock>".to_string()
        }
        _ => String::new(),
    }
}

/// Stable topological sort of comb statements using Kahn's algorithm (BFS/FIFO).
///
/// Dependency edges come in two classes:
///
/// - SEMANTIC edges the final order must respect for sequential
///   correctness: single-writer RAW, (same-block) prior-writer binding,
///   WAR, and WAW.
/// - SETTLED-READ edges: a reader with no same-block prior writer
///   (split-driver nets, cross-block reads) is placed after every
///   overlapping writer so it sees settled values; without them the order
///   needs extra settle passes.
///
/// Offset- and statement-granularity conflation (whole `if` statements,
/// dynamic indices, shared inlined-function scratch) can fabricate a cycle
/// out of edges no wire of the circuit closes.  The sort does NOT answer
/// one by dropping edges: a synthesisable design has an order that needs a
/// single settle pass, so a cycle here means the statements are tracked
/// more coarsely than the circuit, and the cure is to split them.  The
/// cycle is reported to the caller, which splits and asks again, or declines
/// to use the order.
fn stable_topo_sort_impl(
    statements: Vec<sir::Statement>,
    blocks: Option<&[usize]>,
    groups: Option<&[usize]>,
    on_cycle: Option<&mut Vec<bool>>,
) -> SortOutcome {
    let n = statements.len();
    if n <= 1 {
        return (statements, Some(1), false);
    }
    // `VERYL_SIM_DIAG=stage`: which of the five sections below the sort spends
    // its time in.  They have very different complexity in the number of
    // WRITES per variable, so a design that splits finely can move the cost
    // from one to another without changing the statement count much.
    let time_stages = crate::ir::stage_time::stage_time_enabled();
    let mut t = time_stages.then(std::time::Instant::now);
    let mark = move |what: &str, t: &mut Option<std::time::Instant>| {
        if let Some(t) = t {
            log::info!(
                "stage_time (sort n={n}): {what} {:.3}s",
                t.elapsed().as_secs_f64()
            );
            *t = std::time::Instant::now();
        }
    };

    // writer_ranges values are in ascending statement order; the edge
    // rules below rely on it.
    let mut stmt_outputs: Vec<Vec<VarOffset>> = Vec::with_capacity(n);
    let mut stmt_reads: Vec<Vec<(VarOffset, BitRange)>> = Vec::with_capacity(n);
    let mut writer_ranges: HashMap<VarOffset, Vec<(usize, BitRange)>> = HashMap::default();
    {
        // A runtime-indexed access is reported as its first and last element
        // only; the elements between them have to be materialized here or
        // their accesses bind to nothing at all. See `AccessOffsets`.
        let accesses = AccessOffsets::collect(&statements);
        let mut ins = vec![];
        let mut bit_outs = vec![];
        let mut interior = vec![];
        for (i, s) in statements.iter().enumerate() {
            ins.clear();
            let mut outs = vec![];
            s.gather_variable_offsets(&mut ins, &mut outs);
            let mut reads = vec![];
            s.gather_reads_with_ranges(&mut reads);
            interior.clear();
            accesses.interior_reads(s, &mut interior);
            reads.extend(interior.iter().map(|off| (*off, None)));
            stmt_reads.push(reads);
            bit_outs.clear();
            gather_bit_aware_outputs(s, &mut bit_outs);
            interior.clear();
            accesses.interior_writes(s, &mut interior);
            // An interior element carries no bit range of its own: the write
            // covers the whole element.
            outs.extend_from_slice(&interior);
            bit_outs.extend(interior.iter().map(|off| (*off, None)));
            for &(off, br) in &bit_outs {
                writer_ranges.entry(off).or_default().push((i, br));
            }
            stmt_outputs.push(outs);
        }
    }

    // Build a map: variable → set of statement indices that write it.
    // Dedup per stmt so repeated writes (e.g. multiple case arms touching
    // the same var) don't inflate the downstream in-degree count.
    let mut writers: HashMap<VarOffset, Vec<usize>> = HashMap::default();
    let mut unique_outs: HashSet<VarOffset> = HashSet::default();
    for (i, outs) in stmt_outputs.iter().enumerate() {
        unique_outs.clear();
        for &key in outs {
            if unique_outs.insert(key) {
                writers.entry(key).or_default().push(i);
            }
        }
    }

    // SPLIT-DRIVER nets: multi-writer vars whose writers carry static,
    // pairwise-disjoint ranges (per-bit generate assigns).  A later writer
    // never clobbers an earlier one, so the prior-binding and WAR rules
    // would only manufacture false ordering constraints for them.
    // Two pieces of ONE conditional keeping DIFFERENT branches never both
    // run, so no value passes between them.
    let exclusive_pieces = |a: usize, b: usize| -> bool {
        let Some(groups) = groups else {
            return false;
        };
        if groups[a] == 0 || groups[a] != groups[b] {
            return false;
        }
        let (ta, tb) = (branch_tag(&statements[a]), branch_tag(&statements[b]));
        ta != 0 && tb != 0 && ta != tb
    };

    let mut split_driver: HashSet<VarOffset> = HashSet::default();
    'next_var: for (key, ws) in &writers {
        if ws.len() < 2 {
            continue;
        }
        let Some(ranges) = writer_ranges.get(key) else {
            continue;
        };
        // Only writes from DIFFERENT statements can clobber each other.  One
        // statement can name the same range more than once — the gather
        // reports it per branch it writes it in — and comparing those against
        // each other would read a single driver as several.
        for (i, (pa, a)) in ranges.iter().enumerate() {
            if a.is_none() {
                continue 'next_var;
            }
            for (pb, b) in ranges.iter().skip(i + 1) {
                if pa != pb && ranges_overlap(*a, *b) {
                    continue 'next_var;
                }
            }
        }
        split_driver.insert(*key);
    }

    mark("gather+split_driver", &mut t);

    // --- Edge construction ---------------------------------------------
    let mut adj_sem: Vec<HashSet<usize>> = vec![HashSet::default(); n];
    let mut adj_opt: Vec<HashSet<usize>> = vec![HashSet::default(); n];
    // Why each edge exists.  Only populated under `VERYL_SIM_DIAG=pass`: reading a
    // cycle without it means cross-referencing a second dump in a different
    // numbering space.
    let diag = Diag::Pass.on();
    let mut edge_cause: HashMap<(usize, usize), &'static str> = HashMap::default();
    macro_rules! cause {
        ($from:expr, $to:expr, $why:expr) => {
            if diag {
                edge_cause.entry(($from, $to)).or_insert($why);
            }
        };
    }
    // Cross-block prior bindings are indistinguishable without block
    // identity, and void the one-pass hint.
    let mut hint_blocked = blocks.is_none();

    // Without block info every prior writer binds, as before.
    let same_block = |w: usize, r: usize| -> bool { blocks.map(|b| b[w] == b[r]).unwrap_or(true) };
    // Bits of `key` a statement writes on EVERY execution path, as merged
    // (lo, hi) spans (full width = (0, usize::MAX)); an If contributes the
    // INTERSECTION of its branches (a lowered case guarantees a bit only
    // when every arm incl. the default writes it).
    fn merge_spans(mut v: Vec<(usize, usize)>) -> Vec<(usize, usize)> {
        v.sort_unstable();
        let mut m: Vec<(usize, usize)> = Vec::new();
        for (lo, hi) in v {
            match m.last_mut() {
                Some(last) if lo <= last.1.saturating_add(1) => last.1 = last.1.max(hi),
                _ => m.push((lo, hi)),
            }
        }
        m
    }
    fn guaranteed_write_spans(stmt: &sir::Statement, key: &VarOffset) -> Vec<(usize, usize)> {
        fn intersect(a: &[(usize, usize)], b: &[(usize, usize)]) -> Vec<(usize, usize)> {
            let mut out = Vec::new();
            let (mut i, mut j) = (0, 0);
            while i < a.len() && j < b.len() {
                let lo = a[i].0.max(b[j].0);
                let hi = a[i].1.min(b[j].1);
                if lo <= hi {
                    out.push((lo, hi));
                }
                if a[i].1 < b[j].1 {
                    i += 1;
                } else {
                    j += 1;
                }
            }
            out
        }
        match stmt {
            sir::Statement::Assign(a) if a.dst == *key && a.dynamic_select.is_none() => {
                match a.select {
                    None => vec![(0, usize::MAX)],
                    Some((hi, lo)) => vec![(lo, hi)],
                }
            }
            sir::Statement::If(x) => {
                let t = merge_spans(
                    x.true_side
                        .iter()
                        .flat_map(|s| guaranteed_write_spans(s, key))
                        .collect(),
                );
                let f = merge_spans(
                    x.false_side
                        .iter()
                        .flat_map(|s| guaranteed_write_spans(s, key))
                        .collect(),
                );
                intersect(&t, &f)
            }
            sir::Statement::Case(c) => {
                // Guaranteed only if EVERY arm and the default writes the bit
                // (exactly one branch runs) — intersect all branches.
                let mut spans: Option<Vec<(usize, usize)>> = None;
                for branch in c
                    .arms
                    .iter()
                    .map(|arm| &arm.body)
                    .chain(std::iter::once(&c.default))
                {
                    let b = merge_spans(
                        branch
                            .iter()
                            .flat_map(|s| guaranteed_write_spans(s, key))
                            .collect(),
                    );
                    spans = Some(match spans {
                        None => b,
                        Some(acc) => intersect(&acc, &b),
                    });
                }
                spans.unwrap_or_default()
            }
            sir::Statement::SequentialBlock(body) | sir::Statement::Gated(_, body) => merge_spans(
                body.iter()
                    .flat_map(|s| guaranteed_write_spans(s, key))
                    .collect(),
            ),
            _ => Vec::new(),
        }
    }
    // A split If can read a temporary only in the branch which first writes
    // it. Correlate identical guards whose storage remains unchanged from the
    // writer through the reader, so both pieces take the same branch.
    let guarded_write_spans = |writer_idx: usize, reader_idx: usize, key: &VarOffset| {
        let (sir::Statement::If(writer), sir::Statement::If(reader)) =
            (&statements[writer_idx], &statements[reader_idx])
        else {
            return Vec::new();
        };
        let (Some(guard), Some(other)) = (writer.cond.as_ref(), reader.cond.as_ref()) else {
            return Vec::new();
        };
        if !guard.same_structure(other) {
            return Vec::new();
        }
        // A runtime index reads every element of its array, but the offset
        // gather names only the first and last, so test its whole span.
        let mut guard_reads = Vec::new();
        guard.gather_variable_offsets(&mut guard_reads);
        let mut guard_ranges = Vec::new();
        guard.gather_dynamic_read_ranges(&mut guard_ranges);
        if guard_ranges.iter().any(|&(_, _, stride, _)| stride <= 0) {
            return Vec::new();
        }
        let guard_reads_offset =
            |o: &VarOffset| guard_reads.contains(o) || dynamic_ranges_contain(&guard_ranges, *o);
        let mut write_spans = Vec::new();
        for s in &statements[writer_idx..=reader_idx] {
            s.gather_dynamic_write_spans(&mut write_spans);
        }
        let span_hits_guard = |&(base, stride, n): &(VarOffset, isize, usize)| {
            let end = base.raw().saturating_add(stride.saturating_mul(n as isize));
            stride <= 0
                || guard_ranges.iter().any(|&(is_ff, b, st, m)| {
                    is_ff == base.is_ff()
                        && b < end
                        && base.raw() < b.saturating_add(st.saturating_mul(m as isize))
                })
                || guard_reads
                    .iter()
                    .any(|o| dynamic_ranges_contain(&[(base.is_ff(), base.raw(), stride, n)], *o))
        };
        if guard_reads_offset(key)
            || stmt_outputs[writer_idx..=reader_idx]
                .iter()
                .any(|outputs| outputs.iter().any(guard_reads_offset))
            || write_spans.iter().any(span_hits_guard)
        {
            return Vec::new();
        }
        // An opposite arm not reading key makes every read of it conditional
        // on this one guard value. A read in the condition itself was
        // excluded above.
        let reads_key = |side: &[sir::Statement]| {
            side.iter().any(|s| {
                let (mut ins, mut outs, mut ranges) = (Vec::new(), Vec::new(), Vec::new());
                s.gather_variable_offsets(&mut ins, &mut outs);
                s.gather_dynamic_read_ranges(&mut ranges);
                ins.contains(key) || dynamic_ranges_contain(&ranges, *key)
            })
        };
        let body = match (reads_key(&reader.true_side), reads_key(&reader.false_side)) {
            (true, false) => &writer.true_side,
            (false, true) => &writer.false_side,
            _ => return Vec::new(),
        };
        body.iter()
            .flat_map(|s| guaranteed_write_spans(s, key))
            .collect()
    };

    // A prior-bound read stays stable across passes iff every bit a LATER
    // overlapping writer can leave in the slot (the only cross-pass leak
    // channel) is re-produced by the reader's own block before the read:
    // unconditionally, or whenever its unchanged guard selects the read.
    let prior_guaranteed_cover = |reader_idx: usize, key: &VarOffset, rr: BitRange| -> bool {
        let wranges = &writer_ranges[key];
        let mut spans: Vec<(usize, usize)> = Vec::new();
        let mut last_p = usize::MAX;
        for (p, _) in wranges {
            if *p >= reader_idx || !same_block(*p, reader_idx) || *p == last_p {
                continue;
            }
            last_p = *p;
            spans.extend(guaranteed_write_spans(&statements[*p], key));
            spans.extend(guarded_write_spans(*p, reader_idx, key));
        }
        let merged = merge_spans(spans);
        for (p, wr) in wranges {
            if *p <= reader_idx || !ranges_overlap(*wr, rr) || exclusive_pieces(reader_idx, *p) {
                continue;
            }
            // `None` here means "no range recorded", which for a writer of this
            // variable is the WHOLE VARIABLE -- a partial write carries its
            // `Some((hi, lo))`.  `usize::MAX` therefore made the coverage test
            // unsatisfiable: writers that between them cover every bit still
            // could not cover it, and the exact pass hint was refused.  The
            // width is the variable's, so an unknown one still falls back to
            // MAX.
            let (hi, lo) = match wr {
                None => (
                    crate::ir::comb::order::assign_width_of(&statements[*p], *key)
                        .map(|w| w.saturating_sub(1))
                        .unwrap_or(usize::MAX),
                    0,
                ),
                Some((hi, lo)) => (*hi, *lo),
            };
            if !merged.iter().any(|(m_lo, m_hi)| *m_lo <= lo && hi <= *m_hi) {
                return false;
            }
        }
        true
    };

    // RAW, range-filtered: a read of `x[A]` does not depend on a writer
    // of `x[B]` (packed per-bit drivers, pipeline-phase vectors).
    let mut relevant: Vec<usize> = Vec::new();
    let mut split_reads: Vec<(VarOffset, BitRange)> = Vec::new();
    // `[lo, hi]` minus `spans`, and its part inside them, as `(hi, lo)`.
    let carve = |lo: usize, hi: usize, spans: &[BitRange]| -> (Vec<BitRange>, Vec<BitRange>) {
        let mut sorted: Vec<(usize, usize)> =
            spans.iter().flatten().map(|&(h, l)| (l, h)).collect();
        sorted.sort_unstable();
        let (mut outside, mut inside) = (Vec::new(), Vec::new());
        let mut next = lo;
        for (l, h) in sorted {
            if next > hi {
                break;
            }
            if h < next {
                continue;
            }
            if l > next {
                outside.push(Some(((l - 1).min(hi), next)));
            }
            let start = l.max(next);
            if start <= hi {
                inside.push(Some((h.min(hi), start)));
            }
            next = h + 1;
        }
        if next <= hi {
            outside.push(Some((hi, next)));
        }
        (outside, inside)
    };
    for (reader_idx, reads) in stmt_reads.iter().enumerate() {
        // Bits the reader writes itself are produced inside it; of the rest,
        // the bits an earlier statement of its block writes bind to that
        // statement, and the others are settled values of other writers.
        // Each part takes its own edges.
        split_reads.clear();
        for (key, rr) in reads {
            let ranges_where = |keep: &dyn Fn(usize) -> bool| -> Vec<BitRange> {
                writer_ranges
                    .get(key)
                    .into_iter()
                    .flatten()
                    .filter(|(p, _)| keep(*p))
                    .map(|(_, wr)| *wr)
                    .collect()
            };
            // A whole read by a statement that writes part of the variable
            // still takes the other bits from their writers, so it is carved
            // like a ranged read.
            let writes_itself = writer_ranges
                .get(key)
                .is_some_and(|ws| ws.iter().any(|(p, _)| *p == reader_idx));
            let Some((hi, lo)) = rr.or(writes_itself.then_some((usize::MAX, 0))) else {
                split_reads.push((*key, *rr));
                continue;
            };
            let bound_here = writer_ranges.get(key).is_some_and(|ws| {
                ws.iter().any(|(p, _)| {
                    *p == reader_idx || (*p < reader_idx && same_block(*p, reader_idx))
                })
            });
            if !bound_here {
                split_reads.push((*key, *rr));
                continue;
            }
            let own = ranges_where(&|p| p == reader_idx);
            if own.iter().any(|w| w.is_none()) {
                continue;
            }
            let prior = ranges_where(&|p| p < reader_idx && same_block(p, reader_idx));
            if prior.iter().any(|w| w.is_none()) {
                let (outside, _) = carve(lo, hi, &own);
                split_reads.extend(outside.into_iter().map(|r| (*key, r)));
                continue;
            }
            let (outside, _) = carve(lo, hi, &own);
            for piece in outside.into_iter().flatten() {
                let (unbound, bound) = carve(piece.1, piece.0, &prior);
                split_reads.extend(unbound.into_iter().chain(bound).map(|r| (*key, r)));
            }
        }
        for (key, rr) in &split_reads {
            let Some(wranges) = writer_ranges.get(key) else {
                continue;
            };
            relevant.clear();
            relevant.extend(
                wranges
                    .iter()
                    .filter(|(_, wr)| ranges_overlap(*wr, *rr))
                    .map(|(p, _)| *p),
            );
            relevant.dedup();
            if relevant.is_empty() {
                continue;
            }
            if relevant.len() == 1 {
                let writer_idx = relevant[0];
                if writer_idx == reader_idx {
                    // Self-reference only.
                } else if writer_idx < reader_idx
                    || writers.get(key).is_some_and(|ws| ws.len() == 1)
                {
                    adj_sem[writer_idx].insert(reader_idx);
                    cause!(writer_idx, reader_idx, "raw");
                } else {
                    // Sole overlapping writer comes later: a settled-value
                    // read, so the edge is a settled-read edge, not semantic.
                    adj_opt[writer_idx].insert(reader_idx);
                    cause!(writer_idx, reader_idx, "raw-settled");
                }
            } else if let Some(&writer_idx) = (!split_driver.contains(key))
                .then(|| {
                    relevant
                        .iter()
                        .rev()
                        .find(|&&w| w < reader_idx && same_block(w, reader_idx))
                })
                .flatten()
            {
                adj_sem[writer_idx].insert(reader_idx);
                cause!(writer_idx, reader_idx, "prior-binding");
                // Every EARLIER writer of the bits read must run too: binding
                // only the most recent leaned on the WAW chain, which no
                // longer orders non-clobbering pairs.
                for &w in relevant.iter().take_while(|&&w| w < writer_idx) {
                    adj_sem[w].insert(reader_idx);
                    cause!(w, reader_idx, "prior-binding-earlier");
                }
                if relevant
                    .iter()
                    .any(|&w| w > reader_idx && !exclusive_pieces(reader_idx, w))
                    && !prior_guaranteed_cover(reader_idx, key, *rr)
                {
                    if !hint_blocked && Diag::Pass.on() {
                        let later: Vec<String> = wranges
                            .iter()
                            .filter(|(p, wr)| *p > reader_idx && ranges_overlap(*wr, *rr))
                            .take(4)
                            .map(|(p, wr)| {
                                format!(
                                    "#{p}{}{}{} {wr:?}",
                                    where_stmt(&statements[*p]),
                                    where_block(&statements, blocks, *p),
                                    where_branch(&statements[*p])
                                )
                            })
                            .collect();
                        let prior: Vec<String> = wranges
                            .iter()
                            .filter(|(p, _)| *p < reader_idx && same_block(*p, reader_idx))
                            .take(6)
                            .map(|(p, wr)| {
                                format!(
                                    "#{p}{}{} {wr:?} guaranteed={:?}",
                                    where_stmt(&statements[*p]),
                                    where_branch(&statements[*p]),
                                    guaranteed_write_spans(&statements[*p], key)
                                )
                            })
                            .collect();
                        log::info!(
                            "pass_diag: hint blocked: uncovered prior binding reader #{reader_idx}{}{}{} var {key:?} range {rr:?}, written later by {}; prior same-block writers {}",
                            where_stmt(&statements[reader_idx]),
                            where_block(&statements, blocks, reader_idx),
                            where_branch(&statements[reader_idx]),
                            later.join(", "),
                            prior.join(", ")
                        );
                    }
                    hint_blocked = true;
                }
            } else {
                // Split-driver net, cross-block read, or same-block
                // read-before-write: wait for every overlapping writer so
                // the read sees settled values.
                for &writer_idx in &relevant {
                    adj_opt[writer_idx].insert(reader_idx);
                    cause!(writer_idx, reader_idx, "settled-group");
                }
            }
        }
    }

    mark("raw edges", &mut t);

    // A write cannot clobber a read that never happens in the same execution:
    // where reader and writer keep DIFFERENT branches of one conditional, the
    // edge is false.  Same tag does not qualify -- see [`branch_tag`].
    for (reader_idx, reads) in stmt_reads.iter().enumerate() {
        for (key, rr) in reads {
            if split_driver.contains(key) {
                continue;
            }
            let Some(wranges) = writer_ranges.get(key) else {
                continue;
            };
            let has_prior = wranges.iter().any(|(p, wr)| {
                *p < reader_idx && ranges_overlap(*wr, *rr) && same_block(*p, reader_idx)
            });
            if !has_prior {
                continue;
            }
            // Every bit read must be read before the first later write of it,
            // and that is not one writer when the later ones are partial.
            // Only bits a prior same-block writer produces are read as a
            // version; the rest are settled values a later writer supplies.
            let (r_lo, r_hi) = match rr {
                Some((hi, lo)) => (*lo, *hi),
                None => (0, usize::MAX),
            };
            let mut unclobbered: Vec<(usize, usize)> = merge_spans(
                wranges
                    .iter()
                    .filter(|(p, _)| *p < reader_idx && same_block(*p, reader_idx))
                    .filter_map(|(_, wr)| {
                        let (lo, hi) = match wr {
                            Some((hi, lo)) => (*lo, *hi),
                            None => (0, usize::MAX),
                        };
                        let (lo, hi) = (lo.max(r_lo), hi.min(r_hi));
                        (lo <= hi).then_some((lo, hi))
                    })
                    .collect(),
            );
            for (p, wr) in wranges.iter() {
                if unclobbered.is_empty() {
                    break;
                }
                if *p <= reader_idx || exclusive_pieces(reader_idx, *p) {
                    continue;
                }
                let (w_lo, w_hi) = match wr {
                    Some((hi, lo)) => (*lo, *hi),
                    None => (0, usize::MAX),
                };
                if !unclobbered.iter().any(|&(lo, hi)| lo <= w_hi && w_lo <= hi) {
                    continue;
                }
                adj_sem[reader_idx].insert(*p);
                cause!(reader_idx, *p, "war");
                unclobbered = unclobbered
                    .into_iter()
                    .flat_map(|(lo, hi)| {
                        let below = (lo < w_lo).then(|| (lo, (w_lo - 1).min(hi)));
                        let above = (hi > w_hi).then(|| ((w_hi + 1).max(lo), hi));
                        below.into_iter().chain(above)
                    })
                    .collect();
            }
        }
    }

    mark("war edges", &mut t);

    // WAW: order writers that can CLOBBER each other.  `split_driver` is
    // per-variable, so one overlapping pair anywhere would otherwise make
    // every disjoint pair chain for nothing.
    {
        let mut stack: Vec<usize> = Vec::new();
        let mut visited: HashSet<usize> = HashSet::default();
        let mut waw_pairs: u64 = 0;
        let mut waw_pops: u64 = 0;
        let mut deferred: Vec<(usize, usize, VarOffset)> = Vec::new();
        // "Can `next` reach `prev`?" is asked once per candidate pair, and
        // answering it by walking the graph costs the WHOLE graph every time
        // the answer is NO -- which is the common case, so the walk dominated
        // elaboration on a large design.  A topological numbering of `adj_sem`
        // answers NO in one comparison: in a DAG a node can only reach one that
        // comes LATER, so `pos[prev] < pos[next]` rules the path out outright.
        // The walk then runs only where the numbering cannot.
        //
        // A cycle keeps its nodes out of the Kahn order, and they carry
        // `usize::MAX`.  The comparison stays exact anyway, because a numbered
        // node's predecessors are ALL numbered: nothing unnumbered reaches a
        // numbered one, so `prev` numbered and `next` not is a genuine NO, and
        // the two cases with `prev` unnumbered fall through to the walk.
        //
        // An edge added forward in this numbering keeps it valid, so the
        // numbering is never retaken; the deferred sweep does not consult it.
        //
        // ★ THE DEFERRED PAIRS ARE JUDGED AGAINST A GRAPH THAT ALREADY HOLDS
        // the fast path's edges, where before every pair saw only the edges of
        // the pairs before it.  More edges can only make more pairs reachable,
        // so this blocks the exact-pass hint at least as often as before, never
        // less.
        let topo_positions = |adj: &[HashSet<usize>]| -> Vec<usize> {
            let mut in_degree = vec![0usize; n];
            for succs in adj.iter() {
                for &v in succs {
                    in_degree[v] += 1;
                }
            }
            let mut queue: VecDeque<usize> = (0..n).filter(|&i| in_degree[i] == 0).collect();
            let mut pos = vec![usize::MAX; n];
            let mut next_pos = 0usize;
            while let Some(u) = queue.pop_front() {
                pos[u] = next_pos;
                next_pos += 1;
                for &v in &adj[u] {
                    in_degree[v] -= 1;
                    if in_degree[v] == 0 {
                        queue.push_back(v);
                    }
                }
            }
            pos
        };
        let pos = topo_positions(&adj_sem);
        // Bits each writer names, as one bounding span per statement (`None` =
        // full width).  Bounding rather than exact: a statement writing two
        // ranges of one variable keeps a single entry, and answering "can these
        // two clobber" too generously only keeps an edge.
        // Built per variable where it is used: `writer_ranges` lists a
        // statement's entries together and in statement order, so merging runs
        // of one statement yields a list a binary search reads.
        let mut per_stmt_spans: Vec<(usize, BitRange)> = Vec::new();
        let merge_spans_of = |wranges: &[(usize, BitRange)], out: &mut Vec<(usize, BitRange)>| {
            out.clear();
            for &(p, wr) in wranges {
                match out.last_mut() {
                    Some((last, merged)) if *last == p => {
                        *merged = match (*merged, wr) {
                            (Some((ah, al)), Some((bh, bl))) => Some((ah.max(bh), al.min(bl))),
                            _ => None,
                        };
                    }
                    _ => out.push((p, wr)),
                }
            }
        };
        let span_of = |spans: &[(usize, BitRange)], p: usize| -> BitRange {
            spans
                .binary_search_by_key(&p, |(q, _)| *q)
                .ok()
                .and_then(|i| spans[i].1)
        };
        // How far back a writer looks for one it can clobber.  Past this the
        // scan falls back to the immediate predecessor -- the previous
        // behaviour, and conservative, since an extra WAW edge only constrains.
        const MAX_LOOKBACK: usize = 64;
        for (key, writer_indices) in &writers {
            if split_driver.contains(key) {
                continue;
            }
            let per_stmt = writer_ranges.get(key).map(|wranges| {
                merge_spans_of(wranges, &mut per_stmt_spans);
                &per_stmt_spans[..]
            });
            let mut prevs: Vec<usize> = Vec::new();
            for (i, &next) in writer_indices.iter().enumerate().skip(1) {
                prevs.clear();
                match per_stmt {
                    Some(per_stmt) => {
                        let window = i.saturating_sub(MAX_LOOKBACK);
                        let next_span = span_of(per_stmt, next);
                        // EVERY overlapping writer before it: chaining
                        // consecutive pairs made the order transitive, and one
                        // edge does not.
                        prevs.extend(
                            writer_indices[window..i]
                                .iter()
                                .copied()
                                .filter(|&p| ranges_overlap(span_of(per_stmt, p), next_span)),
                        );
                        // Only a truncated scan leaves a pair unordered, so
                        // keep the old chaining there and nothing at all when
                        // the whole prefix is disjoint.
                        if prevs.is_empty() {
                            if window == 0 {
                                continue;
                            }
                            prevs.push(writer_indices[i - 1]);
                        }
                    }
                    None => prevs.push(writer_indices[i - 1]),
                }
                for &prev in &prevs {
                    if pos[prev] < pos[next] {
                        adj_sem[prev].insert(next);
                        cause!(prev, next, "waw");
                    } else {
                        deferred.push((prev, next, *key));
                    }
                }
            }
        }
        // The pairs the numbering could not answer.  `writers` is a HashMap, so
        // walking them in its order made the verdict depend on the hash: this
        // sort is what makes the outcome the same on every run.
        deferred.sort_unstable_by_key(|&(prev, next, _)| (prev, next));
        for (prev, next, key) in deferred {
            let mut reachable = false;
            stack.clear();
            stack.push(next);
            visited.clear();
            waw_pairs += 1;
            while let Some(node) = stack.pop() {
                waw_pops += 1;
                if node == prev {
                    reachable = true;
                    break;
                }
                if visited.insert(node) {
                    stack.extend(adj_sem[node].iter().copied());
                }
            }
            if !reachable {
                adj_sem[prev].insert(next);
                cause!(prev, next, "waw");
            } else {
                // Two overlapping writes whose order the sort cannot
                // guarantee: never claim an exact one-pass schedule.
                if !hint_blocked && Diag::Pass.on() {
                    log::info!(
                        "pass_diag: hint blocked: WAW skip prev #{prev} next #{next} var {key:?}"
                    );
                }
                hint_blocked = true;
            }
        }
        if time_stages {
            log::info!("stage_time (sort n={n}): waw walked={waw_pairs} pops={waw_pops}");
        }
    }
    mark("waw edges", &mut t);

    // Best-effort edges duplicated in the semantic class are redundant;
    // dropping them must actually remove the constraint.
    for u in 0..n {
        if !adj_sem[u].is_empty() && !adj_opt[u].is_empty() {
            let sem = &adj_sem[u];
            adj_opt[u].retain(|v| !sem.contains(v));
        }
    }

    // --- Kahn ------------------------------------------------------------
    // ONE attempt, and every edge constrains it: a graph that does not
    // linearize means the statements are tracked more coarsely than the
    // circuit wires them, and the caller answers that by splitting them
    // finer -- not by dropping edges for an order that needs extra passes.
    let order = {
        let mut in_degree: Vec<usize> = vec![0; n];
        for succs in adj_sem.iter() {
            for &v in succs {
                in_degree[v] += 1;
            }
        }
        for succs in adj_opt.iter() {
            for &v in succs {
                in_degree[v] += 1;
            }
        }
        let mut queue: VecDeque<usize> = VecDeque::new();
        for (i, &deg) in in_degree.iter().enumerate() {
            if deg == 0 {
                queue.push_back(i);
            }
        }
        let mut sorted_indices: Vec<usize> = Vec::with_capacity(n);
        let mut successors: Vec<usize> = Vec::new();
        while let Some(idx) = queue.pop_front() {
            sorted_indices.push(idx);
            successors.clear();
            successors.extend(adj_sem[idx].iter().copied());
            successors.extend(adj_opt[idx].iter().copied());
            // Index order for determinism.
            successors.sort_unstable();
            successors.dedup();
            for &succ in &successors {
                in_degree[succ] -= 1;
                if in_degree[succ] == 0 {
                    queue.push_back(succ);
                }
            }
        }
        (sorted_indices.len() == n).then_some(sorted_indices)
    };

    mark("kahn", &mut t);

    let Some(sorted_indices) = order else {
        let diag = Diag::Pass.on();
        if diag || on_cycle.is_some() {
            use daggy::petgraph::Graph;
            use daggy::petgraph::algo::tarjan_scc;
            let mut g: Graph<(), ()> = Graph::new();
            let nodes: Vec<_> = (0..n).map(|_| g.add_node(())).collect();
            for (u, succs) in adj_sem.iter().enumerate() {
                for &v in succs {
                    g.add_edge(nodes[u], nodes[v], ());
                }
            }
            for (u, succs) in adj_opt.iter().enumerate() {
                for &v in succs {
                    g.add_edge(nodes[u], nodes[v], ());
                }
            }
            let mut scc_id: Vec<usize> = vec![usize::MAX; n];
            let mut nontrivial = 0usize;
            for (i, scc) in tarjan_scc(&g).into_iter().enumerate() {
                if scc.len() > 1 {
                    nontrivial += 1;
                    for node in scc {
                        scc_id[node.index()] = i;
                    }
                }
            }
            if let Some(on_cycle) = on_cycle {
                *on_cycle = scc_id.iter().map(|&id| id != usize::MAX).collect();
            }
            if diag {
                log::info!(
                    "pass_diag: stable_topo_sort n={n}: cycle in {nontrivial} SCC(s); \
                     reporting it for the caller to split",
                );
                trace_sort_cycles(&statements, &adj_sem, &adj_opt, &scc_id, &edge_cause);
            }
        }
        return (statements, None, true);
    };

    let mut sorted = statements;
    crate::ir::comb::order::permute_in_place(&mut sorted, &sorted_indices);
    (sorted, (!hint_blocked).then_some(1), false)
}

/// `VERYL_SIM_DIAG=pass` diagnostic: BFS one shortest cycle per nontrivial
/// SCC and print it with source locations, edge class and cause, and the
/// variable ranges that connect each step.
fn trace_sort_cycles(
    statements: &[sir::Statement],
    adj_sem: &[HashSet<usize>],
    adj_opt: &[HashSet<usize>],
    scc_id: &[usize],
    edge_cause: &HashMap<(usize, usize), &'static str>,
) {
    let n = statements.len();
    // Every nontrivial SCC, not just the first: on a design with several, the
    // one that costs a settle pass is rarely the one that happens to come
    // first in statement order.
    let mut ids: Vec<usize> = Vec::new();
    for &id in scc_id.iter() {
        if id != usize::MAX && !ids.contains(&id) {
            ids.push(id);
        }
    }
    if ids.is_empty() {
        return;
    }
    for (k, id) in ids.iter().enumerate() {
        // One traced cycle names three statements; on a 1600-member SCC that
        // says nothing about WHICH modules have to be split.
        let mut files: Vec<(String, usize)> = Vec::new();
        for i in (0..n).filter(|&i| scc_id[i] == *id) {
            let f = nested_where(&statements[i]);
            let f = f.split(':').next().unwrap_or(&f).to_string();
            match files.iter_mut().find(|(name, _)| *name == f) {
                Some((_, c)) => *c += 1,
                None => files.push((f, 1)),
            }
        }
        files.sort_by_key(|a| std::cmp::Reverse(a.1));
        let top: Vec<String> = files
            .iter()
            .take(6)
            .map(|(f, c)| format!("{f}x{c}"))
            .collect();
        log::info!(
            "pass_diag: SCC {k} (id {id}) has {} members: {}",
            scc_id.iter().filter(|&&x| x == *id).count(),
            top.join(" ")
        );
    }

    const MAX_TRACED: usize = 32;
    for (k, id) in ids.iter().enumerate().take(MAX_TRACED) {
        let members: Vec<usize> = (0..n).filter(|&i| scc_id[i] == *id).collect();
        log::info!("pass_diag: cycle inside SCC {k}:");
        let mset: HashSet<usize> = members.iter().cloned().collect();
        let start = members[0];
        let mut parent: HashMap<usize, usize> = HashMap::default();
        let mut bfsq: VecDeque<usize> = VecDeque::new();
        bfsq.push_back(start);
        let mut closer: Option<usize> = None;
        'bfs: while let Some(u) = bfsq.pop_front() {
            for &v in adj_sem[u].iter().chain(adj_opt[u].iter()) {
                if !mset.contains(&v) {
                    continue;
                }
                if v == start {
                    closer = Some(u);
                    break 'bfs;
                }
                if let std::collections::hash_map::Entry::Vacant(e) = parent.entry(v) {
                    e.insert(u);
                    bfsq.push_back(v);
                }
            }
        }
        let Some(last) = closer else {
            return;
        };
        let mut path = vec![start];
        let mut cur = last;
        let mut rev = vec![];
        while cur != start {
            rev.push(cur);
            cur = parent[&cur];
        }
        rev.reverse();
        path.extend(rev);
        for (i, &m) in path.iter().enumerate() {
            let nxt = path.get(i + 1).copied().unwrap_or(start);
            let kind = if adj_sem[m].contains(&nxt) {
                "sem"
            } else {
                "opt"
            };
            let kind_of = |st: &sir::Statement| match st {
                sir::Statement::Assign(_) => "Assign",
                sir::Statement::AssignDynamic(_) => "AssignDynamic",
                sir::Statement::If(_) => "If",
                sir::Statement::Case(_) => "Case",
                sir::Statement::For(_) => "For",
                sir::Statement::SequentialBlock(_) | sir::Statement::Gated(_, _) => "SeqBlock",
                sir::Statement::TemplateCall(_) => "TemplateCall",
                sir::Statement::SystemFunctionCall(_) => "SysFn",
                _ => "?",
            };
            let desc = format!(
                "{}@{}",
                kind_of(&statements[m]),
                nested_where(&statements[m])
            );
            // The pair of RANGES is what decides whether the edge is real: the
            // writer's bits on `m` against the reader's bits on `nxt`.
            let mut w_bits = vec![];
            gather_bit_aware_outputs(&statements[m], &mut w_bits);
            let mut r_bits = vec![];
            statements[nxt].gather_reads_with_ranges(&mut r_bits);
            let mut via: Vec<String> = Vec::new();
            for (woff, wr) in &w_bits {
                for (roff, rr) in &r_bits {
                    if woff == roff && ranges_overlap(*wr, *rr) {
                        let e = format!("{woff:?} w{wr:?} r{rr:?}");
                        if !via.contains(&e) {
                            via.push(e);
                        }
                    }
                }
            }
            log::info!(
                "  cycle[{i}] #{m} {desc} -[{kind}/{}]-> #{nxt} via {}",
                edge_cause.get(&(m, nxt)).copied().unwrap_or("?"),
                via.join(", ")
            );
            // The node's OWN reads, so a cycle is readable without a second
            // dump in a different numbering space.
            {
                let mut r = vec![];
                statements[m].gather_reads_with_ranges(&mut r);
                r.sort_unstable_by_key(|(o, br)| (o.is_ff(), o.raw(), *br));
                r.dedup();
                let mut w = vec![];
                gather_bit_aware_outputs(&statements[m], &mut w);
                w.sort_unstable_by_key(|(o, br)| (o.is_ff(), o.raw(), *br));
                w.dedup();
                let fmt = |v: &[(VarOffset, BitRange)]| -> String {
                    v.iter()
                        .take(12)
                        .map(|(o, br)| match br {
                            Some((hi, lo)) => format!("{o:?}[{hi}:{lo}]"),
                            None => format!("{o:?}"),
                        })
                        .collect::<Vec<_>>()
                        .join(" ")
                };
                log::info!(
                    "        #{m} writes {} | reads {}{}",
                    fmt(&w),
                    fmt(&r),
                    if r.len() > 12 { " ..." } else { "" }
                );
                // Per-arm reads: a node that writes ONE variable from many
                // arms carries the UNION of the arms' reads, and a cycle
                // through that union is false whenever no single arm closes it.
                if let sir::Statement::Case(c) = &statements[m] {
                    for (a, arm) in c.arms.iter().enumerate() {
                        let mut ar = vec![];
                        arm.cond.gather_variable_offsets(&mut ar);
                        let mut reads: Vec<(VarOffset, BitRange)> =
                            ar.into_iter().map(|o| (o, None)).collect();
                        for st in &arm.body {
                            st.gather_reads_with_ranges(&mut reads);
                        }
                        reads.sort_unstable_by_key(|(o, br)| (o.is_ff(), o.raw(), *br));
                        reads.dedup();
                        log::info!("          arm{a} reads {}", fmt(&reads));
                    }
                }
            }
        }
    }
}
