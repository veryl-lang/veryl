use crate::backend::inst::{HierOutcome, ReuseOutcome, try_compile_inst_chunks};
use crate::ir::context::{Context, Conv, ScopeContext};
use crate::ir::derived_clock::EdgeCandidate;
use crate::ir::expression::{
    ExpressionContext, build_dynamic_write_select, dynamic_ranges_contain,
};
use crate::ir::external::{ExternalOutput, ProtoExternalComponent, ProtoExternalConnect};
use crate::ir::hier::HierInstance;
use crate::ir::module::{
    AccessOffsets, BitRange, edge_signals, gather_bit_aware_outputs, merge_event_statements,
    ranges_overlap,
};
use crate::ir::nested_tb::{self, ResetNet, TbVariable};
use crate::ir::opt::multi_write_analysis::analyze_multi_write;
use crate::ir::opt::multi_write_analysis::collect_dyn_indexed_vars;
use crate::ir::opt::version_split;
use crate::ir::partial_index::partial_index_base;
use crate::ir::statement::{
    ProtoAssignStatement, array_literal_element_exprs, const_array_element_exprs, msb_first_window,
    size_literal_rhs,
};
use crate::ir::variable::{
    ModuleVariableMeta, VarOffset, VariableMeta, align_up_64, collect_string_widths,
    create_variable_meta, ff_cacheline_pad_enabled,
};
use crate::ir::{Event, ProtoExpression, ProtoStatement, Value};
use crate::simulator_error::SimulatorError;
use crate::{HashMap, HashSet};
use std::collections::VecDeque;
use std::sync::Arc;
use veryl_analyzer::ir as air;
use veryl_analyzer::ir::peel::is_test_module;
use veryl_parser::resource_table::{self, StrId};
use veryl_parser::token_range::TokenRange;

/// Read of an `always_ff` reset net, as the `if_reset` condition.  Built as a
/// plain factor so port aliasing and selects are applied like any other read.
fn build_reset_condition(
    context: &mut Context,
    reset: &air::FfReset,
) -> Result<ProtoExpression, SimulatorError> {
    let factor = air::Factor::Variable(
        reset.id,
        reset.index.clone(),
        reset.select.clone(),
        reset.comptime.clone(),
    );
    Conv::conv(context, &air::Expression::Term(Box::new(factor)))
}

/// The declared type kind of a reset net.
fn reset_kind(context: &mut Context, id: air::VarId) -> Option<air::TypeKind> {
    context
        .scope()
        .analyzer_context
        .variables
        .get(&id)
        .map(|x| x.r#type.kind.clone())
}

/// `(active low, synchronous)` a polarity-agnostic `reset` net takes from the
/// instance ports it is wired to.
///
/// Those ports were lowered against their own declarations, so a block reading
/// the same net has to match them or the two ends of one wire run at opposite
/// polarities.  A port of THIS module is excluded: the emitted SystemVerilog
/// resolves it from `reset_type`, and so must the simulator.
fn inst_declared_reset_kind(context: &mut Context, id: air::VarId) -> Option<(bool, bool)> {
    let scope = context.scope();
    let is_port = scope
        .analyzer_context
        .variables
        .get(&id)
        .is_some_and(|v| scope.analyzer_context.port_types.contains_key(&v.path));
    if is_port {
        return None;
    }
    scope.inst_reset_kind.get(&id).copied().flatten()
}

/// True when the reset net asserts LOW.
fn reset_active_low(context: &mut Context, id: air::VarId) -> bool {
    match reset_kind(context, id) {
        Some(air::TypeKind::ResetAsyncHigh) | Some(air::TypeKind::ResetSyncHigh) => false,
        Some(air::TypeKind::ResetAsyncLow) | Some(air::TypeKind::ResetSyncLow) => true,
        _ => inst_declared_reset_kind(context, id)
            .map(|(active_low, _)| active_low)
            .unwrap_or(!context.config.abstract_reset_active_high),
    }
}

/// Which element of a `clock [N]` / `reset [N]` an `always_ff` sits on.
/// A scalar indexes nothing and is element 0.
fn edge_element(
    context: &mut Context,
    id: air::VarId,
    index: &air::VarIndex,
    token: &TokenRange,
) -> Result<u32, SimulatorError> {
    if index.dimension() == 0 {
        return Ok(0);
    }
    let scope = context.scope();
    let Some(values) = index
        .is_const()
        .then(|| index.eval_value(&mut scope.analyzer_context))
        .flatten()
    else {
        return Err(SimulatorError::unsupported_description(token));
    };
    let Some(meta) = scope.variable_meta.get(&id) else {
        return Ok(0);
    };
    let Some(elem) = meta.r#type.array.calc_index(&values) else {
        return Err(SimulatorError::unsupported_description(token));
    };
    Ok(elem as u32)
}

/// True when the reset asserts as an event of its own rather than being
/// sampled at a clock edge.
fn reset_is_async(context: &mut Context, id: air::VarId) -> bool {
    match reset_kind(context, id) {
        Some(air::TypeKind::ResetAsyncHigh) | Some(air::TypeKind::ResetAsyncLow) => true,
        Some(air::TypeKind::ResetSyncHigh) | Some(air::TypeKind::ResetSyncLow) => false,
        _ => inst_declared_reset_kind(context, id)
            .map(|(_, sync)| !sync)
            .unwrap_or(!context.config.abstract_reset_sync),
    }
}

/// Which branch a piece kept (1-based; `0` = not a branch of a conditional).
/// Two pieces of one group with DIFFERENT nonzero tags never both run; the
/// SAME tag does not imply that -- one branch can yield several pieces.
pub(crate) fn branch_tag(stmt: &ProtoStatement) -> usize {
    match stmt {
        ProtoStatement::Case(x) if !x.default.is_empty() => x.arms.len() + 1,
        ProtoStatement::Case(x) => x
            .arms
            .iter()
            .position(|arm| !arm.body.is_empty())
            .map_or(0, |b| b + 1),
        ProtoStatement::If(x) if !x.true_side.is_empty() => 1,
        ProtoStatement::If(x) if !x.false_side.is_empty() => 2,
        _ => 0,
    }
}

/// Result of the block-aware sort: the schedule, an exact required-pass
/// hint (`Some(1)` when one settle pass provably suffices), and whether
/// the sort fell back to source order (callers split and ask again, or
/// decline to use the order).
pub(crate) type SortOutcome = (Vec<ProtoStatement>, Option<usize>, bool);

/// Block-aware variant: `blocks[i]` is the source block (always_comb /
/// assign declaration) statement `i` was flattened from.  A reader binds
/// its OWN block's prior version (sequential reassignment) and reads other
/// blocks' vars SETTLED.  The one-pass hint is exact on strict success: a
/// same-block prior version is re-produced THIS pass (a block's statements
/// execute as a unit), and every other read is ordered after its writers.
pub(crate) fn stable_topo_sort_with_blocks(
    statements: Vec<ProtoStatement>,
    blocks: &[usize],
) -> SortOutcome {
    stable_topo_sort_impl(statements, Some(blocks), None, None)
}

/// As [`stable_topo_sort_with_blocks`]; on a cycle, `on_cycle[i]` also says
/// whether statement `i` sits in a nontrivial strongly connected component.
pub(crate) fn stable_topo_sort_with_blocks_on_cycle(
    statements: Vec<ProtoStatement>,
    blocks: &[usize],
    on_cycle: &mut Vec<bool>,
) -> SortOutcome {
    stable_topo_sort_impl(statements, Some(blocks), None, Some(on_cycle))
}

/// As [`stable_topo_sort_with_blocks`], plus the conditional each statement is
/// a per-branch piece of (`0` = not a piece) -- see [`branch_tag`].
pub(crate) fn stable_topo_sort_with_pieces(
    statements: Vec<ProtoStatement>,
    blocks: &[usize],
    groups: &[usize],
) -> SortOutcome {
    stable_topo_sort_impl(statements, Some(blocks), Some(groups), None)
}

/// First token anywhere in a statement tree.  Only `Assign` carries one, so a
/// conditional or a block reports `@generated` and a cycle through it cannot be
/// located in the source at all; the nearest assign inside it names the scope.
fn nested_token(stmt: &ProtoStatement) -> Option<TokenRange> {
    if let Some(t) = stmt.token().filter(|t| *t != Default::default()) {
        return Some(t);
    }
    let kids: Vec<&ProtoStatement> = match stmt {
        ProtoStatement::If(x) => x.true_side.iter().chain(x.false_side.iter()).collect(),
        ProtoStatement::Case(c) => c
            .arms
            .iter()
            .flat_map(|a| a.body.iter())
            .chain(c.default.iter())
            .collect(),
        ProtoStatement::For(f) => f.body.iter().collect(),
        ProtoStatement::SequentialBlock(b) => b.iter().collect(),
        ProtoStatement::CompiledBlock(cb) => cb.original_stmts.iter().collect(),
        _ => return None,
    };
    kids.into_iter().find_map(nested_token)
}

/// `file:line` of the nearest token, `~` marking one borrowed from a nested
/// statement rather than the statement's own.
fn nested_where(stmt: &ProtoStatement) -> String {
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
fn where_stmt(stmt: &ProtoStatement) -> String {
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
fn where_block(statements: &[ProtoStatement], blocks: Option<&[usize]>, idx: usize) -> String {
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
/// back off the piece the way [`crate::ir::module::split_tagged_by_branch`]
/// does, and how many arms it carries.
fn where_branch(stmt: &ProtoStatement) -> String {
    match stmt {
        ProtoStatement::Case(x) if !x.default.is_empty() => {
            format!(" <Case tag=default/{}>", x.arms.len())
        }
        ProtoStatement::Case(x) => format!(
            " <Case tag={:?}/{}>",
            x.arms.iter().position(|arm| !arm.body.is_empty()),
            x.arms.len()
        ),
        ProtoStatement::If(x) if !x.true_side.is_empty() => " <If tag=true>".to_string(),
        ProtoStatement::If(x) if !x.false_side.is_empty() => " <If tag=false>".to_string(),
        ProtoStatement::If(_) => " <If tag=empty>".to_string(),
        ProtoStatement::Assign(_) => " <Assign>".to_string(),
        ProtoStatement::SequentialBlock(_) => " <SeqBlock>".to_string(),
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
    statements: Vec<ProtoStatement>,
    blocks: Option<&[usize]>,
    groups: Option<&[usize]>,
    on_cycle: Option<&mut Vec<bool>>,
) -> SortOutcome {
    let n = statements.len();
    if n <= 1 {
        return (statements, Some(1), false);
    }
    // `VERYL_STAGE_TIME=1`: which of the five sections below the sort spends
    // its time in.  They have very different complexity in the number of
    // WRITES per variable, so a design that splits finely can move the cost
    // from one to another without changing the statement count much.
    let time_stages = crate::ir::module::stage_time_enabled();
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
    // Why each edge exists.  Only populated under `VERYL_PASS_DIAG`: reading a
    // cycle without it means cross-referencing a second dump in a different
    // numbering space.
    let diag = std::env::var("VERYL_PASS_DIAG").is_ok();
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
    fn guaranteed_write_spans(stmt: &ProtoStatement, key: &VarOffset) -> Vec<(usize, usize)> {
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
            ProtoStatement::Assign(a) if a.dst == *key && a.dynamic_select.is_none() => {
                match a.select {
                    None => vec![(0, usize::MAX)],
                    Some((hi, lo)) => vec![(lo, hi)],
                }
            }
            ProtoStatement::If(x) => {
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
            ProtoStatement::Case(c) => {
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
            ProtoStatement::SequentialBlock(body) => merge_spans(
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
        let (ProtoStatement::If(writer), ProtoStatement::If(reader)) =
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
        let reads_key = |side: &[ProtoStatement]| {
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
                    crate::ir::module::assign_width_of(&statements[*p], *key)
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
                    if !hint_blocked && std::env::var("VERYL_PASS_DIAG").is_ok() {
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
                if !hint_blocked && std::env::var("VERYL_PASS_DIAG").is_ok() {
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
        let diag = std::env::var("VERYL_PASS_DIAG").is_ok();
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
    crate::ir::module::permute_in_place(&mut sorted, &sorted_indices);
    (sorted, (!hint_blocked).then_some(1), false)
}

/// `VERYL_PASS_DIAG=1` diagnostic: BFS one shortest cycle per nontrivial
/// SCC and print it with source locations, edge class and cause, and the
/// variable ranges that connect each step.
fn trace_sort_cycles(
    statements: &[ProtoStatement],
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
            let kind_of = |st: &ProtoStatement| match st {
                ProtoStatement::Assign(_) => "Assign",
                ProtoStatement::AssignDynamic(_) => "AssignDynamic",
                ProtoStatement::If(_) => "If",
                ProtoStatement::Case(_) => "Case",
                ProtoStatement::For(_) => "For",
                ProtoStatement::SequentialBlock(_) => "SeqBlock",
                ProtoStatement::CompiledBlock(_) => "CompiledBlock",
                ProtoStatement::SystemFunctionCall(_) => "SysFn",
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
                if let ProtoStatement::Case(c) = &statements[m] {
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

/// A comb statement list whose reused parts stay shared with the cache they
/// came from: a test hitting the comb pipeline cache only fingerprints them.
#[derive(Default)]
pub struct CombList(Vec<CombPart>);

enum CombPart {
    Owned(Vec<ProtoStatement>),
    Shared(Arc<Vec<ProtoStatement>>),
}

impl CombPart {
    fn as_slice(&self) -> &[ProtoStatement] {
        match self {
            CombPart::Owned(v) => v,
            CombPart::Shared(v) => v,
        }
    }
}

impl From<Vec<ProtoStatement>> for CombList {
    fn from(stmts: Vec<ProtoStatement>) -> Self {
        Self(vec![CombPart::Owned(stmts)])
    }
}

impl CombList {
    pub fn push(&mut self, stmt: ProtoStatement) {
        self.extend(std::iter::once(stmt));
    }

    pub fn shared(stmts: Arc<Vec<ProtoStatement>>) -> Self {
        Self(vec![CombPart::Shared(stmts)])
    }

    pub fn append(&mut self, other: &mut CombList) {
        self.0.append(&mut other.0);
    }

    pub fn extend(&mut self, stmts: impl IntoIterator<Item = ProtoStatement>) {
        if !matches!(self.0.last(), Some(CombPart::Owned(_))) {
            self.0.push(CombPart::Owned(Vec::new()));
        }
        if let Some(CombPart::Owned(v)) = self.0.last_mut() {
            v.extend(stmts);
        }
    }

    pub fn iter(&self) -> impl Iterator<Item = &ProtoStatement> {
        self.0.iter().flat_map(|p| p.as_slice().iter())
    }

    pub fn len(&self) -> usize {
        self.0.iter().map(|p| p.as_slice().len()).sum()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn into_vec(self) -> Vec<ProtoStatement> {
        let mut out = Vec::with_capacity(self.len());
        for part in self.0 {
            match part {
                CombPart::Owned(mut v) => out.append(&mut v),
                CombPart::Shared(v) => match Arc::try_unwrap(v) {
                    Ok(mut v) => out.append(&mut v),
                    Err(v) => out.extend(v.iter().cloned()),
                },
            }
        }
        out
    }
}

/// The fingerprint of a template subtree's statements before the template
/// is built, relative to its start, and of the storage it takes.
fn hier_raw_fingerprint(
    context: &Context,
    ff_start: isize,
    comb_start: isize,
    comb: &CombList,
    post_comb_fns: &[ProtoStatement],
    events: &HashMap<Event, Vec<ProtoStatement>>,
    nested: &[HierInstance],
) -> u128 {
    use std::hash::{Hash, Hasher};
    let relative = |stmts: &mut dyn Iterator<Item = &ProtoStatement>| -> u128 {
        let mut h = crate::backend::registry::Fp128::new();
        for s in stmts {
            let mut s = s.clone();
            s.adjust_offsets(-ff_start, -comb_start);
            s.hash(&mut h);
        }
        h.finish_128()
    };
    let mut per_event: Vec<u128> = events
        .iter()
        .map(|(event, stmts)| {
            let mut h = crate::backend::registry::Fp128::new();
            event.hash(&mut h);
            h.write_u128(relative(&mut stmts.iter()));
            h.finish_128()
        })
        .collect();
    per_event.sort_unstable();
    let mut h = crate::backend::registry::Fp128::new();
    h.write_usize(context.ff_total_bytes - ff_start as usize);
    h.write_usize(context.comb_total_bytes - comb_start as usize);
    h.write_u128(relative(&mut comb.iter()));
    h.write_u128(relative(&mut post_comb_fns.iter()));
    per_event.hash(&mut h);
    // A nested template's statements are not in the lists above.
    for inst in nested {
        h.write_u128(inst.template.fingerprint());
        h.write_isize(inst.ff_delta - ff_start);
        h.write_isize(inst.comb_delta - comb_start);
    }
    h.finish_128()
}

impl std::hash::Hash for CombList {
    /// Hashes as the concatenated slice would.
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        state.write_usize(self.len());
        for s in self.iter() {
            s.hash(state);
        }
    }
}

pub struct ProtoDeclaration {
    pub event_statements: HashMap<Event, Vec<ProtoStatement>>,
    pub comb_statements: CombList,
    /// Post-comb functions: child comb-only JIT functions for pre-event eval.
    pub post_comb_fns: Vec<ProtoStatement>,
    pub child_modules: Vec<ModuleVariableMeta>,
    /// Clock-typed and async-reset-typed non-port variables discovered
    /// inside child instances.  Bubbled up through `Inst` declarations so
    /// the top module sees every derived clock and internally produced
    /// reset across the hierarchy, not just its own locals.
    pub derived_clock_candidates: Vec<EdgeCandidate>,
    /// User-defined component instances declared at this level, and those
    /// of nested test modules under their hierarchical names.
    pub external_components: Vec<ProtoExternalComponent>,
    /// Testbench-facing variables of nested test modules.
    pub tb_variables: Vec<TbVariable>,
    /// Nested testbench reset nets used to resolve component reference events.
    pub tb_reset_nets: Vec<ResetNet>,
    /// Template instances whose comb logic the top schedules (see `ir::hier`).
    pub(crate) hier_instances: Vec<HierInstance>,
}

impl Conv<&air::Declaration> for ProtoDeclaration {
    fn conv(context: &mut Context, src: &air::Declaration) -> Result<Self, SimulatorError> {
        match src {
            air::Declaration::Comb(x) => {
                let mut comb_statements = vec![];
                let prev_in_comb = context.in_comb;
                context.in_comb = true;
                let mut conv_err = None;
                for stmt in &x.statements {
                    match Conv::conv(context, stmt) {
                        Ok(stmts) => {
                            let stmts: Vec<ProtoStatement> = stmts;
                            comb_statements.extend(stmts);
                        }
                        Err(e) => {
                            conv_err = Some(e);
                            break;
                        }
                    }
                }
                context.in_comb = prev_in_comb;
                if let Some(e) = conv_err {
                    return Err(e);
                }
                #[allow(unused_mut)]
                let mut comb_statements = crate::ir::module::order_comb_block(comb_statements);
                // Version-split runs here, before chunk compilation and the
                // cross-test caches, so every module's always_comb is seen
                // while still a flat SequentialBlock (at top level the DUT's
                // blocks end up nested inside CompiledBlocks).
                // Skipped when a statement in the block reads a whole memory:
                // the pass's select chains over such reads buy nothing.
                #[cfg(not(target_family = "wasm"))]
                if version_split::pass_enabled(context.config.use_4state)
                    && !crate::ir::deps::stmts_infeasible(&comb_statements)
                {
                    // Fresh comb offsets for rename temps come from the same
                    // allocator as function locals; instance-reuse records
                    // the post-conv size, so cache replay stays consistent.
                    // A temp has no `VariableMeta`; recording it as a
                    // relocation of the variable it serves lets the owner
                    // tables adopt it (see `Context::comb_reloc`).
                    let use_4state = context.config.use_4state;
                    let comb_total = &mut context.comb_total_bytes;
                    let comb_reloc = &mut context.comb_reloc;
                    let mut alloc = |width: usize, from: isize| -> isize {
                        let nb = crate::ir::variable::native_bytes(width);
                        let vs = crate::ir::variable::value_size(nb, use_4state);
                        let off = *comb_total as isize;
                        *comb_total += vs;
                        comb_reloc.push((from, off, vs));
                        off
                    };
                    let stats = version_split::run(&mut comb_statements, &mut alloc);
                    version_split::accumulate(&stats);
                }
                Ok(ProtoDeclaration {
                    event_statements: HashMap::default(),
                    comb_statements: comb_statements.into(),
                    post_comb_fns: vec![],
                    child_modules: vec![],
                    derived_clock_candidates: vec![],
                    external_components: vec![],
                    tb_variables: vec![],
                    tb_reset_nets: vec![],
                    hier_instances: vec![],
                })
            }
            air::Declaration::Ff(x) => {
                // Converted before the body so statements its own conversion
                // defers (an inlined function inside an index) stay separable
                // from the body's.
                let reset_cond = match &x.reset {
                    Some(reset) => {
                        let cond = build_reset_condition(context, reset)?;
                        let pending = std::mem::take(&mut context.pending_statements);
                        Some((cond, pending))
                    }
                    None => None,
                };

                let mut statements = vec![];
                for stmt in &x.statements {
                    let stmts: Vec<ProtoStatement> = Conv::conv(context, stmt)?;
                    statements.extend(stmts);
                }

                let clock_elem =
                    edge_element(context, x.clock.id, &x.clock.index, &x.clock.comptime.token)?;
                let clock_event = Event::Clock(x.clock.id, clock_elem);
                let mut event_statements: HashMap<Event, Vec<ProtoStatement>> = HashMap::default();

                if let Some(reset) = &x.reset {
                    let (mut cond, mut clock_stmts) = reset_cond.unwrap();
                    let head = statements.remove(0);
                    let (mut true_side, mut false_side) = head.split_if_reset().unwrap();
                    // Statements after `if_reset` run on both reset and clock
                    // edges, so append to both branches instead of dropping them.
                    true_side.extend(statements.iter().cloned());
                    false_side.extend(statements);

                    // The `negedge rst_n` arm of the sensitivity list: an async
                    // reset must also reach a block whose clock is stopped, and
                    // no clock-edge test can express that.  Reaching a block
                    // through both arms in one step runs its reset branch twice,
                    // as it does in SystemVerilog.  A sync reset has no such arm.
                    if reset_is_async(context, reset.id) {
                        let elem =
                            edge_element(context, reset.id, &reset.index, &reset.comptime.token)?;
                        event_statements.insert(Event::Reset(reset.id, elem), true_side.clone());
                    }

                    // The `if (rst)` of the emitted body: a reset produced by
                    // `assign`, by a cast, or by another `always_ff` has no
                    // assertion event and is reached only this way.
                    //
                    // An unknown reset takes the data branch for either polarity.
                    // Swapping the branches for active-low is equivalent to !rst
                    // only in two-state simulation.
                    if reset_active_low(context, reset.id) {
                        if context.config.use_4state {
                            cond = ProtoExpression::Unary {
                                op: air::Op::LogicNot,
                                x: Box::new(cond),
                                width: 1,
                                expr_context: ExpressionContext {
                                    width: 1,
                                    signed: false,
                                },
                            };
                        } else {
                            std::mem::swap(&mut true_side, &mut false_side);
                        }
                    }
                    clock_stmts.push(ProtoStatement::If(crate::ir::ProtoIfStatement {
                        cond: Some(cond),
                        true_side,
                        false_side,
                    }));
                    event_statements.insert(clock_event, clock_stmts);
                } else {
                    event_statements.insert(clock_event, statements);
                }

                Ok(ProtoDeclaration {
                    event_statements,
                    comb_statements: CombList::default(),
                    post_comb_fns: vec![],
                    child_modules: vec![],
                    derived_clock_candidates: vec![],
                    external_components: vec![],
                    tb_variables: vec![],
                    tb_reset_nets: vec![],
                    hier_instances: vec![],
                })
            }
            air::Declaration::Inst(x) => Conv::conv(context, x.as_ref()),
            air::Declaration::Initial(x) => {
                context.in_initial = true;
                let mut initial_statements = vec![];
                let mut conv_err = None;
                for stmt in &x.statements {
                    match Conv::conv(context, stmt) {
                        Ok(stmts) => {
                            let stmts: Vec<ProtoStatement> = stmts;
                            initial_statements.extend(stmts);
                        }
                        Err(e) => {
                            conv_err = Some(e);
                            break;
                        }
                    }
                }
                context.in_initial = false;
                if let Some(e) = conv_err {
                    return Err(e);
                }
                let mut event_statements = HashMap::default();
                event_statements.insert(Event::Initial, initial_statements);
                Ok(ProtoDeclaration {
                    event_statements,
                    comb_statements: CombList::default(),
                    post_comb_fns: vec![],
                    child_modules: vec![],
                    derived_clock_candidates: vec![],
                    external_components: vec![],
                    tb_variables: vec![],
                    tb_reset_nets: vec![],
                    hier_instances: vec![],
                })
            }
            air::Declaration::Final(x) => {
                let mut final_statements = vec![];
                for stmt in &x.statements {
                    let stmts: Vec<ProtoStatement> = Conv::conv(context, stmt)?;
                    final_statements.extend(stmts);
                }
                let mut event_statements = HashMap::default();
                event_statements.insert(Event::Final, final_statements);
                Ok(ProtoDeclaration {
                    event_statements,
                    comb_statements: CombList::default(),
                    post_comb_fns: vec![],
                    child_modules: vec![],
                    derived_clock_candidates: vec![],
                    external_components: vec![],
                    tb_variables: vec![],
                    tb_reset_nets: vec![],
                    hier_instances: vec![],
                })
            }
            air::Declaration::Unsupported(token) => {
                Err(SimulatorError::unsupported_description(token))
            }
            air::Declaration::External(x) => {
                let mut connects = vec![];
                for c in &x.connects {
                    let expr: ProtoExpression = Conv::conv(context, &c.expr)?;
                    // Only a plain (unindexed, unselected) variable
                    // connection can serve as a component output.
                    let output_id = c.output.as_ref().and_then(|dst| {
                        (dst.index.indices.is_empty()
                            && dst.select.0.is_empty()
                            && dst.select.1.is_none())
                        .then_some(dst.id)
                    });
                    let output = match output_id {
                        Some(id) => {
                            let meta = context.scope().variable_meta.get(&id);
                            let Some((meta, element)) =
                                meta.and_then(|x| Some((x, x.elements.first()?)))
                            else {
                                return Err(SimulatorError::unsupported_description(&c.token));
                            };
                            Some(ExternalOutput {
                                offset: element.current,
                                native_bytes: meta.native_bytes,
                                width: meta.width,
                                name: resource_table::insert_str(&meta.path.to_string()),
                            })
                        }
                        None => None,
                    };
                    // Clock/reset events fire on the connected variable;
                    // input-only (modport) connections carry it in the
                    // expression rather than `output`. Hierarchical
                    // references have no VarId here; their event key is
                    // recovered after hier resolution in module conv.
                    let event_var = output_id.or_else(|| {
                        if !(c.is_clock || c.is_reset) {
                            return None;
                        }
                        if let air::Expression::Term(term) = &c.expr
                            && let air::Factor::Variable(var_id, _, _, _) = term.as_ref()
                        {
                            Some(*var_id)
                        } else {
                            None
                        }
                    });
                    connects.push(ProtoExternalConnect {
                        port: c.port,
                        expr,
                        output,
                        input: c.input,
                        group: c.group,
                        member: c.member,
                        event_var: event_var.map(|id| (id, 0)),
                        is_clock: c.is_clock,
                        is_reset: c.is_reset,
                        width: c.width,
                        deferred: None,
                        token: c.token,
                    });
                }
                Ok(ProtoDeclaration {
                    event_statements: HashMap::default(),
                    comb_statements: CombList::default(),
                    post_comb_fns: vec![],
                    child_modules: vec![],
                    derived_clock_candidates: vec![],
                    external_components: vec![ProtoExternalComponent {
                        name: x.name,
                        component: x.component,
                        params: x.params.clone(),
                        connects,
                        is_var_form: x.is_var_form,
                        token: x.token,
                    }],
                    tb_variables: vec![],
                    tb_reset_nets: vec![],
                    hier_instances: vec![],
                })
            }
            air::Declaration::Null => Ok(ProtoDeclaration {
                event_statements: HashMap::default(),
                comb_statements: CombList::default(),
                post_comb_fns: vec![],
                child_modules: vec![],
                derived_clock_candidates: vec![],
                external_components: vec![],
                tb_variables: vec![],
                tb_reset_nets: vec![],
                hier_instances: vec![],
            }),
        }
    }
}

fn reference_copies(
    mask: &num_bigint::BigUint,
    from: &super::variable::VariableElement,
    to: &super::variable::VariableElement,
    full_width: usize,
    token: TokenRange,
    initial: bool,
) -> Vec<ProtoStatement> {
    let mut statements = vec![];
    let mut bit = 0;
    while bit < full_width {
        if !mask.bit(bit as u64) {
            bit += 1;
            continue;
        }
        let lsb = bit;
        while bit + 1 < full_width && mask.bit((bit + 1) as u64) {
            bit += 1;
        }
        let msb = bit;
        let width = msb - lsb + 1;
        let select = (width != full_width).then_some((msb, lsb));
        let expr = ProtoExpression::Variable {
            var_offset: from.current,
            select,
            dynamic_select: None,
            width,
            var_full_width: full_width,
            expr_context: ExpressionContext {
                width,
                signed: false,
            },
        };
        let assign = ProtoAssignStatement {
            dst: to.current,
            dst_width: full_width,
            select,
            dynamic_select: None,
            rhs_select: None,
            expr,
            dst_ff_current_offset: to.current_offset(),
            comb_direct: to.is_ff() && !initial,
            token,
        };
        // A dual-slot FF read-modify-write preserves other bits
        // from its next slot. Keep copied bits there too, matching
        // ordinary combinational assignment lowering.
        if to.is_ff() && to.next_offset != to.current_offset() {
            statements.push(ProtoStatement::Assign(ProtoAssignStatement {
                dst: VarOffset::Ff(to.next_offset),
                ..assign.clone()
            }));
        }
        statements.push(ProtoStatement::Assign(assign));
        bit += 1;
    }
    statements
}

/// Port names may denote the same actual interface element. Resolve this
/// before lowering the child so procedural reads and writes use one slot.
fn interface_reference_bindings(
    analyzer: &mut veryl_analyzer::conv::Context,
    metas: &HashMap<air::VarId, super::variable::VariableMeta>,
    inst: &air::InstDeclaration,
    module: &air::Module,
) -> Result<Vec<air::InstInterfaceBinding>, SimulatorError> {
    fn targets(
        analyzer: &mut veryl_analyzer::conv::Context,
        metas: &HashMap<air::VarId, super::variable::VariableMeta>,
        module: &air::Module,
        binding: &air::InstInterfaceBinding,
    ) -> Option<Vec<VarOffset>> {
        let child = module.variables.get(&binding.child)?;
        let parent = metas.get(&binding.parent)?;
        if !binding.index.is_const()
            || !binding.select.is_empty()
            || child.r#type.total_width() != Some(parent.width)
        {
            return None;
        }
        let selection = binding
            .index
            .eval_selection(analyzer, &parent.r#type.array)?;
        if selection.result_start != 0 || child.r#type.total_array() != Some(selection.length) {
            return None;
        }
        Some(
            parent.elements[selection.source_start..selection.source_start + selection.length]
                .iter()
                .map(|e| e.current)
                .collect(),
        )
    }
    let mut bindings = vec![];
    let mut actuals = HashSet::default();
    for binding in &inst.interface_bindings {
        if !module
            .variables
            .get(&binding.child)
            .is_some_and(|v| v.kind == air::VarKind::Inout)
        {
            continue;
        }
        actuals.extend(
            targets(analyzer, metas, module, binding)
                .ok_or_else(|| SimulatorError::unsupported_description(&inst.token))?,
        );
        bindings.push(binding.clone());
    }
    if bindings.is_empty() {
        return Ok(bindings);
    }
    let is_modport = |id: &air::VarId| {
        module.variables.get(id).is_some_and(|v| {
            module.port_types.iter().any(|(path, (ty, _))| {
                matches!(ty.kind, air::TypeKind::Modport(..)) && v.path.starts_with(&path.0)
            })
        })
    };
    let mut candidates = vec![];
    for input in &inst.inputs {
        if is_modport(&input.id)
            && let air::Expression::Term(factor) = &input.expr
            && let air::Factor::Variable(parent, index, select, _) = factor.as_ref()
        {
            candidates.push(air::InstInterfaceBinding {
                child: input.id,
                parent: *parent,
                index: index.clone(),
                select: select.clone(),
            });
        }
    }
    for output in &inst.outputs {
        if is_modport(&output.id)
            && let [dst] = output.dst.as_slice()
        {
            candidates.push(air::InstInterfaceBinding {
                child: output.id,
                parent: dst.id,
                index: dst.index.clone(),
                select: dst.select.clone(),
            });
        }
    }
    for binding in candidates {
        if let Some(selected) = targets(analyzer, metas, module, &binding)
            && selected.iter().any(|offset| actuals.contains(offset))
        {
            bindings.push(binding);
        }
    }
    Ok(bindings)
}

fn interface_reference_aliases(
    context: &mut Context,
    inst: &air::InstDeclaration,
    module: &air::Module,
    bindings: &[air::InstInterfaceBinding],
) -> Result<Vec<Vec<(air::VarId, usize)>>, SimulatorError> {
    let mut groups: HashMap<VarOffset, Vec<(air::VarId, usize)>> = HashMap::default();
    for binding in bindings {
        let Some(child) = module.variables.get(&binding.child) else {
            continue;
        };
        let scope = context.scope();
        let parent = scope
            .variable_meta
            .get(&binding.parent)
            .ok_or_else(|| SimulatorError::unsupported_description(&inst.token))?;
        if !binding.index.is_const()
            || !binding.select.is_empty()
            || child.r#type.total_width() != Some(parent.width)
        {
            return Err(SimulatorError::unsupported_description(&inst.token));
        }
        let selection = binding
            .index
            .eval_selection(&mut scope.analyzer_context, &parent.r#type.array)
            .ok_or_else(|| SimulatorError::unsupported_description(&inst.token))?;
        if selection.result_start != 0 || child.r#type.total_array() != Some(selection.length) {
            return Err(SimulatorError::unsupported_description(&inst.token));
        }
        for element in 0..selection.length {
            let group = groups
                .entry(parent.elements[selection.source_start + element].current)
                .or_default();
            let member = (binding.child, element);
            if !group.contains(&member) {
                group.push(member);
            }
        }
    }
    Ok(groups.into_values().filter(|g| g.len() > 1).collect())
}

fn coalesce_interface_references(
    groups: &[Vec<(air::VarId, usize)>],
    metas: &mut HashMap<air::VarId, super::variable::VariableMeta>,
) {
    if groups.is_empty() {
        return;
    }
    for group in groups {
        // An FF writer needs FF storage. Combinational writes to that shared
        // slot use the existing direct-store and shadow-mirroring lowering.
        let uniform_ff = group
            .iter()
            .find(|(id, _)| metas[id].elements.iter().all(|e| e.is_ff()));
        let shared = uniform_ff
            .map(|(id, element)| &metas[id].elements[*element])
            .or_else(|| {
                group
                    .iter()
                    .map(|(id, element)| &metas[id].elements[*element])
                    .find(|e| e.is_ff())
            })
            .unwrap_or(&metas[&group[0].0].elements[group[0].1])
            .clone();
        for (id, element) in group {
            metas.get_mut(id).unwrap().elements[*element] = shared.clone();
        }
    }
    for meta in metas.values_mut() {
        if meta.elements.len() < 2 {
            continue;
        }
        let first = &meta.elements[0];
        let stride = meta.elements[1].current_offset() - first.current_offset();
        let uniform = meta.elements.iter().enumerate().all(|(i, element)| {
            element.is_ff() == first.is_ff()
                && element.current_offset() == first.current_offset() + stride * i as isize
                && (!first.is_ff()
                    || element.next_offset == first.next_offset + stride * i as isize)
        });
        if meta.uniform_buffer != uniform {
            std::sync::Arc::make_mut(&mut meta.shape).uniform_buffer = uniform;
        }
    }
}

fn connect_interface_references(
    context: &mut Context,
    inst: &air::InstDeclaration,
    module: &air::Module,
    child_metas: &HashMap<air::VarId, super::variable::VariableMeta>,
    bindings: &[air::InstInterfaceBinding],
) -> Result<Vec<ProtoStatement>, SimulatorError> {
    let mut statements = vec![];
    let mut output_masks: HashMap<VarOffset, num_bigint::BigUint> = HashMap::default();
    for binding in bindings {
        if let Some(child) = child_metas.get(&binding.child) {
            let elements = child.elements.len();
            let masks = if module.is_direction_free_member(binding.child) {
                module.write_summary.driven_masks(binding.child, elements)
            } else if inst.outputs.iter().any(|o| o.id == binding.child) {
                vec![(num_bigint::BigUint::from(1u32) << child.width) - 1u32; elements]
            } else {
                vec![num_bigint::BigUint::default(); elements]
            };
            for (meta, mask) in child.elements.iter().zip(masks) {
                *output_masks.entry(meta.current).or_default() |= mask;
            }
        }
    }
    let mut connected = HashSet::default();
    for binding in bindings {
        let child = child_metas
            .get(&binding.child)
            .ok_or_else(|| SimulatorError::unsupported_description(&inst.token))?;
        let scope = context.scope();
        let parent = scope
            .variable_meta
            .get(&binding.parent)
            .cloned()
            .ok_or_else(|| SimulatorError::unsupported_description(&inst.token))?;
        if !binding.index.is_const() {
            return Err(SimulatorError::unsupported_description(&inst.token));
        }
        let selection = binding
            .index
            .eval_selection(&mut scope.analyzer_context, &parent.r#type.array)
            .ok_or_else(|| SimulatorError::unsupported_description(&inst.token))?;
        if !binding.select.is_empty()
            || parent.width != child.width
            || selection.result_start != 0
            || selection.length != child.elements.len()
        {
            return Err(SimulatorError::unsupported_description(&inst.token));
        }
        let full = (num_bigint::BigUint::from(1u32) << child.width) - 1u32;
        for (element, child_element) in child.elements.iter().enumerate() {
            let parent_element = &parent.elements[selection.source_start + element];
            if !connected.insert((parent_element.current, child_element.current)) {
                continue;
            }
            let output_mask = output_masks
                .get(&child_element.current)
                .cloned()
                .unwrap_or_default()
                & &full;
            let input_mask = &full ^ &output_mask;
            for (mask, from, to) in [
                (&input_mask, parent_element, child_element),
                (&output_mask, child_element, parent_element),
            ] {
                statements.extend(reference_copies(
                    mask,
                    from,
                    to,
                    child.width,
                    inst.token,
                    false,
                ));
            }
        }
    }
    Ok(statements)
}

/// Initial stores operate on the referenced net even when its runtime writer
/// lives in a child. Recover the binding tree from metas so cached subtrees
/// receive the same initialization as freshly lowered instances.
pub(crate) fn propagate_interface_initialization(
    module: &air::Module,
    metas: &HashMap<air::VarId, super::variable::VariableMeta>,
    children: &[ModuleVariableMeta],
    events: &mut HashMap<Event, Vec<ProtoStatement>>,
) -> Result<(), SimulatorError> {
    if !events.keys().any(Event::is_initial) {
        return Ok(());
    }
    struct Binding {
        from: super::variable::VariableElement,
        to: super::variable::VariableElement,
        mask: num_bigint::BigUint,
        width: usize,
        token: TokenRange,
    }
    fn collect(
        module: &air::Module,
        metas: &HashMap<air::VarId, super::variable::VariableMeta>,
        children: &[ModuleVariableMeta],
        bindings: &mut Vec<Binding>,
    ) -> Result<(), SimulatorError> {
        let mut analyzer = None;
        for decl in &module.declarations {
            let air::Declaration::Inst(inst) = decl else {
                continue;
            };
            let air::Component::Module(child_module) = inst.component.as_ref() else {
                continue;
            };
            let Some(child_meta) = children
                .iter()
                .find(|m| m.name == inst.name && m.hierarchy == inst.hierarchy)
            else {
                continue;
            };
            let references = if inst.interface_bindings.iter().any(|b| {
                child_module
                    .variables
                    .get(&b.child)
                    .is_some_and(|v| v.kind == air::VarKind::Inout)
            }) {
                let analyzer = analyzer.get_or_insert_with(|| {
                    let mut analyzer = veryl_analyzer::conv::Context::default();
                    analyzer.variables = module.variables.clone();
                    analyzer.functions = module.functions.clone();
                    analyzer
                });
                interface_reference_bindings(analyzer, metas, inst, child_module)?
            } else {
                vec![]
            };
            for binding in &references {
                let (Some(parent), Some(child)) = (
                    metas.get(&binding.parent),
                    child_meta.variable_meta.get(&binding.child),
                ) else {
                    continue;
                };
                let analyzer = analyzer.get_or_insert_with(|| {
                    let mut analyzer = veryl_analyzer::conv::Context::default();
                    analyzer.variables = module.variables.clone();
                    analyzer.functions = module.functions.clone();
                    analyzer
                });
                let Some(selection) = binding.index.eval_selection(analyzer, &parent.r#type.array)
                else {
                    continue;
                };
                let direction_free = child_module.is_direction_free_member(binding.child);
                let elements = child.elements.len();
                let full = (num_bigint::BigUint::from(1u32) << child.width) - 1u32;
                let (output_masks, initial_masks) = if direction_free {
                    let summary = &child_module.write_summary;
                    let initial = if summary.writes(binding.child).next().is_some() {
                        summary.written_masks(binding.child, elements)
                    } else {
                        vec![full.clone(); elements]
                    };
                    (summary.driven_masks(binding.child, elements), initial)
                } else if inst.outputs.iter().any(|o| o.id == binding.child) {
                    (vec![full.clone(); elements], vec![full.clone(); elements])
                } else {
                    (
                        vec![num_bigint::BigUint::default(); elements],
                        vec![full.clone(); elements],
                    )
                };
                for ((element, child_element), (output_mask, initial_mask)) in child
                    .elements
                    .iter()
                    .enumerate()
                    .zip(output_masks.into_iter().zip(initial_masks))
                {
                    let parent_element = &parent.elements[selection.source_start + element];
                    if output_mask != 0u32.into() {
                        bindings.push(Binding {
                            from: parent_element.clone(),
                            to: child_element.clone(),
                            mask: output_mask,
                            width: child.width,
                            token: inst.token,
                        });
                    }
                    // Any initial store in the child reaches the same net,
                    // including bits with a runtime writer in the child.
                    if initial_mask != 0u32.into() {
                        bindings.push(Binding {
                            from: child_element.clone(),
                            to: parent_element.clone(),
                            mask: initial_mask,
                            width: child.width,
                            token: inst.token,
                        });
                    }
                }
            }
            collect(
                child_module,
                &child_meta.variable_meta,
                &child_meta.children,
                bindings,
            )?;
        }
        Ok(())
    }
    let mut bindings = vec![];
    collect(module, metas, children, &mut bindings)?;
    if bindings.is_empty() {
        return Ok(());
    }
    fn rewrite(statements: &mut Vec<ProtoStatement>, bindings: &HashMap<VarOffset, Vec<&Binding>>) {
        let mut result = vec![];
        for mut statement in std::mem::take(statements) {
            match &mut statement {
                ProtoStatement::If(x) => {
                    rewrite(&mut x.true_side, bindings);
                    rewrite(&mut x.false_side, bindings);
                    result.push(statement);
                    continue;
                }
                ProtoStatement::Case(x) => {
                    for arm in &mut x.arms {
                        rewrite(&mut arm.body, bindings);
                    }
                    rewrite(&mut x.default, bindings);
                    result.push(statement);
                    continue;
                }
                ProtoStatement::For(x) => {
                    rewrite(&mut x.body, bindings);
                    result.push(statement);
                    continue;
                }
                ProtoStatement::SequentialBlock(body) => {
                    rewrite(body, bindings);
                    result.push(statement);
                    continue;
                }
                ProtoStatement::CompiledBlock(x) if !x.original_stmts.is_empty() => {
                    let mut body = x.original_stmts.as_ref().clone();
                    rewrite(&mut body, bindings);
                    result.extend(body);
                    continue;
                }
                _ => {}
            }
            if let ProtoStatement::AssignDynamic(x) = &statement {
                // Match only referenced elements, keeping unconnected storage
                // on the original path. Test the index before executing the
                // store so an RHS/LHS update cannot change which alias receives it.
                let mut indices: Vec<_> = bindings
                    .keys()
                    .filter_map(|offset| {
                        if offset.is_ff() != x.dst_base.is_ff() {
                            return None;
                        }
                        let delta = offset.raw() - x.dst_base.raw();
                        if x.dst_stride == 0 || delta % x.dst_stride != 0 {
                            return None;
                        }
                        let index = delta / x.dst_stride;
                        (index >= 0 && (index as usize) < x.dst_num_elements)
                            .then_some(index as usize)
                    })
                    .collect();
                if x.dst_stride == 0 && bindings.contains_key(&x.dst_base) {
                    indices.extend(0..x.dst_num_elements);
                }
                // A narrow index cannot address every element. Avoid
                // truncating an unreachable element into a matching index.
                let index_bits = x
                    .dst_index_expr
                    .width()
                    .saturating_sub(usize::from(x.dst_index_expr.expr_context().signed));
                indices.retain(|index| {
                    index_bits >= usize::BITS as usize || (*index >> index_bits) == 0
                });
                indices.sort_unstable();
                indices.dedup();
                if !indices.is_empty() {
                    let mut fallback = vec![statement.clone()];
                    for index in indices.into_iter().rev() {
                        let slot = x.dst_base.raw() + x.dst_stride * index as isize;
                        let mut body = vec![ProtoStatement::Assign(ProtoAssignStatement {
                            dst: VarOffset::new(x.dst_base.is_ff(), slot),
                            dst_width: x.dst_width,
                            select: x.select,
                            dynamic_select: x.dynamic_select.clone(),
                            rhs_select: x.rhs_select,
                            expr: x.expr.clone(),
                            dst_ff_current_offset: x.dst_ff_current_base_offset
                                + x.dst_stride * index as isize,
                            comb_direct: x.comb_direct,
                            token: TokenRange::default(),
                        })];
                        rewrite(&mut body, bindings);
                        let width = x.dst_index_expr.width();
                        let operand_context = x.dst_index_expr.expr_context();
                        let cond = ProtoExpression::Binary {
                            x: Box::new(x.dst_index_expr.clone()),
                            op: air::Op::Eq,
                            y: Box::new(ProtoExpression::Value {
                                value: Value::new(index as u64, width, operand_context.signed),
                                width,
                                expr_context: *operand_context,
                            }),
                            width: 1,
                            expr_context: ExpressionContext {
                                width: 1,
                                signed: false,
                            },
                        };
                        fallback = vec![ProtoStatement::If(super::statement::ProtoIfStatement {
                            cond: Some(cond),
                            true_side: body,
                            false_side: fallback,
                        })];
                    }
                    result.extend(fallback);
                    continue;
                }
            }
            let mut written = vec![];
            match &statement {
                ProtoStatement::Assign(x) => written.push((x.dst, x.select)),
                ProtoStatement::SystemFunctionCall(
                    super::statement::ProtoSystemFunctionCall::Readmemh { elements, .. },
                ) => {
                    written.extend(elements.iter().map(|e| (e.current, None)));
                }
                _ => {}
            }
            let mut stores = vec![statement];
            let coverage = |range: BitRange, width: usize| match range {
                Some((msb, lsb)) => {
                    ((num_bigint::BigUint::from(1u32) << (msb - lsb + 1)) - 1u32) << lsb
                }
                None => (num_bigint::BigUint::from(1u32) << width) - 1u32,
            };
            let mut seen: HashMap<VarOffset, num_bigint::BigUint> = HashMap::default();
            for (offset, range) in &written {
                if let Some(edges) = bindings.get(offset) {
                    *seen.entry(*offset).or_default() |= coverage(*range, edges[0].width);
                }
            }
            let mut pending: VecDeque<_> = written.into();
            while let Some((offset, range)) = pending.pop_front() {
                let Some(edges) = bindings.get(&offset) else {
                    continue;
                };
                for binding in edges {
                    let mask = coverage(range, binding.width) & &binding.mask;
                    let previous = seen.entry(binding.to.current).or_default();
                    let mask = &mask ^ (&mask & &*previous);
                    if mask == 0u32.into() {
                        continue;
                    }
                    *previous |= &mask;
                    let copies = reference_copies(
                        &mask,
                        &binding.from,
                        &binding.to,
                        binding.width,
                        binding.token,
                        true,
                    );
                    let mut outputs = vec![];
                    for copy in &copies {
                        gather_bit_aware_outputs(copy, &mut outputs);
                    }
                    pending.extend(outputs);
                    stores.extend(copies);
                }
            }
            // A testbench settles comb logic between statements. Keep the
            // original store and reference updates atomic, or the runtime
            // output copy can overwrite the new parent value first.
            if stores.len() > 1 {
                result.push(ProtoStatement::SequentialBlock(stores));
            } else {
                result.extend(stores);
            }
        }
        *statements = result;
    }
    let mut edges: HashMap<VarOffset, Vec<&Binding>> = HashMap::default();
    for binding in &bindings {
        edges.entry(binding.from.current).or_default().push(binding);
    }
    for (event, statements) in events {
        if event.is_initial() {
            rewrite(statements, &edges);
        }
    }
    Ok(())
}

fn input_port_array_elements(
    context: &mut Context,
    input: &air::Expression,
    port: &VariableMeta,
) -> Result<Option<Vec<ProtoExpression>>, SimulatorError> {
    let count = port.elements.len();
    let target = &port.r#type;
    let mut expressions = if let Some(elements) =
        super::expression::array_slice_elements(context, input, Some(target))?
    {
        if elements.len() != count {
            return Err(SimulatorError::unsupported_description(
                &input.token_range(),
            ));
        }
        elements
    } else if let Some(elements) = const_array_element_exprs(context, input, Some(target), count)? {
        return Ok(Some(elements));
    } else if let Some(elements) = array_literal_element_exprs(context, input, target, count)? {
        elements
    } else {
        return input_port_array_variable(context, input, port);
    };

    for expr in &mut expressions {
        size_literal_rhs(expr, None, None, port.width);
    }
    Ok(Some(expressions))
}

fn input_port_array_variable(
    context: &mut Context,
    input: &air::Expression,
    port: &VariableMeta,
) -> Result<Option<Vec<ProtoExpression>>, SimulatorError> {
    // The shape also distinguishes a one-element array port from a scalar.
    if port.r#type.array.is_empty() {
        return Ok(None);
    }
    let air::Expression::Term(factor) = input else {
        return Ok(None);
    };
    let air::Factor::Variable(id, index, select, _) = factor.as_ref() else {
        return Ok(None);
    };
    if !select.is_empty() {
        return Ok(None);
    }

    let scope = context.scope();
    let Some(source) = scope.variable_meta.get(id) else {
        return Ok(None);
    };
    let count = port.elements.len();
    let base = if index.indices.is_empty() {
        Some(0)
    } else {
        index
            .eval_value(&mut scope.analyzer_context)
            .and_then(|indices| {
                partial_index_base(
                    source.r#type.array.as_slice(),
                    &indices,
                    count,
                    source.elements.len(),
                )
            })
    };
    let Some(base) = base else {
        return Ok(None);
    };
    let token = input.token_range();
    let elements = source
        .elements
        .get(base..base + count)
        .ok_or_else(|| SimulatorError::unsupported_description(&token))?;
    let mut expressions = Vec::with_capacity(count);
    let source_is_string = source.r#type.is_string();
    let width = if source_is_string {
        source.width
    } else {
        port.width
    };
    for element in elements {
        let read = ProtoExpression::Variable {
            var_offset: element.current,
            select: None,
            dynamic_select: None,
            width,
            var_full_width: width,
            expr_context: ExpressionContext {
                width,
                signed: false,
            },
        };
        let expr = if source_is_string {
            super::string_type_utils::cast(
                read,
                source.string_width,
                port.r#type.is_string(),
                "a bit operation",
                &token,
                ExpressionContext {
                    width: port.width,
                    signed: false,
                },
            )?
        } else {
            read
        };
        expressions.push(expr);
    }
    Ok(Some(expressions))
}

/// At a hierarchy template's boundary, the parent net each clock or reset
/// port is wired to: the instance's events read it instead of the port, as
/// aliasing would.  The port copy settles with the comb logic, after the
/// derived edge that fires the event has already been taken from the parent
/// net.
fn clock_reset_inputs(
    context: &mut Context,
    src: &air::InstDeclaration,
    child: &air::Module,
    child_meta: &HashMap<air::VarId, VariableMeta>,
) -> HashMap<VarOffset, VarOffset> {
    let mut map: HashMap<VarOffset, VarOffset> = HashMap::default();
    let scope = context.scope();
    for input in &src.inputs {
        let Some(port) = child.variables.get(&input.id) else {
            continue;
        };
        if !(port.r#type.is_clock() || port.r#type.is_reset()) {
            continue;
        }
        let air::Expression::Term(factor) = &input.expr else {
            continue;
        };
        let air::Factor::Variable(parent_id, index, select, _) = factor.as_ref() else {
            continue;
        };
        if !index.indices.is_empty() || !select.is_empty() {
            continue;
        }
        // An event reading parent storage would race the parent's own NBA.
        if scope.ff_table.has_ff_writer(*parent_id) {
            continue;
        }
        let (Some(parent_meta), Some(child_port)) = (
            scope.variable_meta.get(parent_id),
            child_meta.get(&input.id),
        ) else {
            continue;
        };
        if parent_meta.elements.len() != child_port.elements.len()
            || parent_meta.width != child_port.width
            || parent_meta.native_bytes != child_port.native_bytes
        {
            continue;
        }
        for (c, p) in child_port.elements.iter().zip(&parent_meta.elements) {
            map.insert(c.current, p.current);
        }
    }
    map
}

impl Conv<&air::InstDeclaration> for ProtoDeclaration {
    fn conv(context: &mut Context, src: &air::InstDeclaration) -> Result<Self, SimulatorError> {
        let air::Component::Module(child_module) = src.component.as_ref() else {
            // `$sv::` blackbox instances reach this conv path with a
            // SystemVerilog component — the simulator cannot model them.
            return Err(SimulatorError::unsupported_description(&src.token));
        };

        let mut child_analyzer_context = veryl_analyzer::conv::Context::default();
        child_analyzer_context.variables = child_module.variables.clone();
        let component = Arc::as_ptr(&src.component);
        match context.lowered_functions.get(&component) {
            Some(Some(functions)) => child_analyzer_context.functions = functions.clone(),
            Some(None) => child_analyzer_context.functions = child_module.functions.clone(),
            None => {
                child_analyzer_context.functions = child_module.functions.clone();
                let changed = crate::ir::module::lower_function_loops(
                    child_module,
                    &mut child_analyzer_context,
                );
                context.lowered_functions.insert(
                    component,
                    changed.then(|| child_analyzer_context.functions.clone()),
                );
            }
        }
        let peeled = context
            .peel_cache
            .entry(Arc::as_ptr(&src.component))
            .or_insert_with(|| {
                crate::ir::module::peeled_declarations(child_module, &mut child_analyzer_context)
            })
            .clone();
        let scope = context.scope();
        let reference_bindings = interface_reference_bindings(
            &mut scope.analyzer_context,
            &scope.variable_meta,
            src,
            child_module,
        )?;
        let reference_aliases =
            interface_reference_aliases(context, src, child_module, &reference_bindings)?;
        let reference_ids: HashSet<_> = reference_bindings.iter().map(|b| b.child).collect();
        let (hoisted_child_decls, child_ff_table) = crate::ir::module::simulated_declarations(
            child_module,
            &mut child_analyzer_context,
            context.config.disable_ff_opt,
            peeled,
            &reference_aliases,
        );
        let child_decls: &[air::Declaration] = &hoisted_child_decls;

        let mut ff_start = context.ff_total_bytes as isize;
        if ff_cacheline_pad_enabled() {
            ff_start = align_up_64(ff_start);
            context.ff_total_bytes = ff_start as usize;
        }
        let comb_start = context.comb_total_bytes as isize;
        let comb_reloc_start = context.comb_reloc.len();

        // Analyzer-IR pre-pass to identify multi-RMW FFs.  Same as
        // ProtoModule::conv but for child module.
        let mut multi_rmw_set = analyze_multi_write(
            child_decls,
            &mut child_analyzer_context,
            context.config.disable_ff_opt,
        );
        let dyn_indexed = collect_dyn_indexed_vars(child_decls);
        let has_reference_aliases = !reference_aliases.is_empty();
        // Writes through different port names can be partial writes to one
        // FF. Give their common slot a shadow for ordered read-modify-writes.
        for group in &reference_aliases {
            multi_rmw_set.extend(group.iter().copied());
        }

        let (mut child_variable_meta, child_ff_count, child_comb_count) = create_variable_meta(
            &child_module.variables,
            &collect_string_widths(
                &child_module.variables,
                &child_analyzer_context.functions,
                child_decls,
            )?,
            &child_ff_table,
            &multi_rmw_set,
            &dyn_indexed,
            context.config.use_4state,
            ff_start,
            comb_start,
        )?;

        context.ff_total_bytes += child_ff_count;
        context.comb_total_bytes += child_comb_count;
        coalesce_interface_references(&reference_aliases, &mut child_variable_meta);

        // Alias child input/output port storage to the parent slot it's wired
        // to, eliminating the inter-module copy at settle_comb.  De-aliased only
        // for the reuse-target DUT boundary — see `port_alias_enabled`.
        let component_key = Arc::as_ptr(&src.component);
        // A reused subtree replays its statements only, not the testbench
        // handles renamed below.
        let reusable = context.config.dut_reuse
            && !has_reference_aliases
            && !nested_tb::has_testbench(context, &src.component);
        let hier_template = context
            .dut_reuse
            .is_hier_template_in(component_key, &context.hier_open)
            && !has_reference_aliases
            && !nested_tb::has_testbench(context, &src.component);
        let alias_enabled = !hier_template
            && context.dut_reuse.port_alias_enabled(
                component_key,
                child_ff_count,
                child_comb_count,
                context.in_reuse_dut,
                reusable,
            );
        let mut aliased_input_ids: HashSet<air::VarId> = HashSet::default();
        if alias_enabled {
            for input in &src.inputs {
                if reference_ids.contains(&input.id) {
                    continue;
                }
                let air::Expression::Term(factor) = &input.expr else {
                    continue;
                };
                let air::Factor::Variable(parent_id, idx, sel, _) = factor.as_ref() else {
                    continue;
                };
                if !idx.indices.is_empty() || !sel.is_empty() {
                    continue;
                }
                // Reading parent storage directly during an event would
                // race the parent's own NBA commit; reject when the
                // parent has any always_ff writer.
                let parent_scope = context.scope();
                let parent_has_ff_writer = parent_scope.ff_table.has_ff_writer(*parent_id);
                if parent_has_ff_writer {
                    continue;
                }
                let parent_meta = match parent_scope.variable_meta.get(parent_id) {
                    Some(m) => m.clone(),
                    None => continue,
                };
                let child_meta = match child_variable_meta.get(&input.id) {
                    Some(m) => m,
                    None => continue,
                };
                if parent_meta.elements.len() != child_meta.elements.len()
                    || parent_meta.width != child_meta.width
                    || parent_meta.native_bytes != child_meta.native_bytes
                    || parent_meta.r#type.is_string() != child_meta.r#type.is_string()
                {
                    continue;
                }
                let entry = child_variable_meta.get_mut(&input.id).unwrap();
                for (i, parent_elem) in parent_meta.elements.iter().enumerate() {
                    entry.elements[i].current = parent_elem.current;
                    entry.elements[i].next_offset = parent_elem.next_offset;
                }
                // Drop initial_values so fill_buffers_recursive doesn't
                // overwrite parent storage with the child port's default.
                if !entry.initial_values.is_empty() {
                    std::sync::Arc::make_mut(&mut entry.shape)
                        .initial_values
                        .clear();
                }
                aliased_input_ids.insert(input.id);
            }
        }

        // Output ports are aliased comb→comb only.  An FF on either side
        // has a separate next-slot write that would not reach the comb
        // slot the alias targets.
        let mut aliased_output_ids: HashSet<air::VarId> = HashSet::default();
        let mut already_aliased_parent_ids: HashSet<air::VarId> = HashSet::default();
        if alias_enabled {
            for output in &src.outputs {
                if reference_ids.contains(&output.id) {
                    continue;
                }
                // A concat destructure (multiple dsts) maps each parent var
                // to a slice of the child port — no whole-var alias exists.
                let [parent_dst] = output.dst.as_slice() else {
                    continue;
                };
                if !parent_dst.index.indices.is_empty() || !parent_dst.select.is_empty() {
                    continue;
                }
                let child_output_is_ff = child_ff_table.has_ff_writer(output.id);
                if child_output_is_ff {
                    continue;
                }
                let parent_scope = context.scope();
                let parent_has_ff_writer = parent_scope.ff_table.has_ff_writer(parent_dst.id);
                if parent_has_ff_writer {
                    continue;
                }
                let parent_meta = match parent_scope.variable_meta.get(&parent_dst.id) {
                    Some(m) => m.clone(),
                    None => continue,
                };
                if parent_meta.elements.iter().any(|e| e.is_ff()) {
                    continue;
                }
                let child_meta = match child_variable_meta.get(&output.id) {
                    Some(m) => m,
                    None => continue,
                };
                if parent_meta.elements.len() != child_meta.elements.len()
                    || parent_meta.width != child_meta.width
                    || parent_meta.native_bytes != child_meta.native_bytes
                    || parent_meta.r#type.is_string() != child_meta.r#type.is_string()
                {
                    continue;
                }
                if already_aliased_parent_ids.contains(&parent_dst.id) {
                    continue;
                }
                let entry = child_variable_meta.get_mut(&output.id).unwrap();
                for (i, parent_elem) in parent_meta.elements.iter().enumerate() {
                    entry.elements[i].current = parent_elem.current;
                    entry.elements[i].next_offset = parent_elem.next_offset;
                }
                if !entry.initial_values.is_empty() {
                    std::sync::Arc::make_mut(&mut entry.shape)
                        .initial_values
                        .clear();
                }
                aliased_output_ids.insert(output.id);
                already_aliased_parent_ids.insert(parent_dst.id);
            }
        }

        let mut all_event_statements: HashMap<Event, Vec<ProtoStatement>> = HashMap::default();
        let mut all_comb_statements = CombList::default();
        let mut all_post_comb_fns: Vec<ProtoStatement> = vec![];
        let mut all_child_modules: Vec<ModuleVariableMeta> = vec![];
        let mut all_derived_clock_candidates: Vec<EdgeCandidate> = vec![];
        let mut all_external_components: Vec<ProtoExternalComponent> = vec![];
        let mut all_tb_variables: Vec<TbVariable> = vec![];
        let mut all_tb_reset_nets = vec![];
        let mut all_hier_instances: Vec<HierInstance> = vec![];
        let mut hier_instance: Option<HierInstance> = None;

        // Cross-test DUT reuse: if this component was already converted (earlier
        // test/instance), restore its subtree relocated to this instance's
        // offsets, skipping IR assembly AND codegen.  `child_variable_meta` and
        // the port copies / event remap below are still rebuilt fresh.
        let mut _hier_claim = None;
        let mut hier_verify = None;
        let (reuse_hit, claim_guard) = if hier_template {
            match context
                .dut_reuse
                .hier_lookup(component_key, ff_start, comb_start)
            {
                HierOutcome::Hit(r, inst) => {
                    hier_instance = inst;
                    (Some(r), None)
                }
                HierOutcome::Compute(claim) => {
                    _hier_claim = claim;
                    (None, None)
                }
                HierOutcome::Verify(entry) => {
                    hier_verify = Some(entry);
                    (None, None)
                }
            }
        } else {
            match context.dut_reuse.try_reuse_or_claim(
                component_key,
                alias_enabled,
                ff_start,
                comb_start,
                reusable,
            ) {
                ReuseOutcome::Hit(r) => (Some(r), None),
                ReuseOutcome::Compute(g) => (None, Some(g)),
                ReuseOutcome::Disabled => (None, None),
            }
        };
        if let Some(reuse) = reuse_hit {
            // Re-key the cached subtree's grandchild derived-clock event ids
            // (minted near u32::MAX) to fresh ones, else they collide with ids
            // this context mints for its own parts.  Small per-scope ids pass through.
            let mut id_map: HashMap<air::VarId, air::VarId> = HashMap::default();
            let mut intern = |vid: air::VarId, ctx: &mut Context| {
                if Context::is_internal_event_id(vid) {
                    id_map
                        .entry(vid)
                        .or_insert_with(|| ctx.alloc_internal_event_id());
                }
            };
            for ev in reuse.event_statements.keys() {
                if let Event::Clock(v, _) | Event::Reset(v, _) = ev {
                    intern(*v, context);
                }
            }
            for (v, _, _, _, _) in &reuse.derived_clock_candidates {
                intern(*v, context);
            }
            let rekey = |ev: Event| -> Event {
                match ev {
                    Event::Clock(v, e) => Event::Clock(id_map.get(&v).copied().unwrap_or(v), e),
                    Event::Reset(v, e) => Event::Reset(id_map.get(&v).copied().unwrap_or(v), e),
                    other => other,
                }
            };
            all_event_statements = reuse
                .event_statements
                .into_iter()
                .map(|(ev, stmts)| (rekey(ev), stmts))
                .collect();
            all_comb_statements = reuse.comb_statements;
            all_post_comb_fns = reuse.post_comb_fns;
            all_child_modules = reuse.child_modules;
            all_hier_instances = reuse.hier_instances;
            all_derived_clock_candidates = reuse
                .derived_clock_candidates
                .into_iter()
                .map(|(v, off, nb, pol, neg)| {
                    (id_map.get(&v).copied().unwrap_or(v), off, nb, pol, neg)
                })
                .collect();
            // Reserve the full region the reference conv consumed (declared
            // vars + function-local / temporary allocations + the whole nested
            // subtree).  `create_variable_meta` above only advanced by this
            // component's declared-var counts; the skipped child-decl loop is
            // where the rest was allocated.
            context.ff_total_bytes = ff_start as usize + reuse.ff_size;
            context.comb_total_bytes = comb_start as usize + reuse.comb_size;
            context.comb_reloc.extend(reuse.comb_reloc);
        } else {
            let child_scope = ScopeContext {
                variable_meta: child_variable_meta.clone(),
                analyzer_context: child_analyzer_context,
                ff_table: child_ff_table.clone(),
                inst_reset_kind: crate::ir::module::collect_inst_reset_kinds(
                    &child_module.declarations,
                ),
                func_offset_index: None,
                ff_shadow_offsets: None,
            };
            context.scope_contexts.push(child_scope);

            // If this component is the de-aliased DUT boundary, mark its whole
            // subtree so descendants stay aliased (only the topmost boundary is
            // de-aliased; internals relocate uniformly with the DUT).
            let prev_in_reuse_dut = context.in_reuse_dut;
            context.in_reuse_dut = prev_in_reuse_dut || !alias_enabled;
            if hier_template {
                context
                    .hier_open
                    .push(context.dut_reuse.hier_group(component_key));
            }
            // A template nested in another reads what either lifts.
            let lifted = match (
                hier_template
                    .then(|| context.dut_reuse.hier_lifted(component_key))
                    .flatten(),
                context.hier_lifted.clone(),
            ) {
                (Some(own), Some(outer)) => {
                    Some(Arc::new(own.union(&outer).copied().collect::<HashSet<_>>()))
                }
                (own, outer) => own.or(outer),
            };
            let prev_hier_lifted = std::mem::replace(&mut context.hier_lifted, lifted);

            for decl in child_decls {
                let mut proto_decl: ProtoDeclaration = Conv::conv(context, decl)?;

                for (event, stmts) in proto_decl.event_statements {
                    merge_event_statements(&mut all_event_statements, event, stmts);
                }
                // Move, not clone: `proto_decl` is dropped after this iteration.
                all_comb_statements.append(&mut proto_decl.comb_statements);
                all_post_comb_fns.extend(proto_decl.post_comb_fns);
                all_child_modules.extend(proto_decl.child_modules);
                all_derived_clock_candidates.extend(proto_decl.derived_clock_candidates);
                all_external_components.extend(proto_decl.external_components);
                all_tb_variables.extend(proto_decl.tb_variables);
                all_tb_reset_nets.extend(proto_decl.tb_reset_nets);
                all_hier_instances.extend(proto_decl.hier_instances);
            }

            // A nested test module's initial/final statements merge into the
            // parent, where the same instance names may mean other instances;
            // resolve them against its own child tree while its scope is
            // current.
            crate::ir::external::bind_component_refs(
                &mut all_event_statements,
                &mut all_external_components,
            )?;
            crate::ir::hier_ref::resolve_hier_refs(
                context,
                &mut all_event_statements,
                &all_child_modules,
            )?;
            crate::ir::hier_ref::resolve_component_connects(
                context,
                &mut all_external_components,
                &all_child_modules,
                &all_derived_clock_candidates,
                &nested_tb::signal_offsets(all_tb_variables.iter().map(|x| (&x.id, &x.meta))),
            )?;

            context.in_reuse_dut = prev_in_reuse_dut;
            if hier_template {
                context.hier_open.pop();
            }
            let lifted = std::mem::replace(&mut context.hier_lifted, prev_hier_lifted);
            context.scope_contexts.pop();

            let raw_fingerprint = (hier_template && lifted.is_some()).then(|| {
                hier_raw_fingerprint(
                    context,
                    ff_start,
                    comb_start,
                    &all_comb_statements,
                    &all_post_comb_fns,
                    &all_event_statements,
                    &all_hier_instances,
                )
            });
            let verifying = hier_verify.is_some();
            let verified = hier_verify.filter(|entry| {
                let same =
                    entry.raw_fingerprint().is_some() && entry.raw_fingerprint() == raw_fingerprint;
                if crate::ir::hier::diag() {
                    eprintln!(
                        "[hier] specialization {} {}",
                        child_module.name,
                        if same {
                            "matches its template"
                        } else {
                            "differs, converted flat"
                        }
                    );
                }
                same
            });
            if let Some(entry) = verified {
                #[cfg(test)]
                context
                    .dut_reuse
                    .hier_matched
                    .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                let (reused, inst) =
                    crate::backend::inst::hier_relocate(&entry, ff_start, comb_start);
                all_event_statements = reused.event_statements;
                all_comb_statements = reused.comb_statements;
                all_post_comb_fns = reused.post_comb_fns;
                all_hier_instances = reused.hier_instances;
                hier_instance = inst;
            } else if hier_template && !verifying {
                let mut stmts = std::mem::take(&mut all_comb_statements).into_vec();
                stmts.append(&mut all_post_comb_fns);
                let template = match crate::ir::hier::HierTemplate::build(
                    context,
                    child_module.name,
                    stmts,
                    ff_start,
                    comb_start,
                ) {
                    Ok(t) => Some(t),
                    Err(flat) => {
                        all_comb_statements = CombList::from(flat);
                        None
                    }
                };
                if let Some(t) = &template
                    && context.config.use_jit
                {
                    t.plan_cells(
                        &child_module.name.to_string(),
                        &child_variable_meta,
                        &all_child_modules,
                        &crate::ir::statement::flat_events(&all_event_statements),
                        &context.comb_reloc[comb_reloc_start..],
                        context.config.use_4state,
                    );
                }
                hier_instance = template.as_ref().map(|t| HierInstance {
                    template: Arc::clone(t),
                    ff_delta: 0,
                    comb_delta: 0,
                });
                // Nested templates' events stay their own nodes, beside the
                // ones over this template's statements.
                let nested_events = if template.is_some() {
                    crate::ir::hier::take_nested_events(&mut all_event_statements)
                } else {
                    HashMap::default()
                };
                let comb = Arc::new(std::mem::take(&mut all_comb_statements).into_vec());
                all_comb_statements = CombList::shared(Arc::clone(&comb));
                let nodes = context.dut_reuse.hier_store(
                    component_key,
                    ff_start,
                    comb_start,
                    context.ff_total_bytes - ff_start as usize,
                    context.comb_total_bytes - comb_start as usize,
                    &all_event_statements,
                    comb,
                    &all_child_modules,
                    &all_derived_clock_candidates,
                    &context.comb_reloc[comb_reloc_start..],
                    template,
                    raw_fingerprint,
                    &all_hier_instances,
                    &nested_events,
                );
                if let Some(nodes) = nodes {
                    all_event_statements = nodes;
                }
                for (event, stmts) in nested_events {
                    all_event_statements.entry(event).or_default().extend(stmts);
                }
            } else if !has_reference_aliases && !hears_component_reset(&all_external_components) {
                let mut comb = std::mem::take(&mut all_comb_statements).into_vec();
                try_compile_inst_chunks(
                    context,
                    src,
                    ff_start,
                    comb_start,
                    alias_enabled,
                    &mut all_event_statements,
                    &mut comb,
                );
                all_comb_statements = CombList::from(comb);
            }

            // Publish this component's whole internal subtree (statements +
            // child-module metas + nested derived-clock candidates) for later
            // instances/tests via the single-flight claim guard.  Dropping the
            // guard unfulfilled (on an earlier `?` error) releases the claim.
            // `all_derived_clock_candidates` here holds only the NESTED
            // (grandchild) candidates; this component's own derived clocks are
            // added later by the always-run event remap and stay per-instance.
            if let Some(guard) = claim_guard {
                let ff_size = context.ff_total_bytes - ff_start as usize;
                let comb_size = context.comb_total_bytes - comb_start as usize;
                let comb = Arc::new(std::mem::take(&mut all_comb_statements).into_vec());
                all_comb_statements = CombList::shared(Arc::clone(&comb));
                guard.store(
                    ff_start,
                    comb_start,
                    ff_size,
                    comb_size,
                    &all_event_statements,
                    comb,
                    &all_post_comb_fns,
                    &all_child_modules,
                    &all_derived_clock_candidates,
                    &context.comb_reloc[comb_reloc_start..],
                    &all_hier_instances,
                );
            }
        }
        all_hier_instances.extend(hier_instance);

        // Direction-free interface references exchange only the bits written
        // on each side. Whole-member copies would overwrite disjoint drivers.
        all_comb_statements.extend(connect_interface_references(
            context,
            src,
            child_module,
            &child_variable_meta,
            &reference_bindings,
        )?);

        // Input ports: parent expr → child port var
        for input in &src.inputs {
            if aliased_input_ids.contains(&input.id) || reference_ids.contains(&input.id) {
                continue;
            }
            let child_meta = child_variable_meta.get(&input.id).unwrap();

            let input_expr = &input.expr;
            if let Some(expressions) = input_port_array_elements(context, input_expr, child_meta)? {
                all_comb_statements.extend(context.pending_statements.drain(..));
                for (element, expr) in child_meta.elements.iter().zip(expressions) {
                    all_comb_statements.push(ProtoStatement::Assign(ProtoAssignStatement {
                        dst: element.current,
                        dst_width: child_meta.width,
                        select: None,
                        dynamic_select: None,
                        rhs_select: None,
                        expr,
                        dst_ff_current_offset: 0,
                        comb_direct: false,
                        token: src.token,
                    }));
                }
                continue;
            }

            // A `string` port takes the handle of the text it is given.
            let mut proto_expr: ProtoExpression =
                ProtoExpression::conv_for(context, input_expr, &child_meta.r#type)?;
            // No assignment statement here to size the literal.
            size_literal_rhs(&mut proto_expr, None, None, child_meta.width);
            let element = &child_meta.elements[0];
            let assign = ProtoStatement::Assign(ProtoAssignStatement {
                dst: element.current,
                dst_width: child_meta.width,
                select: None,
                dynamic_select: None,
                rhs_select: None,
                expr: proto_expr.clone(),
                dst_ff_current_offset: 0, // not FF
                comb_direct: false,
                token: TokenRange::default(),
            });
            // A function call in the connection is inlined into pending
            // statements, which must run before the port is assigned; left
            // pending, they are flushed into whatever block converts next.
            // They form one block like a `let`, so the function's sequential
            // reassignments keep their order when statements are sorted.
            if context.pending_statements.is_empty() {
                all_comb_statements.push(assign);
            } else {
                let mut block = std::mem::take(&mut context.pending_statements);
                block.push(assign);
                all_comb_statements.push(ProtoStatement::SequentialBlock(block));
            }
        }

        // Output ports: child port var → parent dst.  A concat destructure
        // (`o: {a, b}`) slices the port value MSB-first within the concat's
        // TOTAL width, truncated / extended like `assign {a, b} = o`.
        for output in &src.outputs {
            if aliased_output_ids.contains(&output.id) || reference_ids.contains(&output.id) {
                continue;
            }
            let child_meta = child_variable_meta.get(&output.id).unwrap();
            let child_is_string = child_meta.r#type.is_string();
            let multi_dst = output.dst.len() > 1;
            let mut parent_is_string = Vec::with_capacity(output.dst.len());
            for parent_dst in &output.dst {
                let is_string = super::string_type_utils::is_var(context, &parent_dst.id);
                super::string_type_utils::check_dst(
                    &parent_dst.comptime.r#type,
                    &parent_dst.select,
                    "a bit operation",
                    &parent_dst.token,
                )?;
                // Several non-string destinations slice the port's value,
                // which for a `string` is its handle, not its text.
                if child_is_string && !is_string && multi_dst {
                    return Err(SimulatorError::unsupported_string_operation(
                        "a bit operation",
                        &parent_dst.token,
                    ));
                }
                parent_is_string.push(is_string);
            }
            // One dst per array element (`o: arr[2*n+:2]`) is element-wise
            // wiring, not a concat destructure of a single packed port value.
            let element_wise = multi_dst && child_meta.elements.len() == output.dst.len();
            let concat_dst = multi_dst && !element_wise;

            // Field widths for the windows below, which slice a single
            // packed child port value.
            let mut dst_widths: Vec<usize> = Vec::with_capacity(output.dst.len());
            if concat_dst {
                if child_meta.elements.len() != 1 {
                    return Err(SimulatorError::unsupported_description(
                        &output.dst[0].token,
                    ));
                }
                for parent_dst in &output.dst {
                    // A dynamic bit-select field has no constant window.
                    if !parent_dst.select.is_empty() && !parent_dst.select.is_const() {
                        return Err(SimulatorError::unsupported_description(&parent_dst.token));
                    }
                    let parent_scope = context.scope();
                    let width = if parent_dst.select.is_empty() {
                        parent_scope
                            .variable_meta
                            .get(&parent_dst.id)
                            .ok_or_else(|| {
                                SimulatorError::unsupported_description(&parent_dst.token)
                            })?
                            .width
                    } else {
                        let (beg, end) = parent_dst
                            .select
                            .eval_value(
                                &mut parent_scope.analyzer_context,
                                &parent_dst.comptime.r#type,
                                false,
                            )
                            .ok_or_else(|| {
                                SimulatorError::unsupported_description(&parent_dst.token)
                            })?;
                        beg - end + 1
                    };
                    dst_widths.push(width);
                }
            }
            let concat_width: usize = dst_widths.iter().sum();
            let mut remaining = concat_width;

            for (dst_idx, parent_dst) in output.dst.iter().enumerate() {
                let (
                    parent_index,
                    parent_select,
                    parent_width,
                    parent_need_dynamic,
                    parent_width_shape,
                    parent_kind_width,
                    parent_index_is_absolute_bits,
                ) = {
                    let parent_scope = context.scope();
                    let unsupported = || SimulatorError::unsupported_description(&parent_dst.token);
                    let parent_meta = parent_scope
                        .variable_meta
                        .get(&parent_dst.id)
                        .ok_or_else(unsupported)?;
                    let parent_index = parent_dst
                        .index
                        .eval_value(&mut parent_scope.analyzer_context)
                        .ok_or_else(unsupported)?;

                    let select = if !parent_dst.select.is_empty() {
                        parent_dst.select.eval_value(
                            &mut parent_scope.analyzer_context,
                            &parent_dst.comptime.r#type,
                            false,
                        )
                    } else {
                        None
                    };
                    let need_dynamic =
                        !parent_dst.select.is_empty() && !parent_dst.select.is_const();
                    let select = if need_dynamic { None } else { select };
                    let width = parent_meta.width;
                    let width_shape = parent_meta.r#type.width().clone();
                    let kind_width = parent_meta.r#type.kind.width().unwrap_or(1);
                    let index_is_absolute_bits = !parent_meta.r#type.kind.is_enum();
                    (
                        parent_index,
                        select,
                        width,
                        need_dynamic,
                        width_shape,
                        kind_width,
                        index_is_absolute_bits,
                    )
                };

                let parent_dynamic_select = if parent_need_dynamic {
                    Some(build_dynamic_write_select(
                        context,
                        &parent_width_shape,
                        &parent_dst.select,
                        parent_kind_width,
                        parent_index_is_absolute_bits,
                    )?)
                } else {
                    None
                };

                let connected_width = if concat_dst {
                    concat_width
                } else if let Some(x) = &parent_dynamic_select {
                    x.window
                } else {
                    parent_select.map_or(parent_width, |(beg, end)| beg - end + 1)
                };
                let sign_extend = child_meta.r#type.signed
                    && !child_is_string
                    && child_meta.width < connected_width;
                let source_width = if sign_extend {
                    connected_width
                } else {
                    child_meta.width
                };

                // MSB-first window, clamped to the source: bits above it read
                // zero.
                let (rhs_select, field_above_port) = if concat_dst {
                    let (msb, lsb) = msb_first_window(&mut remaining, dst_widths[dst_idx]);
                    if lsb >= source_width {
                        (None, true)
                    } else {
                        (Some((msb.min(source_width - 1), lsb)), false)
                    }
                } else {
                    (None, false)
                };

                let parent_scope = context.scope();
                let parent_meta = parent_scope.variable_meta.get(&parent_dst.id).unwrap();

                // Parent elements to connect: full index → 1, empty index →
                // whole array, partial constant prefix → contiguous slice.
                let parent_element_indices: Vec<usize> =
                    if let Some(idx) = parent_meta.r#type.array.calc_index(&parent_index) {
                        vec![idx]
                    } else if parent_index.is_empty() && !parent_meta.r#type.array.is_empty() {
                        (0..parent_meta.elements.len()).collect()
                    } else if let Some(base) = partial_index_base(
                        parent_meta.r#type.array.as_slice(),
                        &parent_index,
                        child_meta.elements.len(),
                        parent_meta.elements.len(),
                    ) {
                        (base..base + child_meta.elements.len()).collect()
                    } else {
                        return Err(SimulatorError::unsupported_description(&parent_dst.token));
                    };

                // A concat field spanning multiple parent array elements
                // has no single rhs_select window.
                if multi_dst && parent_element_indices.len() != 1 {
                    return Err(SimulatorError::unsupported_description(&parent_dst.token));
                }

                // Outside element-wise wiring the child advances alongside the
                // parent, so the two element counts have to agree. They do not
                // when a port and its connection disagree on the unpacked
                // dimensions, which is illegal SystemVerilog (IEEE 1800-2023
                // 7.6) and which the analyzer reports as `mismatch_assignment`
                // -- at Warning severity, so the design still reaches here.
                // Too few child elements ran off the end; too many were
                // dropped without a word.
                if !element_wise && parent_element_indices.len() != child_meta.elements.len() {
                    return Err(SimulatorError::unsupported_description(&parent_dst.token));
                }

                for (elem_idx, &parent_elem_idx) in parent_element_indices.iter().enumerate() {
                    // Element-wise wiring puts one parent element per dst, so
                    // the child element advances with the dst.
                    let child_elem_idx = if element_wise { dst_idx } else { elem_idx };
                    let child_element = &child_meta.elements[child_elem_idx];
                    let parent_element = &parent_meta.elements[parent_elem_idx];

                    let child_expr = if field_above_port {
                        let width = dst_widths[dst_idx];
                        ProtoExpression::Value {
                            value: Value::new(0, width, false),
                            width,
                            expr_context: ExpressionContext {
                                width,
                                signed: false,
                            },
                        }
                    } else {
                        let read = ProtoExpression::Variable {
                            var_offset: child_element.current,
                            select: None,
                            dynamic_select: None,
                            width: child_meta.width,
                            var_full_width: child_meta.width,
                            expr_context: ExpressionContext {
                                width: child_meta.width,
                                signed: false,
                            },
                        };
                        // A `string` port's handle moves into a `string`; a
                        // non-string reads the port as the bytes of its text,
                        // at the width of the child's longest text.
                        if child_is_string {
                            super::string_type_utils::cast(
                                read,
                                child_meta.string_width,
                                parent_is_string[dst_idx],
                                "a bit operation",
                                &parent_dst.token,
                                // No context of its own: the bytes' width.
                                ExpressionContext {
                                    width: 0,
                                    signed: false,
                                },
                            )?
                        } else if sign_extend {
                            ProtoExpression::Resize {
                                x: Box::new(read),
                                width: source_width,
                                sign_extend: true,
                                expr_context: ExpressionContext {
                                    width: source_width,
                                    signed: false,
                                },
                            }
                        } else {
                            read
                        }
                    };

                    let dst_var = if parent_element.is_ff() {
                        VarOffset::Ff(parent_element.next_offset)
                    } else {
                        VarOffset::Comb(parent_element.current_offset())
                    };

                    let stmt = ProtoStatement::Assign(ProtoAssignStatement {
                        dst: dst_var,
                        dst_width: parent_width,
                        select: parent_select,
                        dynamic_select: parent_dynamic_select.clone().map(Box::new),
                        rhs_select,
                        expr: child_expr,
                        dst_ff_current_offset: parent_element.current_offset(),
                        comb_direct: false,
                        token: TokenRange::default(),
                    });

                    all_comb_statements.push(stmt);
                }
            }
        }

        // Remap child event keys to the parent net the port is tied to.  The
        // element rides along as a base: handing over the whole array lines
        // the child's element k up with the parent's, handing over one
        // element ties the child's scalar to that element alone.
        let mut child_to_parent_var: HashMap<air::VarId, (air::VarId, u32)> = HashMap::default();
        for input in &src.inputs {
            if let air::Expression::Term(factor) = &input.expr
                && let air::Factor::Variable(parent_var_id, index, _, _) = factor.as_ref()
            {
                let base = if index.dimension() == 0 {
                    Some(0)
                } else if index.is_const() {
                    let parent_scope = context.scope();
                    let values = index.eval_value(&mut parent_scope.analyzer_context);
                    match (values, parent_scope.variable_meta.get(parent_var_id)) {
                        (Some(values), Some(meta)) => meta.r#type.array.calc_index(&values),
                        _ => None,
                    }
                } else {
                    None
                };
                if let Some(base) = base {
                    child_to_parent_var.insert(input.id, (*parent_var_id, base as u32));
                }
            }
        }

        for binding in &src.interface_bindings {
            if !child_module
                .variables
                .get(&binding.child)
                .is_some_and(|v| v.kind == air::VarKind::Inout)
            {
                continue;
            }
            let scope = context.scope();
            if binding.index.is_const()
                && let Some(meta) = scope.variable_meta.get(&binding.parent)
                && let Some(selection) = binding
                    .index
                    .eval_selection(&mut scope.analyzer_context, &meta.r#type.array)
            {
                child_to_parent_var.insert(
                    binding.child,
                    (binding.parent, selection.source_start as u32),
                );
            }
        }

        // A template's events compile after this point, so all of them see
        // the remap; a reused DUT's are already compiled chunks.
        if hier_template {
            let map = clock_reset_inputs(context, src, child_module, &child_variable_meta);
            let mut inputs: Vec<(VarOffset, VarOffset)> =
                map.iter().map(|(a, b)| (*a, *b)).collect();
            inputs.sort_unstable_by_key(|(a, _)| (a.is_ff(), a.raw()));
            for stmts in all_event_statements.values_mut() {
                for s in stmts {
                    match s {
                        ProtoStatement::HierEvents(h) => {
                            crate::ir::hier::read_from_parent(h, &map, &inputs)
                        }
                        other if !map.is_empty() => other.remap_offsets(&map),
                        _ => {}
                    }
                }
            }
        }

        let mut remapped_events: HashMap<Event, Vec<ProtoStatement>> = HashMap::default();
        for (event, stmts) in all_event_statements {
            let new_event = match &event {
                Event::Clock(child_id, elem) => {
                    if let Some((parent_id, base)) = child_to_parent_var.get(child_id) {
                        Event::Clock(*parent_id, base + elem)
                    } else {
                        event.clone()
                    }
                }
                Event::Reset(child_id, elem) => {
                    if let Some((parent_id, base)) = child_to_parent_var.get(child_id) {
                        Event::Reset(*parent_id, base + elem)
                    } else {
                        event.clone()
                    }
                }
                _ => event.clone(),
            };
            remapped_events
                .entry(new_event)
                .and_modify(|v| v.extend(stmts.clone()))
                .or_insert(stmts);
        }

        // Derived-clock candidates: clock-typed non-port vars of this
        // child, monitored for 0→1 edges by the top simulator.  Offsets
        // in `child_variable_meta` are already absolute (parent-rebased);
        // non-port vars need no alias rewriting.
        //
        // Candidate and event key are re-keyed to a globally-unique id
        // here, where the owner scope closes: VarIds are per-module-scope,
        // so a nested id can numerically equal an ancestor's input-port
        // id, and the event remap at that boundary would hijack the key
        // onto an unrelated clock.
        //
        // An ASYNC reset-typed internal var is a candidate too: no
        // testbench drives it, so without one its `Event::Reset` never
        // fires and `if_reset` waits for the next clock edge instead of
        // asserting when the net does.  Its kind is read from the child's
        // own declarations because this runs after the child scope closed.
        let child_port_var_set: HashSet<air::VarId> =
            child_module.ports.values().copied().collect();
        let mut child_inst_reset_kinds = None;
        // A clock or reset of the child's `$tb` generators gets an id too,
        // but the testbench fires its events itself, so no edge monitor.
        let generators: HashMap<air::VarId, StrId> = child_module
            .tb_handles
            .generators
            .iter()
            .map(|(name, id)| (*id, *name))
            .collect();
        let prefixed = |name: StrId| nested_tb::hierarchical_name(&src.hierarchy, src.name, name);
        let prefixed_path = |path: &air::VarPath| {
            air::VarPath::new(prefixed(resource_table::insert_str(&path.to_string())))
        };
        let tb_variable = |meta: &VariableMeta, id: air::VarId, handle: Option<StrId>| {
            let mut meta = meta.clone();
            std::sync::Arc::make_mut(&mut meta.shape).path = prefixed_path(&meta.path);
            TbVariable {
                id,
                meta,
                handle: handle.map(prefixed),
            }
        };
        for x in &mut all_tb_variables {
            std::sync::Arc::make_mut(&mut x.meta.shape).path = prefixed_path(&x.meta.path);
            x.handle = x.handle.map(prefixed);
        }
        // The id each clock and reset is re-keyed to, for the component
        // connections that fire on it.
        let mut rekeyed: HashMap<(air::VarId, u32), air::VarId> = HashMap::default();
        // A component may hear a reset that fires nothing in the child, when
        // it copies one that does; give it an id and record its storage so
        // the top can follow the copy.
        let track_component_resets = !all_external_components.is_empty();
        for (vid, var) in edge_signals(child_module) {
            if child_port_var_set.contains(vid) {
                continue;
            }
            // Inside the child the element told the nets apart; the monitor
            // below keys on the id alone, so each takes one of its own here.
            let Some(meta) = child_variable_meta.get(vid) else {
                continue;
            };
            let handle = generators.get(vid).copied();
            if var.r#type.is_reset() {
                let mut reset_kind = None;
                for (elem_idx, elem) in meta.elements.iter().enumerate() {
                    let key = (*vid, elem_idx as u32);
                    let stmts = remapped_events.remove(&Event::Reset(key.0, key.1));
                    let has_event = stmts.is_some() || handle.is_some();
                    if !has_event && !track_component_resets {
                        continue;
                    }
                    let unique_id = context.alloc_internal_event_id();
                    rekeyed.insert(key, unique_id);
                    if track_component_resets {
                        all_tb_reset_nets.push(ResetNet {
                            id: unique_id,
                            offset: elem.current,
                            kind: var.r#type.kind.clone(),
                        });
                    }
                    if !has_event {
                        continue;
                    }
                    if let Some(stmts) = stmts {
                        remapped_events.insert(Event::reset(unique_id), stmts);
                    }
                    if handle.is_some() {
                        all_tb_variables.push(tb_variable(meta, unique_id, handle));
                        continue;
                    }
                    let (active_low, is_async) = *reset_kind.get_or_insert_with(|| {
                        let inst_kinds = child_inst_reset_kinds.get_or_insert_with(|| {
                            crate::ir::module::collect_inst_reset_kinds(&child_module.declarations)
                        });
                        crate::ir::module::resolved_reset_kind(
                            &var.r#type.kind,
                            inst_kinds.get(vid).copied().flatten(),
                            &context.config,
                        )
                    });
                    if is_async {
                        all_derived_clock_candidates.push((
                            unique_id,
                            elem.current,
                            elem.native_bytes,
                            Some(active_low),
                            false,
                        ));
                    }
                }
                continue;
            }
            for (elem_idx, elem) in meta.elements.iter().enumerate() {
                let unique_id = context.alloc_internal_event_id();
                if let Some(stmts) = remapped_events.remove(&Event::Clock(*vid, elem_idx as u32)) {
                    remapped_events.insert(Event::clock(unique_id), stmts);
                }
                rekeyed.insert((*vid, elem_idx as u32), unique_id);
                if handle.is_some() {
                    all_tb_variables.push(tb_variable(meta, unique_id, handle));
                    continue;
                }
                all_derived_clock_candidates.push((
                    unique_id,
                    elem.current,
                    elem.native_bytes,
                    None,
                    matches!(var.r#type.kind, air::TypeKind::ClockNegedge),
                ));
            }
        }

        nested_tb::rename_handles(&mut remapped_events, &src.hierarchy, src.name);
        // A re-keyed id passes through every boundary unchanged.
        let mut returns: HashMap<air::VarId, air::VarId> = HashMap::default();
        nested_tb::remap_returns(&mut remapped_events, |id| {
            if Context::is_internal_event_id(id) {
                return id;
            }
            *returns.entry(id).or_insert_with(|| {
                let new_id = context.alloc_internal_event_id();
                if let Some(meta) = child_variable_meta.get(&id) {
                    all_tb_variables.push(tb_variable(meta, new_id, None));
                }
                new_id
            })
        });
        for component in &mut all_external_components {
            component.name = nested_tb::hierarchical_name(&src.hierarchy, src.name, component.name);
            for connect in &mut component.connects {
                if let Some(output) = &mut connect.output {
                    output.name =
                        nested_tb::hierarchical_name(&src.hierarchy, src.name, output.name);
                }
                // Left unset, the event source is recovered from the
                // connected storage at the top.
                connect.event_var = connect.event_var.and_then(|(id, element)| {
                    if let Some(&(parent, base)) = child_to_parent_var.get(&id) {
                        Some((parent, base + element))
                    } else if let Some(&id) = rekeyed.get(&(id, element)) {
                        Some((id, 0))
                    } else {
                        Context::is_internal_event_id(id).then_some((id, element))
                    }
                });
            }
        }

        let child_module_meta = ModuleVariableMeta {
            name: src.name,
            hierarchy: src.hierarchy.clone(),
            is_test: is_test_module(child_module),
            variable_meta: child_variable_meta,
            children: Arc::new(all_child_modules),
            nodump: src.nodump,
        };

        Ok(ProtoDeclaration {
            event_statements: remapped_events,
            comb_statements: all_comb_statements,
            post_comb_fns: all_post_comb_fns,
            child_modules: vec![child_module_meta],
            derived_clock_candidates: all_derived_clock_candidates,
            external_components: all_external_components,
            tb_variables: all_tb_variables,
            tb_reset_nets: all_tb_reset_nets,
            hier_instances: all_hier_instances,
        })
    }
}

/// Whether a component hears a reset of this subtree. The top follows a
/// reset copy through the comb statements, so they must stay uncompiled.
fn hears_component_reset(components: &[ProtoExternalComponent]) -> bool {
    components
        .iter()
        .any(|c| c.connects.iter().any(|connect| connect.is_reset))
}
