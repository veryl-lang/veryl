//! How often an ordered comb has to run to settle, and why.

use crate::ir::analysis::access::{
    AccessOffsets, BitRange, gather_bit_aware_inputs, gather_bit_aware_outputs, ranges_overlap,
    union_bit_ranges,
};
use crate::ir::analysis::big_array::BigArrayFold;
use crate::ir::comb::cache;
use crate::ir::convert::context::Context;
use crate::ir::sir;
use crate::ir::variable::{ModuleVariableMeta, VarOffset};
use crate::simulator_error::SimulatorError;
use crate::switches::Diag;
use crate::{HashMap, HashSet};
use veryl_analyzer::ir as air;

/// Diagnostic: compute strongly-connected components of the stmt-level
/// dataflow graph (stmt A → stmt B when A writes a variable B reads).
/// Returns (num_nontrivial_sccs, max_scc_size, total_stmts_in_sccs).
/// Enabled by VERYL_SIM_DIAG=scc.
///
/// Edges are bit-aware on both sides: a write to x[7:4] does not reach a
/// reader of x[3:0].  Without that, the elements of a PACKED array — which
/// share one `VarOffset` — turn any chain through them into a cycle.  Ranges
/// are used only where they are known precisely; everything else is full
/// width, which can leave a false SCC standing but never hides a real one.
pub(crate) fn compute_scc_stats(sorted: &[sir::Statement]) -> (usize, usize, usize) {
    use daggy::petgraph::Graph;
    use daggy::petgraph::algo::tarjan_scc;

    let n = sorted.len();
    if n == 0 {
        return (0, 0, 0);
    }

    let fold = BigArrayFold::from_statements(sorted.iter());
    let mut stmt_inputs: Vec<Vec<VarOffset>> = Vec::with_capacity(n);
    let mut stmt_outputs: Vec<Vec<VarOffset>> = Vec::with_capacity(n);
    // offset -> the bits this statement is known to touch, unioned.  The
    // offset lists above stay the coverage authority: a range appears here
    // only where it is known precisely, and anything absent is full width.
    let mut read_bits: Vec<HashMap<VarOffset, BitRange>> = Vec::with_capacity(n);
    let mut write_bits: Vec<HashMap<VarOffset, BitRange>> = Vec::with_capacity(n);
    for s in sorted {
        let mut ins = vec![];
        let mut outs = vec![];
        s.gather_variable_offsets_expanded(&fold, &mut ins, &mut outs);
        stmt_inputs.push(ins);
        stmt_outputs.push(outs);

        let mut bit_ins = vec![];
        gather_bit_aware_inputs(s, &mut bit_ins);
        read_bits.push(union_bit_ranges(bit_ins));
        let mut bit_outs = vec![];
        gather_bit_aware_outputs(s, &mut bit_outs);
        write_bits.push(union_bit_ranges(bit_outs));
    }

    // var → list of (writer stmt index, the bits it writes there).
    let mut writers: HashMap<VarOffset, Vec<(usize, BitRange)>> = HashMap::default();
    for (i, outs) in stmt_outputs.iter().enumerate() {
        for &off in outs {
            if off.is_ff() {
                continue;
            }
            let br = write_bits[i].get(&off).copied().flatten();
            writers.entry(off).or_default().push((i, br));
        }
    }

    let mut graph: Graph<usize, ()> = Graph::new();
    let nodes: Vec<_> = (0..n).map(|i| graph.add_node(i)).collect();
    let mut edge_set: HashSet<(usize, usize)> = HashSet::default();
    // A → B only when the bits A writes are bits B reads.  Elements of a
    // PACKED array share one `VarOffset`, so without the ranges a chain
    // through `a[0] -> a[1] -> a[2]` closes into a cycle that no bit
    // actually takes.
    for (reader, ins) in stmt_inputs.iter().enumerate() {
        for &off in ins {
            if off.is_ff() {
                continue;
            }
            let rbr = read_bits[reader].get(&off).copied().flatten();
            if let Some(ws) = writers.get(&off) {
                for &(w, wbr) in ws {
                    if w == reader {
                        continue;
                    }
                    if !ranges_overlap(wbr, rbr) {
                        continue;
                    }
                    if edge_set.insert((w, reader)) {
                        graph.add_edge(nodes[w], nodes[reader], ());
                    }
                }
            }
        }
    }

    let sccs = tarjan_scc(&graph);
    let mut nontrivial = 0usize;
    let mut max_size = 0usize;
    let mut total = 0usize;
    let mut size_hist: Vec<usize> = Vec::new();
    for scc in &sccs {
        if scc.len() > 1 {
            nontrivial += 1;
            total += scc.len();
            if scc.len() > max_size {
                max_size = scc.len();
            }
            size_hist.push(scc.len());
        }
    }
    size_hist.sort_unstable();
    size_hist.reverse();
    if nontrivial > 0 && Diag::Scc.on() {
        let top: Vec<String> = size_hist.iter().take(10).map(|s| s.to_string()).collect();
        log::info!(
            "SCC stats: {} nontrivial SCCs, max={}, total_stmts_in_SCCs={}, top sizes=[{}]",
            nontrivial,
            max_size,
            total,
            top.join(", ")
        );
        // Position ranges of the largest SCCs to verify contiguity.
        let mut sccs_sorted = sccs.clone();
        sccs_sorted.sort_by_key(|scc| std::cmp::Reverse(scc.len()));
        for (i, scc) in sccs_sorted.iter().take(5).enumerate() {
            if scc.len() <= 1 {
                break;
            }
            let mut positions: Vec<usize> = scc.iter().map(|&idx| idx.index()).collect();
            positions.sort_unstable();
            let min_pos = positions[0];
            let max_pos = positions[positions.len() - 1];
            let range_span = max_pos - min_pos + 1;
            let density = scc.len() as f64 / range_span as f64;
            log::info!(
                "  SCC[{}]: size={}, position range=[{}..{}], span={}, density={:.2}",
                i,
                scc.len(),
                min_pos,
                max_pos,
                range_span,
                density
            );
        }

        // Count unique comb-output offsets written by the SCC stmts.
        // This tells us how narrow a snapshot/compare scope for
        // SCC-only convergence would be.
        let mut all_scc_outs: HashSet<VarOffset> = HashSet::default();
        for scc in &sccs {
            if scc.len() > 1 {
                for node in scc {
                    let idx = node.index();
                    for &off in &stmt_outputs[idx] {
                        if !off.is_ff() {
                            all_scc_outs.insert(off);
                        }
                    }
                }
            }
        }
        log::info!(
            "SCC comb outputs: {} unique offsets ({} stmts in SCCs)",
            all_scc_outs.len(),
            total
        );

        // Kind histogram + in/out offset histogram for the largest SCC.
        let largest = sccs_sorted.first().filter(|s| s.len() > 1);
        if let Some(scc) = largest {
            let mut kind_hist: HashMap<&'static str, usize> = HashMap::default();
            let mut out_counts: HashMap<VarOffset, usize> = HashMap::default();
            let mut in_counts: HashMap<VarOffset, usize> = HashMap::default();
            let mut source_hist: HashMap<String, usize> = HashMap::default();
            let mut line_samples: Vec<(String, u32)> = Vec::new();
            for node in scc {
                let idx = node.index();
                if let sir::Statement::Assign(x) = &sorted[idx] {
                    let src = x.token.beg.source.to_string();
                    let line = x.token.beg.line;
                    *source_hist.entry(src.clone()).or_insert(0) += 1;
                    line_samples.push((src, line));
                }
            }
            let mut sources: Vec<_> = source_hist.into_iter().collect();
            sources.sort_by_key(|(_, c)| std::cmp::Reverse(*c));
            let src_str: Vec<String> = sources
                .iter()
                .take(15)
                .map(|(s, c)| format!("{}={}", s, c))
                .collect();
            log::info!("SCC[0] source file distribution: {}", src_str.join(", "));
            line_samples.sort();
            let uniq: Vec<String> = line_samples
                .iter()
                .take(10)
                .map(|(s, l)| format!("{}:{}", s, l))
                .collect();
            log::info!("SCC[0] first 10 (src:line): {:?}", uniq);

            for node in scc {
                let idx = node.index();
                let kind = match &sorted[idx] {
                    sir::Statement::Assign(_) => "Assign",
                    sir::Statement::AssignDynamic(_) => "AssignDynamic",
                    sir::Statement::If(_) => "If",
                    sir::Statement::Case(_) => "Case",
                    sir::Statement::For(_) => "For",
                    sir::Statement::Break => "Break",
                    sir::Statement::SystemFunctionCall(_) => "SystemFunctionCall",
                    sir::Statement::TemplateCall(_) => "TemplateCall",
                    sir::Statement::SequentialBlock(_) | sir::Statement::Gated(_, _) => {
                        "SequentialBlock"
                    }
                    sir::Statement::TbMethodCall { .. } => "TbMethodCall",
                    &sir::Statement::HierAssign(_) => {
                        unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
                    }
                    &sir::Statement::HierEvents(_) => {
                        unreachable!("template events are expanded by expand_hier_events")
                    }
                };
                *kind_hist.entry(kind).or_insert(0) += 1;
                for &off in &stmt_outputs[idx] {
                    if !off.is_ff() {
                        *out_counts.entry(off).or_insert(0) += 1;
                    }
                }
                for &off in &stmt_inputs[idx] {
                    if !off.is_ff() {
                        *in_counts.entry(off).or_insert(0) += 1;
                    }
                }
            }
            let mut kinds: Vec<_> = kind_hist.into_iter().collect();
            kinds.sort_by_key(|(_, c)| std::cmp::Reverse(*c));
            let kstr: Vec<String> = kinds.iter().map(|(k, c)| format!("{}={}", k, c)).collect();
            log::info!("SCC[0] kind histogram: {}", kstr.join(", "));

            // Find offsets that are BOTH written and read many times within
            // the SCC — these are the "pivots" forming the cycles.
            let mut pivots: Vec<(VarOffset, usize, usize)> = out_counts
                .iter()
                .filter_map(|(&off, &wc)| in_counts.get(&off).map(|&rc| (off, wc, rc)))
                .collect();
            pivots.sort_by_key(|(_, wc, rc)| std::cmp::Reverse(wc * rc));
            log::info!("SCC[0] top pivots (offset, writers, readers):");
            for (off, wc, rc) in pivots.iter().take(10) {
                // Collect the bit ranges of writers to this offset within the SCC.
                let mut bit_writers: Vec<BitRange> = Vec::new();
                for node in scc {
                    let idx = node.index();
                    let mut outs: Vec<(VarOffset, BitRange)> = Vec::new();
                    gather_bit_aware_outputs(&sorted[idx], &mut outs);
                    for (w_off, br) in &outs {
                        if w_off == off {
                            bit_writers.push(*br);
                        }
                    }
                }
                let full_count = bit_writers.iter().filter(|b| b.is_none()).count();
                let partial_count = bit_writers.len() - full_count;
                let ranges: Vec<String> = bit_writers
                    .iter()
                    .filter_map(|b| b.map(|(hi, lo)| format!("[{}:{}]", hi, lo)))
                    .take(8)
                    .collect();
                log::info!(
                    "    {:?}: {} writers ({} full, {} partial), {} readers; partial ranges: {:?}",
                    off,
                    wc,
                    full_count,
                    partial_count,
                    rc,
                    ranges
                );
            }
        }
    }
    (nontrivial, max_size, total)
}

/// Build a map from comb VarOffset → human-readable variable path.
/// Walks ModuleVariableMeta recursively and records the offset of each
/// VariableElement's `current` slot together with the module hierarchy
/// prefix.
pub(crate) fn build_offset_path_map(meta: &ModuleVariableMeta) -> HashMap<VarOffset, String> {
    let mut map = HashMap::default();
    fn walk(meta: &ModuleVariableMeta, prefix: &str, out: &mut HashMap<VarOffset, String>) {
        let name = meta.qualified_name();
        let mod_prefix = if prefix.is_empty() {
            name.clone()
        } else {
            format!("{}.{}", prefix, name)
        };
        for var_meta in meta.variable_meta.values() {
            let var_name = var_meta
                .path
                .0
                .iter()
                .map(|v| v.to_string())
                .collect::<Vec<_>>()
                .join(".");
            for (i, element) in var_meta.elements.iter().enumerate() {
                let display = if var_meta.elements.len() > 1 {
                    format!("{}.{}[{}]", mod_prefix, var_name, i)
                } else {
                    format!("{}.{}", mod_prefix, var_name)
                };
                out.insert(element.current, display);
            }
        }
        for child in meta.children.iter() {
            walk(child, &mod_prefix, out);
        }
    }
    walk(meta, "", &mut map);
    map
}

/// Diagnostic: trace a concrete cycle in the largest SCC of the comb
/// dataflow graph and print it as a sequence of variable names.
/// Helps pinpoint the exact combinational loop in source.
pub(crate) fn trace_scc_cycles(sorted: &[sir::Statement], meta: &ModuleVariableMeta) {
    use daggy::petgraph::Graph;
    use daggy::petgraph::algo::tarjan_scc;

    let n = sorted.len();
    if n == 0 {
        return;
    }

    let path_map = build_offset_path_map(meta);

    // Build stmt-level dataflow graph (same as compute_scc_stats).
    let mut stmt_inputs: Vec<Vec<VarOffset>> = Vec::with_capacity(n);
    let mut stmt_outputs: Vec<Vec<VarOffset>> = Vec::with_capacity(n);
    for s in sorted {
        let mut ins = vec![];
        let mut outs = vec![];
        s.gather_variable_offsets(&mut ins, &mut outs);
        stmt_inputs.push(ins);
        stmt_outputs.push(outs);
    }

    let mut writers: HashMap<VarOffset, Vec<usize>> = HashMap::default();
    for (i, outs) in stmt_outputs.iter().enumerate() {
        for &off in outs {
            if off.is_ff() {
                continue;
            }
            writers.entry(off).or_default().push(i);
        }
    }

    // adj[reader] = list of writer-stmt indices whose outputs the reader reads.
    // (Edge direction in trace: reader ← writer, but for cycle finding we
    // walk writer → reader.)
    let mut adj: Vec<Vec<(usize, VarOffset)>> = vec![vec![]; n];
    let mut graph: Graph<usize, ()> = Graph::new();
    let nodes: Vec<_> = (0..n).map(|i| graph.add_node(i)).collect();
    let mut edge_set: HashSet<(usize, usize)> = HashSet::default();
    for (reader, ins) in stmt_inputs.iter().enumerate() {
        for &off in ins {
            if off.is_ff() {
                continue;
            }
            if let Some(ws) = writers.get(&off) {
                for &w in ws {
                    if w != reader && edge_set.insert((w, reader)) {
                        graph.add_edge(nodes[w], nodes[reader], ());
                        adj[w].push((reader, off));
                    }
                }
            }
        }
    }

    let sccs = tarjan_scc(&graph);
    let mut sccs_sorted = sccs.clone();
    sccs_sorted.sort_by_key(|s| std::cmp::Reverse(s.len()));

    for (scc_idx, scc) in sccs_sorted.iter().enumerate() {
        if scc.len() <= 1 {
            break;
        }
        let member_set: HashSet<usize> = scc.iter().map(|n| n.index()).collect();

        // Find a concrete cycle: BFS from the first member, through
        // edges confined to the SCC, find shortest path back to start.
        let start = scc[0].index();
        let mut parent: HashMap<usize, (usize, VarOffset)> = HashMap::default();
        let mut queue: std::collections::VecDeque<usize> = Default::default();
        queue.push_back(start);
        let mut found_back_to_start = None;
        while let Some(u) = queue.pop_front() {
            for &(v, off) in &adj[u] {
                if !member_set.contains(&v) {
                    continue;
                }
                if v == start {
                    // Found cycle: start → ... → u → (off) → start
                    found_back_to_start = Some((u, off));
                    break;
                }
                if let std::collections::hash_map::Entry::Vacant(e) = parent.entry(v) {
                    e.insert((u, off));
                    queue.push_back(v);
                }
            }
            if found_back_to_start.is_some() {
                break;
            }
        }

        log::info!("SCC[{}] cycle trace (size={}):", scc_idx, scc.len());
        if let Some((last, last_off)) = found_back_to_start {
            // Rebuild path from start → last.
            let mut path: Vec<(usize, VarOffset)> = vec![(last, last_off)];
            let mut cur = last;
            while cur != start {
                if let Some(&(p, off)) = parent.get(&cur) {
                    path.push((p, off));
                    cur = p;
                } else {
                    break;
                }
            }
            path.reverse();
            let describe_offset = |off: VarOffset| -> String {
                path_map
                    .get(&off)
                    .cloned()
                    .unwrap_or_else(|| format!("{:?}", off))
            };
            let describe_stmt = |idx: usize| -> String {
                let (tok_beg, kind) = match &sorted[idx] {
                    sir::Statement::Assign(x) => (Some(x.token.beg), "Assign"),
                    _ => (
                        None,
                        match &sorted[idx] {
                            sir::Statement::If(_) => "If",
                            sir::Statement::Case(_) => "Case",
                            sir::Statement::AssignDynamic(_) => "AssignDynamic",
                            sir::Statement::For(_) => "For",
                            sir::Statement::SequentialBlock(_) | sir::Statement::Gated(_, _) => {
                                "SeqBlock"
                            }
                            sir::Statement::TemplateCall(_) => "TemplateCall",
                            sir::Statement::SystemFunctionCall(_) => "SysFn",
                            sir::Statement::TbMethodCall { .. } => "TbCall",
                            sir::Statement::Break => "Break",
                            _ => "?",
                        },
                    ),
                };
                if let Some(tok) = tok_beg {
                    let src = tok.source.to_string();
                    let file = src.rsplit('/').next().unwrap_or(&src);
                    format!("[{}] {}:{}", kind, file, tok.line)
                } else {
                    format!("[{}] #{}", kind, idx)
                }
            };
            log::info!("  start at stmt {} ({})", start, describe_stmt(start));
            for (stmt_idx, via_off) in &path {
                log::info!(
                    "    ── writes {} ──→ stmt {} ({})",
                    describe_offset(*via_off),
                    stmt_idx,
                    describe_stmt(*stmt_idx)
                );
            }
            log::info!(
                "    ── writes {} ──→ back to start",
                describe_offset(last_off)
            );
        } else {
            log::info!("  (no cycle found from start; graph error?)");
        }

        // Also list the top pivot variables by name.
        let mut out_counts: HashMap<VarOffset, usize> = HashMap::default();
        let mut in_counts: HashMap<VarOffset, usize> = HashMap::default();
        for &idx in &member_set {
            for &off in &stmt_outputs[idx] {
                if !off.is_ff() {
                    *out_counts.entry(off).or_insert(0) += 1;
                }
            }
            for &off in &stmt_inputs[idx] {
                if !off.is_ff() {
                    *in_counts.entry(off).or_insert(0) += 1;
                }
            }
        }
        let mut pivots: Vec<(VarOffset, usize, usize)> = out_counts
            .iter()
            .filter_map(|(&off, &wc)| in_counts.get(&off).map(|&rc| (off, wc, rc)))
            .collect();
        pivots.sort_by_key(|(_, wc, rc)| std::cmp::Reverse(wc * rc));
        log::info!("  top pivot variables (by writers × readers):");
        for (off, wc, rc) in pivots.iter().take(10) {
            let name = path_map
                .get(off)
                .cloned()
                .unwrap_or_else(|| format!("{:?}", off));
            log::info!("    {}: {} writers, {} readers", name, wc, rc);
        }

        if scc_idx >= 3 {
            break; // Print at most a few SCCs.
        }
    }
}

/// A comb list that settles in more than one pass is rejected unless the
/// configuration allows it: a synthesisable design always has a one-pass
/// order, so the extra passes mean the analysis failed somewhere.
pub(crate) fn check_multi_pass(
    context: &Context,
    src: &air::Module,
    multi: &cache::MultiPass,
    passes: usize,
) -> Result<(), SimulatorError> {
    if context.config.allow_multi_pass {
        if multi.linearized {
            log::warn!(
                "module \"{}\" was ordered but settles in {passes} passes, a simulator bug. \
                 Re-run with VERYL_SIM_DIAG=pass to see the backward edges.",
                src.name
            );
        } else {
            log::warn!(
                "module \"{}\" settles in {passes} passes: no one-pass order was found. \
                 Re-run with VERYL_SIM_DIAG=pass to see the backward edges.",
                src.name
            );
        }
        return Ok(());
    }
    if multi.linearized {
        return Err(SimulatorError::UnprovenPassCount {
            module_name: src.name.to_string(),
            passes,
        });
    }
    let (trigger, rest) = match multi.participants.split_first() {
        Some((first, rest)) => (*first, rest),
        None => (src.token, &[][..]),
    };
    Err(SimulatorError::unordered_combinational_logic(
        &trigger, rest,
    ))
}

/// The writer-to-reader edges [`compute_required_passes`] counts between the
/// statements of a sorted comb list, stored per reader (`in_edges[reader]`
/// lists its writers), plus the write maps the pass diagnostics use.
struct PassEdges {
    in_edges: Vec<Vec<usize>>,
    writer_ranges: HashMap<VarOffset, Vec<(usize, BitRange)>>,
    full_writers: HashMap<VarOffset, Vec<usize>>,
}

/// The writers each statement reads from, one list for each.
#[cfg(not(target_family = "wasm"))]
pub(crate) fn comb_edges(stmts: &[sir::Statement]) -> Vec<Vec<usize>> {
    pass_edges(stmts).in_edges
}

fn pass_edges(sorted: &[sir::Statement]) -> PassEdges {
    // The sort binds the middle elements of runtime-indexed accesses, so the
    // count it is checked against has to see them too. See `AccessOffsets`.
    let accesses = AccessOffsets::collect(sorted);
    let mut interior = vec![];
    let mut writer_ranges: HashMap<VarOffset, Vec<(usize, BitRange)>> = HashMap::default();
    let mut full_writers: HashMap<VarOffset, Vec<usize>> = HashMap::default();
    for (pos, stmt) in sorted.iter().enumerate() {
        let mut outs = vec![];
        gather_bit_aware_outputs(stmt, &mut outs);
        interior.clear();
        accesses.interior_writes(stmt, &mut interior);
        outs.extend(interior.iter().map(|off| (*off, None)));
        for (key, br) in outs {
            writer_ranges.entry(key).or_default().push((pos, br));
        }
        if let sir::Statement::Assign(a) = stmt
            && a.select.is_none()
            && a.dynamic_select.is_none()
        {
            full_writers.entry(a.dst).or_default().push(pos);
        }
    }

    // Statement dataflow edges writer→reader.  Self-references and
    // non-overlapping writers are skipped; a BACKWARD edge is also dropped
    // when an unconditional full-width write earlier in the pass already
    // produced the value (the read is stable on re-execution).  Forward
    // edges stay: the read inherits whatever extra passes its producer
    // needs.
    let mut in_edges: Vec<Vec<usize>> = vec![Vec::new(); sorted.len()];
    {
        let mut edge_set: HashSet<(usize, usize)> = HashSet::default();
        let mut ins = vec![];
        let mut outs = vec![];
        let mut reads = vec![];
        let mut output_set: HashSet<VarOffset> = HashSet::default();
        for (pos, stmt) in sorted.iter().enumerate() {
            ins.clear();
            outs.clear();
            stmt.gather_variable_offsets(&mut ins, &mut outs);
            accesses.interior_writes(stmt, &mut outs);
            output_set.clear();
            output_set.extend(outs.iter().cloned());
            reads.clear();
            stmt.gather_reads_with_ranges(&mut reads);
            interior.clear();
            accesses.interior_reads(stmt, &mut interior);
            reads.extend(interior.iter().map(|off| (*off, None)));

            for (key, rr) in &reads {
                if output_set.contains(key) {
                    continue;
                }
                let covered = full_writers
                    .get(key)
                    .is_some_and(|fw| fw.first().is_some_and(|&f| f < pos));
                if let Some(wranges) = writer_ranges.get(key) {
                    for (writer_pos, wr) in wranges {
                        if *writer_pos == pos
                            || (covered && *writer_pos > pos)
                            || !ranges_overlap(*wr, *rr)
                        {
                            continue;
                        }
                        if edge_set.insert((*writer_pos, pos)) {
                            in_edges[pos].push(*writer_pos);
                        }
                    }
                }
            }
        }
    }

    PassEdges {
        in_edges,
        writer_ranges,
        full_writers,
    }
}

/// Tokens of the statements on a backward edge, each once in program order:
/// what a pass count above one is made of.
pub(crate) fn backward_edge_tokens(
    sorted: &[sir::Statement],
) -> Vec<veryl_parser::token_range::TokenRange> {
    use veryl_parser::token_range::TokenRange;
    let edges = pass_edges(sorted);
    let mut on_edge = vec![false; sorted.len()];
    for (r, writers) in edges.in_edges.iter().enumerate() {
        for &w in writers {
            if w > r {
                on_edge[w] = true;
                on_edge[r] = true;
            }
        }
    }
    let mut tokens: Vec<TokenRange> = sorted
        .iter()
        .zip(&on_edge)
        .filter(|(_, on)| **on)
        .filter_map(|(s, _)| s.token())
        .filter(|t| *t != TokenRange::default())
        .collect();
    tokens.sort_by_key(|t| (t.beg.source, t.beg.pos, t.end.pos));
    tokens.dedup_by_key(|t| (t.beg.source, t.beg.pos, t.end.pos));
    // A large design can put thousands of statements on backward edges; a
    // diagnostic naming that many helps no one.
    tokens.truncate(MAX_REPORTED_PARTICIPANTS);
    tokens
}

const MAX_REPORTED_PARTICIPANTS: usize = 16;

/// Number of eval_comb passes needed for the comb list to converge.
///
/// A backward dataflow edge (a statement reads a value written later in
/// the sorted order) costs one extra pass; the result is the longest
/// backward-edge chain + 1 over the statement dependency graph.
pub(crate) fn compute_required_passes(scope: &str, sorted: &[sir::Statement]) -> usize {
    use daggy::petgraph::Graph;
    use daggy::petgraph::algo::tarjan_scc;

    let n = sorted.len();
    if n == 0 {
        return 1;
    }

    if Diag::Scc.on() {
        compute_scc_stats(sorted);
    }

    let PassEdges {
        in_edges,
        writer_ranges,
        full_writers,
    } = pass_edges(sorted);
    let mut graph: Graph<usize, ()> = Graph::new();
    let nodes: Vec<_> = (0..n).map(|i| graph.add_node(i)).collect();
    for (r, writers) in in_edges.iter().enumerate() {
        for &w in writers {
            graph.add_edge(nodes[w], nodes[r], ());
        }
    }

    // Delay D[stmt] = extra eval passes before its value settles: forward
    // in-edges cost 0, backward 1, and delay flows THROUGH forward edges
    // (a backward→forward→backward chain is depth 2, not 1).  Propagate
    // over the SCC condensation (tarjan_scc yields reverse topological
    // order, so the reversed walk visits writers first); within a
    // non-trivial SCC, seed from cross-SCC edges and scan backward edges
    // highest-position-first (positions strictly decrease along a backward
    // chain, so it terminates; intra-SCC forward hops stay uncounted).
    let sccs = tarjan_scc(&graph);
    let mut delay = vec![0usize; n];
    let mut members: HashSet<usize> = HashSet::default();
    let mut positions: Vec<usize> = Vec::new();
    for scc in sccs.iter().rev() {
        // Singleton SCCs (the common, acyclic case) stay allocation-free.
        if let [node] = scc.as_slice() {
            let r = node.index();
            let mut d = 0usize;
            for &w in &in_edges[r] {
                d = d.max(delay[w] + usize::from(w > r));
            }
            delay[r] = d;
            continue;
        }
        members.clear();
        members.extend(scc.iter().map(|nx| nx.index()));
        positions.clear();
        positions.extend(scc.iter().map(|nx| nx.index()));
        positions.sort_unstable();
        // Cross-SCC seeds.
        for &r in &positions {
            let mut d = 0usize;
            for &w in &in_edges[r] {
                if members.contains(&w) {
                    continue;
                }
                d = d.max(delay[w] + usize::from(w > r));
            }
            delay[r] = d;
        }
        // Intra-SCC backward chains, highest position first.
        for idx in (0..positions.len()).rev() {
            let r = positions[idx];
            for &w in &in_edges[r] {
                if members.contains(&w) && w > r {
                    delay[r] = delay[r].max(delay[w] + 1);
                }
            }
        }
    }

    let max_delay = delay.iter().copied().max().unwrap_or(0);
    // +1 safety margin when any backward chain exists: intra-SCC forward
    // hops stay uncounted (a terminating approximation, measured one pass
    // short on a real design), and no tight static bound exists for
    // value-dependent false-SCC convergence.
    let passes = if max_delay == 0 { 1 } else { max_delay + 2 };
    if passes > 1 {
        log::debug!(
            "compute_required_passes ({scope}): {} passes needed ({} stmts, {} backward edge chain depth)",
            passes,
            n,
            max_delay
        );
    }
    if passes > 1 && Diag::Pass.on() {
        dump_backward_edge_chain(
            sorted,
            &delay,
            &in_edges,
            &writer_ranges,
            &full_writers,
            max_delay,
        );
    }
    // SCC iteration depth is computed only as a diagnostic — `passes`
    // returned above uses DAG depth alone.  Counting backward edges into
    // the pass total would penalise every `settle_comb` call on designs
    // with false SCCs (e.g. multi-driver array writes the IR can't
    // disambiguate), and the regression is severe for large-memory
    // designs where each extra full pass walks every comb byte.
    if Diag::Scc.on() {
        let scc_depth = compute_scc_iteration_depth(sorted);
        log::info!("  (diagnostic) SCC iteration depth: {}", scc_depth);
    }
    passes
}

/// `VERYL_SIM_DIAG=pass` diagnostic: aggregate backward-edge stats
/// (classified by whether the reader also has a PRIOR writer of the same
/// var — sequential reassignment vs a read-before-producer the sort
/// failed to order) plus one max-delay chain walk.
fn dump_backward_edge_chain(
    sorted: &[sir::Statement],
    delay: &[usize],
    in_edges: &[Vec<usize>],
    writer_ranges: &HashMap<VarOffset, Vec<(usize, BitRange)>>,
    full_writers: &HashMap<VarOffset, Vec<usize>>,
    max_delay: usize,
) {
    let covered_by_prior_full = |key: &VarOffset, pos: usize| -> bool {
        full_writers
            .get(key)
            .is_some_and(|fw| fw.first().is_some_and(|&f| f < pos))
    };
    // Latest writer past `pos` whose range overlaps the read.
    let later_writer = |key: &VarOffset, rr: BitRange, pos: usize| -> Option<usize> {
        writer_ranges.get(key).and_then(|ws| {
            ws.iter()
                .rev()
                .take_while(|(p, _)| *p > pos)
                .find(|(_, wr)| ranges_overlap(*wr, rr))
                .map(|(p, _)| *p)
        })
    };
    let n = sorted.len();
    let mut stmt_reads: Vec<Vec<(VarOffset, BitRange)>> = Vec::with_capacity(n);
    let mut stmt_outputs: Vec<Vec<VarOffset>> = Vec::with_capacity(n);
    for s in sorted {
        let mut ins = vec![];
        let mut outs = vec![];
        s.gather_variable_offsets(&mut ins, &mut outs);
        stmt_outputs.push(outs);
        let mut reads = vec![];
        s.gather_reads_with_ranges(&mut reads);
        stmt_reads.push(reads);
    }

    let describe_stmt = |idx: usize| -> String {
        let (tok_beg, kind) = match &sorted[idx] {
            sir::Statement::Assign(x) => (Some(x.token.beg), "Assign"),
            _ => (
                None,
                match &sorted[idx] {
                    sir::Statement::If(_) => "If",
                    sir::Statement::Case(_) => "Case",
                    sir::Statement::AssignDynamic(_) => "AssignDynamic",
                    sir::Statement::For(_) => "For",
                    sir::Statement::SequentialBlock(_) | sir::Statement::Gated(_, _) => "SeqBlock",
                    sir::Statement::TemplateCall(_) => "TemplateCall",
                    sir::Statement::SystemFunctionCall(_) => "SysFn",
                    sir::Statement::TbMethodCall { .. } => "TbCall",
                    _ => "?",
                },
            ),
        };
        if let Some(tok) = tok_beg {
            let src = tok.source.to_string();
            let file = src.rsplit('/').next().unwrap_or(&src);
            format!("#{idx} [{kind}] {file}:{}", tok.line)
        } else {
            format!("#{idx} [{kind}]")
        }
    };

    // Aggregate: classify every backward edge.
    let mut total = 0usize;
    let mut with_prior = 0usize;
    // The read-before-producer ones by name: those are the class a schedule is
    // supposed to have none of, and a count alone does not say where they are.
    let mut without_prior: Vec<String> = Vec::new();
    for (pos, reads) in stmt_reads.iter().enumerate() {
        let output_set: HashSet<VarOffset> = stmt_outputs[pos].iter().cloned().collect();
        for (key, rr) in reads {
            if output_set.contains(key) || covered_by_prior_full(key, pos) {
                continue;
            }
            if let Some(w) = later_writer(key, *rr, pos) {
                total += 1;
                if writer_ranges[key].iter().any(|(w, _)| *w < pos) {
                    with_prior += 1;
                } else if without_prior.len() < 4 {
                    without_prior.push(format!(
                        "{} reads {key:?}{rr:?} <- {}",
                        describe_stmt(pos),
                        describe_stmt(w)
                    ));
                }
            }
        }
    }
    log::info!(
        "pass_diag: {} backward edges total, {} with a prior writer (reassignment), {} without",
        total,
        with_prior,
        total - with_prior
    );
    for e in &without_prior {
        log::info!("pass_diag:   read before its producer: {e}");
    }

    // Walk one max-delay chain over the metric's own edges: pick an
    // in-edge whose writer accounts for the current delay (a backward hop
    // costs one pass, a forward hop inherits).  Step-bounded — forward
    // sub-chains can be arbitrarily long.
    let Some(mut pos) = (0..n).find(|&p| delay[p] == max_delay) else {
        return;
    };
    log::info!("pass_diag: longest chain (depth {max_delay}):");
    for _ in 0..64 {
        if delay[pos] == 0 {
            break;
        }
        let Some(&w) = in_edges[pos]
            .iter()
            .find(|&&w| delay[w] + usize::from(w > pos) == delay[pos])
        else {
            log::info!("  (chain broken at {})", describe_stmt(pos));
            return;
        };
        if w > pos {
            log::info!(
                "  {} (delay {}) <- written later by {} (delay {})",
                describe_stmt(pos),
                delay[pos],
                describe_stmt(w),
                delay[w],
            );
        } else {
            log::info!(
                "  {} (delay {}) <- forward from {}",
                describe_stmt(pos),
                delay[pos],
                describe_stmt(w),
            );
        }
        pos = w;
    }
    log::info!("  chain tail: {}", describe_stmt(pos));
}

/// Compute the max backward-edge chain depth inside any non-trivial SCC
/// of the comb dataflow graph. Returns 0 if no non-trivial SCCs exist.
///
/// Intuition: within an SCC, some edges must run "backward" in any topo
/// order (that's what makes it an SCC). The longest chain of such
/// backward edges is how many extra full passes the design needs to
/// settle the cycle.
fn compute_scc_iteration_depth(sorted: &[sir::Statement]) -> usize {
    use daggy::petgraph::Graph;
    use daggy::petgraph::algo::tarjan_scc;

    let n = sorted.len();
    if n == 0 {
        return 0;
    }

    let fold = BigArrayFold::from_statements(sorted.iter());
    let mut stmt_inputs: Vec<Vec<VarOffset>> = Vec::with_capacity(n);
    let mut stmt_outputs: Vec<Vec<VarOffset>> = Vec::with_capacity(n);
    for s in sorted {
        let mut ins = vec![];
        let mut outs = vec![];
        s.gather_variable_offsets_expanded(&fold, &mut ins, &mut outs);
        stmt_inputs.push(ins);
        stmt_outputs.push(outs);
    }

    // Build stmt-level DAG edges (comb writer → comb reader) and find
    // SCCs.
    let mut writers: HashMap<VarOffset, Vec<usize>> = HashMap::default();
    for (i, outs) in stmt_outputs.iter().enumerate() {
        for &off in outs {
            if !off.is_ff() {
                writers.entry(off).or_default().push(i);
            }
        }
    }

    let mut graph: Graph<usize, ()> = Graph::new();
    let nodes: Vec<_> = (0..n).map(|i| graph.add_node(i)).collect();
    let mut edge_set: HashSet<(usize, usize)> = HashSet::default();
    for (reader, ins) in stmt_inputs.iter().enumerate() {
        for &off in ins {
            if off.is_ff() {
                continue;
            }
            if let Some(ws) = writers.get(&off) {
                for &w in ws {
                    if w != reader && edge_set.insert((w, reader)) {
                        graph.add_edge(nodes[w], nodes[reader], ());
                    }
                }
            }
        }
    }

    let sccs = tarjan_scc(&graph);
    let mut max_depth = 0usize;

    for scc in &sccs {
        if scc.len() <= 1 {
            continue;
        }
        // SCC members and their original positions.
        let member_positions: Vec<usize> = scc.iter().map(|&idx| idx.index()).collect();
        let mut member_set: HashSet<usize> = HashSet::default();
        for &p in &member_positions {
            member_set.insert(p);
        }

        // Within the SCC subgraph (restricted to members and their
        // edges), compute backward-chain depth using the same algorithm
        // as the DAG case. Use original sorted position as the topo
        // order — this is a topo order of the whole graph but may
        // include many "backward" edges inside the SCC (which is
        // expected; that's what iteration resolves).
        let mut sorted_positions = member_positions.clone();
        sorted_positions.sort_unstable();

        // Build a writer map restricted to SCC members.
        let mut scc_writers: HashMap<VarOffset, Vec<usize>> = HashMap::default();
        for &p in &sorted_positions {
            for &off in &stmt_outputs[p] {
                if !off.is_ff() {
                    scc_writers.entry(off).or_default().push(p);
                }
            }
        }

        // Map original position → internal order (0, 1, 2, ...).
        let mut pos_to_ord: HashMap<usize, usize> = HashMap::default();
        for (ord, &p) in sorted_positions.iter().enumerate() {
            pos_to_ord.insert(p, ord);
        }

        let scc_n = sorted_positions.len();
        let mut delay = vec![0usize; scc_n];
        // Reverse scan by internal order.
        for ord in (0..scc_n).rev() {
            let p = sorted_positions[ord];
            let output_set: HashSet<VarOffset> = stmt_outputs[p].iter().cloned().collect();
            for key in &stmt_inputs[p] {
                if output_set.contains(key) {
                    continue;
                }
                if let Some(ws) = scc_writers.get(key) {
                    // A backward edge exists if any writer's internal
                    // order is strictly greater than this stmt's order.
                    for &wp in ws {
                        if wp == p {
                            continue;
                        }
                        if !member_set.contains(&wp) {
                            continue;
                        }
                        if let Some(&wo) = pos_to_ord.get(&wp)
                            && wo > ord
                        {
                            delay[ord] = delay[ord].max(delay[wo] + 1);
                        }
                    }
                }
            }
        }

        // Add 1 for the safety of propagation through the cycle head:
        // the reverse-scan counts "backward edges along longest path"
        // but the cycle head needs one extra iteration for its own
        // stale-input read to settle.  Empirically a real design needed
        // K_runtime = 4 where the marginless algo returns 3.
        let scc_max = delay.iter().copied().max().unwrap_or(0) + 1;
        if scc_max > max_depth {
            max_depth = scc_max;
        }
    }

    max_depth
}
