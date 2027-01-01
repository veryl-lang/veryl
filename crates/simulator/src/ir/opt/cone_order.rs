//! Cone reorder of the comb schedule.
//!
//! Statements are attributed to the module-instance subtree they compute, and
//! each qualifying subtree's statements are pulled into a few contiguous runs
//! by a topological re-sort of the complete hazard graph, so the reorder never
//! flips a dataflow edge and the positional pass count cannot move.

use super::owners::{
    OwnerInputs, diag, first_ff_span, first_span, has_side_effects, merge_ranges, prefix_max_end,
};
use crate::ir::analysis::big_array::BigArrayFold;
use crate::ir::sir;
use crate::ir::variable::VarOffset;

thread_local! {
    /// Why statements ended up attributed to the root, and so in no cone:
    /// `0` unbounded storage, `1` no comb output, `2` a root-level write.
    static ROOT_REASONS: std::cell::Cell<[usize; 9]> = const { std::cell::Cell::new([0; 9]) };
}

thread_local! {
    /// Comb offsets that landed in no owner span, for the diag report.
    static MISSES: std::cell::RefCell<Vec<usize>> = const { std::cell::RefCell::new(Vec::new()) };
}

fn record_miss(off: usize) {
    MISSES.with(|m| m.borrow_mut().push(off));
}

fn root_reason(k: usize) {
    ROOT_REASONS.with(|c| {
        let mut v = c.get();
        v[k] += 1;
        c.set(v);
    });
}

/// Print and clear the [`root_reason`] tally.  Every one of these statements
/// lands outside every cone, so the mix says whether that remainder is an
/// analysis gap or the design's own top level.
fn report_root_reasons(name: &str, owner: &[(usize, usize, u32)]) {
    let v = ROOT_REASONS.with(|c| c.replace([0; 9]));
    if v.iter().any(|&x| x > 0) {
        eprintln!(
            "[cone_order] root-attributed stmts: unbounded={} no_comb_out={} root_write={} {}",
            v[0], v[1], v[2], name,
        );
        eprintln!(
            "[cone_order]   unbounded by: out_comb_miss={} out_ff={} out_neg={} \
             in_comb_miss={} in_ff_miss={} in_neg={}",
            v[3], v[4], v[5], v[6], v[7], v[8],
        );
        MISSES.with(|m| {
            let mut v = m.borrow_mut();
            v.sort_unstable();
            v.dedup();
            let (lo, hi) = (v.first().copied(), v.last().copied());
            eprintln!(
                "[cone_order]   unowned comb offsets: distinct={} min={lo:?} max={hi:?}",
                v.len(),
            );
            let covered: usize = owner.iter().map(|&(a, b, _)| b - a).sum();
            let extent = owner.last().map_or(0, |&(_, e, _)| e);
            eprintln!(
                "[cone_order]   comb_owner: spans={} covered={covered} extent={extent} ({:.1}% of extent)",
                owner.len(),
                100.0 * covered as f64 / extent.max(1) as f64,
            );
            v.clear();
        });
    }
}

/// A subtree carrying fewer statements than this is not worth a cone of its
/// own; its statements join an ancestor's, or no cone at all.
const MIN_CONE_STMTS: usize = 300;
/// Below this comb statement count the schedule is left alone.
const CLUSTER_MIN_STMTS: usize = 5_000;

pub(crate) struct StmtInfo {
    pub(crate) node: u32,
    /// Whole-variable comb spans this statement reads / writes.
    pub(crate) in_comb: Vec<(usize, usize)>,
    pub(crate) in_ff: Vec<(usize, usize)>,
    pub(crate) out_comb: Vec<(usize, usize)>,
    /// FF element spans this statement writes.  A combinational write into
    /// an FF word joins no cone (it sets `unbounded`), but the hazard graph
    /// still has to order it against the statements that READ those bytes:
    /// those resolve through `ff_owner` and are tracked, so the
    /// untracked-footprint chain does not cover the pair.
    pub(crate) out_ff: Vec<(usize, usize)>,
    /// A read or write fell outside every known variable.
    pub(crate) unbounded: bool,
    /// A read fell outside every known variable: any writer may feed it.
    pub(crate) unknown_in: bool,
}

/// The permutation (`order[new_index] = old_index`) that leaves each
/// qualifying cone in few contiguous runs.  `None` keeps the incoming order.
pub fn cone_order(stmts: &[sir::Statement], inputs: &OwnerInputs) -> Option<Vec<u32>> {
    let n = stmts.len();
    if n < CLUSTER_MIN_STMTS {
        return None;
    }
    let span_in = |table: &[(usize, usize, u32)], x: usize| -> Option<(usize, usize, u32)> {
        let i = table.partition_point(|&(s, _, _)| s <= x);
        i.checked_sub(1)
            .map(|i| table[i])
            .filter(|&(s, e, _)| s <= x && x < e)
    };
    let parent = |x: u32| -> Option<u32> { inputs.parent(x) };
    let lca = |a: u32, b: u32| -> u32 { inputs.lca(a, b) };

    // -- per-statement info + node attribution.
    let root = (0..inputs.node_parent.len() as u32)
        .find(|&i| inputs.node_parent[i as usize] == u32::MAX)?;
    let mut infos: Vec<StmtInfo> = Vec::with_capacity(n);
    let mut poisoned: Vec<bool> = vec![false; inputs.node_parent.len()];
    let mut ins: Vec<VarOffset> = Vec::new();
    let mut outs: Vec<VarOffset> = Vec::new();
    // Membership and the hazard edges are keyed on owner spans, and a folded
    // array owns exactly one — `build_inputs` collapses whatever this fold
    // does.  Expanding its elements would resolve that same span once per
    // element, before `merge_ranges` collapsed them back into it.
    let fold = BigArrayFold::from_statements(stmts.iter());
    for s in stmts {
        ins.clear();
        outs.clear();
        s.gather_variable_offsets_expanded(&fold, &mut ins, &mut outs);
        let mut info = StmtInfo {
            node: root,
            in_comb: Vec::new(),
            in_ff: Vec::new(),
            out_comb: Vec::new(),
            out_ff: Vec::new(),
            unbounded: false,
            unknown_in: false,
        };
        let mut node: Option<u32> = None;
        for o in &outs {
            match o {
                VarOffset::Comb(x) if *x >= 0 => match span_in(&inputs.comb_owner, *x as usize) {
                    Some((s0, e0, id)) => {
                        info.out_comb.push((s0, e0));
                        node = Some(node.map_or(id, |a| lca(a, id)));
                    }
                    None => {
                        info.unbounded = true;
                        if diag() {
                            root_reason(3); // out: comb offset outside every owner span
                            record_miss(*x as usize);
                        }
                    }
                },
                VarOffset::Ff(x) => {
                    if *x >= 0
                        && let Some(span) = inputs.ff_owner.span(*x as usize)
                    {
                        info.out_ff.push(span);
                    }
                    info.unbounded = true; // FF-writing: root only
                    if diag() {
                        root_reason(4);
                    }
                }
                _ => {
                    info.unbounded = true; // negative offset
                    if diag() {
                        root_reason(5);
                    }
                }
            }
        }
        for o in &ins {
            match o {
                VarOffset::Comb(x) if *x >= 0 => match span_in(&inputs.comb_owner, *x as usize) {
                    Some((s0, e0, _)) => info.in_comb.push((s0, e0)),
                    None => {
                        info.unbounded = true;
                        info.unknown_in = true;
                        if diag() {
                            root_reason(6); // in: comb offset outside every owner span
                            record_miss(*x as usize);
                        }
                    }
                },
                VarOffset::Ff(x) if *x >= 0 => match inputs.ff_owner.span(*x as usize) {
                    Some((s0, e0)) => info.in_ff.push((s0, e0)),
                    None => {
                        info.unbounded = true;
                        info.unknown_in = true;
                        if diag() {
                            root_reason(7); // in: ff offset outside every owner run
                        }
                    }
                },
                _ => {
                    info.unbounded = true;
                    info.unknown_in = true;
                    if diag() {
                        root_reason(8); // in: negative offset
                    }
                }
            }
        }
        merge_ranges(&mut info.in_comb);
        merge_ranges(&mut info.in_ff);
        merge_ranges(&mut info.out_comb);
        merge_ranges(&mut info.out_ff);
        info.node = if info.unbounded || outs.is_empty() {
            root
        } else {
            node.unwrap_or(root)
        };
        if diag() && info.node == root {
            // Why this statement could not join a cone.  Every one of these
            // runs on EVERY settle, so the mix decides whether the ceiling is
            // an analysis gap (fixable) or the design's own top level.
            root_reason(if info.unbounded {
                0
            } else if outs.is_empty() {
                1
            } else {
                2
            });
        }
        // A side-effecting or unbounded statement poisons its whole ancestor
        // chain: no cone may contain it.
        if has_side_effects(s) || info.unbounded {
            let mut m = info.node;
            loop {
                poisoned[m as usize] = true;
                match parent(m) {
                    Some(p) => m = p,
                    None => break,
                }
            }
        }
        infos.push(info);
    }
    // -- statement counts per node, aggregated up.
    let mut count: Vec<usize> = vec![0; inputs.node_parent.len()];
    for info in &infos {
        let mut m = info.node;
        loop {
            count[m as usize] += 1;
            match parent(m) {
                Some(p) => m = p,
                None => break,
            }
        }
    }
    if diag() {
        // Where does the mass outside every cone sit?  For every statement parked at
        // the root by an untracked offset (a rename/selector temp), estimate
        // the node its TRACKED reads/writes point at — the recoverable mass
        // per node if temps were carried in the owner tables.
        let mut direct: Vec<usize> = vec![0; inputs.node_parent.len()];
        let mut rescuable: Vec<usize> = vec![0; inputs.node_parent.len()];
        for (i, info) in infos.iter().enumerate() {
            direct[info.node as usize] += 1;
            if info.unbounded && !has_side_effects(&stmts[i]) {
                let mut node: Option<u32> = None;
                for &(s0, _) in &info.out_comb {
                    if let Some((_, _, id)) = span_in(&inputs.comb_owner, s0) {
                        node = Some(node.map_or(id, |a| lca(a, id)));
                    }
                }
                if node.is_none() {
                    for &(s0, _) in &info.in_comb {
                        if let Some((_, _, id)) = span_in(&inputs.comb_owner, s0) {
                            node = Some(node.map_or(id, |a| lca(a, id)));
                        }
                    }
                }
                if let Some(m) = node
                    && m != root
                {
                    rescuable[m as usize] += 1;
                }
            }
        }
        for m in 0..inputs.node_parent.len() {
            if direct[m] >= 64 || rescuable[m] >= 64 || count[m] >= MIN_CONE_STMTS {
                eprintln!(
                    "[cone_order] node count={} direct={} rescuable={} poisoned={} {}",
                    count[m], direct[m], rescuable[m], poisoned[m], inputs.node_path[m],
                );
            }
        }
        report_root_reasons(&inputs.node_path[root as usize], &inputs.comb_owner);
    }

    // -- candidates: every qualifying node.  A statement joins its DEEPEST
    //    qualifying ancestor: deep subtrees (an idle arbiter, an FPU) are the
    //    ones whose inputs actually sit still, while a huge ancestor cone
    //    would inherit the always-active core.  A shallower qualifying node
    //    still takes its RESIDUAL statements as its own slot.
    let qualifies = |m: u32| -> bool {
        m != root && !poisoned[m as usize] && count[m as usize] >= MIN_CONE_STMTS
    };
    let cones: Vec<u32> = (0..inputs.node_parent.len() as u32)
        .filter(|&m| qualifies(m))
        .collect();
    if cones.is_empty() {
        return None;
    }

    // -- statement -> cone slot (0 = outside, i+1 = cones[i]).
    let cone_of = |mut m: u32| -> usize {
        loop {
            if qualifies(m)
                && let Some(i) = cones.iter().position(|&c| c == m)
            {
                return i + 1;
            }
            match parent(m) {
                Some(p) => m = p,
                None => return 0,
            }
        }
    };
    let slot: Vec<usize> = infos.iter().map(|i| cone_of(i.node)).collect();

    // -- per-span writer lists, consumed by the clustering
    //    re-sort below.  They come out position-ascending
    //    and duplicate-free because the statement loop runs in order and two
    //    owner spans are always either identical or disjoint, so no span is
    //    reachable from two of one statement's merged out ranges.
    let mut writers: Vec<Vec<u32>> = vec![Vec::new(); inputs.comb_owner.len()];
    for (i, info) in infos.iter().enumerate() {
        for &(s, e) in &info.out_comb {
            let mut j = first_span(&inputs.comb_owner, s);
            while j < inputs.comb_owner.len() && inputs.comb_owner[j].0 < e {
                if inputs.comb_owner[j].1 > s {
                    writers[j].push(i as u32);
                }
                j += 1;
            }
        }
    }

    // -- Pass-preserving clustering re-sort: an anchored Kahn over the
    //    COMPLETE hazard graph.  Constraint edges cover RAW (a reader stays
    //    after its latest earlier writer), WAR (a reader stays before its
    //    next later writer — this also pins the orientation of every settle
    //    back-edge, whose reader positionally precedes its writer), WAW
    //    (writers of a span keep their order), and a chain over statements
    //    with untracked footprints (side effects, offsets outside the owner
    //    tables — rename/selector temps).  Every edge points forward in the
    //    incoming order, so the graph is acyclic with the incoming order as
    //    witness, and ANY topological order of it preserves each dataflow
    //    edge's positional direction — the positional pass metric cannot
    //    move.  WAR is what makes that hold: without it a settle back-edge
    //    can flip, and the extra passes cost more than tighter runs save.
    let mut edge_set: crate::HashSet<(u32, u32)> = crate::HashSet::default();
    let mut csucc: Vec<Vec<u32>> = vec![Vec::new(); n];
    let mut cdeg: Vec<u32> = vec![0; n];
    let mut add_edge = |a: u32, b: u32, csucc: &mut Vec<Vec<u32>>, cdeg: &mut Vec<u32>| {
        debug_assert!(a < b, "constraint edges must point forward");
        if edge_set.insert((a, b)) {
            csucc[a as usize].push(b);
            cdeg[b as usize] += 1;
        }
    };
    // WAW: chain each span's writers.
    for w in &writers {
        for p in w.windows(2) {
            add_edge(p[0], p[1], &mut csucc, &mut cdeg);
        }
    }
    // RAW + WAR per (reader, span).
    for (i, info) in infos.iter().enumerate() {
        for &(s, e) in &info.in_comb {
            let mut j = first_span(&inputs.comb_owner, s);
            while j < inputs.comb_owner.len() && inputs.comb_owner[j].0 < e {
                if inputs.comb_owner[j].1 > s {
                    let w = &writers[j];
                    let mut k = w.partition_point(|&x| (x as usize) < i);
                    if let Some(p) = k.checked_sub(1) {
                        add_edge(w[p], i as u32, &mut csucc, &mut cdeg);
                    }
                    if w.get(k) == Some(&(i as u32)) {
                        k += 1; // a self-reading writer orders via WAW
                    }
                    if let Some(&q) = w.get(k) {
                        add_edge(i as u32, q, &mut csucc, &mut cdeg);
                    }
                }
                j += 1;
            }
        }
    }
    // RAW + WAR per (reader, FF element span).  A combinational write into
    // an FF word is unbounded, but its readers resolve through `ff_owner`
    // and are tracked, so the chain below -- which assumes tracked
    // statements never touch untracked bytes -- leaves that pair free to
    // swap.  One such swap flips a settle back-edge and costs the whole
    // comb list an extra pass.  WAW needs no edges here: every FF writer is
    // unbounded, so the chain below already keeps them in order.
    let mut ff_spans: Vec<(usize, usize)> = infos.iter().flat_map(|i| i.out_ff.clone()).collect();
    ff_spans.sort_unstable();
    ff_spans.dedup();
    if !ff_spans.is_empty() {
        let ff_max_end = prefix_max_end(&ff_spans);
        let mut ff_writers: Vec<Vec<u32>> = vec![Vec::new(); ff_spans.len()];
        for (i, info) in infos.iter().enumerate() {
            for &(s, e) in &info.out_ff {
                let mut j = first_ff_span(&ff_max_end, s);
                while j < ff_spans.len() && ff_spans[j].0 < e {
                    if ff_spans[j].1 > s {
                        ff_writers[j].push(i as u32);
                    }
                    j += 1;
                }
            }
        }
        for (i, info) in infos.iter().enumerate() {
            for &(s, e) in &info.in_ff {
                let mut j = first_ff_span(&ff_max_end, s);
                while j < ff_spans.len() && ff_spans[j].0 < e {
                    if ff_spans[j].1 > s {
                        let w = &ff_writers[j];
                        let mut k = w.partition_point(|&x| (x as usize) < i);
                        if let Some(p) = k.checked_sub(1) {
                            add_edge(w[p], i as u32, &mut csucc, &mut cdeg);
                        }
                        // A self-reading writer orders via the untracked chain
                        // below, so skip past itself. It can appear more than
                        // once: unlike the comb side, whose owner spans are
                        // disjoint by construction, these come from each
                        // statement's MERGED out ranges, and two of one
                        // statement's ranges can reach the same span.
                        while w.get(k) == Some(&(i as u32)) {
                            k += 1;
                        }
                        if let Some(&q) = w.get(k) {
                            add_edge(i as u32, q, &mut csucc, &mut cdeg);
                        }
                    }
                    j += 1;
                }
            }
        }
    }
    // Untracked-footprint chain: statements whose reads or writes fall
    // outside the owner tables can only conflict with each other (tracked
    // statements never touch those bytes, except for the FF spans handled
    // just above), so keeping their relative order is a sufficient
    // conservative constraint.
    let mut prev_special: Option<u32> = None;
    for (i, info) in infos.iter().enumerate() {
        if info.unbounded || has_side_effects(&stmts[i]) {
            if let Some(p) = prev_special {
                add_edge(p, i as u32, &mut csucc, &mut cdeg);
            }
            prev_special = Some(i as u32);
        }
    }

    // Slot-sticky Kahn: outside statements are emitted by lowest original
    // position (their relative order survives), cone statements are pulled
    // into contiguous runs.  Eager emission stratifies each cone by
    // readiness: its FF-fed (quiet) statements are all ready before any
    // outside statement runs and convene into the first bursts, while
    // parts chained behind live core logic surface later, so a cone's
    // quiet mass is not fused with its active mass.  Pinning the runs
    // the original order already contains would defeat that: their members
    // block the rest of their cone from convening.
    use std::cmp::Reverse;
    use std::collections::BinaryHeap;
    let nslots = cones.len() + 1;
    let mut ready: Vec<BinaryHeap<Reverse<u32>>> = (0..nslots).map(|_| BinaryHeap::new()).collect();
    for i in 0..n {
        if cdeg[i] == 0 {
            ready[slot[i]].push(Reverse(i as u32));
        }
    }
    let mut order: Vec<u32> = Vec::with_capacity(n);
    let mut cur_slot = 0usize;
    while order.len() < n {
        let sl = if !ready[cur_slot].is_empty() {
            cur_slot
        } else {
            (1..nslots)
                .filter(|&sl| !ready[sl].is_empty())
                .min_by_key(|&sl| ready[sl].peek().unwrap().0)
                .unwrap_or(0)
        };
        let Some(Reverse(i)) = ready[sl].pop() else {
            // Unreachable by construction (all edges forward => acyclic);
            // bail to the unclustered schedule rather than trusting a
            // partial order.
            debug_assert!(false, "hazard graph stalled");
            order = (0..n as u32).collect();
            break;
        };
        cur_slot = sl;
        order.push(i);
        for &c in &csucc[i as usize] {
            let c = c as usize;
            cdeg[c] -= 1;
            if cdeg[c] == 0 {
                ready[slot[c]].push(Reverse(c as u32));
            }
        }
    }
    if diag() {
        eprintln!("[cone_order] order: stmts={n} cones={}", cones.len());
    }
    Some(order)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::opt::owners::FfOwner;

    /// `dst = src`, one-byte comb variables.
    fn copy(dst: usize, src: usize) -> sir::Statement {
        let ctx = sir::ExpressionContext {
            width: 8,
            signed: false,
        };
        sir::Statement::Assign(sir::AssignStatement {
            dst: VarOffset::Comb(dst as isize),
            dst_width: 8,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: sir::Expression::Variable {
                var_offset: VarOffset::Comb(src as isize),
                select: None,
                dynamic_select: None,
                width: 8,
                var_full_width: 8,
                expr_context: ctx,
            },
            dst_ff_current_offset: -1,
            comb_direct: false,
            token: Default::default(),
        })
    }

    /// One copy chain of `len` statements per leaf under the root, the
    /// chains' statements `interleaved` or one chain after another.
    fn chain_design(
        leaves: usize,
        len: usize,
        interleaved: bool,
    ) -> (OwnerInputs, Vec<sir::Statement>) {
        let var = |leaf: usize, i: usize| (leaf * (len + 1) + i) * 8;
        let mut node_parent = vec![u32::MAX];
        node_parent.extend(std::iter::repeat_n(0, leaves));
        let mut comb_owner = Vec::new();
        for leaf in 0..leaves {
            for i in 0..=len {
                comb_owner.push((var(leaf, i), var(leaf, i) + 1, leaf as u32 + 1));
            }
        }
        let inputs = OwnerInputs {
            use_4state: false,
            node_path: (0..node_parent.len()).map(|n| format!("n{n}")).collect(),
            node_parent,
            comb_owner,
            ff_owner: FfOwner { runs: vec![] },
            comb_var: Vec::new(),
            ff_node: Vec::new(),
            ff_next_alias: Vec::new(),
            last: Default::default(),
            tour: Default::default(),
        };
        let stmt = |leaf: usize, i: usize| copy(var(leaf, i + 1), var(leaf, i));
        let stmts = if interleaved {
            (0..len)
                .flat_map(|i| (0..leaves).map(move |leaf| (leaf, i)))
                .map(|(leaf, i)| stmt(leaf, i))
                .collect()
        } else {
            (0..leaves)
                .flat_map(|leaf| (0..len).map(move |i| (leaf, i)))
                .map(|(leaf, i)| stmt(leaf, i))
                .collect()
        };
        (inputs, stmts)
    }

    #[test]
    fn cone_order_clusters_each_qualifying_subtree() {
        // The re-sort pulls each interleaved chain together.
        let (inputs, stmts) = chain_design(3, 1_700, true);
        let o = cone_order(&stmts, &inputs).unwrap();
        assert!(o.windows(2).take(1_699).all(|w| w[1] == w[0] + 3));
        // Chains already in place keep their order.
        let (inputs, stmts) = chain_design(3, 1_700, false);
        let o = cone_order(&stmts, &inputs).unwrap();
        assert!(o.iter().enumerate().all(|(i, &x)| i == x as usize));
        // Subtrees too small to form a cone, and a design too small to sort.
        let (inputs, stmts) = chain_design(60, 100, true);
        assert!(cone_order(&stmts, &inputs).is_none());
        let (inputs, stmts) = chain_design(3, 400, true);
        assert!(cone_order(&stmts, &inputs).is_none());
    }
}
