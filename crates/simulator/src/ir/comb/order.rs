//! An order of the comb statements in which each runs after what it reads.

use crate::ir::analysis::access::{
    AccessOffsets, BitRange, atom_indices, gather_bit_aware_outputs, ranges_overlap,
    self_referenced_bit_atoms, union_bit_ranges,
};
use crate::ir::comb::build::pass_diag_phase;
use crate::ir::comb::order::passes::compute_required_passes;
use crate::ir::comb::order::self_reads::split_self_reads;
use crate::ir::comb::order::split::{
    blocks_to_keep_in_source_order, flatten_blocks, split_assign_by_concat, split_by_branch,
    split_copies_by_source_writes, split_nested, split_tagged_by_branch,
};
use crate::ir::comb::order::topo::{
    branch_tag, stable_topo_sort_with_blocks, stable_topo_sort_with_blocks_on_cycle,
    stable_topo_sort_with_pieces,
};
use crate::ir::sir::{self, dynamic_ranges_contain};
use crate::ir::stage_time::StageTimer;
use crate::ir::variable::VarOffset;
use crate::simulator_error::SimulatorError;
use crate::switches::Diag;
use crate::{HashMap, HashSet};
use daggy::Dag;
use daggy::petgraph::Direction::Outgoing;
use std::cmp::Reverse;
use std::collections::{BinaryHeap, VecDeque};

pub(crate) mod passes;
pub(crate) mod self_reads;
pub(crate) mod split;
pub(crate) mod topo;

/// Rearrange `v` in place so position `k` holds what was at `order[k]`.
/// Panics unless `order` is a permutation of `0..v.len()`.
pub(crate) fn permute_in_place<T>(v: &mut [T], order: &[usize]) {
    assert_eq!(v.len(), order.len(), "permutation length");
    let mut pending = vec![false; v.len()];
    for &from in order {
        assert!(!pending[from], "index {from} repeated in permutation");
        pending[from] = true;
    }
    for start in 0..v.len() {
        let mut at = start;
        while pending[at] {
            pending[at] = false;
            let from = order[at];
            if from == start {
                break;
            }
            v.swap(at, from);
            at = from;
        }
    }
}

/// Replace each element of `v`, in order, by what `f` pushes for it.  The
/// output fills the slots the input vacates in `v`'s buffer, which is
/// reallocated only when unconsumed input and output together outgrow it; the
/// final conversion back to a `Vec` may move elements to make them contiguous.
pub(crate) fn expand_in_place<T>(v: &mut Vec<T>, mut f: impl FnMut(T, &mut Vec<T>)) {
    let n = v.len();
    let mut ring = VecDeque::from(std::mem::take(v));
    let mut piece = Vec::new();
    for _ in 0..n {
        let x = ring.pop_front().unwrap();
        f(x, &mut piece);
        ring.extend(piece.drain(..));
    }
    *v = Vec::from(ring);
}

/// [`analyze_dependency_at`] starting at the nested split, so every returned
/// statement is a single-write-set piece: a hierarchy template's parent
/// orders its pieces, and a whole block would conflate their I/O.
pub(crate) fn analyze_dependency_split(
    statements: Vec<sir::Statement>,
    alloc: &mut dyn FnMut(usize, isize) -> isize,
) -> Result<(Vec<sir::Statement>, Option<usize>, bool), SimulatorError> {
    analyze_dependency_at(statements, alloc, true)
}

/// Returns the scheduled statements plus an exact required-pass hint when the
/// block-aware sort could derive one (see `stable_topo_sort_with_blocks`);
/// `None` means the caller must fall back to `compute_required_passes`.
/// The flag says whether some granularity found an order honouring every
/// edge.  An order needing more than one pass is rejected by
/// `check_multi_pass` either way, as unordered logic when the flag is false
/// and as an internal error when it is true, unless multi-pass settling is
/// allowed.
/// `alloc(width, from)` reserves a version-rename temp standing in for the
/// comb variable at offset `from` (see `rename_versions`).
/// With `split` it starts at the nested split, so every returned statement
/// is a piece with one write set.
pub(crate) fn analyze_dependency_at(
    statements: Vec<sir::Statement>,
    alloc: &mut dyn FnMut(usize, isize) -> isize,
    split: bool,
) -> Result<(Vec<sir::Statement>, Option<usize>, bool), SimulatorError> {
    let statements = split_self_reads(statements);

    #[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
    enum Node {
        /// `(variable, bit atom)`. Atom 0 is the whole variable unless
        /// `self_referenced_bit_atoms` split it.
        Var(VarOffset, usize),
        Statement(usize),
    }

    // Helper: build DAG and attempt stable topological sort (Kahn's algorithm).
    // Returns the order as indices into `table`, or `None` on a cycle.  It
    // only reads the statements, so a caller can sort borrowed ones and
    // materialize the order only when it is kept.
    // Uses FIFO queue initialized in source order to preserve source ordering
    // for statements that have no explicit dependency between them.
    let try_topo_sort = |table: &[&sir::Statement]| -> Option<Vec<usize>> {
        // A statement writing some bits of a variable and reading others
        // has that read dropped as a self-reference below. At variable
        // granularity there is no alternative — the edge would be a self
        // loop — but dropping it breaks the very invariant this phase
        // reports by returning `Some(1)`: nothing orders the reader after
        // its writer any more, and the schedule silently needs a second
        // pass. Split exactly those variables at their writers' bit
        // boundaries, so the dependency survives as an edge between
        // distinct atoms.
        let atoms = self_referenced_bit_atoms(table);
        // A runtime-indexed access names its first and last element only,
        // so nothing here would order the accesses of a MIDDLE element.
        // See `AccessOffsets`.
        let accesses = AccessOffsets::collect(table.iter().copied());

        let mut dag = Dag::<Node, ()>::new();
        let mut dag_nodes: HashMap<Node, _> = HashMap::default();

        let mut node_to_stmt: HashMap<daggy::NodeIndex, usize> = HashMap::default();

        let mut bit_reads = vec![];
        let mut bit_writes = vec![];
        // Insertion-ordered so the emitted DAG stays deterministic; the
        // set only suppresses the duplicates bit splitting introduces.
        let mut edges: Vec<(Node, Node)> = vec![];
        let mut edge_seen: HashSet<(Node, Node)> = HashSet::default();
        for (id, x) in table.iter().copied().enumerate() {
            let mut inputs = vec![];
            let mut outputs = vec![];
            x.gather_variable_offsets(&mut inputs, &mut outputs);
            let interior_from = outputs.len();
            accesses.interior_writes(x, &mut outputs);
            let interior_read_from = inputs.len();
            accesses.interior_reads(x, &mut inputs);
            let stmt_node = Node::Statement(id);
            let stmt = dag.add_node(stmt_node);
            dag_nodes.insert(stmt_node, stmt);
            node_to_stmt.insert(stmt, id);

            let output_set: HashSet<VarOffset> = outputs.iter().cloned().collect();
            let split_here = !atoms.is_empty()
                && (inputs.iter().any(|key| atoms.contains_key(key))
                    || output_set.iter().any(|key| atoms.contains_key(key)));
            bit_reads.clear();
            bit_writes.clear();
            if split_here {
                x.gather_reads_with_ranges(&mut bit_reads);
                gather_bit_aware_outputs(x, &mut bit_writes);
                // An interior element is written whole; `gather_bit_aware_outputs`
                // keeps the base+last encoding and would leave it out.
                bit_writes.extend(outputs[interior_from..].iter().map(|off| (*off, None)));
                bit_reads.extend(inputs[interior_read_from..].iter().map(|off| (*off, None)));
            }

            edges.clear();
            edge_seen.clear();
            let mut push = |edges: &mut Vec<(Node, Node)>, edge: (Node, Node)| {
                if edge_seen.insert(edge) {
                    edges.push(edge);
                }
            };
            for var_key in &inputs {
                let Some(starts) = atoms.get(var_key) else {
                    if !output_set.contains(var_key) {
                        push(&mut edges, (Node::Var(*var_key, 0), stmt_node));
                    }
                    continue;
                };
                for (read_key, read) in bit_reads.iter().filter(|(k, _)| k == var_key) {
                    for atom in atom_indices(starts, *read) {
                        let written = bit_writes
                            .iter()
                            .filter(|(k, _)| k == read_key)
                            .any(|(_, write)| atom_indices(starts, *write).contains(&atom));
                        if !written {
                            push(&mut edges, (Node::Var(*read_key, atom), stmt_node));
                        }
                    }
                }
            }
            for var_key in &outputs {
                let Some(starts) = atoms.get(var_key) else {
                    push(&mut edges, (stmt_node, Node::Var(*var_key, 0)));
                    continue;
                };
                for (write_key, write) in bit_writes.iter().filter(|(k, _)| k == var_key) {
                    for atom in atom_indices(starts, *write) {
                        push(&mut edges, (stmt_node, Node::Var(*write_key, atom)));
                    }
                }
            }

            for (source, destination) in edges.iter().copied() {
                let source = *dag_nodes
                    .entry(source)
                    .or_insert_with(|| dag.add_node(source));
                let destination = *dag_nodes
                    .entry(destination)
                    .or_insert_with(|| dag.add_node(destination));
                dag.add_edge(source, destination, ()).ok()?;
            }
        }

        let graph = dag.graph();
        let node_count = graph.node_count();
        let mut in_degree: HashMap<daggy::NodeIndex, usize> = HashMap::default();
        for idx in graph.node_indices() {
            in_degree.insert(idx, 0);
        }
        for edge in graph.edge_indices() {
            if let Some((_src, tgt)) = graph.edge_endpoints(edge) {
                *in_degree.entry(tgt).or_insert(0) += 1;
            }
        }

        let mut queue: VecDeque<daggy::NodeIndex> = VecDeque::new();
        let mut zero_nodes: Vec<daggy::NodeIndex> = in_degree
            .iter()
            .filter(|&(_, &deg)| deg == 0)
            .map(|(&idx, _)| idx)
            .collect();
        zero_nodes.sort_by_key(|&idx| node_to_stmt.get(&idx).copied().unwrap_or(usize::MAX));
        for idx in zero_nodes {
            queue.push_back(idx);
        }

        let mut ret = Vec::with_capacity(table.len());
        let mut visited = 0;
        while let Some(idx) = queue.pop_front() {
            visited += 1;
            if let Node::Statement(x) = graph[idx] {
                ret.push(x);
            }
            let mut successors: Vec<daggy::NodeIndex> =
                graph.neighbors_directed(idx, Outgoing).collect();
            successors.sort_by_key(|&s| node_to_stmt.get(&s).copied().unwrap_or(usize::MAX));
            for succ in successors {
                let deg = in_degree.get_mut(&succ).unwrap();
                *deg -= 1;
                if *deg == 0 {
                    queue.push_back(succ);
                }
            }
        }

        if visited != node_count {
            return None;
        }

        Some(ret)
    };

    let mut stage = StageTimer::new("analyze_dependency");

    // Phase 1: Try with TemplateCalls as atomic nodes. The bipartite model
    // orders every reader after ALL writers of its inputs, so the schedule
    // settles in exactly one pass.
    let refs: Vec<&sir::Statement> = statements.iter().collect();
    let phase1 = if split { None } else { try_topo_sort(&refs) };
    drop(refs);
    stage.mark("phase1");
    if let Some(order) = phase1 {
        pass_diag_phase("phase1: bipartite, calls atomic");
        let mut statements = statements;
        permute_in_place(&mut statements, &order);
        return Ok((statements, Some(1), true));
    }

    // Phase 1 has already failed, so its cycle is either real or an artefact
    // of statement granularity.  Nothing below needs a BLOCK to expand — the
    // deep split reaches a concatenation too, which is all a module written
    // from `assign` alone has.
    //
    // Keeping hazard blocks atomic buys a one-pass order the full flatten
    // below does not reach for cross-block no-prior-writer reads.  On failure
    // fall through: an atomic block's conflated I/O can form a phantom cycle
    // that the per-statement flatten resolves.
    fn hazard_flatten<'a>(stmt: &'a sir::Statement, out: &mut Vec<&'a sir::Statement>) {
        match stmt {
            sir::Statement::SequentialBlock(body) | sir::Statement::Gated(_, body) => {
                if block_has_reorder_hazard(body) {
                    out.push(stmt);
                } else {
                    for sub in body {
                        hazard_flatten(sub, out);
                    }
                }
            }
            _ => out.push(stmt),
        }
    }
    let mut fast: Vec<&sir::Statement> = Vec::new();
    // An entry kept whole at top level is moved out of `statements` on
    // success; only the nested ones are cloned.
    let mut top_of: Vec<Option<usize>> = Vec::new();
    for (i, stmt) in statements.iter().enumerate() {
        let from = fast.len();
        hazard_flatten(stmt, &mut fast);
        let whole = fast.len() == from + 1 && std::ptr::eq(fast[from], stmt);
        top_of.resize(fast.len(), whole.then_some(i));
    }
    let phase2_fast = if split { None } else { try_topo_sort(&fast) };
    stage.mark("phase2-fast");
    if let Some(order) = phase2_fast {
        pass_diag_phase("phase2-fast: hazard-flatten + bipartite");
        let nested: Vec<Option<sir::Statement>> = order
            .iter()
            .map(|&i| top_of[i].is_none().then(|| fast[i].clone()))
            .collect();
        drop(fast);
        let mut statements: Vec<Option<sir::Statement>> =
            statements.into_iter().map(Some).collect();
        let sorted = order
            .iter()
            .zip(nested)
            .map(|(&i, nested)| {
                nested.unwrap_or_else(|| statements[top_of[i].unwrap()].take().unwrap())
            })
            .collect();
        return Ok((sorted, Some(1), true));
    }

    // Flatten only the hazard blocks on a cycle.  The full flatten below
    // exposes every block's sequential reassignment to the statement-level
    // sort, whose pass proof is weaker than keeping a block atomic, so one
    // block on a false cycle would otherwise cost the proof for all of them.
    let on_cycle = entries_on_cycle(&fast);
    if on_cycle.iter().any(|&c| c) {
        let mut mid: Vec<sir::Statement> = Vec::new();
        let mut mid_block_of: Vec<usize> = Vec::new();
        for (i, stmt) in fast.iter().enumerate() {
            let block = matches!(stmt, sir::Statement::SequentialBlock(_));
            if on_cycle[i] && block {
                flatten(stmt, &mut mid);
            } else {
                mid.push((*stmt).clone());
            }
            mid_block_of.resize(mid.len(), i);
        }
        let (sorted, passes_hint, fell_back) = stable_topo_sort_with_blocks(mid, &mid_block_of);
        stage.mark("phase2-cycle");
        if !fell_back && passes_hint == Some(1) {
            pass_diag_phase("phase2-cycle: hazard-flatten, cyclic blocks split");
            return Ok((sorted, passes_hint, true));
        }
    }
    drop(fast);

    // Recursive: SequentialBlock's gather conflates per-stmt I/O, so
    // nested SeqBlocks must be unwrapped too or they manufacture phantom edges.
    //
    // The per-branch phase below re-splits from the unsplit blocks, so this
    // copies the leaves rather than taking them; only this already-failing
    // path pays for it.
    fn flatten(stmt: &sir::Statement, out: &mut Vec<sir::Statement>) {
        match stmt {
            sir::Statement::SequentialBlock(body) | sir::Statement::Gated(_, body) => {
                for sub in body {
                    flatten(sub, out);
                }
            }
            other => split_nested(other.clone(), out, false, false),
        }
    }

    let mut flat: Vec<sir::Statement> = Vec::new();
    // Flattened stmt id → source block (index into `unsplit`).
    let mut block_of: Vec<usize> = Vec::new();
    for (key, stmt) in statements.iter().enumerate() {
        flatten(stmt, &mut flat);
        block_of.resize(flat.len(), key);
    }
    let unsplit = statements;

    // Sort the flattened (program-order) statements with the block-aware
    // `stable_topo_sort`, NOT the bipartite `try_topo_sort`: the bipartite
    // model makes a reader wait for EVERY writer of a var, reordering
    // sequential reassignment — flattened `x=a; y=x; x=b` would become
    // `x=a; x=b; y=x`, so `y` wrongly reads `b`. `stable_topo_sort` links
    // `y` to its most recent PRIOR writer only.
    let mut on_cycle = Vec::new();
    let (sorted, passes_hint, fell_back) = if split {
        on_cycle = vec![false; flat.len()];
        (flat, None, true)
    } else {
        stable_topo_sort_with_blocks_on_cycle(flat, &block_of, &mut on_cycle)
    };
    stage.mark("phase2-full");
    if !fell_back {
        pass_diag_phase("phase2-full: flatten + stable_topo_sort");
        return Ok((sorted, passes_hint, true));
    }
    // A reported cycle hands the statements back in program order.
    let flat = sorted;
    // The sort reports a cycle rather than answering with a degraded order:
    // a synthesisable design has a one-pass order, so the cycle is in the
    // SCHEDULE, not in the circuit.  The usual source is a `Case`/`If` kept
    // whole, whose reads and writes are the union over its arms, so two of
    // them cross through variables no single arm pairs.  Splitting inside
    // the arms is exactly what resolves that.

    // Still cyclic: the loop may run through a conditional several levels
    // down, which the flat split cannot reach.  Splitting in place keeps the
    // flattened program order, and only a design that would otherwise fail to
    // schedule pays for the re-evaluated guards.

    // Only copies on a reported cycle are cut, since every part is one more
    // statement each settle evaluates; an off-cycle copy still lends the cuts
    // it would take to one that is.
    let cycle_blocks: HashSet<usize> = block_of
        .iter()
        .zip(&on_cycle)
        .filter_map(|(&b, &c)| c.then_some(b))
        .collect();
    let mut deep_stmts = flat;
    let mut deep_block_of: Vec<usize> = Vec::with_capacity(deep_stmts.len());
    let mut deep_on_cycle: Vec<bool> = Vec::with_capacity(deep_stmts.len());
    let mut blocks = block_of.into_iter().zip(on_cycle);
    expand_in_place(&mut deep_stmts, |stmt, out| {
        split_nested(stmt, out, true, false);
        let (block, cyclic) = blocks.next().unwrap();
        deep_block_of.resize(deep_block_of.len() + out.len(), block);
        deep_on_cycle.resize(deep_on_cycle.len() + out.len(), cyclic);
    });
    let mut deep_group_of = vec![0usize; deep_stmts.len()];
    split_copies_by_source_writes(
        &mut deep_stmts,
        &mut deep_block_of,
        &mut deep_group_of,
        Some(&mut deep_on_cycle),
        SPECULATIVE_MAX_PARTS,
        SPECULATIVE_MAX_ROUNDS,
    );
    // Versions before scheduling: each write is its own statement now, so
    // a reader between two of them can be given the earlier version's
    // storage and stop forcing a WAR edge to the later write.
    let mut groups = vec![0usize; deep_stmts.len()];
    let renamed = rename_versions(&mut deep_stmts, &mut deep_block_of, &mut groups, alloc);
    if renamed > 0 {
        pass_diag_phase(&format!("phase2-deep: {renamed} version(s) renamed"));
    }
    let block_of = deep_block_of;

    stage.mark("phase2-deep split");
    let (sorted, passes_hint, fell_back) = stable_topo_sort_with_blocks(deep_stmts, &block_of);
    stage.mark("phase2-deep sort");
    if !fell_back {
        pass_diag_phase("phase2-deep: nested split + stable_topo_sort");
        return Ok((sorted, passes_hint, true));
    }
    let deep_stmts = sorted;

    // Phase 2-branch: a group's reads are the UNION over its branches, which
    // pairs one arm's read with another arm's write.  Split from the UNSPLIT
    // blocks so one branch's pieces stay adjacent.
    {
        let mut branch_stmts: Vec<sir::Statement> = Vec::new();
        let mut branch_block_of: Vec<usize> = Vec::new();
        let mut split_any = false;
        // A dynamic write names only its first and last element, so this phase
        // must emit the block that makes such a write whole; the hazard is one
        // block's, not the scope's.
        let mut branch_group_of: Vec<usize> = Vec::new();
        let mut group_seq = 0usize;
        if let Some(whole) = blocks_to_keep_in_source_order(&unsplit) {
            for (key, stmt) in unsplit.into_iter().enumerate() {
                if whole.contains(&key) {
                    branch_stmts.push(stmt);
                } else {
                    let mut flat = Vec::new();
                    flatten_blocks(stmt, &mut flat);
                    for stmt in flat {
                        let split = split_by_branch(stmt, &mut branch_stmts);
                        split_any |= split;
                        let group = if split {
                            group_seq += 1;
                            group_seq
                        } else {
                            0
                        };
                        branch_group_of.resize(branch_stmts.len(), group);
                    }
                }
                branch_block_of.resize(branch_stmts.len(), key);
                branch_group_of.resize(branch_stmts.len(), 0);
            }
        }
        if split_any {
            let mut branch_on_cycle: Vec<bool> = branch_block_of
                .iter()
                .map(|b| cycle_blocks.contains(b))
                .collect();
            split_copies_by_source_writes(
                &mut branch_stmts,
                &mut branch_block_of,
                &mut branch_group_of,
                Some(&mut branch_on_cycle),
                SPECULATIVE_MAX_PARTS,
                SPECULATIVE_MAX_ROUNDS,
            );
            let renamed = rename_versions(
                &mut branch_stmts,
                &mut branch_block_of,
                &mut branch_group_of,
                alloc,
            );
            let (sorted, passes_hint, fell_back) =
                stable_topo_sort_with_pieces(branch_stmts, &branch_block_of, &branch_group_of);
            if !fell_back {
                pass_diag_phase(&format!(
                    "phase2-branch: per-branch split ({renamed} version(s) renamed)"
                ));
                return Ok((sorted, passes_hint, true));
            }
        }
    }

    // No granularity linearized it, so no order here honours every edge.
    // Phase 3 below still produces one, but it is not the one-pass order a
    // synthesisable design has, so the returns below report that nothing
    // linearized it, which the comb pipeline turns into an error unless
    // multi-pass settling is allowed.

    let table = deep_stmts;
    // DAG-based sort failed (false cycle from inlined function bodies).
    // Fall back to the block-aware statement-level sort over what Phase 2
    // flattened.
    // An order the verification accepts may still be known to need extra
    // passes, so the cuts below get their chance at a better one before
    // the first acyclic order is taken.
    let multi_pass = |sorted: &[sir::Statement], hint: Option<usize>| match hint {
        Some(n) => n > 1,
        None => compute_required_passes("phase3", sorted) > 1,
    };
    let mut fallback = None;
    match sort_and_verify_acyclic(table.clone(), &block_of) {
        Ok((sorted, passes_hint)) if !multi_pass(&sorted, passes_hint) => {
            pass_diag_phase("phase3: stable_topo_sort");
            return Ok((sorted, passes_hint, false));
        }
        Ok(ordered) => fallback = Some(ordered),
        Err(_) => {}
    }
    // Every part costs each settle, so concatenations, then conditional
    // arms, are cut only where the cuts before them do not order it.
    let attempt = |mut stmts: Vec<sir::Statement>, split_concats: bool, cut_arms: bool| {
        let mut blocks = Vec::with_capacity(stmts.len());
        let mut by_block = block_of.iter().copied();
        expand_in_place(&mut stmts, |stmt, out| {
            match stmt {
                sir::Statement::Assign(a) if split_concats => {
                    split_assign_by_concat(a, out, LAST_RESORT_MAX_PARTS)
                }
                stmt @ (sir::Statement::If(_) | sir::Statement::Case(_)) if cut_arms => {
                    split_nested(stmt, out, true, true)
                }
                other => out.push(other),
            }
            blocks.resize(blocks.len() + out.len(), by_block.next().unwrap());
        });
        // `groups` tags branches for `stable_topo_sort_with_pieces`; this
        // phase sorts by block and never reads them.
        let mut groups = vec![0usize; stmts.len()];
        split_copies_by_source_writes(
            &mut stmts,
            &mut blocks,
            &mut groups,
            None,
            LAST_RESORT_MAX_PARTS,
            LAST_RESORT_MAX_ROUNDS,
        );
        sort_and_verify_acyclic(stmts, &blocks)
    };
    let mut rejected = None;
    for (split_concats, cut_arms, phase) in [
        (
            false,
            false,
            "phase3: stable_topo_sort after the copy split",
        ),
        (
            true,
            false,
            "phase3: stable_topo_sort after the concatenation and copy split",
        ),
        (
            true,
            true,
            "phase3: stable_topo_sort after cutting conditional arms",
        ),
    ] {
        match attempt(table.clone(), split_concats, cut_arms) {
            Ok((sorted, passes_hint)) if !multi_pass(&sorted, passes_hint) => {
                pass_diag_phase(phase);
                return Ok((sorted, passes_hint, false));
            }
            Ok(ordered) => {
                fallback.get_or_insert(ordered);
            }
            Err(x) => rejected = Some(x),
        }
    }
    if let Some((sorted, passes_hint)) = fallback {
        pass_diag_phase("phase3: stable_topo_sort, more than one pass");
        return Ok((sorted, passes_hint, false));
    }
    let (sorted, cycle_indices) = rejected.expect("every attempt was rejected");
    // The split turns one assign into a part per written range, each
    // carrying its token, so a ring through a widely split copy would
    // name one line once per part.  First of each keeps program order.
    let mut tokens: Vec<_> = Vec::new();
    for token in cycle_indices
        .iter()
        .filter_map(|&i| sorted[i].token())
        .filter(|t| *t != Default::default())
    {
        if !tokens.contains(&token) {
            tokens.push(token);
        }
    }
    let trigger = tokens.pop().unwrap_or_default();
    Err(SimulatorError::combinational_loop(&trigger, &tokens))
}

/// Whether each entry sits on a cycle of the bipartite writer-to-reader graph
/// `analyze_dependency`'s `try_topo_sort` builds, at whole-variable grain.
fn entries_on_cycle(table: &[&sir::Statement]) -> Vec<bool> {
    use daggy::petgraph::Graph;
    use daggy::petgraph::algo::tarjan_scc;

    let n = table.len();
    let accesses = AccessOffsets::collect(table.iter().copied());
    let mut graph: Graph<(), ()> = Graph::new();
    let stmt_nodes: Vec<_> = (0..n).map(|_| graph.add_node(())).collect();
    let mut var_nodes: HashMap<VarOffset, daggy::petgraph::graph::NodeIndex> = HashMap::default();
    let mut ins = vec![];
    let mut outs = vec![];
    for (i, stmt) in table.iter().enumerate() {
        ins.clear();
        outs.clear();
        stmt.gather_variable_offsets(&mut ins, &mut outs);
        accesses.interior_writes(stmt, &mut outs);
        accesses.interior_reads(stmt, &mut ins);
        let out_set: HashSet<VarOffset> = outs.iter().copied().collect();
        let in_set: HashSet<VarOffset> = ins
            .iter()
            .copied()
            .filter(|key| !out_set.contains(key))
            .collect();
        for key in in_set {
            let v = *var_nodes.entry(key).or_insert_with(|| graph.add_node(()));
            graph.add_edge(v, stmt_nodes[i], ());
        }
        for &key in &out_set {
            let v = *var_nodes.entry(key).or_insert_with(|| graph.add_node(()));
            graph.add_edge(stmt_nodes[i], v, ());
        }
    }
    let mut on_cycle = vec![false; n];
    for scc in tarjan_scc(&graph) {
        if scc.len() > 1 {
            for node in scc {
                if node.index() < n {
                    on_cycle[node.index()] = true;
                }
            }
        }
    }
    on_cycle
}

/// A write to a comb var an earlier statement of the block read or wrote
/// (WAR/WAW/reassignment): those statements need their program order.
fn block_has_reorder_hazard(stmts: &[sir::Statement]) -> bool {
    let accesses = AccessOffsets::collect(stmts);
    let mut seen: HashSet<VarOffset> = HashSet::default();
    for s in stmts {
        let mut ins = vec![];
        let mut outs = vec![];
        s.gather_variable_offsets(&mut ins, &mut outs);
        accesses.interior_reads(s, &mut ins);
        accesses.interior_writes(s, &mut outs);
        ins.retain(|o| !o.is_ff());
        outs.retain(|o| !o.is_ff());
        if outs.iter().any(|o| seen.contains(o)) {
            return true;
        }
        seen.extend(ins);
        seen.extend(outs);
    }
    false
}

/// Partition guarded statements so any two writing a variable in common stay
/// together.  Returns each statement's group, numbered in first-appearance
/// order so the emitted schedule is stable, and the group count.
pub(crate) fn group_by_write_set<'a>(
    stmts: impl Iterator<Item = &'a sir::Statement>,
    by_range: bool,
) -> (Vec<usize>, usize) {
    // Bit ranges, not just variables: two arms of one `case` writing disjoint
    // slices of the same vector are independent nodes, and welding them makes
    // every bit of the result depend on every input the block reads.  A write
    // whose bits are unknown (`None`) still conflicts with every write of that
    // variable, so the conservative case is unchanged.
    let stmts: Vec<&sir::Statement> = stmts.collect();
    let accesses = AccessOffsets::collect(stmts.iter().copied());
    let mut writes: Vec<Vec<(VarOffset, BitRange)>> = Vec::new();
    let mut interior = vec![];
    for stmt in stmts {
        let mut outs = vec![];
        gather_bit_aware_outputs(stmt, &mut outs);
        accesses.interior_writes(stmt, &mut interior);
        outs.extend(interior.drain(..).map(|off| (off, None)));
        outs.sort_unstable_by_key(|(o, r)| (o.is_ff(), o.raw(), *r));
        outs.dedup();
        writes.push(outs);
    }
    let n = writes.len();
    let conflict = |a: &[(VarOffset, BitRange)], b: &[(VarOffset, BitRange)]| {
        a.iter().any(|(ao, ar)| {
            b.iter()
                .any(|(bo, br)| ao == bo && (!by_range || ranges_overlap(*ar, *br)))
        })
    };

    // Union statements that write any bit in common.
    let mut parent: Vec<usize> = (0..n).collect();
    fn find(parent: &mut [usize], mut i: usize) -> usize {
        while parent[i] != i {
            parent[i] = parent[parent[i]];
            i = parent[i];
        }
        i
    }
    for i in 0..n {
        for j in (i + 1)..n {
            if !conflict(&writes[i], &writes[j]) {
                continue;
            }
            let (a, b) = (find(&mut parent, i), find(&mut parent, j));
            if a != b {
                parent[a] = b;
            }
        }
    }

    let mut renumber: HashMap<usize, usize> = HashMap::default();
    let mut ids = Vec::with_capacity(n);
    for i in 0..n {
        let root = find(&mut parent, i);
        let next = renumber.len();
        ids.push(*renumber.entry(root).or_insert(next));
    }
    let count = renumber.len();
    (ids, count)
}

/// The order to emit the groups in so every ordering the bodies impose
/// survives the split, or `None` when no such order exists.
///
/// Groups run in emission order, so a RAW pair keeps the writer's group
/// first and a WAR pair the reader's.  Every group re-evaluates the guard,
/// so a body writing a variable a guard reads has no valid order at all.
pub(crate) fn group_emission_order(
    guards: &[&sir::Expression],
    bodies: &[&[sir::Statement]],
    ids: &[usize],
    count: usize,
) -> Option<Vec<usize>> {
    let accesses =
        AccessOffsets::collect_guarded(guards, bodies.iter().flat_map(|body| body.iter()));
    let mut guard_reads: HashSet<VarOffset> = HashSet::default();
    let mut ins = vec![];
    let mut outs = vec![];
    let mut interior = vec![];
    for g in guards {
        ins.clear();
        g.gather_variable_offsets(&mut ins);
        accesses.interior_guard_reads(g, &mut ins);
        guard_reads.extend(ins.iter().copied().filter(|o| !o.is_ff()));
    }

    let mut succ: Vec<HashSet<usize>> = vec![HashSet::default(); count];
    let mut i = 0;
    for body in bodies {
        // Bodies are mutually exclusive, so each starts with a clean history.
        // A reader follows the last writer of the variable and every earlier
        // one writing bits it reads: a write cut into parts leaves its other
        // parts in other groups.
        let mut writers: HashMap<VarOffset, Vec<(usize, BitRange)>> = HashMap::default();
        let mut read_ranges = vec![];
        let mut write_ranges = vec![];
        let mut readers: HashMap<VarOffset, Vec<usize>> = HashMap::default();
        for stmt in *body {
            ins.clear();
            outs.clear();
            stmt.gather_variable_offsets(&mut ins, &mut outs);
            interior.clear();
            accesses.interior_reads(stmt, &mut interior);
            ins.extend_from_slice(&interior);
            read_ranges.clear();
            stmt.gather_reads_with_ranges(&mut read_ranges);
            read_ranges.extend(interior.iter().map(|off| (*off, None)));
            interior.clear();
            accesses.interior_writes(stmt, &mut interior);
            outs.extend_from_slice(&interior);
            for o in outs.iter().filter(|o| !o.is_ff()) {
                if guard_reads.contains(o) {
                    return None;
                }
                for &r in readers.get(o).into_iter().flatten() {
                    succ[r].insert(ids[i]);
                }
            }
            for o in ins.iter().filter(|o| !o.is_ff()) {
                let Some(ws) = writers.get(o) else { continue };
                if let Some(&(w, _)) = ws.last() {
                    succ[w].insert(ids[i]);
                }
                for &(w, wr) in ws {
                    if read_ranges
                        .iter()
                        .any(|&(ro, rr)| ro == *o && ranges_overlap(rr, wr))
                    {
                        succ[w].insert(ids[i]);
                    }
                }
            }
            write_ranges.clear();
            gather_bit_aware_outputs(stmt, &mut write_ranges);
            write_ranges.extend(interior.iter().map(|off| (*off, None)));
            for &(o, wr) in write_ranges.iter().filter(|(o, _)| !o.is_ff()) {
                writers.entry(o).or_default().push((ids[i], wr));
            }
            for o in ins.iter().filter(|o| !o.is_ff()) {
                readers.entry(*o).or_default().push(ids[i]);
            }
            i += 1;
        }
    }

    // Kahn over the groups, lowest group id first so the emitted order stays
    // the statements' own order whenever nothing constrains it.
    let mut indeg = vec![0usize; count];
    for (g, ss) in succ.iter().enumerate() {
        for &s in ss {
            if s != g {
                indeg[s] += 1;
            }
        }
    }
    let mut ready: BinaryHeap<Reverse<usize>> =
        (0..count).filter(|&g| indeg[g] == 0).map(Reverse).collect();
    let mut order = Vec::with_capacity(count);
    while let Some(Reverse(g)) = ready.pop() {
        order.push(g);
        for &s in &succ[g] {
            if s == g {
                continue;
            }
            indeg[s] -= 1;
            if indeg[s] == 0 {
                ready.push(Reverse(s));
            }
        }
    }
    (order.len() == count).then_some(order)
}

/// Most parts a copy or a concatenation is cut into while a later phase
/// remains: each part is a statement every settle evaluates.
pub(crate) const SPECULATIVE_MAX_PARTS: usize = 64;

/// The same cap for the last phase, where refusing to cut costs the whole
/// design rather than granularity.  It is capped at all only because each part
/// read-modify-writes the full destination, making the split O(parts * width)
/// per settle.  Clears a real register bundle (~100 boundaries) by enough to
/// rule out only a bus assembled a bit at a time.
const LAST_RESORT_MAX_PARTS: usize = 4096;

/// Most rounds of [`split_copies_by_source_writes`] while a later phase
/// remains: each round rescans every statement.
const SPECULATIVE_MAX_ROUNDS: usize = 4;

/// The same for the last phase, where it keeps a ring of shifted copies, which
/// gains one cut per lap, from taking a round per bit.
const LAST_RESORT_MAX_ROUNDS: usize = 64;

/// A verified order and its pass count, or that order plus the statements the
/// surviving cycle runs through.
type SortOutcome = Result<(Vec<sir::Statement>, Option<usize>), (Vec<sir::Statement>, Vec<usize>)>;

/// Sort `stmts`, then verify no cycle survives a bit- and branch-aware
/// reading of the result.
fn sort_and_verify_acyclic(stmts: Vec<sir::Statement>, blocks: &[usize]) -> SortOutcome {
    let (sorted, passes_hint, _) = stable_topo_sort_with_blocks(stmts, blocks);
    // Verify no genuine combinational loop remains.  One `VarOffset` is a
    // whole struct and a conditional's reads are the union over its
    // branches, so key by bits AND by per-branch piece; `sorted` still runs.
    let mut pieces: Vec<sir::Statement> = Vec::new();
    let mut piece_stmt: Vec<usize> = Vec::new();
    let mut piece_branch: Vec<usize> = Vec::new();
    for (si, s) in sorted.iter().enumerate() {
        let first = pieces.len();
        split_tagged_by_branch(s, &mut pieces, &mut piece_branch);
        piece_stmt.resize(pieces.len(), si);
        debug_assert!(pieces.len() > first);
    }
    let n = pieces.len();
    let mut s_inputs: Vec<Vec<VarOffset>> = Vec::with_capacity(n);
    let mut s_outputs: Vec<Vec<VarOffset>> = Vec::with_capacity(n);
    let mut read_bits: Vec<HashMap<VarOffset, BitRange>> = Vec::with_capacity(n);
    let mut write_bits: Vec<HashMap<VarOffset, BitRange>> = Vec::with_capacity(n);
    let mut bit_ranges = vec![];
    for s in &pieces {
        let mut ins = vec![];
        let mut outs = vec![];
        s.gather_variable_offsets(&mut ins, &mut outs);
        // FF reads/writes don't participate in comb cycles, and
        // `packed_ff` collapses next_offset onto current_offset so they'd
        // share a VarOffset and form phantom edges otherwise.
        ins.retain(|o| !o.is_ff());
        outs.retain(|o| !o.is_ff());
        s_inputs.push(ins);
        s_outputs.push(outs);
        bit_ranges.clear();
        s.gather_reads_with_ranges(&mut bit_ranges);
        read_bits.push(union_bit_ranges(std::mem::take(&mut bit_ranges)));
        gather_bit_aware_outputs(s, &mut bit_ranges);
        write_bits.push(union_bit_ranges(std::mem::take(&mut bit_ranges)));
    }
    // Ascending piece order, and pieces of one statement are contiguous:
    // the rules below read both off the list.
    let mut w: HashMap<VarOffset, Vec<(usize, BitRange)>> = HashMap::default();
    for (i, outs) in s_outputs.iter().enumerate() {
        for &key in outs {
            let wbr = write_bits[i].get(&key).copied().flatten();
            w.entry(key).or_default().push((i, wbr));
        }
    }
    // Variables whose every bit has one writing statement, so no write can
    // overwrite another.  One statement names a range once per branch that
    // writes it, which is still one writer.
    let split_driver: HashSet<VarOffset> = w
        .iter()
        .filter(|(_, wis)| {
            let mut spans: Vec<(usize, usize, usize)> = Vec::with_capacity(wis.len());
            for &(p, wbr) in wis.iter() {
                let Some((hi, lo)) = wbr else { return false };
                spans.push((lo, hi, piece_stmt[p]));
            }
            spans.sort_unstable();
            // In `lo` order a span overlapping an earlier one also overlaps
            // the earlier one reaching furthest, and if those two share a
            // statement, that one overlapped the other and was caught then.
            let mut reach: Option<(usize, usize)> = None;
            for (lo, hi, st) in spans {
                if let Some((rhi, rst)) = reach {
                    if lo <= rhi && rst != st {
                        return false;
                    }
                    if hi > rhi {
                        reach = Some((hi, st));
                    }
                } else {
                    reach = Some((hi, st));
                }
            }
            true
        })
        .map(|(key, _)| *key)
        .collect();
    let mut a: Vec<HashSet<usize>> = vec![HashSet::default(); n];
    let mut deg: Vec<usize> = vec![0; n];
    let mut bound: Vec<usize> = vec![];
    for (ri, ins) in s_inputs.iter().enumerate() {
        let rs = piece_stmt[ri];
        for key in ins {
            let Some(wis) = w.get(key) else { continue };
            let rbr = read_bits[ri].get(key).copied().flatten();
            bound.clear();
            // WHICH writer binds stays a statement's decision: pieces of
            // one statement never overwrite each other.
            let sole = piece_stmt[wis[0].0] == piece_stmt[wis[wis.len() - 1].0];
            let overlapping = |from: Option<usize>, bound: &mut Vec<usize>| {
                bound.extend(
                    wis.iter()
                        .filter(|&&(p, wbr)| {
                            from.is_none_or(|s| piece_stmt[p] == s) && ranges_overlap(wbr, rbr)
                        })
                        .map(|&(p, _)| p),
                )
            };
            if sole || split_driver.contains(key) {
                // A sole writer binds the read even when it sits later:
                // that backward edge is what a loop looks like here.  With
                // one writer per bit nothing is overwritten either, so the
                // bits read come from their writers whatever the order.
                overlapping(None, &mut bound);
            } else if let Some(ws) = wis
                .iter()
                .rev()
                .find(|&&(p, wbr)| piece_stmt[p] < rs && ranges_overlap(wbr, rbr))
                .map(|&(p, _)| piece_stmt[p])
            {
                overlapping(Some(ws), &mut bound);
            } else if wis.iter().any(|&(p, _)| piece_stmt[p] < rs) {
                // Something ran before the read but wrote other bits, so
                // the value comes from a LATER writer of the bits read.
                // Without binding those, a ring closed this way is missed.
                overlapping(None, &mut bound);
            }
            for &wi in &bound {
                // Two pieces of one statement that keep different branches
                // never both run, so no value passes from one to the other.
                let exclusive = piece_stmt[wi] == rs
                    && piece_branch[wi] != piece_branch[ri]
                    && piece_branch[wi] != 0
                    && piece_branch[ri] != 0;
                if wi != ri && !exclusive && a[wi].insert(ri) {
                    deg[ri] += 1;
                }
            }
        }
    }
    let mut q: VecDeque<usize> = VecDeque::new();
    for (i, &d) in deg.iter().enumerate() {
        if d == 0 {
            q.push_back(i);
        }
    }
    let mut cnt = 0;
    while let Some(idx) = q.pop_front() {
        cnt += 1;
        for &succ in &a[idx] {
            deg[succ] -= 1;
            if deg[succ] == 0 {
                q.push_back(succ);
            }
        }
    }
    if cnt == n {
        // Where the sort refused to linearize, `sorted` is the unsorted input
        // and may settle in several passes; `check_multi_pass` decides.
        return Ok((sorted, passes_hint));
    }
    // `deg > 0` includes the cycle's downstream cone; isolate just the
    // cycle (SCC size >= 2) so the diagnostic focuses on the real loop.
    let cycle_indices: Vec<usize> = {
        use daggy::petgraph::Graph;
        use daggy::petgraph::algo::tarjan_scc;
        let mut g: Graph<usize, ()> = Graph::new();
        let nodes: Vec<_> = (0..n).map(|i| g.add_node(i)).collect();
        for (u, succs) in a.iter().enumerate() {
            for &v in succs {
                g.add_edge(nodes[u], nodes[v], ());
            }
        }
        let mut cycle: Vec<usize> = tarjan_scc(&g)
            .into_iter()
            .filter(|c| c.len() >= 2)
            .flat_map(|c| c.into_iter().map(|ni| piece_stmt[g[ni]]))
            .collect();
        cycle.sort();
        // Several pieces of one statement can sit on the cycle; the
        // diagnostic names source lines, so report each line once.
        cycle.dedup();
        cycle
    };
    Err((sorted, cycle_indices))
}

/// Does `new_of` keep every overlapping (reader, writer) pair pointing the
/// same way?  Stronger than `compute_required_passes`' metric -- it skips that
/// metric's `covered` shortcut -- so passing it carries an exact hint.
pub(crate) fn preserves_edge_directions(sorted: &[sir::Statement], new_of: &[usize]) -> bool {
    let accesses = AccessOffsets::collect(sorted);
    let mut interior = vec![];
    let mut writer_ranges: HashMap<VarOffset, Vec<(usize, BitRange)>> = HashMap::default();
    for (pos, stmt) in sorted.iter().enumerate() {
        let mut outs = vec![];
        gather_bit_aware_outputs(stmt, &mut outs);
        accesses.interior_writes(stmt, &mut interior);
        outs.extend(interior.drain(..).map(|off| (off, None)));
        for (key, br) in outs {
            writer_ranges.entry(key).or_default().push((pos, br));
        }
    }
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
        accesses.interior_reads(stmt, &mut interior);
        reads.extend(interior.drain(..).map(|off| (off, None)));
        for (key, rr) in &reads {
            if output_set.contains(key) {
                continue;
            }
            let Some(wranges) = writer_ranges.get(key) else {
                continue;
            };
            for (writer_pos, wr) in wranges {
                if *writer_pos == pos || !ranges_overlap(*wr, *rr) {
                    continue;
                }
                if (*writer_pos < pos) != (new_of[*writer_pos] < new_of[pos]) {
                    if Diag::Pass.on() {
                        log::info!(
                            "pass_diag: reorder moved a dataflow edge: writer #{writer_pos} -> #{} , reader #{pos} -> #{} on {key:?}",
                            new_of[*writer_pos],
                            new_of[pos]
                        );
                    }
                    return false;
                }
            }
        }
    }
    true
}

/// Give the readers that sit BETWEEN two writes of one comb variable their own
/// storage.
///
/// A reader between two versions observes the earlier one, but sharing one
/// offset forces a WAR edge to the later write, which can close a cycle the
/// circuit does not have.  Copying the earlier version into a temp right after
/// its write removes the edge without moving any computation; where the
/// versions this block produced form one static range, only that range is
/// copied and only readers within it are redirected.  Runs on the DEEP-SPLIT
/// table because only there is each write a separate statement.
fn rename_versions(
    stmts: &mut Vec<sir::Statement>,
    blocks: &mut Vec<usize>,
    groups: &mut Vec<usize>,
    alloc: &mut dyn FnMut(usize, isize) -> isize,
) -> usize {
    // Offsets a runtime bit select touches.
    let mut dynamic: HashSet<VarOffset> = HashSet::default();
    for s in stmts.iter() {
        collect_dynamic_bases(s, &mut dynamic);
    }
    let accesses = AccessOffsets::collect(stmts.iter());

    let n = stmts.len();
    let mut writes: HashMap<VarOffset, Vec<usize>> = HashMap::default();
    let mut reads: HashMap<VarOffset, Vec<usize>> = HashMap::default();
    let mut widths: HashMap<VarOffset, usize> = HashMap::default();
    for (i, s) in stmts.iter().enumerate() {
        let mut ins = vec![];
        let mut outs = vec![];
        s.gather_variable_offsets(&mut ins, &mut outs);
        accesses.interior_writes(s, &mut outs);
        for o in outs.iter().filter(|o| !o.is_ff()) {
            let w = writes.entry(*o).or_default();
            if w.last() != Some(&i) {
                w.push(i);
            }
            if let Some(width) = assign_width_of(s, *o) {
                widths.entry(*o).or_insert(width);
            }
        }
        for o in ins.iter().filter(|o| !o.is_ff()) {
            let r = reads.entry(*o).or_default();
            if r.last() != Some(&i) {
                r.push(i);
            }
        }
    }

    struct Plan {
        after: usize,
        readers: Vec<usize>,
        from: VarOffset,
        to: VarOffset,
        width: usize,
        select: BitRange,
    }
    let mut plans: Vec<Plan> = Vec::new();
    let mut declined = 0usize;
    for (off, ws) in &writes {
        if ws.len() < 2 || dynamic.contains(off) {
            continue;
        }
        let Some(&width) = widths.get(off) else {
            continue;
        };
        let (first, last) = (ws[0], *ws.last().unwrap());
        // A reader through a runtime index names the whole array, which the
        // copy of one element cannot stand in for: it keeps its edges.
        let by_runtime_index = |r: usize| {
            let mut ranges = vec![];
            stmts[r].gather_dynamic_read_ranges(&mut ranges);
            dynamic_ranges_contain(&ranges, *off)
        };
        let mids: Vec<usize> = reads
            .get(off)
            .into_iter()
            .flatten()
            .copied()
            .filter(|&r| r > first && r < last && !ws.contains(&r) && !by_runtime_index(r))
            .collect();
        let (Some(&lo), Some(&hi)) = (mids.first(), mids.last()) else {
            continue;
        };
        // One gap only: readers on both sides of a write would need a temp per
        // gap, and the block they came from must be the producer's.
        if ws.iter().any(|&w| w > lo && w < hi) {
            continue;
        }
        let Some(&after) = ws.iter().rfind(|&&w| w < lo) else {
            continue;
        };
        if mids.iter().any(|&r| blocks[r] != blocks[after]) {
            continue;
        }
        // The copy holds the versions this block produced up to `after`.  A
        // whole-variable copy would also read bits only other statements
        // write, binding it to them for nothing, so where those versions
        // cover one range, copy just that range for the readers inside it.
        // Any other reader keeps the variable and its edges.
        let mut produced_spans: Vec<BitRange> = Vec::new();
        for &w in ws
            .iter()
            .filter(|&&w| w <= after && blocks[w] == blocks[after])
        {
            let mut outs = vec![];
            gather_bit_aware_outputs(&stmts[w], &mut outs);
            produced_spans.extend(outs.iter().filter(|(o, _)| o == off).map(|(_, r)| *r));
        }
        let produced = if produced_spans.iter().any(|r| r.is_none()) {
            None
        } else {
            let mut spans: Vec<(usize, usize)> = produced_spans
                .iter()
                .flatten()
                .map(|&(h, l)| (l, h))
                .collect();
            spans.sort_unstable();
            spans
                .into_iter()
                .try_fold(None::<(usize, usize)>, |acc, (l, h)| match acc {
                    None => Some(Some((l, h))),
                    Some((al, ah)) if l <= ah + 1 => Some(Some((al, ah.max(h)))),
                    Some(_) => None,
                })
                .flatten()
                .map(|(l, h)| (h, l))
                .filter(|&(hi, _)| hi < width)
        };
        let (select, readers) = match produced {
            Some((hi, lo)) => {
                let inside: Vec<usize> = mids
                    .iter()
                    .copied()
                    .filter(|&r| {
                        let mut reads = vec![];
                        stmts[r].gather_reads_with_ranges(&mut reads);
                        reads
                            .iter()
                            .filter(|(o, _)| o == off)
                            .all(|(_, rr)| rr.is_some_and(|(rh, rl)| lo <= rl && rh <= hi))
                    })
                    .collect();
                if inside.is_empty() {
                    continue;
                }
                (produced, inside)
            }
            None => (None, mids.clone()),
        };
        // The WAR edge this copy breaks is false when every write and
        // mid-reader is a piece of one conditional with differing tags.
        let group = groups[ws[0]];
        if group != 0
            && ws.iter().all(|&w| groups[w] == group)
            && mids.iter().all(|&r| groups[r] == group)
            && mids.iter().all(|&r| {
                let tr = branch_tag(&stmts[r]);
                tr != 0
                    && ws.iter().filter(|&&w| w > r).all(|&w| {
                        let tw = branch_tag(&stmts[w]);
                        tw != 0 && tw != tr
                    })
            })
        {
            declined += 1;
            continue;
        }
        let to = VarOffset::Comb(alloc(width, off.raw()));
        plans.push(Plan {
            after,
            readers,
            from: *off,
            to,
            width,
            select,
        });
    }
    if plans.is_empty() {
        return 0;
    }
    // Deterministic: allocation order already follows `writes`' iteration, so
    // sort by the position the copy lands at and then by the temp.
    plans.sort_by_key(|p| (p.after, p.to.raw()));

    let mut insert_at: HashMap<usize, Vec<sir::Statement>> = HashMap::default();
    for p in &plans {
        for &r in &p.readers {
            let (from, to) = (p.from, p.to);
            stmts[r].remap_offsets_with(&|o| if o == from { to } else { o });
        }
        let whole = sir::Expression::Variable {
            var_offset: p.from,
            select: None,
            dynamic_select: None,
            width: p.width,
            var_full_width: p.width,
            expr_context: sir::ExpressionContext {
                width: p.width,
                signed: false,
            },
        };
        let expr = match p.select {
            Some((hi, lo)) => whole
                .bit_parallel_window(hi, lo)
                .expect("a plain variable read has every window"),
            None => whole,
        };
        insert_at
            .entry(p.after)
            .or_default()
            .push(sir::Statement::Assign(sir::AssignStatement {
                dst: p.to,
                dst_width: p.width,
                select: p.select,
                dynamic_select: None,
                rhs_select: None,
                expr,
                dst_ff_current_offset: 0,
                comb_direct: false,
                token: stmts[p.after].token().unwrap_or_default(),
            }));
    }

    let old_stmts = std::mem::take(stmts);
    let old_blocks = std::mem::take(blocks);
    let old_groups = std::mem::take(groups);
    for (i, s) in old_stmts.into_iter().enumerate() {
        stmts.push(s);
        blocks.push(old_blocks[i]);
        groups.push(old_groups[i]);
        if let Some(copies) = insert_at.remove(&i) {
            for c in copies {
                stmts.push(c);
                blocks.push(old_blocks[i]);
                // A copy runs unconditionally, so it is nobody's branch.
                groups.push(0);
            }
        }
    }
    debug_assert_eq!(stmts.len(), blocks.len());
    debug_assert_eq!(stmts.len(), groups.len());
    if declined > 0 && Diag::Pass.on() {
        log::info!(
            "pass_diag: {declined} version copy/copies declined: their writes are alternatives \
             of one conditional, and the WAR edge they would break is false anyway"
        );
    }
    let _ = n;
    plans.len()
}

/// Width of the variable an `Assign` inside `stmt` writes to `off`.
pub(crate) fn assign_width_of(stmt: &sir::Statement, off: VarOffset) -> Option<usize> {
    match stmt {
        sir::Statement::Assign(a) if a.dst == off => Some(a.dst_width),
        sir::Statement::If(x) => x
            .true_side
            .iter()
            .chain(&x.false_side)
            .find_map(|s| assign_width_of(s, off)),
        sir::Statement::Case(x) => x
            .arms
            .iter()
            .flat_map(|a| a.body.iter())
            .chain(x.default.iter())
            .find_map(|s| assign_width_of(s, off)),
        sir::Statement::For(x) => x.body.iter().find_map(|s| assign_width_of(s, off)),
        sir::Statement::SequentialBlock(body) | sir::Statement::Gated(_, body) => {
            body.iter().find_map(|s| assign_width_of(s, off))
        }
        _ => None,
    }
}

/// Offsets whose bits a runtime select reads or writes.
fn collect_dynamic_bases(stmt: &sir::Statement, out: &mut HashSet<VarOffset>) {
    fn expr(e: &sir::Expression, out: &mut HashSet<VarOffset>) {
        match e {
            sir::Expression::Variable {
                var_offset,
                dynamic_select: Some(d),
                ..
            } => {
                out.insert(*var_offset);
                expr(&d.index_expr, out);
            }
            sir::Expression::Variable { .. } | sir::Expression::HierVariable(_) => {}
            sir::Expression::Unary { x, .. } | sir::Expression::Resize { x, .. } => expr(x, out),
            sir::Expression::StringBytes {
                x, dynamic_select, ..
            } => {
                expr(x, out);
                if let Some(d) = dynamic_select {
                    expr(&d.index_expr, out);
                }
            }
            sir::Expression::String { op, .. } => {
                for x in op.children() {
                    expr(x, out);
                }
            }
            sir::Expression::Binary { x, y, .. } => {
                expr(x, out);
                expr(y, out);
            }
            sir::Expression::Ternary {
                cond,
                true_expr,
                false_expr,
                ..
            } => {
                expr(cond, out);
                expr(true_expr, out);
                expr(false_expr, out);
            }
            sir::Expression::Concatenation { elements, .. } => {
                for (e, _, _) in elements {
                    expr(e, out);
                }
            }
            _ => {}
        }
    }
    match stmt {
        sir::Statement::Assign(a) => {
            if a.dynamic_select.is_some() {
                out.insert(a.dst);
            }
            expr(&a.expr, out);
        }
        sir::Statement::If(x) => {
            if let Some(c) = &x.cond {
                expr(c, out);
            }
            for s in x.true_side.iter().chain(&x.false_side) {
                collect_dynamic_bases(s, out);
            }
        }
        sir::Statement::Case(x) => {
            for a in &x.arms {
                expr(&a.cond, out);
                for s in &a.body {
                    collect_dynamic_bases(s, out);
                }
            }
            for s in &x.default {
                collect_dynamic_bases(s, out);
            }
        }
        sir::Statement::For(x) => {
            for s in &x.body {
                collect_dynamic_bases(s, out);
            }
        }
        sir::Statement::SequentialBlock(body) | sir::Statement::Gated(_, body) => {
            for s in body {
                collect_dynamic_bases(s, out);
            }
        }
        _ => {}
    }
}

#[cfg(test)]
mod reorder_in_place_tests {
    use super::{expand_in_place, permute_in_place};

    #[test]
    fn permute_matches_gather() {
        // Fixed points, a 2-cycle and a 3-cycle.
        let order = [3, 1, 6, 5, 4, 0, 2, 7];
        let mut v: Vec<String> = (0..order.len()).map(|i| i.to_string()).collect();
        let want: Vec<String> = order.iter().map(|&i| v[i].clone()).collect();
        permute_in_place(&mut v, &order);
        assert_eq!(v, want);
    }

    #[test]
    #[should_panic(expected = "repeated in permutation")]
    fn permute_rejects_a_repeated_index() {
        let mut v = [0, 1, 2];
        permute_in_place(&mut v, &[1, 1, 2]);
    }

    #[test]
    fn expand_keeps_order_past_capacity() {
        let mut v: Vec<usize> = Vec::with_capacity(4);
        v.extend([1, 0, 3, 2]);
        expand_in_place(&mut v, |x, out| out.extend(std::iter::repeat_n(x, x)));
        assert_eq!(v, [1, 3, 3, 3, 2, 2]);
    }
}
