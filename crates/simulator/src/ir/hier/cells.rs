//! Dirty-tracked cells of a hierarchy template.
//!
//! A template's statements are grouped into the dataflow plan's cells (each
//! comb byte has one writing cell), split along the template's classes.  Every
//! cell is compiled once and run per instance at the instance's delta, only
//! when something it reads changed since its last run.  Inside the template
//! the writer signals the change: a cell compares the bytes other cells read
//! around its run and marks those readers.  FF state and comb bytes events
//! write are marked from outside through the reader tables, like a dataflow
//! settle's; input ports the parent writes are compared against a copy when
//! the reading class starts, since the parent's code does not mark.
//!
//! Each instance is a partition of the dataflow dirty buffer: its cells' dirty
//! bits, then the input copies.

use crate::ir::analysis::deps::{StmtDeps, collect_stmt_deps};
use crate::ir::opt::dataflow::DataflowPlan;
use crate::ir::sir;
use crate::ir::variable::value_size;
use crate::{HashMap, HashSet};
use std::sync::Arc;

/// Comb bytes the cells read and nothing marks: the parent's writes.
pub(crate) struct ExtInput {
    pub(crate) start: isize,
    pub(crate) len: u32,
    /// Byte offset of this input's copy past the partition's dirty bits.
    pub(crate) copy: u32,
    pub(crate) readers: Vec<u32>,
}

/// What the cells of a template are built from.
#[derive(serde::Serialize, serde::Deserialize)]
pub(crate) struct HierSource {
    /// The template's statements in run order.
    pub(crate) stmts: Arc<Vec<sir::Statement>>,
    /// The dataflow plan's cells over them.
    pub(crate) cells: Vec<Vec<u32>>,
    /// See `DataflowPlan::whole`.
    pub(crate) whole: bool,
    #[cfg(not(target_family = "wasm"))]
    pub(crate) regroup: Option<Arc<crate::ir::opt::regroup::Regroup>>,
    pub(crate) class_of: Vec<u32>,
    pub(crate) class_order: Vec<u32>,
    /// The comb bytes the template's events write.
    pub(crate) event_written: HashSet<isize>,
    /// What the plan came from.
    pub(crate) inputs: Arc<crate::ir::opt::owners::OwnerInputs>,
}

impl HierSource {
    /// What tells apart the cells left to the next plan of the template.
    pub(crate) fn saved_as(&self) -> Option<[u8; 16]> {
        #[cfg(not(target_family = "wasm"))]
        return self.regroup.as_ref()?.saved_as();
        #[cfg(target_family = "wasm")]
        None
    }

    /// Takes the cells a run has left since. The classes stay: they follow
    /// from the statements alone.
    pub(crate) fn plan_again(&mut self) -> Option<()> {
        let plan = crate::ir::opt::dataflow::plan(&self.stmts, &self.inputs)?;
        self.cells = plan.cells;
        #[cfg(not(target_family = "wasm"))]
        {
            self.regroup = plan.regroup;
        }
        Some(())
    }
}

/// The statements of a class, and what they read and write.
type ClassView = (Arc<Vec<sir::Statement>>, Arc<crate::ir::hier::HierSummary>);

pub(crate) struct HierCells {
    pub(crate) source: HierSource,
    /// The cells as a dataflow plan in template coordinates.  The cells of a
    /// class start at a dirty word of their own, after cells of no statements.
    pub(crate) plan: DataflowPlan,
    pub(crate) use_4state: bool,
    /// Per class, made when first asked for.
    pub(crate) views: Vec<std::sync::OnceLock<ClassView>>,
    /// Per class: the dirty words of its cells.
    pub(crate) class_words: Vec<std::ops::Range<usize>>,
    /// Per class: the compared inputs its cells read.
    pub(crate) class_ext: Vec<Vec<u32>>,
    pub(crate) ext: Vec<ExtInput>,
    /// Per class: the cell of each statement, in the class block's order.
    pub(crate) class_stmt_cell: Vec<Vec<u32>>,
    /// Where the input copies start.
    pub(crate) copy_word: usize,
    /// The cells that run whenever their class does, laid out like a
    /// partition's dirty bits.
    pub(crate) always_bits: Vec<u64>,
    /// Partition length in dirty words: those of the plan, then the input copies.
    pub(crate) words: usize,
    pub(crate) fingerprint: u64,
    /// The cell of `source` each cell is part of; `None` for one of no
    /// statements.
    pub(crate) plan_cell: Vec<Option<u32>>,
    /// Where a run leaves better cells for the next build.
    #[cfg(not(target_family = "wasm"))]
    pub(crate) regroup: Option<Arc<crate::ir::opt::regroup::Regroup>>,
    /// A statement prints, asserts or finishes: its runs keep their order.
    pub(crate) effects: bool,
}

/// Stands for the planned cell of a cell of no statements.
const NO_CELL: u32 = u32::MAX;

/// Bytes two ranges may sit apart and still be compared as one: a few extra
/// bytes cost less than another comparison, and only ever add a mark.
const GAP: isize = 32;

/// Merge `(start, end)` intervals in place, bridging gaps up to `gap`.
fn merge(v: &mut Vec<(isize, isize)>, gap: isize) {
    v.sort_unstable();
    let mut out: Vec<(isize, isize)> = Vec::with_capacity(v.len());
    for &(s, e) in v.iter() {
        match out.last_mut() {
            Some(last) if s <= last.1 + gap => last.1 = last.1.max(e),
            _ => out.push((s, e)),
        }
    }
    *v = out;
}

/// A cell's boundary as compared ranges, each with the cells reading it:
/// ranges overlapping, or near enough and read by the same cells, compare as
/// one.
fn boundary_ranges(mut raw: Vec<(isize, isize, u32)>) -> (Vec<(isize, isize)>, Vec<Vec<u32>>) {
    raw.sort_unstable();
    let mut spans: Vec<(isize, isize, Vec<u32>)> = Vec::new();
    for (s, e, c) in raw {
        match spans.last_mut() {
            Some(last) if last.0 == s && last.1 == e => last.2.push(c),
            _ => spans.push((s, e, vec![c])),
        }
    }
    let mut out: Vec<(isize, isize, Vec<u32>)> = Vec::with_capacity(spans.len());
    for (s, e, mut c) in spans {
        c.sort_unstable();
        c.dedup();
        match out.last_mut() {
            Some(last) if s < last.1 || (s <= last.1 + GAP && last.2 == c) => {
                last.1 = last.1.max(e);
                if last.2 != c {
                    last.2.extend(c);
                    last.2.sort_unstable();
                    last.2.dedup();
                }
            }
            _ => out.push((s, e, c)),
        }
    }
    let ranges = out.iter().map(|r| (r.0, r.1)).collect();
    (ranges, out.into_iter().map(|r| r.2).collect())
}

/// `(ff, start, end)` of one read or written variable.
type Span = (bool, isize, isize);

fn deps_of(s: &sir::Statement, use_4state: bool) -> (Vec<Span>, Vec<Span>) {
    let mut d = StmtDeps::default();
    collect_stmt_deps(s, &mut d);
    let span = |dep: &crate::ir::analysis::deps::Dep| {
        let nb = dep.bytes.map(|b| b as usize).unwrap_or(8);
        let len = value_size(nb, use_4state) as isize;
        (dep.off.is_ff(), dep.off.raw(), dep.off.raw() + len)
    };
    (
        d.ins.iter().map(span).collect(),
        d.outs.iter().map(span).collect(),
    )
}

/// `(ff, start, end, cell)` folded into disjoint comb and FF reader tables.
fn reader_tables(
    mut raw: Vec<(bool, isize, isize, u32)>,
) -> Option<(Arc<crate::marks::Readers>, Arc<crate::marks::Readers>)> {
    raw.sort_unstable();
    raw.dedup();
    let mut tables: [crate::marks::Readers; 2] = Default::default();
    for (ff, s0, e0, cell) in raw {
        let (Ok(a), Ok(b)) = (u32::try_from(s0), u32::try_from(e0)) else {
            return decline(format_args!("a read at a negative offset"));
        };
        let table = &mut tables[ff as usize];
        match table.last_mut() {
            Some(last) if last.0 == a && last.1 == b => last.2.push(cell),
            _ => table.push((a, b, vec![cell])),
        }
    }
    let [comb, ff] = tables.map(|t| Arc::new(crate::ir::opt::dataflow::merge_overlaps(t)));
    Some((comb, ff))
}

fn decline<T>(why: std::fmt::Arguments) -> Option<T> {
    if crate::ir::hier::diag() {
        eprintln!("[hier] cells declined: {why}");
    }
    None
}

/// Plan the cells of a template for one class partition, or `None` when the
/// plan's single-writer property does not hold for these statements.
pub(crate) fn build(use_4state: bool, source: HierSource) -> Option<HierCells> {
    let HierSource {
        stmts,
        cells: plan_cells,
        class_of,
        class_order,
        event_written,
        whole,
        ..
    } = &source;
    let classes = class_order.len();
    let mut rank = vec![0u32; classes];
    for (r, &c) in class_order.iter().enumerate() {
        rank[c as usize] = r as u32;
    }
    // Split each plan cell by class; order cells by class rank, then by plan
    // order, which is topological.
    let mut parts: Vec<(u32, u32, Vec<u32>)> = Vec::new();
    for (ci, cell) in plan_cells.iter().enumerate() {
        let mut by_class: HashMap<u32, Vec<u32>> = HashMap::default();
        for &s in cell {
            by_class.entry(class_of[s as usize]).or_default().push(s);
        }
        for (c, mut v) in by_class {
            v.sort_unstable();
            parts.push((rank[c as usize], ci as u32, v));
        }
    }
    parts.sort_by_key(|p| (p.0, p.1));
    let mut class_words: Vec<std::ops::Range<usize>> = vec![0..0; classes];
    let mut placed: Vec<(u32, u32, Vec<u32>)> = Vec::with_capacity(parts.len());
    for part in parts {
        let class = class_order[part.0 as usize] as usize;
        if class_words[class].is_empty() {
            let word = placed.len().div_ceil(64);
            placed.resize(word * 64, (part.0, NO_CELL, Vec::new()));
            class_words[class].start = word;
        }
        placed.push(part);
        class_words[class].end = placed.len().div_ceil(64);
    }
    let parts = placed;

    let n = parts.len();
    let mut reads: Vec<Vec<(bool, isize, isize)>> = Vec::with_capacity(n);
    let mut writes: Vec<Vec<(isize, isize)>> = Vec::with_capacity(n);
    let mut always = vec![false; n];
    for (i, part) in parts.iter().enumerate() {
        always[i] = *whole && part.1 != NO_CELL;
    }
    // `(cell, start, end)` of every FF write, in template coordinates.
    let mut ff_writes: Vec<(u32, isize, isize)> = Vec::new();
    for (i, (_, _, ss)) in parts.iter().enumerate() {
        let mut r = Vec::new();
        let mut w = Vec::new();
        for &s in ss {
            let stmt = &stmts[s as usize];
            if crate::ir::opt::owners::has_side_effects(stmt) {
                always[i] = true;
            }
            let (ins, outs) = deps_of(stmt, use_4state);
            r.extend(ins);
            for (ff, s0, e0) in outs {
                if ff {
                    always[i] = true;
                    ff_writes.push((i as u32, s0, e0));
                } else {
                    w.push((s0, e0));
                }
            }
        }
        merge(&mut w, 0);
        reads.push(r);
        writes.push(w);
    }

    // Disjoint pieces of the written comb bytes, each with its writing
    // cells in run order.
    let mut events: Vec<(isize, bool, u32)> = Vec::new();
    for (i, w) in writes.iter().enumerate() {
        for &(s0, e0) in w {
            events.push((s0, true, i as u32));
            events.push((e0, false, i as u32));
        }
    }
    events.sort_unstable_by_key(|&(p, open, c)| (p, open, c));
    let mut pieces: Vec<(isize, isize, Vec<u32>)> = Vec::new();
    let mut active: Vec<u32> = Vec::new();
    let mut k = 0;
    while k < events.len() {
        let at = events[k].0;
        while k < events.len() && events[k].0 == at {
            let (_, open, c) = events[k];
            if open {
                active.push(c);
            } else if let Some(j) = active.iter().position(|&x| x == c) {
                active.swap_remove(j);
            }
            k += 1;
        }
        if let Some(&(next, _, _)) = events.get(k)
            && !active.is_empty()
        {
            let mut owners = active.clone();
            owners.sort_unstable();
            owners.dedup();
            pieces.push((at, next, owners));
        }
    }
    // A later writer of a byte an earlier one rewrites must run after it.
    let mut cowriters: Vec<Vec<u32>> = vec![Vec::new(); n];
    for (_, _, owners) in &pieces {
        for w in owners.windows(2) {
            cowriters[w[0] as usize].push(w[1]);
        }
    }
    // Writers of one byte in different cells may sit on either side of a
    // reader of an intermediate value; skipping one of them would hand that
    // reader the wrong value, so they all run.
    for i in 0..n {
        if !cowriters[i].is_empty() {
            always[i] = true;
            for &c in &cowriters[i] {
                always[c as usize] = true;
            }
        }
    }
    let mut evt: Vec<isize> = event_written.iter().copied().collect();
    evt.sort_unstable();

    let mut boundary_readers: Vec<Vec<(isize, isize, u32)>> = vec![Vec::new(); n];
    // `(ff, start, end, cell)` an outside write marks.
    let mut marked_raw: Vec<(bool, isize, isize, u32)> = Vec::new();
    // `(start, end, cell)` the parent writes, compared instead.
    let mut ext_raw: Vec<(isize, isize, u32)> = Vec::new();
    // A comb byte an event also writes: its writing cells rerun to restore
    // their value once the event changed it.
    for (s0, e0, owners) in &pieces {
        let k = evt.partition_point(|o| o < s0);
        if evt.get(k).is_some_and(|o| o < e0) {
            for &w in owners {
                marked_raw.push((false, *s0, *e0, w));
            }
        }
    }
    for (i, r) in reads.iter().enumerate() {
        for &(ff, s0, e0) in r {
            if ff {
                marked_raw.push((true, s0, e0, i as u32));
                for &(w, ws, we) in &ff_writes {
                    if w as usize != i && ws < e0 && s0 < we {
                        cowriters[w as usize].push(i as u32);
                    }
                }
                continue;
            }
            let mut at = s0;
            let mut k = pieces.partition_point(|o| o.1 <= s0);
            while at < e0 {
                match pieces.get(k) {
                    Some((ws, we, owners)) if *ws < e0 => {
                        if *ws > at {
                            ext_raw.push((at, *ws, i as u32));
                        }
                        let (os, oe) = ((*ws).max(s0), (*we).min(e0));
                        for &p in owners {
                            if p as usize != i {
                                boundary_readers[p as usize].push((os, oe, i as u32));
                            }
                        }
                        at = (*we).max(at);
                        k += 1;
                    }
                    _ => {
                        ext_raw.push((at, e0, i as u32));
                        at = e0;
                    }
                }
            }
        }
    }

    marked_raw.extend(ext_raw.iter().map(|&(s0, e0, c)| (false, s0, e0, c)));
    let (comb_marked, ff_marked) = reader_tables(marked_raw)?;
    ext_raw.sort_unstable();
    let mut ext: Vec<ExtInput> = Vec::new();
    for (s0, e0, reader) in ext_raw {
        match ext.last_mut() {
            Some(x) if s0 <= x.start + x.len as isize + GAP => {
                let end = (x.start + x.len as isize).max(e0);
                x.len = (end - x.start) as u32;
                x.readers.push(reader);
            }
            _ => ext.push(ExtInput {
                start: s0,
                len: (e0 - s0) as u32,
                copy: 0,
                readers: vec![reader],
            }),
        }
    }
    let mut at = 0u32;
    for x in &mut ext {
        x.copy = at;
        at += x.len;
        x.readers.sort_unstable();
        x.readers.dedup();
    }
    let mut class_ext: Vec<Vec<u32>> = vec![Vec::new(); classes];
    for (e, x) in ext.iter().enumerate() {
        let mut seen: HashSet<u32> = HashSet::default();
        for &r in &x.readers {
            let c = class_order[parts[r as usize].0 as usize];
            if seen.insert(c) {
                class_ext[c as usize].push(e as u32);
            }
        }
    }

    let mut plan = DataflowPlan {
        comb_marked,
        ff_marked,
        mark_always: vec![false; n],
        cells: parts.iter().map(|p| p.2.clone()).collect(),
        ..Default::default()
    };
    for (readers, cowriters) in boundary_readers.into_iter().zip(cowriters) {
        let (ranges, readers) = boundary_ranges(readers);
        let bytes = |&(s, e): &(isize, isize)| Some((s.try_into().ok()?, e.try_into().ok()?));
        let ranges: Option<Vec<(u32, u32)>> = ranges.iter().map(bytes).collect();
        let Some(ranges) = ranges else {
            return decline(format_args!("a boundary at a negative offset"));
        };
        plan.boundary.push(ranges);
        plan.consumers.push(word_masks(readers.iter().flatten()));
        let per_range = readers.iter().map(word_masks).collect();
        plan.range_consumers.push(per_range);
        plan.on_run.push(word_masks(&cowriters));
    }
    let mut cell_of = vec![0u32; stmts.len()];
    for (k, (_, _, ss)) in parts.iter().enumerate() {
        for &s in ss {
            cell_of[s as usize] = k as u32;
        }
    }
    let mut class_stmt_cell: Vec<Vec<u32>> = vec![Vec::new(); classes];
    for (s, &c) in class_of.iter().enumerate() {
        class_stmt_cell[c as usize].push(cell_of[s]);
    }
    let mut always_bits = vec![0u64; plan.words()];
    for k in (0..n).filter(|&k| always[k]) {
        always_bits[k / 64] |= 1 << (k % 64);
    }
    let copy_word = plan.buffer_words();
    use std::hash::{Hash, Hasher};
    // The statements too: two templates of one shape are told apart by it,
    // their instances' class runs keyed on it.
    let mut h = std::collections::hash_map::DefaultHasher::new();
    stmts.hash(&mut h);
    plan_cells.hash(&mut h);
    class_of.hash(&mut h);
    class_order.hash(&mut h);
    Some(HierCells {
        views: (0..classes).map(|_| Default::default()).collect(),
        class_words,
        class_ext,
        ext,
        class_stmt_cell,
        copy_word,
        always_bits,
        words: copy_word + (at as usize).div_ceil(8),
        fingerprint: h.finish(),
        plan_cell: parts
            .iter()
            .map(|p| (p.1 != NO_CELL).then_some(p.1))
            .collect(),
        #[cfg(not(target_family = "wasm"))]
        regroup: source
            .regroup
            .as_ref()
            .map(|r| Arc::new(r.in_parts(class_of))),
        effects: *whole || stmts.iter().any(crate::ir::opt::owners::has_side_effects),
        use_4state,
        source,
        plan,
    })
}

/// Bits of `cells` as `(word, mask)` pairs.
fn word_masks<'a>(cells: impl IntoIterator<Item = &'a u32>) -> Vec<(u32, u64)> {
    let mut cells: Vec<u32> = cells.into_iter().copied().collect();
    cells.sort_unstable();
    crate::marks::merge_word_masks(cells.iter().map(|&c| (c / 64, 1u64 << (c % 64))))
}

impl HierCells {
    /// Bytes stored per value byte.
    pub(crate) fn planes(&self) -> usize {
        value_size(1, self.use_4state)
    }

    /// The class's statements at the template's own offsets, shared by every
    /// instance.
    pub(crate) fn class_view(&self, class: u32) -> &ClassView {
        self.views[class as usize].get_or_init(|| {
            let of = self.source.stmts.iter().zip(&self.source.class_of);
            let stmts: Vec<_> = of
                .filter(|(_, c)| **c == class)
                .map(|(s, _)| s.clone())
                .collect();
            let summary = crate::ir::hier::HierSummary::new(&stmts, self.planes());
            (Arc::new(stmts), Arc::new(summary))
        })
    }

    pub(crate) fn cell_count(&self) -> u32 {
        self.plan.cells.len() as u32
    }

    /// The cell holding statement `index` of `class`'s block.
    pub(crate) fn cell_of(&self, class: u32, index: usize) -> u32 {
        self.class_stmt_cell[class as usize][index]
    }

    pub(crate) fn summary(&self) -> String {
        let ext_bytes: usize = self.ext.iter().map(|x| x.len as usize).sum();
        let always: u32 = self.always_bits.iter().map(|w| w.count_ones()).sum();
        let cells = self.plan_cell.iter().flatten().count();
        format!(
            "{} cells ({} always) in {} classes, {} compared inputs over {} bytes, {} comb and {} FF marked ranges",
            cells,
            always,
            self.class_words.len(),
            self.ext.len(),
            ext_bytes,
            self.plan.comb_marked.len(),
            self.plan.ff_marked.len(),
        )
    }
}

/// The cells of a template instance and its FF and comb deltas.
pub(crate) type Instance = (Arc<HierCells>, isize, isize);

/// The partition of each `(cells, instance comb delta)`.
pub(crate) type PartitionIndex = HashMap<(usize, isize), u32>;

/// The templates of `instances`, in the order of `Partition::template`.
pub(crate) fn templates(instances: &[Instance]) -> Vec<Arc<HierCells>> {
    let mut out: Vec<Arc<HierCells>> = Vec::new();
    for (cells, ..) in instances {
        if !out.iter().any(|c| Arc::ptr_eq(c, cells)) {
            out.push(Arc::clone(cells));
        }
    }
    out
}

/// Number every instance's class blocks with its partition, in first-run
/// order: each partition's `(cells, ff delta, comb delta)`, and the index.
pub(crate) fn assign_partitions(stmts: &mut [sir::Statement]) -> (Vec<Instance>, PartitionIndex) {
    let mut index: PartitionIndex = HashMap::default();
    let mut out = Vec::new();
    for s in stmts {
        let sir::Statement::TemplateCall(cb) = s else {
            continue;
        };
        let (ff_delta, comb_delta) = (cb.ff_delta_bytes, cb.comb_delta_bytes);
        let h = &mut cb.hier;
        let key = (Arc::as_ptr(&h.cells) as usize, comb_delta);
        h.partition = *index.entry(key).or_insert_with(|| {
            out.push((Arc::clone(&h.cells), ff_delta, comb_delta));
            out.len() as u32 - 1
        });
    }
    (out, index)
}

/// Cells holding one class call each, batched by their first cell: a later
/// call joins when no cell from the first one on marks it
/// and no other class of its instance runs in between, so it can run before
/// the first one's cell compares its outputs.
#[cfg(not(target_family = "wasm"))]
pub(crate) fn call_batches(
    cells: &[Vec<&sir::Statement>],
    plan: &crate::ir::opt::dataflow::DataflowPlan,
) -> HashMap<usize, Vec<BatchCall>> {
    let call = |k: usize| match cells[k][..] {
        [sir::Statement::TemplateCall(cb)] => Some(&cb.hier)
            .filter(|h| !h.cells.effects)
            .map(|h| (k, cb.comb_delta_bytes, h.cells.fingerprint, h.run)),
        _ => None,
    };
    let calls: Vec<BatchCall> = (0..cells.len()).filter_map(call).collect();
    let is_call: HashSet<usize> = calls.iter().map(|c| c.0).collect();
    let mut markers: HashMap<usize, Vec<usize>> = HashMap::default();
    for (c, list) in plan.consumers.iter().enumerate() {
        for &(w, m) in list {
            let mut bits = m;
            while bits != 0 {
                let to = w as usize * 64 + bits.trailing_zeros() as usize;
                bits &= bits - 1;
                if is_call.contains(&to) {
                    markers.entry(to).or_default().push(c);
                }
            }
        }
    }
    let mut out: HashMap<usize, Vec<BatchCall>> = HashMap::default();
    let mut members: Vec<BatchCall> = Vec::new();
    for (i, &member) in calls.iter().enumerate() {
        let (k, delta, template, _) = member;
        let leader = members.first().map_or(k, |m| m.0);
        // The instance's other classes pass values inside the template,
        // which the parent's marks do not show.
        let marked = markers
            .get(&k)
            .is_some_and(|m| m.iter().any(|&c| leader <= c && c < k))
            || calls[..i]
                .iter()
                .any(|&(c, d, t, _)| leader <= c && (d, t) == (delta, template));
        if marked {
            out.insert(leader, std::mem::take(&mut members));
        }
        members.push(member);
    }
    if let Some(&(leader, ..)) = members.first() {
        out.insert(leader, members);
    }
    out.retain(|_, members| members.len() > 1);
    if crate::ir::opt::dataflow::diag() {
        let joined: usize = out.values().map(Vec::len).sum();
        eprintln!(
            "[dataflow] {} class calls of {}, run as {} ({} batches, longest {})",
            calls.len(),
            cells.len(),
            calls.len() - joined + out.len(),
            out.len(),
            out.values().map(Vec::len).max().unwrap_or(0)
        );
    }
    out
}

/// A class call batched with others: its cell, comb delta, template fingerprint
/// and run number.
#[cfg(not(target_family = "wasm"))]
pub(crate) type BatchCall = (usize, isize, u64, u32);

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_boundary_range_marks_only_the_cells_reading_it() {
        // Cell 7 reads [0, 4), cell 8 reads [100, 104) and [120, 124), cell 9
        // reads [2, 6) overlapping cell 7's.
        let raw = vec![(0, 4, 7), (100, 104, 8), (120, 124, 8), (2, 6, 9)];
        let (ranges, readers) = boundary_ranges(raw);
        assert_eq!(ranges, vec![(0, 6), (100, 124)]);
        assert_eq!(readers, vec![vec![7, 9], vec![8]]);
        // Near ranges read by different cells stay apart.
        let (ranges, readers) = boundary_ranges(vec![(0, 4, 1), (8, 12, 2)]);
        assert_eq!(ranges, vec![(0, 4), (8, 12)]);
        assert_eq!(readers, vec![vec![1], vec![2]]);
    }

    #[test]
    fn a_write_inside_a_wide_read_does_not_mark_the_other_element_readers() {
        // Cell 0 reads a whole array, cells 1 and 2 one element each.
        let raw = vec![(false, 0, 16, 0), (false, 0, 4, 1), (false, 8, 12, 2)];
        let (comb, ff) = reader_tables(raw).unwrap();
        assert!(ff.is_empty());
        let readers_of = |at: u32| -> Vec<u32> {
            comb.iter()
                .filter(|r| r.0 <= at && at < r.1)
                .flat_map(|r| r.2.clone())
                .collect()
        };
        assert_eq!(readers_of(1), vec![0, 1]);
        assert_eq!(readers_of(9), vec![0, 2]);
        assert_eq!(readers_of(13), vec![0]);
    }
}
