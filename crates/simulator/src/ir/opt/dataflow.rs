//! Dataflow settle planning (on unless `VERYL_SIM_OFF=dataflow`).
//!
//! The comb list is regrouped into CELLS that a settle runs only when a byte
//! they read has changed since their last run.  The change is signalled by
//! the writer: a cell compares its boundary outputs around its run and marks
//! the cells that read them, and the simulator marks the readers of what an
//! event or a commit changed.  Nothing compares on the consumer side, so a
//! cell nobody marked costs nothing.
//!
//! Soundness rests on every comb byte having exactly one writing cell.  A
//! NODE is the union of all writers of a variable, plus every statement
//! between two of those writers that reads bits a later writer still changes
//! (it consumes an intermediate value, so it must stay between them); the
//! node graph's cycles are collapsed.
//! Inside a node the statements keep their original order, and a read after
//! a variable's last writer only needs that writer's node to run first.  A
//! skipped cell therefore always holds its own final values, whoever reads
//! them and whenever.
//!
//! Cells group nodes whose transitive state inputs (FF spans and comb spans
//! no statement writes) agree under a MinHash signature: such nodes are
//! dirtied by the same events, so grouping them saves dispatches without
//! running much extra.  A node joins a cell only when that keeps the cell
//! order topological.

use super::owners::{OwnerInputs, has_side_effects};
use crate::ir::analysis::big_array::BigArrayFold;
use crate::ir::sir;
use crate::ir::variable::{VarOffset, native_bytes as calc_native_bytes};
use crate::marks::{
    EventMarks, GateBits, MarkSpan, MarkTable, Readers, StoreMarks, add_word_mask,
    merge_word_masks, store_hits,
};
use crate::switches::{Diag, Off};
use crate::{HashMap, HashSet};
use std::cmp::Reverse;

/// `VERYL_SIM_DIAG=dataflow`, read once: the runtime asks on hot paths.
pub(crate) fn diag() -> bool {
    Diag::Dataflow.on()
}

fn bail<T>(why: std::fmt::Arguments) -> Option<T> {
    if diag() {
        eprintln!("[dataflow] declined: {why}");
    }
    None
}

/// On unless `VERYL_SIM_OFF=dataflow`, which has every settle run the whole
/// comb.  That path exists for debugging: it is far slower and is not what
/// a default run measures, so turning it off warns once.
pub fn enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| {
        let off = Off::Dataflow.on();
        if off {
            eprintln!(
                "warning: VERYL_SIM_OFF=dataflow has every settle run the whole comb, a debugging \
                 fallback: slow and not representative of a default run"
            );
        }
        !off
    })
}

/// Why a module built under `config` with this pass count gets no dataflow
/// settle, judged before planning; `None` when it is planned.
/// `VERYL_SIM_OFF=dataflow` is not a reason here: callers check [`enabled`].
pub(crate) fn decline_reason(
    config: &crate::ir::Config,
    required_comb_passes: usize,
) -> Option<String> {
    if !config.use_jit {
        Some("no compiled backend".into())
    } else if required_comb_passes > 1 {
        Some(format!("{required_comb_passes} comb passes required"))
    } else {
        None
    }
}

/// Statements a cell may hold before it stops absorbing co-active nodes.
const CELL_CAP_STMTS: u32 = 64;

/// What a cell call costs beyond its statements, in statements, to choose by
/// what a run showed.  Calibrated by cycles, against running all statements
/// without cells: any cost from 8 to 16 told the faster of the two.
pub(crate) const CALL_COST: u32 = 12;

/// The same without a run to go by: the dirty-bit scan, the call and the
/// boundary compare.
pub(crate) const CELL_CALL_COST: u32 = 24;

/// What an event gate reads, or a watched clock or reset net: its bit is set
/// when any of it changes.
#[derive(Clone, Debug, Default, Hash, serde::Serialize, serde::Deserialize)]
pub struct GateReads {
    pub comb: Vec<(u32, u32)>,
    pub ff: Vec<(u32, u32)>,
    /// Comb bytes whose writing cell sets the bit whenever it runs.
    pub ran: Vec<(u32, u32)>,
}

#[derive(Clone, Debug, Default, Hash, serde::Serialize, serde::Deserialize)]
pub struct DataflowPlan {
    /// Statement indices per cell, in execution order.  Cells are numbered
    /// in a topological order: a cell only marks cells after it.
    pub cells: Vec<Vec<u32>>,
    /// Whether a settle runs every cell instead of what was marked: nothing
    /// marks these cells, and they mark nothing.
    pub whole: bool,
    /// Event gates, each a bit past the cells' in the reader tables.
    pub gates: u32,
    /// Comb ranges each cell writes that a later cell or a gate reads.
    pub boundary: Vec<Vec<(u32, u32)>>,
    /// `(word, mask)` of the cells reading each cell's boundary outputs.
    pub consumers: Vec<Vec<(u32, u64)>>,
    /// Per boundary range, the `(word, mask)` of the cells reading it.
    pub range_consumers: Vec<Vec<Vec<(u32, u64)>>>,
    /// Cells holding a print, assert or `$finish`: dirty at every settle.
    pub always_run: Vec<u32>,
    /// Cells that write FF storage another cell reads (a comb assignment to
    /// an element of an otherwise sequential array).  Their boundary is not
    /// in the comb buffer, so they mark their consumers on every run.
    pub mark_always: Vec<bool>,
    /// `(word, mask)` of the cells to run whenever each cell did, whatever it
    /// changed; empty where there are none.
    pub on_run: Vec<Vec<(u32, u64)>>,
    /// Comb ranges any cell reads, with the reading cells.  Sorted by start,
    /// disjoint.
    pub comb_readers: Readers,
    /// `comb_readers` plus the cells writing each range: an outside write
    /// also has to rerun a co-writer, or the outside value stands.
    pub comb_marked: std::sync::Arc<Readers>,
    /// The FF counterpart.
    pub ff_marked: std::sync::Arc<Readers>,
    /// Every comb range a cell writes, sorted, with its writing cell.
    pub written: Vec<(u32, u32)>,
    /// Every FF range a cell writes, sorted (checked by `VERYL_SIM_CHECK=dataflow`).
    pub written_ff: Vec<(u32, u32)>,
    pub writer_cell: Vec<u32>,
    /// What each cell reads, `(is_ff, start, end)` (diagnostics).
    pub cell_inputs: Vec<Vec<(bool, u32, u32)>>,
    /// Where a run leaves better cells for the next build.
    #[cfg(not(target_family = "wasm"))]
    pub regroup: Option<std::sync::Arc<super::regroup::Regroup>>,
}

/// `words` of bits and room for a few more.
pub(crate) fn with_room(words: usize) -> usize {
    (words + 4).next_multiple_of(32)
}

/// Places for `lens` bytes each, and their end.  Room after every few keeps
/// the places of the others when an edit of the design changes one length.
pub(crate) fn shadow_places(lens: impl Iterator<Item = u32>) -> (Vec<u32>, u32) {
    const TOGETHER: usize = 64;
    let mut at = 0u32;
    let places = lens.enumerate().map(|(k, len)| {
        if k % TOGETHER == 0 && k != 0 {
            at = (at + 32).next_multiple_of(256);
        }
        at += len;
        at - len
    });
    (places.collect(), at)
}

impl DataflowPlan {
    pub fn words(&self) -> usize {
        self.cells.len().div_ceil(64)
    }

    /// Words of a bit per gate.
    fn gate_words(&self) -> usize {
        self.gates.div_ceil(64) as usize
    }

    /// Words ahead of the shadow: the cells' bits, and the gates' twice.  With
    /// room, so that one more of either leaves the shadow where it is.
    pub(crate) fn bit_words(&self) -> usize {
        with_room(self.words() + 2 * self.gate_words())
    }

    /// Where each comparing cell's range shadows start, in bytes past the
    /// bits, and where they end.
    pub(crate) fn shadows(&self) -> (Vec<u32>, u32) {
        let compares = self.boundary.iter().zip(&self.mark_always);
        shadow_places(compares.map(|(b, &always)| {
            let len = b.iter().map(|&(a, e)| e - a).sum::<u32>();
            if always { 0 } else { len }
        }))
    }

    /// Dirty buffer length in words: the shadow holds every compared range,
    /// in cell order.
    pub fn buffer_words(&self) -> usize {
        self.bit_words() + self.shadows().1.div_ceil(8) as usize
    }
}

/// One instance of a cell set: where its storage starts and which words of
/// the dirty buffer it owns.  The set's code addresses storage and dirty
/// words relative to these bases.
#[derive(Clone, Debug)]
pub struct Partition {
    /// Index of the compiled cells in `CellSpace::templates`, which calls in
    /// other cells run; `None` for the root, which the settle runs.
    pub template: Option<u32>,
    pub ff_base: isize,
    pub comb_base: isize,
    /// First dirty word: the cell bits, then the set's own state (a
    /// dataflow set's boundary shadow, a template's input copies).
    pub word_base: u32,
    pub cells: u32,
}

impl Partition {
    pub fn cell_words(&self) -> std::ops::Range<usize> {
        let w = self.word_base as usize;
        w..w + (self.cells as usize).div_ceil(64)
    }
}

/// What `CellLayout::new` places: a set's tables in its own coordinates.
pub struct PartitionSpec<'a> {
    pub template: Option<u32>,
    pub comb_marked: &'a std::sync::Arc<Readers>,
    pub ff_marked: &'a std::sync::Arc<Readers>,
    pub always_run: &'a [u32],
    pub cells: u32,
    pub words: usize,
    pub gates: u32,
    pub ff_base: isize,
    pub comb_base: isize,
}

impl<'a> PartitionSpec<'a> {
    /// A dataflow plan run once at the storage origin.
    pub fn root(plan: &'a DataflowPlan) -> Self {
        PartitionSpec {
            template: None,
            comb_marked: &plan.comb_marked,
            ff_marked: &plan.ff_marked,
            always_run: &plan.always_run,
            cells: plan.cells.len() as u32,
            words: plan.buffer_words(),
            gates: plan.gates,
            ff_base: 0,
            comb_base: 0,
        }
    }
}

/// The dirty buffer of a dataflow settle: the partitions it holds and, over
/// all of them, which dirty bits each storage byte's readers and co-writers
/// own.  Bit numbers here are absolute in the buffer.
#[derive(Clone, Debug)]
pub struct CellLayout {
    pub partitions: Vec<Partition>,
    pub words: usize,
    pub comb_marked: std::sync::Arc<Readers>,
    pub ff_marked: std::sync::Arc<Readers>,
    pub always_run: Vec<u32>,
    pub gates: GateBits,
}

impl CellLayout {
    /// Place the partitions one after another in the dirty buffer, in run
    /// order.  A range more than one partition reads (a port the parent
    /// writes and a child instance reads) marks the readers of both.
    pub fn new(specs: &[PartitionSpec]) -> Self {
        let mut partitions = Vec::with_capacity(specs.len());
        let mut words = 0usize;
        for spec in specs {
            partitions.push(Partition {
                template: spec.template,
                ff_base: spec.ff_base,
                comb_base: spec.comb_base,
                word_base: words as u32,
                cells: spec.cells,
            });
            words += spec.words;
        }
        let expand = |ff: bool| {
            fn table<'a>(s: &PartitionSpec<'a>, ff: bool) -> &'a std::sync::Arc<Readers> {
                if ff { s.ff_marked } else { s.comb_marked }
            }
            if let [s] = specs
                && s.ff_base == 0
                && s.comb_base == 0
            {
                return std::sync::Arc::clone(table(s, ff));
            }
            let mut out: Readers = Vec::new();
            for (p, s) in partitions.iter().zip(specs) {
                let base = if ff { p.ff_base } else { p.comb_base };
                let at = |o: u32| (o as isize + base) as u32;
                let bit = p.word_base * 64;
                out.extend(table(s, ff).iter().map(|(a, b, cells)| {
                    (at(*a), at(*b), cells.iter().map(|c| c + bit).collect())
                }));
            }
            std::sync::Arc::new(merge_overlaps(out))
        };
        let comb_marked = expand(false);
        let ff_marked = expand(true);
        let always_run = partitions
            .iter()
            .zip(specs)
            .flat_map(|(p, s)| s.always_run.iter().map(|k| k + p.word_base * 64))
            .collect();
        CellLayout {
            partitions,
            words,
            comb_marked,
            ff_marked,
            always_run,
            gates: specs.first().map_or(GateBits::default(), |s| GateBits {
                first: s.cells.div_ceil(64),
                words: s.gates.div_ceil(64),
            }),
        }
    }

    /// Whether a settle with these marks runs no cell.
    pub fn rests(&self, dirty: &[u64]) -> bool {
        let bits = |p: &Partition| {
            let at = p.word_base as usize;
            at..at + p.cells.div_ceil(64) as usize
        };
        let mut words = self.partitions.iter().flat_map(|p| &dirty[bits(p)]);
        self.always_run.is_empty() && words.all(|&w| w == 0)
    }

    /// `comb_marked` with each cell list folded to `(word, mask)` pairs, for
    /// code that marks them at a store.
    pub fn store_marks(&self) -> MarkTable {
        fold_marks(&self.comb_marked)
    }

    /// What event code marks, with a fingerprint.
    #[cfg(not(target_family = "wasm"))]
    pub fn event_marks(&self) -> (StoreMarks, u128) {
        let marks = EventMarks {
            comb: self.store_marks(),
            ff: self.ff_store_marks(),
            gates: self.gates,
        };
        let mut h = crate::fingerprint::Fp128::new();
        std::hash::Hash::hash(&marks, &mut h);
        (std::sync::Arc::new(marks), h.finish_128())
    }

    /// `store_marks` for FF storage, marked at the log push.
    pub fn ff_store_marks(&self) -> MarkTable {
        fold_marks(&self.ff_marked)
    }

    /// The `h`-th hierarchy template instance's partition.
    pub fn hier_partition(&self, h: usize) -> Option<&Partition> {
        self.partitions.get(self.hier_index(h))
    }

    /// Its index among all partitions.
    pub fn hier_index(&self, h: usize) -> usize {
        self.root().is_some() as usize + h
    }

    /// The partition the settle runs.
    pub fn root(&self) -> Option<&Partition> {
        self.partitions.first().filter(|p| p.template.is_none())
    }
}

/// Have each root cell mark the template instance cells reading its
/// boundary outputs, as the instances' class runs no longer compare the
/// inputs their parent writes.  The root partition is the layout's first.
pub fn mark_instance_readers(plan: &mut DataflowPlan, layout: &CellLayout) {
    let Some(root) = layout.root().filter(|_| !plan.whole) else {
        return;
    };
    let first_other = layout
        .partitions
        .get(1)
        .map_or(u32::MAX, |p| p.word_base * 64);
    debug_assert_eq!(root.word_base, 0);
    let table = &layout.comb_marked;
    for (k, watch) in plan.boundary.iter().enumerate() {
        let list = &mut plan.consumers[k];
        let per_range = &mut plan.range_consumers[k];
        for (r, &(a, b)) in watch.iter().enumerate() {
            let first = table.partition_point(|t| t.1 <= a);
            for (_, _, cells) in table[first..].iter().take_while(|t| t.0 < b) {
                for &c in cells.iter().filter(|&&c| c >= first_other) {
                    add_mark(list, c);
                    add_mark(&mut per_range[r], c);
                }
            }
            per_range[r].sort_unstable();
        }
        list.sort_unstable();
    }
}

fn add_mark(list: &mut Vec<(u32, u64)>, cell: u32) {
    add_word_mask(list, cell / 64, 1u64 << (cell % 64));
}

/// `v` sorted and cut into disjoint ranges, each with every reader of the
/// input ranges covering it.
pub(crate) fn merge_overlaps(mut v: Readers) -> Readers {
    v.sort_unstable_by_key(|r| (r.0, r.1));
    if v.windows(2).all(|w| w[0].1 <= w[1].0) {
        return v;
    }
    let mut out: Readers = Vec::with_capacity(v.len());
    let mut i = 0;
    while i < v.len() {
        let mut end = v[i].1;
        let mut j = i + 1;
        while j < v.len() && v[j].0 < end {
            end = end.max(v[j].1);
            j += 1;
        }
        if j == i + 1 {
            out.push(std::mem::take(&mut v[i]));
            i = j;
            continue;
        }
        let cluster = &v[i..j];
        let mut cuts: Vec<u32> = cluster.iter().flat_map(|r| [r.0, r.1]).collect();
        cuts.sort_unstable();
        cuts.dedup();
        let mut ahead = cluster.iter().peekable();
        let mut here: Vec<&(u32, u32, Vec<u32>)> = Vec::new();
        for w in cuts.windows(2) {
            let (lo, hi) = (w[0], w[1]);
            here.extend(std::iter::from_fn(|| ahead.next_if(|r| r.0 <= lo)));
            here.retain(|r| hi <= r.1);
            let mut cells: Vec<u32> = here.iter().flat_map(|r| r.2.iter().copied()).collect();
            if cells.is_empty() {
                continue;
            }
            cells.sort_unstable();
            cells.dedup();
            match out.last_mut() {
                Some(last) if last.1 == lo && last.2 == cells => last.1 = hi,
                _ => out.push((lo, hi, cells)),
            }
        }
        i = j;
    }
    out
}

fn fold_marks(table: &Readers) -> MarkTable {
    table
        .iter()
        .map(|(a, b, readers)| {
            let words = merge_word_masks(readers.iter().map(|&c| (c / 64, 1u64 << (c % 64))));
            (*a, *b, words)
        })
        .collect()
}

struct StmtIo {
    in_comb: Vec<(usize, usize)>,
    in_ff: Vec<(usize, usize)>,
    out_comb: Vec<(usize, usize)>,
    /// FF spans written, keyed by the current slot readers see.
    out_ff: Vec<(usize, usize)>,
    /// FF bytes actually written, next slots included.
    out_ff_raw: Vec<(usize, usize)>,
    /// Prints, asserts or finishes: must run every settle, in order.
    effect: bool,
}

/// Whether `reader` reads only bits of span `key` (`[a, b)`) that none of
/// `writers` writes.  Both sides come from the statements themselves: each
/// access's own width and select, every element for a runtime index.
fn disjoint_bits<'a>(
    reader: &sir::Statement,
    writers: impl Iterator<Item = &'a sir::Statement>,
    key: u64,
    (a, b): (usize, usize),
) -> bool {
    let is_ff = key >> 63 == 1;
    let in_this =
        |o: &VarOffset| o.is_ff() == is_ff && o.raw() >= 0 && (a..b).contains(&(o.raw() as usize));
    let in_span = |v: &[(VarOffset, usize, usize)]| -> Vec<(usize, usize)> {
        v.iter()
            .filter(|(o, ..)| in_this(o))
            .map(|&(o, lo, hi)| {
                let base = (o.raw() as usize - a) * 8;
                (base + lo, base + hi)
            })
            .collect()
    };
    let mut r = Reads::default();
    if !read_bits(reader, &mut r) {
        return false;
    }
    let mut w = Vec::new();
    for s in writers {
        if !write_bits(s, &mut w) {
            return false;
        }
    }
    let (read, written) = (in_span(&r.bits), in_span(&w));
    if read.is_empty() && r.unread.iter().any(in_this) {
        return true;
    }
    // Nothing found in the span means the walk could not place the access.
    !read.is_empty()
        && !written.is_empty()
        && read
            .iter()
            .all(|&(rl, rh)| written.iter().all(|&(wl, wh)| rh < wl || wh < rl))
}

#[derive(Default)]
struct Reads {
    /// `(variable, lo, hi)` relative to each variable.
    bits: Vec<(VarOffset, usize, usize)>,
    /// Variables named but never read: array elements a runtime index can
    /// never select, and the ones a truncation drops whole.
    unread: Vec<VarOffset>,
}

/// An inclusive `[lo, hi]` range of unsigned values.
type ValueRange = (u128, u128);

/// The unsigned values `e` can evaluate to, `[lo, hi]`, or `None` when they
/// cannot be bounded.  Values with X/Z bits are left out: such an index
/// selects no element.
pub(crate) fn value_range(e: &sir::Expression) -> Option<ValueRange> {
    use crate::ir::Op;
    let fits = |hi: u128, w: usize| w >= 128 || hi >> w == 0;
    let full = |w: usize| (w < 128).then(|| (0, (1u128 << w) - 1));
    let signed = |e: &sir::Expression| match e {
        sir::Expression::Resize {
            expr_context,
            sign_extend,
            ..
        } => expr_context.signed || *sign_extend,
        sir::Expression::Variable { expr_context, .. }
        | sir::Expression::Value { expr_context, .. }
        | sir::Expression::Unary { expr_context, .. }
        | sir::Expression::Binary { expr_context, .. }
        | sir::Expression::Concatenation { expr_context, .. }
        | sir::Expression::Ternary { expr_context, .. }
        | sir::Expression::DynamicVariable { expr_context, .. }
        | sir::Expression::StringBytes { expr_context, .. }
        | sir::Expression::String { expr_context, .. } => expr_context.signed,
        sir::Expression::HierVariable(_) => true,
    };
    let boolean = Some((0, 1));
    match e {
        // A width-0 literal such as `'1` is filled to its context width when
        // evaluated, so its stored payload is not its value.
        sir::Expression::Value { value, .. } if value.width() == 0 => None,
        sir::Expression::Value { value, .. } => value.to_u64().map(|v| (v as u128, v as u128)),
        sir::Expression::Variable {
            dynamic_select: None,
            width,
            expr_context,
            ..
        } if !expr_context.signed => full(*width),
        sir::Expression::Unary {
            op: Op::LogicNot, ..
        } => boolean,
        sir::Expression::Resize { x, width, .. } if !signed(e) => {
            let (lo, hi) = value_range(x)?;
            if fits(hi, *width) {
                Some((lo, hi))
            } else {
                full(*width)
            }
        }
        sir::Expression::Binary {
            x,
            op,
            y,
            width,
            expr_context,
        } => {
            let operands_signed = signed(x) || signed(y);
            let ranges = || Some((value_range(x)?, value_range(y)?));
            let cmp = |lt: fn(ValueRange, ValueRange) -> Option<bool>| {
                if operands_signed {
                    return boolean;
                }
                match ranges().and_then(|(rx, ry)| lt(rx, ry)) {
                    Some(t) => Some((t as u128, t as u128)),
                    None => boolean,
                }
            };
            match op {
                // Each comparison decided when the ranges do not overlap.
                Op::Less => cmp(|x, y| {
                    (x.1 < y.0)
                        .then_some(true)
                        .or((x.0 >= y.1).then_some(false))
                }),
                Op::LessEq => cmp(|x, y| {
                    (x.1 <= y.0)
                        .then_some(true)
                        .or((x.0 > y.1).then_some(false))
                }),
                Op::Greater => cmp(|x, y| {
                    (x.0 > y.1)
                        .then_some(true)
                        .or((x.1 <= y.0).then_some(false))
                }),
                Op::GreaterEq => cmp(|x, y| {
                    (x.0 >= y.1)
                        .then_some(true)
                        .or((x.1 < y.0).then_some(false))
                }),
                Op::Eq | Op::Ne | Op::LogicAnd | Op::LogicOr => boolean,
                _ if operands_signed || expr_context.signed => None,
                _ => {
                    let ((xl, xh), (yl, yh)) = ranges()?;
                    let w = (*width).min(expr_context.width);
                    let (lo, hi) = match op {
                        Op::Add => (xl.checked_add(yl)?, xh.checked_add(yh)?),
                        Op::Sub if xl >= yh => (xl - yh, xh - yl),
                        Op::Mul => (xl.checked_mul(yl)?, xh.checked_mul(yh)?),
                        Op::LogicShiftL if yl == yh && yl < 128 && (xh << yl) >> yl == xh => {
                            (xl << yl, xh << yl)
                        }
                        Op::LogicShiftR => (
                            xl.checked_shr(yh.min(127) as u32).unwrap_or(0),
                            xh.checked_shr(yl.min(127) as u32).unwrap_or(0),
                        ),
                        Op::BitAnd => (0, xh.min(yh)),
                        _ => return None,
                    };
                    fits(hi, w).then_some((lo, hi))
                }
            }
        }
        sir::Expression::Ternary {
            cond,
            true_expr,
            false_expr,
            ..
        } if !signed(e) && !signed(true_expr) && !signed(false_expr) => match value_range(cond) {
            Some((lo, _)) if lo > 0 => value_range(true_expr),
            Some((0, 0)) => value_range(false_expr),
            _ => {
                let (tl, th) = value_range(true_expr)?;
                let (fl, fh) = value_range(false_expr)?;
                Some((tl.min(fl), th.max(fh)))
            }
        },
        _ => None,
    }
}

/// The bits `e` reads into `out.bits`.  False for an access it cannot place.
fn expr_read_bits(e: &sir::Expression, out: &mut Reads) -> bool {
    match e {
        sir::Expression::Value { .. } => true,
        sir::Expression::Variable {
            var_offset,
            select,
            dynamic_select,
            var_full_width,
            ..
        } => {
            let full = (0, var_full_width.max(&1) - 1);
            let (lo, hi) = match (select, dynamic_select) {
                (Some((hi, lo)), None) => (*lo, *hi),
                _ => full,
            };
            out.bits.push((*var_offset, lo, hi));
            dynamic_select
                .as_ref()
                .is_none_or(|d| expr_read_bits(&d.index_expr, out))
        }
        sir::Expression::DynamicVariable {
            base_offset,
            stride,
            element_native_bytes,
            index_expr,
            num_elements,
            dynamic_select,
            ..
        } => {
            let reach = value_range(index_expr).map_or(0..*num_elements, |(lo, hi)| {
                let n = *num_elements as u128;
                lo.min(n) as usize..hi.saturating_add(1).min(n) as usize
            });
            for i in 0..*num_elements {
                let off =
                    VarOffset::new(base_offset.is_ff(), base_offset.raw() + stride * i as isize);
                if reach.contains(&i) {
                    out.bits
                        .push((off, 0, element_native_bytes.max(&1) * 8 - 1));
                } else {
                    out.unread.push(off);
                }
            }
            expr_read_bits(index_expr, out)
                && dynamic_select
                    .as_ref()
                    .is_none_or(|d| expr_read_bits(&d.index_expr, out))
        }
        // A truncation reads only the bits it keeps, as the comb sort counts
        // it; counting more would decline an order the sort chose by it.
        sir::Expression::Resize { x, width, .. } if *width > 0 && *width < x.width() => {
            let mut kept = Vec::new();
            let mut named = Reads::default();
            if !expr_read_bits(x, &mut named) {
                return false;
            }
            if x.gather_reads_in_window(width - 1, 0, &mut kept)
                && kept.iter().all(|(_, range)| range.is_some())
            {
                out.unread.extend(
                    named
                        .bits
                        .iter()
                        .map(|&(o, ..)| o)
                        .filter(|o| kept.iter().all(|(k, _)| k != o)),
                );
                out.unread.extend(named.unread);
                out.bits.extend(
                    kept.into_iter()
                        .filter_map(|(o, range)| range.map(|(hi, lo)| (o, lo, hi))),
                );
            } else {
                out.bits.extend(named.bits);
                out.unread.extend(named.unread);
            }
            true
        }
        sir::Expression::Unary { x, .. } | sir::Expression::Resize { x, .. } => {
            expr_read_bits(x, out)
        }
        sir::Expression::StringBytes {
            x, dynamic_select, ..
        } => {
            expr_read_bits(x, out)
                && dynamic_select
                    .as_ref()
                    .is_none_or(|d| expr_read_bits(&d.index_expr, out))
        }
        sir::Expression::String { op, .. } => op.children().all(|x| expr_read_bits(x, out)),
        sir::Expression::Binary { x, y, .. } => expr_read_bits(x, out) && expr_read_bits(y, out),
        sir::Expression::Ternary {
            cond,
            true_expr,
            false_expr,
            ..
        } => {
            expr_read_bits(cond, out)
                && expr_read_bits(true_expr, out)
                && expr_read_bits(false_expr, out)
        }
        sir::Expression::Concatenation { elements, .. } => {
            elements.iter().all(|(e, _, _)| expr_read_bits(e, out))
        }
        sir::Expression::HierVariable(_) => false,
    }
}

/// `expr_read_bits` over every expression `s` evaluates.
fn read_bits(s: &sir::Statement, out: &mut Reads) -> bool {
    match s {
        sir::Statement::Assign(x) => {
            expr_read_bits(&x.expr, out)
                && x.dynamic_select
                    .as_ref()
                    .is_none_or(|d| expr_read_bits(&d.index_expr, out))
        }
        sir::Statement::AssignDynamic(x) => {
            expr_read_bits(&x.expr, out)
                && expr_read_bits(&x.dst_index_expr, out)
                && x.dynamic_select
                    .as_ref()
                    .is_none_or(|d| expr_read_bits(&d.index_expr, out))
        }
        sir::Statement::If(x) => {
            x.cond.as_ref().is_none_or(|c| expr_read_bits(c, out))
                && x.true_side
                    .iter()
                    .chain(x.false_side.iter())
                    .all(|s| read_bits(s, out))
        }
        sir::Statement::Case(x) => {
            x.arms
                .iter()
                .all(|a| expr_read_bits(&a.cond, out) && a.body.iter().all(|s| read_bits(s, out)))
                && x.default.iter().all(|s| read_bits(s, out))
        }
        sir::Statement::SequentialBlock(b) | sir::Statement::Gated(_, b) => {
            b.iter().all(|s| read_bits(s, out))
        }
        sir::Statement::Break => true,
        _ => false,
    }
}

/// The `[lo, hi]` bit ranges of a whole-variable assign that can change: a
/// concatenation element copying the destination's own bits back to where
/// they sit, as in `x = {x[7:4], y}`, leaves those bits as they were.
fn changed_bits(x: &sir::AssignStatement, lo: usize, hi: usize) -> Vec<(usize, usize)> {
    let whole = vec![(lo, hi)];
    if x.select.is_some() || x.dynamic_select.is_some() || x.rhs_select.is_some() {
        return whole;
    }
    let sir::Expression::Concatenation { elements, .. } = &x.expr else {
        return whole;
    };
    let total: usize = elements.iter().map(|(_, r, w)| r * w).sum();
    if total != x.dst_width {
        return whole;
    }
    let mut kept: Vec<(usize, usize)> = Vec::new();
    let mut top = total;
    for (e, repeat, width) in elements {
        let span = repeat * width;
        let (el, eh) = (top - span, top - 1);
        top -= span;
        if *repeat == 1
            && let sir::Expression::Variable {
                var_offset,
                select: Some((sh, sl)),
                dynamic_select: None,
                ..
            } = e.as_ref()
            && *var_offset == x.dst
            && (*sl, *sh) == (el, eh)
        {
            kept.push((el, eh));
        }
    }
    if kept.is_empty() {
        return whole;
    }
    let mut out = Vec::new();
    let mut at = lo;
    kept.sort_unstable();
    for (kl, kh) in kept {
        if kl > at {
            out.push((at, kl - 1));
        }
        at = kh + 1;
    }
    if at <= hi {
        out.push((at, hi));
    }
    out
}

/// The bits each assignment in `s` writes, `(target, lo, hi)` relative to the
/// target, from the assignment's own width and select.  False when a write
/// cannot be bounded that way (a runtime index).
fn write_bits(s: &sir::Statement, out: &mut Vec<(VarOffset, usize, usize)>) -> bool {
    match s {
        sir::Statement::Assign(x) => {
            let (hi, lo) = x.select.unwrap_or((x.dst_width.max(1) - 1, 0));
            for (l, h) in changed_bits(x, lo, hi) {
                out.push((x.dst, l, h));
            }
            true
        }
        sir::Statement::If(x) => x
            .true_side
            .iter()
            .chain(x.false_side.iter())
            .all(|s| write_bits(s, out)),
        sir::Statement::Case(x) => x
            .arms
            .iter()
            .flat_map(|a| a.body.iter())
            .chain(x.default.iter())
            .all(|s| write_bits(s, out)),
        sir::Statement::For(x) => {
            out.push((x.var_offset, 0, x.var_native_bytes.max(1) * 8 - 1));
            x.body.iter().all(|s| write_bits(s, out))
        }
        sir::Statement::SequentialBlock(b) | sir::Statement::Gated(_, b) => {
            b.iter().all(|s| write_bits(s, out))
        }
        sir::Statement::SystemFunctionCall(_) | sir::Statement::Break => true,
        _ => false,
    }
}

/// Side effects a cell can carry by running every settle: output, checks and
/// `$finish`, none of which writes state the plan would have to track.
fn output_effects_only(s: &sir::Statement) -> bool {
    match s {
        sir::Statement::Assign(_) | sir::Statement::AssignDynamic(_) | sir::Statement::Break => {
            true
        }
        sir::Statement::If(x) => x
            .true_side
            .iter()
            .chain(x.false_side.iter())
            .all(output_effects_only),
        sir::Statement::Case(x) => x
            .arms
            .iter()
            .flat_map(|a| a.body.iter())
            .chain(x.default.iter())
            .all(output_effects_only),
        sir::Statement::For(x) => x.body.iter().all(output_effects_only),
        sir::Statement::SequentialBlock(b) | sir::Statement::Gated(_, b) => {
            b.iter().all(output_effects_only)
        }
        sir::Statement::SystemFunctionCall(f) => {
            !matches!(f, sir::SystemFunctionCall::Readmemh { .. })
        }
        // A template class runs its own cells, which skip what nothing
        // marked, so the cell holding it runs at every settle.
        sir::Statement::TemplateCall(_) => true,
        _ => false,
    }
}

/// A hierarchy class block's instance: its template's cells and comb base.
fn hier_instance(s: &sir::Statement) -> Option<(usize, isize)> {
    match s {
        sir::Statement::TemplateCall(cb) => Some((
            std::sync::Arc::as_ptr(&cb.hier.cells) as usize,
            cb.comb_delta_bytes,
        )),
        _ => None,
    }
}

/// Template class calls whose inputs are done, each with its rank among them.
/// Calls with nothing between them that marks one of them run as one batch, so
/// those ready together go one after the other: what they make ready waits for
/// the next batch.
#[derive(Default)]
pub(super) struct ReadyCalls {
    waiting: Vec<(u32, u32)>,
    /// The batch being taken, last first.
    batch: Vec<(u32, u32)>,
}

impl ReadyCalls {
    pub fn push(&mut self, call: (u32, u32)) {
        self.waiting.push(call);
    }

    pub fn pop(&mut self) -> Option<u32> {
        if self.batch.is_empty() {
            std::mem::swap(&mut self.batch, &mut self.waiting);
            self.batch.sort_unstable_by_key(|&c| Reverse(c));
        }
        self.batch.pop().map(|c| c.1)
    }
}

/// Span keys shared by comb and FF spans: FF starts carry the top bit.
fn key_comb(a: usize) -> u64 {
    a as u64
}

fn key_ff(a: usize) -> u64 {
    (a as u64) | (1 << 63)
}

impl StmtIo {
    fn ins(&self) -> impl Iterator<Item = u64> + '_ {
        let c = self.in_comb.iter().map(|&(a, _)| key_comb(a));
        c.chain(self.in_ff.iter().map(|&(a, _)| key_ff(a)))
    }

    fn in_spans(&self) -> impl Iterator<Item = (u64, (usize, usize))> + '_ {
        let c = self.in_comb.iter().map(|&sp| (key_comb(sp.0), sp));
        c.chain(self.in_ff.iter().map(|&sp| (key_ff(sp.0), sp)))
    }

    fn outs(&self) -> impl Iterator<Item = u64> + '_ {
        let c = self.out_comb.iter().map(|&(a, _)| key_comb(a));
        c.chain(self.out_ff.iter().map(|&(a, _)| key_ff(a)))
    }
}

/// `None` when a statement falls outside what the plan can track: a side
/// effect, or storage no owner span covers whose writes cannot be bounded.
fn stmt_io(stmts: &[sir::Statement], inputs: &OwnerInputs) -> Option<Vec<StmtIo>> {
    // A byte must belong to one span, or a writer would mark the readers of
    // one span while a reader of the same bytes is keyed on another.  Owner
    // spans can nest (a folded array's span over bytes another entry also
    // claims), so overlapping spans merge into one.
    let mut owner: Vec<(usize, usize)> =
        inputs.comb_owner.iter().map(|&(s, e, _)| (s, e)).collect();
    owner.sort_unstable();
    let mut merged: Vec<(usize, usize)> = Vec::with_capacity(owner.len());
    for (s, e) in owner {
        match merged.last_mut() {
            Some(last) if s < last.1 => last.1 = last.1.max(e),
            _ => merged.push((s, e)),
        }
    }
    let span_in = |x: usize| -> Option<(usize, usize)> {
        let i = merged.partition_point(|&(s, _)| s <= x).checked_sub(1)?;
        let (s, e) = merged[i];
        (x < e).then_some((s, e))
    };
    let fold = BigArrayFold::from_statements(stmts.iter());
    // What each template instance's classes write: a class reading it is
    // marked by the instance's own cells, not the root's.
    let mut instance_writes: HashMap<(usize, isize), HashSet<VarOffset>> = HashMap::default();
    for s in stmts {
        if let (Some(key), sir::Statement::TemplateCall(cb)) = (hier_instance(s), s) {
            instance_writes
                .entry(key)
                .or_default()
                .extend(cb.output_offsets.iter().copied());
        }
    }
    let mut ins: Vec<VarOffset> = Vec::new();
    let mut outs: Vec<VarOffset> = Vec::new();
    let mut io = Vec::with_capacity(stmts.len());
    // Comb bytes outside every owner span, as `(offset, statement, write)`.
    let mut untracked: Vec<(usize, usize, bool)> = Vec::new();
    for (i, s) in stmts.iter().enumerate() {
        let effect = has_side_effects(s);
        if effect && !output_effects_only(s) {
            return bail(format_args!("statement {i} has a side effect on state"));
        }
        ins.clear();
        outs.clear();
        // A class's storage no owner covers is its template's own: no root
        // statement reads it, or that read declines below.
        let class = hier_instance(s).is_some();
        match (hier_instance(s), s) {
            (Some(key), sir::Statement::TemplateCall(cb)) => {
                let own = &instance_writes[&key];
                ins.extend(cb.input_offsets.iter().filter(|o| !own.contains(o)));
                outs.extend(cb.output_offsets.iter().copied());
            }
            _ => {
                s.gather_variable_offsets_expanded(&fold, &mut ins, &mut outs);
            }
        }
        let mut x = StmtIo {
            in_comb: Vec::new(),
            in_ff: Vec::new(),
            out_comb: Vec::new(),
            out_ff: Vec::new(),
            out_ff_raw: Vec::new(),
            effect,
        };
        for o in &outs {
            match o {
                VarOffset::Comb(off) if *off >= 0 => match span_in(*off as usize) {
                    Some(sp) => x.out_comb.push(sp),
                    None if class => {}
                    None => untracked.push((*off as usize, i, true)),
                },
                VarOffset::Ff(off) if *off >= 0 => {
                    let off = *off as usize;
                    // A dual-slot element is written at its next slot too;
                    // readers see the current one, so that is its span.
                    let next = inputs
                        .ff_next_alias
                        .binary_search_by_key(&off, |&(n, _)| n)
                        .ok()
                        .map(|k| inputs.ff_next_alias[k].1);
                    match inputs.ff_owner.span(next.unwrap_or(off)) {
                        Some((a, b)) => {
                            x.out_ff.push((a, b));
                            let at = if next.is_some() { off } else { a };
                            x.out_ff_raw.push((at, at + (b - a)));
                        }
                        None => {
                            return bail(format_args!(
                                "statement {i} writes untracked ff {off:#x}"
                            ));
                        }
                    }
                }
                _ => return bail(format_args!("statement {i} writes {o:?}")),
            }
        }
        for o in &ins {
            match o {
                VarOffset::Comb(off) if *off >= 0 => match span_in(*off as usize) {
                    Some(sp) => x.in_comb.push(sp),
                    None if class => {}
                    None => untracked.push((*off as usize, i, false)),
                },
                VarOffset::Ff(off) if *off >= 0 => match inputs.ff_owner.span(*off as usize) {
                    Some(sp) => x.in_ff.push(sp),
                    None => return bail(format_args!("statement {i} reads untracked ff {off:#x}")),
                },
                _ => return bail(format_args!("statement {i} reads {o:?}")),
            }
        }
        for v in [
            &mut x.in_comb,
            &mut x.in_ff,
            &mut x.out_comb,
            &mut x.out_ff,
            &mut x.out_ff_raw,
        ] {
            v.sort_unstable();
            v.dedup();
        }
        io.push(x);
    }
    // Storage no variable owns, such as an operand a selected write evaluates
    // once, gets a span of its own over the bytes its writers store, so it
    // joins the plan as a variable would.
    untracked.sort_unstable();
    let starts: Vec<usize> = untracked.iter().map(|&(off, _, _)| off).collect();
    // Per writing statement, the widest store to each comb offset, gathered
    // once: an unrolled loop writes many such offsets from one block.
    let mut stored: HashMap<usize, Option<HashMap<isize, usize>>> = HashMap::default();
    let mut bits = Vec::new();
    for group in untracked.chunk_by(|a, b| a.0 == b.0) {
        let off = group[0].0;
        let mut width: Option<usize> = None;
        for &(_, i, _) in group.iter().filter(|&&(_, _, w)| w) {
            let widths = stored.entry(i).or_insert_with(|| {
                bits.clear();
                write_bits(&stmts[i], &mut bits).then(|| {
                    let mut m: HashMap<isize, usize> = HashMap::default();
                    for &(dst, _, hi) in &bits {
                        if let VarOffset::Comb(d) = dst {
                            let e = m.entry(d).or_insert(0);
                            *e = (*e).max(hi + 1);
                        }
                    }
                    m
                })
            });
            let w = widths
                .as_ref()
                .and_then(|m| m.get(&(off as isize)).copied());
            let Some(w) = w else {
                return bail(format_args!(
                    "statement {i} writes untracked comb {off:#x} of no bounded width"
                ));
            };
            width = Some(width.map_or(w, |x| x.max(w)));
        }
        let next = merged[merged.partition_point(|&(s, _)| s <= off)..]
            .first()
            .map_or(usize::MAX, |&(s, _)| s)
            .min(
                starts[starts.partition_point(|&s| s <= off)..]
                    .first()
                    .copied()
                    .unwrap_or(usize::MAX),
            );
        let writer = group.iter().find(|&&(_, _, w)| w).map(|&(_, i, _)| i);
        let span = match (writer, width) {
            (Some(i), Some(w)) => {
                let nb = calc_native_bytes(w);
                let span = (off, off + crate::ir::value_size(nb, inputs.use_4state));
                if span.1 > next {
                    return bail(format_args!(
                        "statement {i} writes untracked comb {off:#x} over a claimed byte"
                    ));
                }
                span
            }
            _ => {
                let i = group[0].1;
                return bail(format_args!("statement {i} reads untracked comb {off:#x}"));
            }
        };
        for &(_, i, w) in group {
            let v = if w {
                &mut io[i].out_comb
            } else {
                &mut io[i].in_comb
            };
            if let Err(k) = v.binary_search(&span) {
                v.insert(k, span);
            }
        }
    }
    Some(io)
}

fn find(uf: &mut [u32], mut x: u32) -> u32 {
    while uf[x as usize] != x {
        uf[x as usize] = uf[uf[x as usize] as usize];
        x = uf[x as usize];
    }
    x
}

fn union(uf: &mut [u32], a: u32, b: u32) {
    let (x, y) = (find(uf, a), find(uf, b));
    if x != y {
        uf[x as usize] = y;
    }
}

/// Strongly connected components, numbered in reverse topological order of
/// discovery (iterative Tarjan).
fn scc(adj: &[Vec<u32>]) -> Vec<u32> {
    let n = adj.len();
    let mut index = vec![u32::MAX; n];
    let mut low = vec![0u32; n];
    let mut on = vec![false; n];
    let mut stack: Vec<u32> = Vec::new();
    let mut comp = vec![u32::MAX; n];
    let (mut ncomp, mut next) = (0u32, 0u32);
    let mut call: Vec<(u32, usize)> = Vec::new();
    for s0 in 0..n as u32 {
        if index[s0 as usize] != u32::MAX {
            continue;
        }
        call.push((s0, 0));
        while let Some(&mut (v, ref mut k)) = call.last_mut() {
            let vu = v as usize;
            if *k == 0 && index[vu] == u32::MAX {
                index[vu] = next;
                low[vu] = next;
                next += 1;
                stack.push(v);
                on[vu] = true;
            }
            if *k < adj[vu].len() {
                let w = adj[vu][*k];
                *k += 1;
                if index[w as usize] == u32::MAX {
                    call.push((w, 0));
                } else if on[w as usize] {
                    low[vu] = low[vu].min(index[w as usize]);
                }
                continue;
            }
            if low[vu] == index[vu] {
                loop {
                    let w = stack.pop().expect("tarjan stack holds v");
                    on[w as usize] = false;
                    comp[w as usize] = ncomp;
                    if w == v {
                        break;
                    }
                }
                ncomp += 1;
            }
            call.pop();
            if let Some(&(p, _)) = call.last() {
                low[p as usize] = low[p as usize].min(low[vu]);
            }
        }
    }
    comp
}

pub(crate) fn splitmix(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

/// Statements one run of `s` executes at most: a branch counts its longest
/// arm, an unrolled loop every statement in it, a template call as one.
fn stmt_weight(s: &sir::Statement) -> u32 {
    let sum = |b: &[sir::Statement]| b.iter().map(stmt_weight).sum::<u32>();
    match s {
        sir::Statement::For(x) => 1 + sum(&x.body),
        sir::Statement::If(x) => 1 + sum(&x.true_side).max(sum(&x.false_side)),
        sir::Statement::Case(x) => {
            1 + x
                .arms
                .iter()
                .map(|a| sum(&a.body))
                .fold(sum(&x.default), u32::max)
        }
        sir::Statement::SequentialBlock(b) | sir::Statement::Gated(_, b) => sum(b),
        _ => 1,
    }
}

/// Groups `stmts` into cells, or `None` when the comb falls outside what the
/// plan can track.
///
/// The rule for reads between two writers assumes no bit is read in a pass
/// before its first write there, so a read of bits no later writer changes
/// sees their final value.  The analyzer rejects a read of an unassigned
/// variable in `always_comb` (`UnassignVariable`), and the scheduler orders a
/// separate assign after the writers of what it reads.
///
/// The cells are those an earlier run of `stmts` asked for, if one did.
pub fn plan(stmts: &[sir::Statement], inputs: &OwnerInputs) -> Option<DataflowPlan> {
    plan_gated(stmts, inputs, &[])
}

/// `plan`, marking the event gates reading what a cell writes.
pub fn plan_gated(
    stmts: &[sir::Statement],
    inputs: &OwnerInputs,
    gates: &[GateReads],
) -> Option<DataflowPlan> {
    plan_cells(stmts, inputs, gates, Cells::FromRuns)
}

#[cfg(test)]
thread_local! {
    /// Has the planner decline everything.
    pub(crate) static DECLINE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Cells of `stmts` in their order, for a settle no marks can lead.  What
/// `takes` refuses gets a cell of its own, so that the rest compiles.
pub fn whole(stmts: &[sir::Statement], takes: impl Fn(&sir::Statement) -> bool) -> DataflowPlan {
    let mut cells: Vec<Vec<u32>> = Vec::new();
    let mut room = 0;
    for (i, s) in stmts.iter().enumerate() {
        let mass = s.statement_mass();
        let alone = hier_instance(s).is_some() || !takes(s);
        if alone || mass > room {
            cells.push(Vec::new());
            room = WHOLE_CELL_MASS.max(mass);
        }
        if let Some(cell) = cells.last_mut() {
            cell.push(i as u32);
        }
        room = if alone { 0 } else { room - mass };
    }
    let n = cells.len();
    DataflowPlan {
        cells,
        whole: true,
        boundary: vec![Vec::new(); n],
        consumers: vec![Vec::new(); n],
        range_consumers: vec![Vec::new(); n],
        mark_always: vec![false; n],
        ..Default::default()
    }
}

/// Nested statements in a cell of `whole`: calls cost more as cells shrink,
/// their compile and the registers they spill as they grow.
const WHOLE_CELL_MASS: usize = 1024;

#[cfg(not(target_family = "wasm"))]
/// `plan_gated` with the cells of `regroup`.
pub fn plan_given(
    stmts: &[sir::Statement],
    inputs: &OwnerInputs,
    gates: &[GateReads],
    regroup: super::regroup::Regroup,
) -> Option<DataflowPlan> {
    plan_cells(stmts, inputs, gates, Cells::Given(regroup))
}

enum Cells {
    FromRuns,
    #[cfg(not(target_family = "wasm"))]
    Given(super::regroup::Regroup),
}

#[cfg_attr(target_family = "wasm", allow(unused_variables))]
fn plan_cells(
    stmts: &[sir::Statement],
    inputs: &OwnerInputs,
    gates: &[GateReads],
    wanted: Cells,
) -> Option<DataflowPlan> {
    let n = stmts.len();
    if n == 0 {
        return None;
    }
    #[cfg(test)]
    if DECLINE.get() {
        return None;
    }
    let io = stmt_io(stmts, inputs)?;

    // Writers per span, in statement order.
    let mut writers: HashMap<u64, Vec<u32>> = HashMap::default();
    for (i, x) in io.iter().enumerate() {
        for k in x.outs() {
            writers.entry(k).or_default().push(i as u32);
        }
    }

    // Nodes: all writers of a span, plus the readers between them.  A read
    // BEFORE the first writer consumes the previous settle's value, which a
    // reordered schedule cannot reproduce.
    let mut uf: Vec<u32> = (0..n as u32).collect();
    for w in writers.values() {
        for p in w.windows(2) {
            union(&mut uf, p[0], p[1]);
        }
    }
    // A read before the first writer is fine when the bits it reads are
    // ones no writer of the span touches; such a pair orders nothing.
    let mut unordered: HashSet<(u32, u64)> = HashSet::default();
    for (r, x) in io.iter().enumerate() {
        let r = r as u32;
        for (a, span) in x.in_spans() {
            let Some(w) = writers.get(&a) else { continue };
            if w.binary_search(&r).is_ok() {
                continue;
            }
            let (lo, hi) = (w[0], w[w.len() - 1]);
            if r < lo {
                if disjoint_bits(
                    &stmts[r as usize],
                    w.iter().map(|&i| &stmts[i as usize]),
                    a,
                    span,
                ) {
                    unordered.insert((r, a));
                    continue;
                }
                return bail(format_args!(
                    "statement {r} reads span {a:#x} before its first writer {lo}"
                ));
            }
            // Between the writers, only a read of bits a later writer still
            // changes sees an intermediate value; any other read sees the
            // final one, so it can run after the writers like a later read.
            if r < hi {
                let later = &w[w.partition_point(|&i| i < r)..];
                if !disjoint_bits(
                    &stmts[r as usize],
                    later.iter().map(|&i| &stmts[i as usize]),
                    a,
                    span,
                ) {
                    union(&mut uf, lo, r);
                }
            }
        }
    }
    let mut node_id = vec![u32::MAX; n];
    let mut node = vec![0u32; n];
    let mut nn = 0u32;
    for (i, slot) in node.iter_mut().enumerate() {
        let root = find(&mut uf, i as u32) as usize;
        if node_id[root] == u32::MAX {
            node_id[root] = nn;
            nn += 1;
        }
        *slot = node_id[root];
    }
    let nn = nn as usize;
    let mut adj: Vec<Vec<u32>> = vec![Vec::new(); nn];
    for (r, x) in io.iter().enumerate() {
        for a in x.ins() {
            if unordered.contains(&(r as u32, a)) {
                continue;
            }
            for &w in writers.get(&a).into_iter().flatten() {
                let (u, v) = (node[w as usize], node[r]);
                if u != v {
                    adj[u as usize].push(v);
                }
            }
        }
    }
    // Effects keep their schedule order, and so do the classes of a template
    // instance, which pass values no span here shows.  Calls of different
    // instances are apart: only the data between them orders them.
    let effects: Vec<usize> = (0..n).filter(|&i| io[i].effect).collect();
    let mut last_effect = None;
    let mut last_class: HashMap<(usize, isize), usize> = HashMap::default();
    for &i in &effects {
        let instance = hier_instance(&stmts[i]);
        let shown = match &stmts[i] {
            sir::Statement::TemplateCall(cb) => cb.hier.cells.effects,
            _ => true,
        };
        let before = [
            instance.and_then(|key| last_class.insert(key, i)),
            shown.then(|| last_effect.replace(i)).flatten(),
        ];
        for w in before.into_iter().flatten() {
            let (u, v) = (node[w], node[i]);
            if u != v {
                adj[u as usize].push(v);
            }
        }
    }
    for a in &mut adj {
        a.sort_unstable();
        a.dedup();
    }
    let comp_of_node = scc(&adj);
    let nc = comp_of_node
        .iter()
        .map(|&c| c as usize + 1)
        .max()
        .unwrap_or(0);
    let comp: Vec<u32> = node.iter().map(|&v| comp_of_node[v as usize]).collect();
    let weight: Vec<u32> = stmts.iter().map(stmt_weight).collect();
    let mut csize = vec![0u32; nc];
    let mut cweight = vec![0u32; nc];
    let mut cfirst = vec![u32::MAX; nc];
    for (i, &c) in comp.iter().enumerate() {
        csize[c as usize] += 1;
        cweight[c as usize] += weight[i];
        cfirst[c as usize] = cfirst[c as usize].min(i as u32);
    }

    // Component DAG in topological order, ties broken by first statement.
    let mut cadj: Vec<Vec<u32>> = vec![Vec::new(); nc];
    for (u, a) in adj.iter().enumerate() {
        for &v in a {
            let (cu, cv) = (comp_of_node[u], comp_of_node[v as usize]);
            if cu != cv {
                cadj[cu as usize].push(cv);
            }
        }
    }
    let mut indeg = vec![0u32; nc];
    for a in &mut cadj {
        a.sort_unstable();
        a.dedup();
        for &v in a.iter() {
            indeg[v as usize] += 1;
        }
    }
    // Per-component reads (minus its own outputs) and outputs, as span keys.
    let mut c_in: Vec<Vec<u64>> = vec![Vec::new(); nc];
    let mut c_out: Vec<Vec<u64>> = vec![Vec::new(); nc];
    for (i, x) in io.iter().enumerate() {
        let c = comp[i] as usize;
        c_out[c].extend(x.outs());
        c_in[c].extend(x.ins());
    }
    for c in 0..nc {
        c_out[c].sort_unstable();
        c_out[c].dedup();
        let outs = std::mem::take(&mut c_out[c]);
        c_in[c].sort_unstable();
        c_in[c].dedup();
        c_in[c].retain(|x| outs.binary_search(x).is_err());
        c_out[c] = outs;
    }
    let mut span_writer: HashMap<u64, u32> = HashMap::default();
    for (c, outs) in c_out.iter().enumerate() {
        for &x in outs {
            span_writer.insert(x, c as u32);
        }
    }

    // Co-activity signature: one MinHash of the transitive state inputs.  Two
    // statements share it with probability equal to the Jaccard similarity of
    // their input sets; requiring more hashes to agree splits a dense design
    // into cells so small that dispatch costs more than the work it skips.
    // A component's writers come before it, so its signature is known once it
    // is ready.
    let mut sig = vec![u64::MAX; nc];
    let signature = |c: usize, sig: &[u64]| -> u64 {
        let mut m = u64::MAX;
        for &x in &c_in[c] {
            m = m.min(match span_writer.get(&x) {
                Some(&w) => sig[w as usize],
                None => splitmix(x ^ (1u64 << 56)),
            });
        }
        m
    };

    // Topological order.  Among the ready components, one sharing the last
    // one's signature goes next, so co-active components sit together for
    // the bundling below; otherwise the first in statement order.  Template
    // class calls wait until nothing else is ready.
    use std::collections::BinaryHeap;
    type Ready = BinaryHeap<Reverse<(u32, u32)>>;
    let mut c_call = vec![false; nc];
    for (i, s) in stmts.iter().enumerate() {
        if hier_instance(s).is_some() {
            c_call[comp[i] as usize] = true;
        }
    }
    let mut any: Ready = BinaryHeap::new();
    let mut calls = ReadyCalls::default();
    let mut by_sig: HashMap<u64, Ready> = HashMap::default();
    let mut done = vec![false; nc];
    let make_ready = |c: usize,
                      sig: &mut [u64],
                      any: &mut Ready,
                      calls: &mut ReadyCalls,
                      by_sig: &mut HashMap<u64, Ready>| {
        sig[c] = signature(c, sig);
        let entry = Reverse((cfirst[c], c as u32));
        if c_call[c] {
            calls.push(entry.0);
        } else {
            any.push(entry);
            by_sig.entry(sig[c]).or_default().push(entry);
        }
    };
    for (c, _) in indeg.iter().enumerate().filter(|(_, d)| **d == 0) {
        make_ready(c, &mut sig, &mut any, &mut calls, &mut by_sig);
    }
    let pop_live = |h: &mut Ready, done: &[bool]| -> Option<u32> {
        while let Some(Reverse((_, c))) = h.pop() {
            if !done[c as usize] {
                return Some(c);
            }
        }
        None
    };
    let mut topo: Vec<u32> = Vec::with_capacity(nc);
    let mut last: Option<u64> = None;
    loop {
        let next = last
            .and_then(|s| by_sig.get_mut(&s))
            .and_then(|h| pop_live(h, &done))
            .or_else(|| pop_live(&mut any, &done))
            .or_else(|| calls.pop());
        let Some(c) = next else { break };
        done[c as usize] = true;
        topo.push(c);
        last = Some(sig[c as usize]);
        for &v in &cadj[c as usize] {
            let vu = v as usize;
            indeg[vu] -= 1;
            if indeg[vu] == 0 {
                make_ready(vu, &mut sig, &mut any, &mut calls, &mut by_sig);
            }
        }
    }
    if topo.len() != nc {
        return bail(format_args!("component graph is cyclic"));
    }
    let mut cell_of = vec![u32::MAX; nc];
    let mut cell_size: Vec<u32> = Vec::new();
    let mut open: HashMap<u64, u32> = HashMap::default();
    // A shared signature makes components likely, not certain, to run
    // together.  One whose work outweighs a call costs less alone than run
    // idle with its cell, so it joins only components reading exactly its
    // inputs: no input change then runs it for a co-member.
    let mut open_heavy: HashMap<&[u64], u32> = HashMap::default();
    // A component with an effect runs every settle, so it gets a cell of its
    // own rather than dragging co-active statements along.
    let mut c_effect = vec![false; nc];
    for &i in &effects {
        c_effect[comp[i] as usize] = true;
    }
    for &c in &topo {
        let cu = c as usize;
        if c_effect[cu] {
            cell_of[cu] = cell_size.len() as u32;
            cell_size.push(csize[cu]);
            continue;
        }
        let floor = c_in[cu]
            .iter()
            .filter_map(|x| span_writer.get(x))
            .map(|&w| cell_of[w as usize])
            .max();
        let heavy = cweight[cu] >= CELL_CALL_COST;
        let slot = if heavy {
            open_heavy.get(c_in[cu].as_slice())
        } else {
            open.get(&sig[cu])
        };
        let k = match slot {
            Some(&k)
                if floor.is_none_or(|f| f <= k)
                    && cell_size[k as usize] + csize[cu] <= CELL_CAP_STMTS =>
            {
                k
            }
            _ => {
                let k = cell_size.len() as u32;
                cell_size.push(0);
                if heavy {
                    open_heavy.insert(&c_in[cu], k);
                } else {
                    open.insert(sig[cu], k);
                }
                k
            }
        };
        cell_of[cu] = k;
        cell_size[k as usize] += csize[cu];
    }
    #[cfg(not(target_family = "wasm"))]
    let (chosen, regroup) = match wanted {
        Cells::Given(r) => {
            if r.cell.len() != topo.len() {
                return None;
            }
            (Some(r.cell.clone()), Some(std::sync::Arc::new(r)))
        }
        Cells::FromRuns => super::regroup::choose(inputs.last, stmts, || {
            let mut unit = vec![0u32; nc];
            for (u, &c) in topo.iter().enumerate() {
                unit[c as usize] = u as u32;
            }
            let of = |v: &[u32]| topo.iter().map(|&c| v[c as usize]).collect();
            let named = |v: &[u32]| v.iter().map(|&c| unit[c as usize]).collect();
            let mut readers: HashMap<(bool, usize, usize), Vec<u32>> = HashMap::default();
            for (i, x) in io.iter().enumerate() {
                let spans = x.in_comb.iter().map(|&(a, b)| (false, a, b));
                for s in spans.chain(x.in_ff.iter().map(|&(a, b)| (true, a, b))) {
                    let to = readers.entry(s).or_default();
                    to.push(unit[comp[i] as usize]);
                }
            }
            let mut spans: Vec<_> = readers
                .into_iter()
                .map(|((is_ff, a, b), mut readers)| {
                    readers.sort_unstable();
                    readers.dedup();
                    let key = if is_ff { key_ff(a) } else { key_comb(a) };
                    super::regroup::Span {
                        is_ff,
                        start: a as u32,
                        end: b as u32,
                        writer: span_writer.get(&key).map(|&c| unit[c as usize]),
                        readers,
                    }
                })
                .collect();
            spans.sort_unstable_by_key(|s| (s.is_ff, s.start, s.end));
            // The elements of a memory are read as one.
            spans.dedup_by(|b, a| {
                let one = a.is_ff == b.is_ff
                    && a.end == b.start
                    && a.writer.is_none()
                    && b.writer.is_none()
                    && a.readers == b.readers;
                if one {
                    a.end = b.end;
                }
                one
            });
            super::regroup::Units {
                of: named(&comp),
                weight: of(&cweight),
                effect: topo.iter().map(|&c| c_effect[c as usize]).collect(),
                call: topo.iter().map(|&c| c_call[c as usize]).collect(),
                after: topo.iter().map(|&c| named(&cadj[c as usize])).collect(),
                usual: of(&cell_of),
                // Storage has one writer; what writes none keeps its order.
                id: {
                    let mut nth = u64::MAX;
                    let id = |&c: &u32| {
                        c_out[c as usize].first().copied().unwrap_or_else(|| {
                            nth -= 1;
                            nth
                        })
                    };
                    topo.iter().map(id).collect()
                },
                spans,
            }
        }),
    };
    #[cfg(not(target_family = "wasm"))]
    for (&c, k) in topo.iter().zip(chosen.into_iter().flatten()) {
        cell_of[c as usize] = k;
    }
    let ncells = cell_of.iter().max().map_or(0, |&k| k as usize + 1);
    let cell = |i: usize| cell_of[comp[i] as usize];
    let mut always_run: Vec<u32> = effects.iter().map(|&i| cell(i)).collect();
    always_run.sort_unstable();
    always_run.dedup();

    let mut cells: Vec<Vec<u32>> = vec![Vec::new(); ncells];
    for i in 0..n {
        cells[cell(i) as usize].push(i as u32);
    }

    // Readers per span, in cells.
    let mut comb_map: HashMap<(usize, usize), Vec<u32>> = HashMap::default();
    let mut ff_map: HashMap<(usize, usize), Vec<u32>> = HashMap::default();
    for (i, x) in io.iter().enumerate() {
        for &sp in &x.in_comb {
            comb_map.entry(sp).or_default().push(cell(i));
        }
        for &sp in &x.in_ff {
            ff_map.entry(sp).or_default().push(cell(i));
        }
    }
    let finish = |m: HashMap<(usize, usize), Vec<u32>>| -> Readers {
        let mut v: Readers = m
            .into_iter()
            .map(|((a, b), mut r)| {
                r.sort_unstable();
                r.dedup();
                (a as u32, b as u32, r)
            })
            .collect();
        v.sort_unstable_by_key(|x| x.0);
        v
    };
    let (mut comb_out, mut ff_out) = (comb_map.clone(), ff_map.clone());
    for (i, x) in io.iter().enumerate() {
        for &sp in &x.out_comb {
            comb_out.entry(sp).or_default().push(cell(i));
        }
        for &sp in &x.out_ff {
            ff_out.entry(sp).or_default().push(cell(i));
        }
    }
    let comb_readers = finish(comb_map);
    let ff_readers = finish(ff_map);
    let first_gate = ncells.div_ceil(64) * 64;
    let gated = |ranges: &dyn Fn(&GateReads) -> &Vec<(u32, u32)>| -> Readers {
        let mut v: Readers = Vec::new();
        for (g, reads) in gates.iter().enumerate() {
            let bit = (first_gate + g) as u32;
            v.extend(ranges(reads).iter().map(|&(a, b)| (a, b, vec![bit])));
        }
        merge_overlaps(v)
    };
    let gates_comb = gated(&|g| &g.comb);
    let gates_ff = gated(&|g| &g.ff);
    let marked = |cells: Readers, gates: &Readers| {
        std::sync::Arc::new(merge_overlaps([cells, gates.clone()].concat()))
    };
    let comb_marked = marked(finish(comb_out), &gates_comb);
    let ff_marked = marked(finish(ff_out), &gates_ff);
    // What each span a cell writes marks, the gates' bits after the cells'.
    let to_mark =
        |readers: &Readers, gates: &Readers, out: &dyn Fn(&StmtIo) -> &Vec<(usize, usize)>| {
            let mut all: std::collections::BTreeMap<(u32, u32), Vec<u32>> =
                readers.iter().map(|r| ((r.0, r.1), r.2.clone())).collect();
            if !gates.is_empty() {
                let written: std::collections::BTreeSet<(usize, usize)> =
                    io.iter().flat_map(|x| out(x).iter().copied()).collect();
                for (a, b) in written {
                    let mut bits = Vec::new();
                    crate::marks::for_each_reader(gates, a, b, |g| bits.push(g));
                    bits.sort_unstable();
                    bits.dedup();
                    if !bits.is_empty() {
                        all.entry((a as u32, b as u32)).or_default().extend(bits);
                    }
                }
            }
            all
        };
    let comb_marks = to_mark(&comb_readers, &gates_comb, &|x| &x.out_comb);
    let ff_marks = to_mark(&ff_readers, &gates_ff, &|x| &x.out_ff);

    let mut spans_of: Vec<Vec<MarkSpan>> = vec![Vec::new(); ncells];
    let mut consumers: Vec<Vec<(u32, u64)>> = vec![Vec::new(); ncells];
    let mut mark_always = vec![false; ncells];
    let spans = comb_marks
        .iter()
        .map(|r| (false, r))
        .chain(ff_marks.iter().map(|r| (true, r)));
    for (is_ff, ((a, b), readers)) in spans {
        let key = if is_ff {
            key_ff(*a as usize)
        } else {
            key_comb(*a as usize)
        };
        let Some(&wc) = span_writer.get(&key) else {
            continue;
        };
        let wcell = cell_of[wc as usize];
        let mut span_marks: Vec<(u32, u64)> = Vec::new();
        for &rc in readers {
            // An earlier cell reads only bits this one leaves alone (see
            // `unordered`): nothing to mark.
            if rc <= wcell {
                continue;
            }
            add_mark(&mut span_marks, rc);
            add_mark(&mut consumers[wcell as usize], rc);
        }
        if !span_marks.is_empty() {
            if is_ff {
                mark_always[wcell as usize] = true;
            } else {
                spans_of[wcell as usize].push((*a, *b, span_marks));
            }
        }
    }
    for c in &mut consumers {
        c.sort_unstable();
    }
    // Abutting spans compare as one when they mark the same cells.
    let mut boundary: Vec<Vec<(u32, u32)>> = Vec::with_capacity(ncells);
    let mut range_consumers: Vec<Vec<Vec<(u32, u64)>>> = Vec::with_capacity(ncells);
    for mut spans in spans_of {
        spans.sort_unstable_by_key(|s| (s.0, s.1));
        let mut merged: Vec<MarkSpan> = Vec::with_capacity(spans.len());
        for (lo, hi, mut marks) in spans {
            marks.sort_unstable();
            match merged.last_mut() {
                Some(last) if last.1 > lo || (last.1 == lo && last.2 == marks) => {
                    last.1 = last.1.max(hi);
                    for (w, m) in marks {
                        add_word_mask(&mut last.2, w, m);
                    }
                    last.2.sort_unstable();
                }
                _ => merged.push((lo, hi, marks)),
            }
        }
        boundary.push(merged.iter().map(|m| (m.0, m.1)).collect());
        range_consumers.push(merged.into_iter().map(|m| m.2).collect());
    }

    let mut written: Vec<(u32, u32, u32)> = io
        .iter()
        .enumerate()
        .flat_map(|(i, x)| {
            x.out_comb
                .iter()
                .map(move |&(a, b)| (a as u32, b as u32, i))
        })
        .map(|(a, b, i)| (a, b, cell(i)))
        .collect();
    written.sort_unstable();
    written.dedup_by_key(|w| (w.0, w.1));
    let mut written_ff: Vec<(u32, u32)> = io
        .iter()
        .flat_map(|x| x.out_ff_raw.iter().map(|&(a, b)| (a as u32, b as u32)))
        .collect();
    written_ff.sort_unstable();
    written_ff.dedup();
    let writer_cell: Vec<u32> = written.iter().map(|w| w.2).collect();
    let written: Vec<(u32, u32)> = written.iter().map(|w| (w.0, w.1)).collect();
    let mut cell_inputs: Vec<Vec<(bool, u32, u32)>> = vec![Vec::new(); ncells];
    for (i, x) in io.iter().enumerate() {
        let c = &mut cell_inputs[cell(i) as usize];
        c.extend(x.in_comb.iter().map(|&(a, b)| (false, a as u32, b as u32)));
        c.extend(x.in_ff.iter().map(|&(a, b)| (true, a as u32, b as u32)));
    }
    for c in &mut cell_inputs {
        c.sort_unstable();
        c.dedup();
    }
    let mut on_run: Vec<Vec<(u32, u64)>> = Vec::new();
    // The bits a call computes of a word that registers share are not among
    // its outputs.
    let mut in_calls: Vec<(usize, usize, usize)> = Vec::new();
    if !gates_ff.is_empty() {
        let (mut reads, mut writes) = (Vec::new(), Vec::new());
        for (i, s) in stmts.iter().enumerate() {
            if let sir::Statement::TemplateCall(call) = s {
                reads.clear();
                writes.clear();
                call.hier.summary.ranges(call, &mut reads, &mut writes);
                let ff = writes.iter().filter(|w| w.0);
                in_calls.extend(ff.map(|&(_, a, b)| (i, a, b)));
            }
        }
    }
    if !in_calls.is_empty() || gates.iter().any(|g| !g.ran.is_empty()) {
        on_run.resize(ncells, Vec::new());
        for (i, a, b) in in_calls {
            crate::marks::for_each_reader(&gates_ff, a, b, |g| {
                add_mark(&mut on_run[cell(i) as usize], g)
            });
        }
        let opened: Readers = merge_overlaps(
            gates
                .iter()
                .enumerate()
                .flat_map(|(g, r)| r.ran.iter().map(move |&(a, b)| (a, b, vec![g as u32])))
                .collect(),
        );
        for (i, x) in io.iter().enumerate() {
            for &(a, b) in &x.out_comb {
                crate::marks::for_each_reader(&opened, a, b, |g| {
                    add_mark(&mut on_run[cell(i) as usize], first_gate as u32 + g)
                });
            }
        }
        debug_assert!(
            {
                let out = merge_overlaps(
                    io.iter()
                        .flat_map(|x| &x.out_comb)
                        .map(|&(a, b)| (a as u32, b as u32, vec![0]))
                        .collect(),
                );
                opened.iter().all(|&(a, b, _)| {
                    let first = out.partition_point(|w| w.1 <= a);
                    let over = out[first..].iter().take_while(|w| w.0 < b);
                    over.map(|w| b.min(w.1) - a.max(w.0)).sum::<u32>() == b - a
                })
            },
            "no cell writes some of what opens a gate"
        );
        on_run.iter_mut().for_each(|m| m.sort_unstable());
    }
    Some(DataflowPlan {
        cells,
        whole: false,
        gates: gates.len() as u32,
        boundary,
        consumers,
        range_consumers,
        mark_always,
        written_ff,
        always_run,
        on_run,
        comb_readers,
        comb_marked,
        ff_marked,
        written,
        writer_cell,
        cell_inputs,
        #[cfg(not(target_family = "wasm"))]
        regroup,
    })
}

/// Does `stmt` write a marked comb byte anywhere inside it?
fn writes_marked(stmt: &sir::Statement, marks: &StoreMarks) -> bool {
    let (mut ins, mut outs) = (Vec::new(), Vec::new());
    stmt.gather_variable_offsets(&mut ins, &mut outs);
    outs.iter().any(|o| match o {
        VarOffset::Comb(off) if *off >= 0 => {
            store_hits(marks, *off as u32, *off as u32 + 1).is_some()
        }
        VarOffset::Comb(_) => true,
        _ => false,
    })
}

/// Does `s` contain a statement matching `leaf`?
fn contains(s: &sir::Statement, leaf: &dyn Fn(&sir::Statement) -> bool) -> bool {
    leaf(s)
        || match s {
            sir::Statement::If(x) => x
                .true_side
                .iter()
                .chain(x.false_side.iter())
                .any(|s| contains(s, leaf)),
            sir::Statement::Case(x) => x
                .arms
                .iter()
                .flat_map(|a| a.body.iter())
                .chain(x.default.iter())
                .any(|s| contains(s, leaf)),
            sir::Statement::For(x) => x.body.iter().any(|s| contains(s, leaf)),
            sir::Statement::SequentialBlock(v) | sir::Statement::Gated(_, v) => {
                v.iter().any(|s| contains(s, leaf))
            }
            sir::Statement::TemplateCall(x) => x.originals().iter().any(|s| contains(s, leaf)),
            _ => false,
        }
}

/// `$readmemh` stores its elements directly, with no mark and no log push,
/// and `gather_variable_offsets` reports none of them.
fn is_readmemh(s: &sir::Statement) -> bool {
    matches!(
        s,
        sir::Statement::SystemFunctionCall(sir::SystemFunctionCall::Readmemh { .. })
    )
}

/// Can `stmt`, interpreted, change something without marking its readers?
pub fn changes_unmarked(stmt: &sir::Statement, marks: &StoreMarks) -> bool {
    writes_marked(stmt, marks) || stmt.writes_ff() || contains(stmt, &is_readmemh)
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::ir::opt::owners::FfOwner;
    use veryl_analyzer::value::{Value, ValueU64};
    use veryl_parser::token_range::TokenRange;

    #[test]
    fn merged_word_masks_match_a_scan_past_the_index_threshold() {
        let pairs: Vec<(u32, u64)> = (0..200u32)
            .map(|i| ((i * 7) % 40, 1u64 << (i % 64)))
            .collect();
        let mut scanned: Vec<(u32, u64)> = Vec::new();
        for &(w, m) in &pairs {
            match scanned.iter_mut().find(|x| x.0 == w) {
                Some(x) => x.1 |= m,
                None => scanned.push((w, m)),
            }
        }
        assert_eq!(merge_word_masks(pairs), scanned);
    }

    #[test]
    fn strided_span_is_symmetric_in_the_stride_sign() {
        assert_eq!(crate::ir::strided_span(100, 4, 5, 4), Some((100, 120)));
        assert_eq!(crate::ir::strided_span(100, -4, 5, 4), Some((84, 104)));
        assert_eq!(crate::ir::strided_span(100, 4, 0, 4), Some((100, 104)));
        assert_eq!(crate::ir::strided_span(0, isize::MAX, 3, 1), None);
    }

    fn cvar(off: isize) -> sir::Expression {
        sir::Expression::Variable {
            var_offset: VarOffset::Comb(off),
            select: None,
            dynamic_select: None,
            width: 8,
            var_full_width: 8,
            expr_context: sir::ExpressionContext {
                width: 8,
                signed: false,
            },
        }
    }

    fn add(x: isize, y: isize) -> sir::Expression {
        sir::Expression::Binary {
            x: Box::new(cvar(x)),
            op: crate::ir::Op::Add,
            y: Box::new(cvar(y)),
            width: 8,
            expr_context: sir::ExpressionContext {
                width: 8,
                signed: false,
            },
        }
    }

    fn assign_expr(dst: isize, expr: sir::Expression) -> sir::Statement {
        sir::Statement::Assign(sir::AssignStatement {
            dst: VarOffset::Comb(dst),
            dst_width: 8,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr,
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: TokenRange::default(),
        })
    }

    pub(crate) fn assign(dst: isize, src: isize) -> sir::Statement {
        sir::Statement::Assign(sir::AssignStatement {
            dst: VarOffset::Comb(dst),
            dst_width: 8,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: cvar(src),
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: TokenRange::default(),
        })
    }

    /// One-byte comb variables at offsets `0, 8, 16, ...`.
    fn inputs(vars: usize) -> OwnerInputs {
        OwnerInputs {
            node_parent: vec![u32::MAX],
            node_path: vec![String::new()],
            use_4state: false,
            comb_owner: (0..vars).map(|i| (i * 8, i * 8 + 1, 0)).collect(),
            ff_owner: FfOwner::default(),
            ff_node: Vec::new(),
            comb_var: Vec::new(),
            ff_next_alias: Vec::new(),
            last: Default::default(),
            tour: std::sync::OnceLock::new(),
        }
    }

    fn cell_of(p: &DataflowPlan, stmt: u32) -> usize {
        p.cells.iter().position(|c| c.contains(&stmt)).unwrap()
    }

    #[test]
    fn a_read_between_two_writers_stays_between_them() {
        // `b` reads `a` between its two writers, so it sees `x`, not `y`.
        // Its other inputs give it its own co-activity signature, so only
        // the node rule keeps it in `a`'s cell.
        let v = |i: isize| i * 8;
        let (x, y, a, b) = (v(0), v(1), v(2), v(3));
        let mut stmts = vec![assign(a, x)];
        let mut e = cvar(a);
        for i in 4..12 {
            e = sir::Expression::Binary {
                x: Box::new(e),
                op: crate::ir::Op::Add,
                y: Box::new(cvar(v(i))),
                width: 8,
                expr_context: sir::ExpressionContext {
                    width: 8,
                    signed: false,
                },
            };
        }
        stmts.push(assign_expr(b, e));
        stmts.push(assign(a, y));
        let p = plan(&stmts, &inputs(12)).expect("plannable");
        let k = cell_of(&p, 0);
        assert_eq!(p.cells[k], vec![0, 1, 2], "{:?}", p.cells);
    }

    #[test]
    fn a_block_weighs_the_statements_nested_in_it() {
        // A block of three writes is one top-level statement but three
        // statements of work, as an unrolled loop is.
        let v = |i: isize| i * 8;
        let stmts = [
            sir::Statement::SequentialBlock(vec![
                assign(v(3), v(0)),
                assign(v(4), v(1)),
                assign(v(5), v(2)),
            ]),
            assign(v(6), v(3)),
        ];
        assert_eq!(stmts.each_ref().map(stmt_weight), [3, 1]);
    }

    #[test]
    fn a_heavy_node_shares_a_cell_only_with_its_exact_inputs() {
        let v = |i: isize| i * 8;
        let block = |base: isize, rhs: &dyn Fn() -> sir::Expression| {
            let n = CELL_CALL_COST as isize;
            sir::Statement::SequentialBlock(
                (0..n).map(|j| assign_expr(v(base + j), rhs())).collect(),
            )
        };
        let n = CELL_CALL_COST as isize;
        let stmts = vec![
            block(2, &|| cvar(v(0))),
            block(2 + n, &|| add(v(0), v(1))),
            block(2 + 2 * n, &|| cvar(v(0))),
            block(2 + 3 * n, &|| cvar(v(1))),
        ];
        let p = plan(&stmts, &inputs(2 + 4 * n as usize)).expect("plannable");
        // The middle block shares its signature with one of the single-input
        // blocks, whichever input hashes lower.
        assert_eq!(cell_of(&p, 0), cell_of(&p, 2), "{:?}", p.cells);
        assert_ne!(cell_of(&p, 1), cell_of(&p, 0), "{:?}", p.cells);
        assert_ne!(cell_of(&p, 1), cell_of(&p, 3), "{:?}", p.cells);
    }

    #[test]
    fn a_read_before_the_first_writer_declines() {
        // `b = a` before `a = x` consumes last settle's `a`.
        let (x, a, b) = (0, 8, 16);
        let stmts = vec![assign(b, a), assign(a, x)];
        assert!(plan(&stmts, &inputs(3)).is_none());
    }

    #[test]
    fn a_read_of_bits_the_writer_copies_back_plans() {
        // `b = a[4]` before `a = {a[7:4], x[3:0]}`: the writer only changes
        // the low half, so bit 4 reads the same either side of it.
        let (x, a, b) = (0, 8, 16);
        let part = |off: isize, h: usize, l: usize| sir::Expression::Variable {
            var_offset: VarOffset::Comb(off),
            select: Some((h, l)),
            dynamic_select: None,
            width: h - l + 1,
            var_full_width: 8,
            expr_context: sir::ExpressionContext {
                width: h - l + 1,
                signed: false,
            },
        };
        let read = assign_expr(b, part(a, 4, 4));
        let concat = sir::Expression::Concatenation {
            elements: vec![
                (Box::new(part(a, 7, 4)), 1, 4),
                (Box::new(part(x, 3, 0)), 1, 4),
            ],
            width: 8,
            expr_context: sir::ExpressionContext {
                width: 8,
                signed: false,
            },
        };
        let stmts = vec![read, assign_expr(a, concat)];
        assert!(plan(&stmts, &inputs(3)).is_some());
        // Copying the bits to another position changes them.
        let shifted = sir::Expression::Concatenation {
            elements: vec![
                (Box::new(part(x, 3, 0)), 1, 4),
                (Box::new(part(a, 7, 4)), 1, 4),
            ],
            width: 8,
            expr_context: sir::ExpressionContext {
                width: 8,
                signed: false,
            },
        };
        let stmts = vec![assign_expr(b, part(a, 4, 4)), assign_expr(a, shifted)];
        assert!(plan(&stmts, &inputs(3)).is_none());
    }

    fn ctx(width: usize) -> sir::ExpressionContext {
        sir::ExpressionContext {
            width,
            signed: false,
        }
    }

    fn konst(v: u64, width: usize) -> sir::Expression {
        sir::Expression::Value {
            value: Value::U64(ValueU64 {
                payload: v,
                mask_xz: 0,
                width: width as u32,
                signed: false,
            }),
            width,
            expr_context: ctx(width),
        }
    }

    fn binary(
        x: sir::Expression,
        op: crate::ir::Op,
        y: sir::Expression,
        width: usize,
    ) -> sir::Expression {
        sir::Expression::Binary {
            x: Box::new(x),
            op,
            y: Box::new(y),
            width,
            expr_context: ctx(width),
        }
    }

    /// `t[row][sel]` over a `[2, 2]` array of bytes at `0, 8, 16, 24`, as
    /// the bounds-checked flat index `(row < 2) ? sel + row * 2 : 4` with a
    /// `sel_width`-bit `sel` at offset 40.
    fn row_read(row: u64, sel_width: usize) -> sir::Expression {
        let sel = sir::Expression::Variable {
            var_offset: VarOffset::Comb(40),
            select: None,
            dynamic_select: None,
            width: sel_width,
            var_full_width: sel_width,
            expr_context: ctx(sel_width),
        };
        let sel = sir::Expression::Resize {
            x: Box::new(sel),
            width: 32,
            sign_extend: false,
            expr_context: ctx(32),
        };
        let index = sir::Expression::Ternary {
            cond: Box::new(binary(konst(row, 32), crate::ir::Op::Less, konst(2, 32), 1)),
            true_expr: Box::new(binary(
                sel,
                crate::ir::Op::Add,
                binary(konst(row, 32), crate::ir::Op::Mul, konst(2, 32), 32),
                32,
            )),
            false_expr: Box::new(konst(4, 32)),
            width: 32,
            expr_context: ctx(32),
        };
        sir::Expression::DynamicVariable {
            base_offset: VarOffset::Comb(0),
            stride: 8,
            element_native_bytes: 1,
            index_expr: Box::new(index),
            num_elements: 4,
            select: None,
            dynamic_select: None,
            width: 8,
            expr_context: ctx(8),
        }
    }

    #[test]
    fn a_runtime_index_reads_only_the_elements_it_can_reach() {
        // Row 0 is written, then read through `sel`, then row 1 is written.
        // A one-bit `sel` reaches only row 0, so the read before row 1's
        // writers orders nothing; a two-bit one reaches row 1 too.
        let (x, b) = (32, 48);
        let stmts = |sel_width| {
            vec![
                assign(0, x),
                assign(8, x),
                assign_expr(b, row_read(0, sel_width)),
                assign(16, x),
                assign(24, x),
            ]
        };
        assert!(plan(&stmts(1), &inputs(7)).is_some());
        assert!(plan(&stmts(2), &inputs(7)).is_none());
    }

    #[test]
    fn an_unsized_fill_literal_does_not_bound_an_index() {
        // `sel & '1` with a two-bit `sel` reaches every element, although the
        // literal's stored payload is 1.
        let sel = sir::Expression::Variable {
            var_offset: VarOffset::Comb(40),
            select: None,
            dynamic_select: None,
            width: 2,
            var_full_width: 2,
            expr_context: ctx(2),
        };
        let index = binary(sel, crate::ir::Op::BitAnd, konst(1, 0), 2);
        assert!(value_range(&index).is_none_or(|(_, hi)| hi >= 3));

        let read = sir::Expression::DynamicVariable {
            base_offset: VarOffset::Comb(0),
            stride: 8,
            element_native_bytes: 1,
            index_expr: Box::new(index),
            num_elements: 4,
            select: None,
            dynamic_select: None,
            width: 8,
            expr_context: ctx(8),
        };
        let (x, b) = (32, 48);
        let stmts = vec![
            assign(0, x),
            assign(8, x),
            assign_expr(b, read),
            assign(16, x),
            assign(24, x),
        ];
        assert!(plan(&stmts, &inputs(7)).is_none());
    }

    #[test]
    fn every_reader_of_a_boundary_is_marked_and_runs_later() {
        // Chains over distinct inputs joined pairwise, so the co-activity
        // signatures differ and the joins read across cells.
        let v = |i: isize| i * 8;
        let mut stmts = Vec::new();
        for i in 0..6 {
            stmts.push(assign(v(8 + i), v(i)));
        }
        for i in 0..5 {
            stmts.push(assign_expr(v(16 + i), add(v(8 + i), v(9 + i))));
        }
        let p = plan(&stmts, &inputs(24)).expect("plannable");
        let mut checked = 0;
        for (a, b, readers) in &p.comb_readers {
            let Some(w) = p.written.iter().position(|&(wa, wb)| wa == *a && wb == *b) else {
                continue;
            };
            let wc = p.writer_cell[w];
            for &r in readers.iter().filter(|&&r| r != wc) {
                assert!(r > wc, "reader cell {r} runs before writer cell {wc}");
                let (word, mask) = (r / 64, 1u64 << (r % 64));
                assert!(
                    p.consumers[wc as usize]
                        .iter()
                        .any(|&(w, m)| w == word && m & mask != 0),
                    "cell {wc} does not mark reader {r} of [{a}, {b})"
                );
                let range = p.boundary[wc as usize]
                    .iter()
                    .position(|&(lo, hi)| lo <= *a && *b <= hi);
                let range = range.unwrap_or_else(|| panic!("cell {wc} does not watch [{a}, {b})"));
                assert!(
                    p.range_consumers[wc as usize][range]
                        .iter()
                        .any(|&(w, m)| w == word && m & mask != 0),
                    "a change of [{a}, {b}) in cell {wc} does not mark reader {r}"
                );
                checked += 1;
            }
        }
        assert!(checked > 0, "one cell holds everything: {:?}", p.cells);
    }

    #[test]
    fn a_change_marks_only_the_readers_of_the_changed_range() {
        // `c` and `d` share their writer's inputs, so one cell writes both;
        // `e` reads only `c` and `f` only `d`, each joined with another cell.
        let (a, x, y, c, d, g, h, e, f) = (0, 8, 16, 24, 32, 40, 48, 56, 64);
        let stmts = vec![
            assign(c, a),
            assign(d, a),
            assign(g, x),
            assign(h, y),
            assign_expr(e, add(c, g)),
            assign_expr(f, add(d, h)),
        ];
        let p = plan(&stmts, &inputs(9)).expect("plannable");
        let cell = |s: u32| p.cells.iter().position(|c| c.contains(&s)).unwrap() as u32;
        let (wc, ec, fc) = (cell(0), cell(4), cell(5));
        assert_eq!(wc, cell(1), "{:?}", p.cells);
        assert_ne!(ec, fc, "{:?}", p.cells);
        let marks_of = |off: u32| {
            let k = p.boundary[wc as usize]
                .iter()
                .position(|&(lo, hi)| lo <= off && off < hi)
                .unwrap_or_else(|| panic!("{:?}", p.boundary));
            let mut cells = Vec::new();
            for &(w, m) in &p.range_consumers[wc as usize][k] {
                cells.extend((0..64).filter(|b| m & (1u64 << b) != 0).map(|b| w * 64 + b));
            }
            cells
        };
        assert_eq!(marks_of(c as u32), vec![ec]);
        assert_eq!(marks_of(d as u32), vec![fc]);
    }

    #[test]
    fn storage_no_variable_owns_is_planned_through_its_writers() {
        // Byte 64 lies past every variable, as an operand evaluated once
        // before a selected write does; each unrolled copy writes it again.
        let (x, b, scratch) = (0, 8, 64);
        let stmts = vec![
            assign(scratch, x),
            assign(b, scratch),
            assign(scratch, x),
            assign(b, scratch),
        ];
        let p = plan(&stmts, &inputs(2)).expect("plannable");
        assert!(p.written.contains(&(64, 65)), "{:?}", p.written);

        // Read with no writer, nothing defines its value.
        assert!(plan(&[assign(b, scratch)], &inputs(2)).is_none());

        // A writer whose bytes run into a variable cannot be given a span.
        let wide = sir::Statement::Assign(sir::AssignStatement {
            dst: VarOffset::Comb(4),
            dst_width: 64,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: cvar(x),
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: TokenRange::default(),
        });
        assert!(plan(&[wide, assign(b, 4)], &inputs(2)).is_none());
    }

    #[test]
    fn a_store_inside_a_span_hits_it() {
        let marks: StoreMarks = std::sync::Arc::new(EventMarks {
            gates: Default::default(),
            comb: vec![
                (0, 4, vec![(0, 1)]),
                (8, 16, vec![(0, 2)]),
                (16, 24, vec![(1, 4)]),
            ],
            ff: Vec::new(),
        });
        assert_eq!(store_hits(&marks, 12, 13), Some((8, 16, vec![(0, 2)])));
        assert_eq!(store_hits(&marks, 4, 8), None);
        assert_eq!(
            store_hits(&marks, 15, 17),
            Some((8, 24, vec![(0, 2), (1, 4)]))
        );
    }

    #[test]
    fn marked_tables_include_the_writing_cell() {
        // An outside write to `a` must rerun `a`'s writer, or its value stands.
        // Nothing reads `a`, so only the writer rule puts it in the table.
        let (x, a) = (0, 8);
        let stmts = vec![assign(a, x)];
        let p = plan(&stmts, &inputs(2)).expect("plannable");
        let wc = cell_of(&p, 0) as u32;
        let row = p.comb_marked.iter().find(|r| r.0 == a as u32);
        let row = row.unwrap_or_else(|| panic!("{:?}", p.comb_marked));
        assert!(row.2.contains(&wc), "{:?}", p.comb_marked);
    }

    fn plan_with(cells: usize, comb: Readers, ff: Readers, always: Vec<u32>) -> DataflowPlan {
        DataflowPlan {
            cells: vec![vec![0]; cells],
            boundary: vec![vec![(0, 9)]; cells],
            mark_always: vec![false; cells],
            comb_marked: std::sync::Arc::new(comb),
            ff_marked: std::sync::Arc::new(ff),
            always_run: always,
            ..Default::default()
        }
    }

    #[test]
    fn a_lone_instance_at_the_origin_shares_its_plan_tables() {
        let p = plan_with(3, vec![(4, 8, vec![1])], vec![(0, 2, vec![2])], vec![0]);
        let l = CellLayout::new(&[PartitionSpec::root(&p)]);
        assert!(std::sync::Arc::ptr_eq(&l.comb_marked, &p.comb_marked));
        assert!(std::sync::Arc::ptr_eq(&l.ff_marked, &p.ff_marked));
        assert_eq!(l.words, p.buffer_words());
        assert_eq!(l.always_run, vec![0]);
        assert_eq!(l.store_marks(), vec![(4, 8, vec![(0, 0b10)])]);
    }

    #[test]
    fn overlapping_reader_ranges_mark_every_reader() {
        let merged = merge_overlaps(vec![(4, 12, vec![1]), (0, 2, vec![0]), (8, 16, vec![70])]);
        assert_eq!(
            merged,
            vec![
                (0, 2, vec![0]),
                (4, 8, vec![1]),
                (8, 12, vec![1, 70]),
                (12, 16, vec![70]),
            ]
        );
    }

    #[test]
    fn merged_ranges_have_the_readers_of_every_byte() {
        let mut x = 1u32;
        let mut next = |n: u32| {
            x = x.wrapping_mul(1664525).wrapping_add(1013904223);
            (x >> 16) % n
        };
        for _ in 0..200 {
            let ranges: Readers = (0..12)
                .map(|c| {
                    let a = next(40);
                    (a, a + 1 + next(12), vec![c % 5])
                })
                .collect();
            let merged = merge_overlaps(ranges.clone());
            assert!(merged.windows(2).all(|w| w[0].1 <= w[1].0));
            for b in 0..60 {
                let of = |v: &Readers| {
                    let over = v.iter().filter(|r| r.0 <= b && b < r.1);
                    let mut cells: Vec<u32> = over.flat_map(|r| r.2.clone()).collect();
                    cells.sort_unstable();
                    cells.dedup();
                    cells
                };
                assert_eq!(of(&merged), of(&ranges));
            }
        }
    }

    #[test]
    fn a_longer_shadow_moves_only_those_near_it() {
        let mut lens = vec![9u32; 200];
        let (before, end) = shadow_places(lens.iter().copied());
        lens[10] += 24;
        let (after, end_after) = shadow_places(lens.iter().copied());
        assert_eq!(before[..11], after[..11]);
        assert_eq!(before[64..], after[64..]);
        assert_eq!(end, end_after);
        for k in 1..lens.len() {
            assert!(after[k - 1] + lens[k - 1] <= after[k]);
        }
    }

    #[test]
    fn instances_mark_their_own_words_at_their_own_bytes() {
        let a = plan_with(70, vec![(4, 8, vec![65])], vec![(0, 2, vec![3])], vec![]);
        let b = plan_with(2, vec![(0, 4, vec![0, 1])], vec![(0, 1, vec![1])], vec![1]);
        let l = CellLayout::new(&[
            PartitionSpec::root(&a),
            PartitionSpec {
                ff_base: 0x100,
                comb_base: 0x200,
                template: Some(0),
                ..PartitionSpec::root(&b)
            },
        ]);
        // `a`: two cell words and their room, 64 shadows of 9 bytes, then 6 more after room.
        let b_word = 32 + (768 + 6 * 9usize).div_ceil(8);
        assert_eq!(l.partitions[1].word_base as usize, b_word);
        assert_eq!(l.partitions[1].cell_words(), b_word..b_word + 1);
        assert_eq!(l.words, b_word + b.buffer_words());
        let bit = b_word as u32 * 64;
        assert_eq!(
            *l.comb_marked,
            vec![(4, 8, vec![65]), (0x200, 0x204, vec![bit, bit + 1])]
        );
        assert_eq!(
            *l.ff_marked,
            vec![(0, 2, vec![3]), (0x100, 0x101, vec![bit + 1])]
        );
        assert_eq!(l.always_run, vec![bit + 1]);
    }
}
