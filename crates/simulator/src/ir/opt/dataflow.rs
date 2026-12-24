//! Dataflow settle planning (on unless `VERYL_DATAFLOW=0`).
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
use crate::ir::big_array::BigArrayFold;
use crate::ir::expression::ProtoExpression;
use crate::ir::statement::ProtoStatement;
use crate::ir::variable::{VarOffset, native_bytes as calc_native_bytes};
use crate::{HashMap, HashSet};

/// `VERYL_DATAFLOW_DIAG=1`, read once: the runtime asks on hot paths.
pub(crate) fn diag() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("VERYL_DATAFLOW_DIAG").as_deref() == Ok("1"))
}

fn bail<T>(why: std::fmt::Arguments) -> Option<T> {
    if diag() {
        eprintln!("[dataflow] declined: {why}");
    }
    None
}

/// On unless `VERYL_DATAFLOW=0`, which leaves every module on the per-chunk
/// settle.  That path exists for debugging: it is far slower and is not what
/// a default run measures, so turning it off warns once.
pub fn enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| {
        let off = std::env::var("VERYL_DATAFLOW").as_deref() == Ok("0");
        if off {
            eprintln!(
                "warning: VERYL_DATAFLOW=0 selects the per-chunk settle, a debugging \
                 fallback: slow and not representative of a default run"
            );
        }
        !off
    })
}

/// Why a module built under `config` with this pass count gets no dataflow
/// settle, judged before planning; `None` when it is planned.
/// `VERYL_DATAFLOW=0` is not a reason here: callers check [`enabled`].
pub(crate) fn decline_reason(
    config: &crate::ir::Config,
    required_comb_passes: usize,
) -> Option<String> {
    if !config.aot_c && !config.use_jit {
        Some("no compiled backend".into())
    } else if config.aot_c && !crate::component::loader::native_loading_supported() {
        Some("native loading unsupported".into())
    } else if config.use_4state && !cells_take_4state(config) {
        Some("4-state".into())
    } else if required_comb_passes > 1 {
        Some(format!("{required_comb_passes} comb passes required"))
    } else {
        None
    }
}

/// Whether the compiled cells carry x and z bits.
pub(crate) fn cells_take_4state(_config: &crate::ir::Config) -> bool {
    #[cfg(not(target_family = "wasm"))]
    return !_config.aot_c && crate::backend::lir::events_enabled();
    #[cfg(target_family = "wasm")]
    false
}

/// Statements a cell may hold before it stops absorbing co-active nodes.
const CELL_CAP_STMTS: u32 = 64;

/// What a cell call costs beyond its statements, in statements: the dirty-bit
/// scan, the call and the boundary compare.
pub(crate) const CELL_CALL_COST: u32 = 24;

/// A byte range and the cells that read it.
pub type Readers = Vec<(u32, u32, Vec<u32>)>;

/// A byte range and the `(word, mask)` of the cells reading it.
type MarkedSpan = (u32, u32, Vec<(u32, u64)>);

#[derive(Clone, Debug, Default, Hash)]
pub struct DataflowPlan {
    /// Statement indices per cell, in execution order.  Cells are numbered
    /// in a topological order: a cell only marks cells after it.
    pub cells: Vec<Vec<u32>>,
    /// Statements a run of each cell executes at most (see `stmt_weight`),
    /// the unit the settle-entry choice weighs work in: an unrolled loop is
    /// one top-level statement.
    pub cell_weight: Vec<u32>,
    /// Comb ranges each cell writes that a later cell reads.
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
    /// Every FF range a cell writes, sorted (checked by `VERYL_DATAFLOW_CHECK`).
    pub written_ff: Vec<(u32, u32)>,
    pub writer_cell: Vec<u32>,
    /// What each cell reads, `(is_ff, start, end)` (diagnostics).
    pub cell_inputs: Vec<Vec<(bool, u32, u32)>>,
}

impl DataflowPlan {
    pub fn words(&self) -> usize {
        self.cells.len().div_ceil(64)
    }

    /// Dirty buffer length in words: the shadow holds every boundary range,
    /// in cell order.
    pub fn buffer_words(&self) -> usize {
        let shadow: usize = self
            .boundary
            .iter()
            .flatten()
            .map(|&(a, b)| (b - a) as usize)
            .sum();
        self.words() + shadow.div_ceil(8)
    }
}

/// One instance of a cell set: where its storage starts and which words of
/// the dirty buffer it owns.  The set's code addresses storage and dirty
/// words relative to these bases.
#[derive(Clone, Debug)]
pub struct Partition {
    /// Index of the compiled set in `CellSpace::sets`; `None` for a
    /// hierarchy template instance, which runs from its class blocks.
    pub set: Option<u32>,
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
    pub set: Option<u32>,
    pub comb_marked: &'a std::sync::Arc<Readers>,
    pub ff_marked: &'a std::sync::Arc<Readers>,
    pub always_run: &'a [u32],
    pub cells: u32,
    pub words: usize,
    pub ff_base: isize,
    pub comb_base: isize,
}

impl<'a> PartitionSpec<'a> {
    /// A dataflow plan run once at the storage origin.
    pub fn root(plan: &'a DataflowPlan, set: u32) -> Self {
        PartitionSpec {
            set: Some(set),
            comb_marked: &plan.comb_marked,
            ff_marked: &plan.ff_marked,
            always_run: &plan.always_run,
            cells: plan.cells.len() as u32,
            words: plan.buffer_words(),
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
                set: spec.set,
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
        }
    }

    /// `comb_marked` with each cell list folded to `(word, mask)` pairs, for
    /// code that marks them at a store.
    pub fn store_marks(&self) -> MarkTable {
        fold_marks(&self.comb_marked)
    }

    /// `store_marks` for FF storage, marked at the log push.
    pub fn ff_store_marks(&self) -> MarkTable {
        fold_marks(&self.ff_marked)
    }

    /// The `h`-th hierarchy template instance's partition.
    pub fn hier_partition(&self, h: usize) -> Option<&Partition> {
        self.partitions.iter().filter(|p| p.set.is_none()).nth(h)
    }

    /// The partitions a dataflow set runs, with that set.
    pub fn set_partitions(&self) -> impl Iterator<Item = (usize, &Partition, u32)> + '_ {
        self.partitions
            .iter()
            .enumerate()
            .filter_map(|(i, p)| p.set.map(|s| (i, p, s)))
    }
}

/// A module's dataflow settle: its compiled cell sets, indexed like the
/// partitions' `set`, and the layout of their instances.  With no set, only
/// hierarchy template instances use the marks.
pub struct CellSpace {
    pub sets: Vec<std::sync::Arc<DataflowRt>>,
    pub layout: CellLayout,
}

impl CellSpace {
    /// The set at the storage origin, which owns the settle's mode.
    pub fn root_set(&self) -> Option<&DataflowRt> {
        self.sets.first().map(|s| &**s)
    }
}

/// Have each root cell mark the template instance cells reading its
/// boundary outputs, as the instances' class runs no longer compare the
/// inputs their parent writes.  The root partition is the layout's first.
pub fn mark_instance_readers(plan: &mut DataflowPlan, layout: &CellLayout) {
    let Some(root) = layout.partitions.first().filter(|p| p.set.is_some()) else {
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

/// `(word, mask)` pairs ORed per word, in first-seen order.  The lists can
/// reach thousands of words (a store into a big array a whole subtree
/// reads), so past a few words the lookup goes through an index.
pub(crate) fn merge_word_masks(pairs: impl IntoIterator<Item = (u32, u64)>) -> Vec<(u32, u64)> {
    const LINEAR_WORDS: usize = 16;
    let mut words: Vec<(u32, u64)> = Vec::new();
    let mut at: Option<HashMap<u32, usize>> = None;
    for (w, m) in pairs {
        let i = match &mut at {
            Some(at) => *at.entry(w).or_insert(words.len()),
            None => words.iter().position(|x| x.0 == w).unwrap_or(words.len()),
        };
        if i == words.len() {
            words.push((w, m));
        } else {
            words[i].1 |= m;
        }
        if at.is_none() && words.len() > LINEAR_WORDS {
            at = Some(words.iter().enumerate().map(|(i, x)| (x.0, i)).collect());
        }
    }
    words
}

fn add_word_mask(list: &mut Vec<(u32, u64)>, w: u32, m: u64) {
    match list.iter_mut().find(|x| x.0 == w) {
        Some(x) => x.1 |= m,
        None => list.push((w, m)),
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
        for w in cuts.windows(2) {
            let (lo, hi) = (w[0], w[1]);
            let mut cells: Vec<u32> = cluster
                .iter()
                .filter(|r| r.0 <= lo && hi <= r.1)
                .flat_map(|r| r.2.iter().copied())
                .collect();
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
    reader: &ProtoStatement,
    writers: impl Iterator<Item = &'a ProtoStatement>,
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
fn value_range(e: &ProtoExpression) -> Option<ValueRange> {
    use crate::ir::Op;
    let fits = |hi: u128, w: usize| w >= 128 || hi >> w == 0;
    let full = |w: usize| (w < 128).then(|| (0, (1u128 << w) - 1));
    let signed = |e: &ProtoExpression| match e {
        ProtoExpression::Resize {
            expr_context,
            sign_extend,
            ..
        } => expr_context.signed || *sign_extend,
        ProtoExpression::Variable { expr_context, .. }
        | ProtoExpression::Value { expr_context, .. }
        | ProtoExpression::Unary { expr_context, .. }
        | ProtoExpression::Binary { expr_context, .. }
        | ProtoExpression::Concatenation { expr_context, .. }
        | ProtoExpression::Ternary { expr_context, .. }
        | ProtoExpression::DynamicVariable { expr_context, .. }
        | ProtoExpression::StringBytes { expr_context, .. }
        | ProtoExpression::String { expr_context, .. } => expr_context.signed,
        ProtoExpression::HierVariable(_) => true,
    };
    let boolean = Some((0, 1));
    match e {
        // A width-0 literal such as `'1` is filled to its context width when
        // evaluated, so its stored payload is not its value.
        ProtoExpression::Value { value, .. } if value.width() == 0 => None,
        ProtoExpression::Value { value, .. } => value.to_u64().map(|v| (v as u128, v as u128)),
        ProtoExpression::Variable {
            dynamic_select: None,
            width,
            expr_context,
            ..
        } if !expr_context.signed => full(*width),
        ProtoExpression::Unary {
            op: Op::LogicNot, ..
        } => boolean,
        ProtoExpression::Resize { x, width, .. } if !signed(e) => {
            let (lo, hi) = value_range(x)?;
            if fits(hi, *width) {
                Some((lo, hi))
            } else {
                full(*width)
            }
        }
        ProtoExpression::Binary {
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
        ProtoExpression::Ternary {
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
fn expr_read_bits(e: &ProtoExpression, out: &mut Reads) -> bool {
    match e {
        ProtoExpression::Value { .. } => true,
        ProtoExpression::Variable {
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
        ProtoExpression::DynamicVariable {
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
        ProtoExpression::Resize { x, width, .. } if *width > 0 && *width < x.width() => {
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
        ProtoExpression::Unary { x, .. } | ProtoExpression::Resize { x, .. } => {
            expr_read_bits(x, out)
        }
        ProtoExpression::StringBytes {
            x, dynamic_select, ..
        } => {
            expr_read_bits(x, out)
                && dynamic_select
                    .as_ref()
                    .is_none_or(|d| expr_read_bits(&d.index_expr, out))
        }
        ProtoExpression::String { op, .. } => op.children().all(|x| expr_read_bits(x, out)),
        ProtoExpression::Binary { x, y, .. } => expr_read_bits(x, out) && expr_read_bits(y, out),
        ProtoExpression::Ternary {
            cond,
            true_expr,
            false_expr,
            ..
        } => {
            expr_read_bits(cond, out)
                && expr_read_bits(true_expr, out)
                && expr_read_bits(false_expr, out)
        }
        ProtoExpression::Concatenation { elements, .. } => {
            elements.iter().all(|(e, _, _)| expr_read_bits(e, out))
        }
        ProtoExpression::HierVariable(_) => false,
    }
}

/// `expr_read_bits` over every expression `s` evaluates.
fn read_bits(s: &ProtoStatement, out: &mut Reads) -> bool {
    match s {
        ProtoStatement::Assign(x) => {
            expr_read_bits(&x.expr, out)
                && x.dynamic_select
                    .as_ref()
                    .is_none_or(|d| expr_read_bits(&d.index_expr, out))
        }
        ProtoStatement::AssignDynamic(x) => {
            expr_read_bits(&x.expr, out)
                && expr_read_bits(&x.dst_index_expr, out)
                && x.dynamic_select
                    .as_ref()
                    .is_none_or(|d| expr_read_bits(&d.index_expr, out))
        }
        ProtoStatement::If(x) => {
            x.cond.as_ref().is_none_or(|c| expr_read_bits(c, out))
                && x.true_side
                    .iter()
                    .chain(x.false_side.iter())
                    .all(|s| read_bits(s, out))
        }
        ProtoStatement::Case(x) => {
            x.arms
                .iter()
                .all(|a| expr_read_bits(&a.cond, out) && a.body.iter().all(|s| read_bits(s, out)))
                && x.default.iter().all(|s| read_bits(s, out))
        }
        ProtoStatement::SequentialBlock(b) => b.iter().all(|s| read_bits(s, out)),
        ProtoStatement::Break => true,
        _ => false,
    }
}

/// The `[lo, hi]` bit ranges of a whole-variable assign that can change: a
/// concatenation element copying the destination's own bits back to where
/// they sit, as in `x = {x[7:4], y}`, leaves those bits as they were.
fn changed_bits(
    x: &crate::ir::statement::ProtoAssignStatement,
    lo: usize,
    hi: usize,
) -> Vec<(usize, usize)> {
    let whole = vec![(lo, hi)];
    if x.select.is_some() || x.dynamic_select.is_some() || x.rhs_select.is_some() {
        return whole;
    }
    let ProtoExpression::Concatenation { elements, .. } = &x.expr else {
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
            && let ProtoExpression::Variable {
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
fn write_bits(s: &ProtoStatement, out: &mut Vec<(VarOffset, usize, usize)>) -> bool {
    match s {
        ProtoStatement::Assign(x) => {
            let (hi, lo) = x.select.unwrap_or((x.dst_width.max(1) - 1, 0));
            for (l, h) in changed_bits(x, lo, hi) {
                out.push((x.dst, l, h));
            }
            true
        }
        ProtoStatement::If(x) => x
            .true_side
            .iter()
            .chain(x.false_side.iter())
            .all(|s| write_bits(s, out)),
        ProtoStatement::Case(x) => x
            .arms
            .iter()
            .flat_map(|a| a.body.iter())
            .chain(x.default.iter())
            .all(|s| write_bits(s, out)),
        ProtoStatement::For(x) => {
            out.push((x.var_offset, 0, x.var_native_bytes.max(1) * 8 - 1));
            x.body.iter().all(|s| write_bits(s, out))
        }
        ProtoStatement::SequentialBlock(b) => b.iter().all(|s| write_bits(s, out)),
        ProtoStatement::SystemFunctionCall(_) | ProtoStatement::Break => true,
        _ => false,
    }
}

/// The storage of every loop variable in `s`, which the loop stores at each
/// iteration and the offset gathers do not report.
pub fn loop_vars(s: &ProtoStatement, out: &mut Vec<VarOffset>) {
    match s {
        ProtoStatement::For(x) => {
            out.push(x.var_offset);
            x.body.iter().for_each(|s| loop_vars(s, out));
        }
        ProtoStatement::If(x) => x
            .true_side
            .iter()
            .chain(x.false_side.iter())
            .for_each(|s| loop_vars(s, out)),
        ProtoStatement::Case(x) => x
            .arms
            .iter()
            .flat_map(|a| a.body.iter())
            .chain(x.default.iter())
            .for_each(|s| loop_vars(s, out)),
        ProtoStatement::SequentialBlock(b) => b.iter().for_each(|s| loop_vars(s, out)),
        _ => {}
    }
}

/// Side effects a cell can carry by running every settle: output, checks and
/// `$finish`, none of which writes state the plan would have to track.
fn output_effects_only(s: &ProtoStatement) -> bool {
    use crate::ir::statement::ProtoSystemFunctionCall;
    match s {
        ProtoStatement::Assign(_) | ProtoStatement::AssignDynamic(_) | ProtoStatement::Break => {
            true
        }
        ProtoStatement::If(x) => x
            .true_side
            .iter()
            .chain(x.false_side.iter())
            .all(output_effects_only),
        ProtoStatement::Case(x) => x
            .arms
            .iter()
            .flat_map(|a| a.body.iter())
            .chain(x.default.iter())
            .all(output_effects_only),
        ProtoStatement::For(x) => x.body.iter().all(output_effects_only),
        ProtoStatement::SequentialBlock(b) => b.iter().all(output_effects_only),
        ProtoStatement::SystemFunctionCall(f) => {
            !matches!(f, ProtoSystemFunctionCall::Readmemh { .. })
        }
        // A template class runs its own cells, which skip what nothing
        // marked, so the cell holding it runs at every settle.
        ProtoStatement::CompiledBlock(cb) => cb.hier.is_some(),
        _ => false,
    }
}

/// A hierarchy class block's instance: its template's cells and comb base.
fn hier_instance(s: &ProtoStatement) -> Option<(usize, isize)> {
    match s {
        ProtoStatement::CompiledBlock(cb) => cb.hier.as_ref().map(|h| {
            (
                std::sync::Arc::as_ptr(&h.cells) as usize,
                cb.comb_delta_bytes,
            )
        }),
        _ => None,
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
fn stmt_io(stmts: &[ProtoStatement], inputs: &OwnerInputs) -> Option<Vec<StmtIo>> {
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
        if let (Some(key), ProtoStatement::CompiledBlock(cb)) = (hier_instance(s), s) {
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
            (Some(key), ProtoStatement::CompiledBlock(cb)) => {
                let own = &instance_writes[&key];
                ins.extend(cb.input_offsets.iter().filter(|o| !own.contains(o)));
                outs.extend(cb.output_offsets.iter().copied());
            }
            _ => {
                s.gather_variable_offsets_expanded(&fold, &mut ins, &mut outs);
                loop_vars(s, &mut outs);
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

fn splitmix(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

/// Statements one run of `s` executes at most: a branch counts its longest
/// arm, an unrolled loop every statement in it.  A template call counts as
/// one, which undercounts it under the whole-settle entry, where it runs every
/// cell of the template.
fn stmt_weight(s: &ProtoStatement) -> u32 {
    let sum = |b: &[ProtoStatement]| b.iter().map(stmt_weight).sum::<u32>();
    match s {
        ProtoStatement::For(x) => 1 + sum(&x.body),
        ProtoStatement::If(x) => 1 + sum(&x.true_side).max(sum(&x.false_side)),
        ProtoStatement::Case(x) => {
            1 + x
                .arms
                .iter()
                .map(|a| sum(&a.body))
                .fold(sum(&x.default), u32::max)
        }
        ProtoStatement::SequentialBlock(b) => sum(b),
        ProtoStatement::CompiledBlock(cb) if cb.hier.is_none() => sum(&cb.original_stmts).max(1),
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
pub fn plan(stmts: &[ProtoStatement], inputs: &OwnerInputs) -> Option<DataflowPlan> {
    let n = stmts.len();
    if n == 0 {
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
    // Effects keep their schedule order.
    let effects: Vec<usize> = (0..n).filter(|&i| io[i].effect).collect();
    for p in effects.windows(2) {
        let (u, v) = (node[p[0]], node[p[1]]);
        if u != v {
            adj[u as usize].push(v);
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
    // class calls wait until nothing else is ready: calls with nothing
    // between them that marks one of them run as one batch.
    use std::cmp::Reverse;
    use std::collections::BinaryHeap;
    type Ready = BinaryHeap<Reverse<(u32, u32)>>;
    let mut c_call = vec![false; nc];
    for (i, s) in stmts.iter().enumerate() {
        if hier_instance(s).is_some() {
            c_call[comp[i] as usize] = true;
        }
    }
    let mut any: Ready = BinaryHeap::new();
    let mut calls: Ready = BinaryHeap::new();
    let mut by_sig: HashMap<u64, Ready> = HashMap::default();
    let mut done = vec![false; nc];
    let make_ready = |c: usize,
                      sig: &mut [u64],
                      any: &mut Ready,
                      calls: &mut Ready,
                      by_sig: &mut HashMap<u64, Ready>| {
        sig[c] = signature(c, sig);
        let entry = Reverse((cfirst[c], c as u32));
        if c_call[c] {
            calls.push(entry);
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
            .or_else(|| pop_live(&mut calls, &done));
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
    let ncells = cell_size.len();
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
    let comb_marked = std::sync::Arc::new(finish(comb_out));
    let ff_marked = std::sync::Arc::new(finish(ff_out));

    let mut spans_of: Vec<Vec<MarkedSpan>> = vec![Vec::new(); ncells];
    let mut consumers: Vec<Vec<(u32, u64)>> = vec![Vec::new(); ncells];
    let mut mark_always = vec![false; ncells];
    let spans = comb_readers
        .iter()
        .map(|r| (false, r))
        .chain(ff_readers.iter().map(|r| (true, r)));
    for (is_ff, (a, b, readers)) in spans {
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
        let mut merged: Vec<MarkedSpan> = Vec::with_capacity(spans.len());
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
    let cell_weight = cells
        .iter()
        .map(|c| c.iter().map(|&i| weight[i as usize]).sum())
        .collect();
    Some(DataflowPlan {
        cells,
        cell_weight,
        boundary,
        consumers,
        range_consumers,
        mark_always,
        written_ff,
        always_run,
        comb_readers,
        comb_marked,
        ff_marked,
        written,
        writer_cell,
        cell_inputs,
    })
}

/// A planned dataflow settle and its compiled module.
pub struct DataflowRt {
    pub plan: DataflowPlan,
    /// Empty until the `.so` lands, and for good without AOT-C.
    #[cfg(not(target_family = "wasm"))]
    pub cell: crate::backend::aot_c::emit::AotCell,
    /// `(offset, bytes)` kept in C locals, never stored to the buffer.
    pub localized: Vec<(isize, usize)>,
    /// The same cells compiled by Cranelift, run while `cell` is empty.
    #[cfg(not(target_family = "wasm"))]
    pub jit: Option<DataflowJit>,
    /// No `.so` is coming: the Cranelift cells are the settle, not a stopgap.
    pub jit_only: bool,
}

/// One Cranelift function per cell, indexed like `DataflowPlan::cells`.
#[cfg(not(target_family = "wasm"))]
pub struct DataflowJit {
    /// `None` for a cell Cranelift could not compile; `interp` holds it.
    /// Called through `call_cell`, not directly.
    pub funcs: Vec<Option<crate::FuncPtr>>,
    /// The cells the dispatcher interprets, with their statements.
    pub interp: Vec<(usize, Vec<ProtoStatement>)>,
    /// `(offset, bytes)` the cells keep in registers, never stored.
    pub localized: Vec<(isize, usize)>,
    /// The whole settle loop over `table`, when every cell compiled.
    pub dispatch: Option<crate::FuncPtr>,
    whole: WholeSettle,
    _table: Box<[crate::FuncPtr]>,
    _keepalive: Vec<memmap2::Mmap>,
}

/// All cells one after another for the whole-settle mode, compiled when
/// something first asks for them.
#[cfg(not(target_family = "wasm"))]
struct WholeSettle {
    stmts: std::sync::Arc<Vec<ProtoStatement>>,
    config: crate::ir::Config,
    /// Per cell, the ranges it keeps in registers.
    locals: Vec<Vec<(isize, usize)>>,
    key: Option<crate::backend::code_cache::Key>,
    code: std::sync::OnceLock<Option<WholeCode>>,
}

#[cfg(not(target_family = "wasm"))]
struct WholeCode {
    funcs: Vec<crate::FuncPtr>,
    _keepalive: Vec<memmap2::Mmap>,
}

#[cfg(not(target_family = "wasm"))]
impl DataflowJit {
    /// The functions that run every cell of `plan` in order, without marks.
    pub fn whole(&self, plan: &DataflowPlan) -> Option<&[crate::FuncPtr]> {
        let code = self.whole.code.get_or_init(|| self.whole.compile(plan));
        code.as_ref().map(|c| &c.funcs[..])
    }
}

#[cfg(not(target_family = "wasm"))]
impl WholeSettle {
    fn compile(&self, plan: &DataflowPlan) -> Option<WholeCode> {
        if !crate::backend::lir::events_enabled() {
            return None;
        }
        // Whole cells only: what a cell leaves to others has to be stored.
        type Part = (Vec<ProtoStatement>, Vec<(isize, usize)>);
        let mut parts: Vec<Part> = Vec::new();
        let most = crate::ir::module::jit_chunk_size();
        for (cell, locals) in plan.cells.iter().zip(&self.locals) {
            let fits = |p: &Part| p.0.len() + cell.len() <= most;
            if !parts.last().is_some_and(fits) {
                parts.push(Default::default());
            }
            let (body, dead) = parts.last_mut()?;
            body.extend(cell.iter().map(|&i| self.stmts[i as usize].clone()));
            dead.extend(locals);
        }
        let mut code = WholeCode {
            funcs: Vec::new(),
            _keepalive: Vec::new(),
        };
        use crate::backend::{code_cache, cranelift::runtime};
        let four = self.config.use_4state;
        parts.retain(|p| !p.0.is_empty());
        let found = self.key.and_then(code_cache::load);
        let kept = found.and_then(|c| c.into_iter().collect::<Option<Vec<_>>>());
        let codes = match kept {
            Some(c) if c.len() == parts.len() => c,
            _ => {
                let made = parts.iter().map(|(b, d)| runtime::word_settle(b, d, four));
                let made = made.collect::<Option<Vec<_>>>()?;
                if let Some(key) = self.key {
                    code_cache::save(key, &made.iter().map(Some).collect::<Vec<_>>());
                }
                made
            }
        };
        for (c, (body, _)) in codes.iter().zip(&parts) {
            let (f, keep) = runtime::place_words(c, &[], body)?;
            code.funcs.push(f);
            code._keepalive.extend(keep);
        }
        Some(code)
    }
}

/// Compile every cell with Cranelift, in parallel, to run until the `.so`
/// lands.
#[cfg(not(target_family = "wasm"))]
pub fn compile_jit(
    config: &crate::ir::Config,
    all: &std::sync::Arc<Vec<ProtoStatement>>,
    plan: &DataflowPlan,
    localize: Option<&crate::backend::LocalizeInfo>,
) -> Option<DataflowJit> {
    let stmts = &all[..];
    use crate::backend::code_cache;
    use crate::backend::cranelift::runtime::{
        CellWatch, PERFMAP_CELL, build_cell_binary, place_words, word_cell,
    };
    let t = std::time::Instant::now();
    let n = plan.cells.len();
    let locals: Vec<Vec<(isize, usize)>> = match localize {
        Some(info) if crate::backend::native::cell_locals() => {
            crate::backend::aot_c::emit::dataflow_cell_locals(stmts, plan, info)
        }
        _ => vec![Vec::new(); n],
    };
    let locals = &locals;
    // Where each comparing cell's range shadows start, as the AOT-C settle
    // lays them out past the dirty words.
    let shadows: Vec<Option<u32>> = {
        let mut at = (plan.words() * 8) as u32;
        (0..n)
            .map(|k| {
                let b = &plan.boundary[k];
                if b.is_empty() || plan.mark_always[k] {
                    return None;
                }
                let here = at;
                at += b.iter().map(|&(a, e)| e - a).sum::<u32>();
                Some(here)
            })
            .collect()
    };
    let shadows = &shadows;
    let body = |k: usize| -> Vec<ProtoStatement> {
        plan.cells[k]
            .iter()
            .map(|&i| stmts[i as usize].clone())
            .collect()
    };
    let threads = std::thread::available_parallelism()
        .map_or(1, |p| p.get())
        .clamp(1, 8);
    let per = n.div_ceil(threads).max(1);
    enum Compiled {
        Code(crate::backend::native::Code),
        Placed(crate::FuncPtr, Option<memmap2::Mmap>),
        No,
    }
    let key = code_cache::key("cells", stmts, (plan, locals, config.use_4state));
    let found = key.and_then(code_cache::load).filter(|c| c.len() == n);
    let hit = found.is_some();
    let kept = found.map(|c| {
        c.into_iter()
            .map(|c| c.map_or(Compiled::No, Compiled::Code))
            .collect()
    });
    let results: Vec<Compiled> = kept.unwrap_or_else(|| {
        std::thread::scope(|sc| {
            let handles: Vec<_> = (0..n)
                .step_by(per)
                .map(|lo| {
                    std::thread::Builder::new()
                        .stack_size(crate::IR_WALK_STACK_BYTES)
                        .spawn_scoped(sc, move || {
                            (lo..(lo + per).min(n))
                                .map(|k| {
                                    let watch = CellWatch {
                                        boundary: &plan.boundary[k],
                                        consumers: &plan.consumers[k],
                                        always: plan.mark_always[k],
                                        shadow: shadows[k]
                                            .filter(|_| crate::backend::native::enabled())
                                            .map(|at| {
                                                let r = plan.range_consumers.get(k);
                                                (r.map_or(&[][..], |v| v.as_slice()), at)
                                            }),
                                        own:
                                            crate::backend::cranelift::runtime::cells_return_marks()
                                                .then_some((k / 64) as u32),
                                    };
                                    crate::backend::native::census::record(
                                        &format!("k{k}of{n}"),
                                        &body(k),
                                    );
                                    if let Some(c) = word_cell(config, &body(k), &watch, &locals[k])
                                    {
                                        return Compiled::Code(c);
                                    }
                                    PERFMAP_CELL.with(|c| c.set(Some((k, n))));
                                    let r = build_cell_binary(config, body(k), &watch, &locals[k]);
                                    PERFMAP_CELL.with(|c| c.set(None));
                                    r.map_or(Compiled::No, |(f, m)| Compiled::Placed(f, m))
                                })
                                .collect::<Vec<Compiled>>()
                        })
                })
                .collect();
            handles
                .into_iter()
                .flat_map(|h| h.ok().and_then(|h| h.join().ok()).unwrap_or_default())
                .collect()
        })
    });
    if results.len() != n {
        return None;
    }
    let placed = |c: &Compiled| matches!(c, Compiled::Placed(..));
    if let Some(key) = key.filter(|_| !hit && !results.iter().any(placed)) {
        let codes = results.iter().map(|c| match c {
            Compiled::Code(c) => Some(c),
            _ => None,
        });
        code_cache::save(key, &codes.collect::<Vec<_>>());
    }
    let mut funcs = Vec::with_capacity(n);
    let mut interp = Vec::new();
    let mut keep = Vec::new();
    for (k, r) in results.into_iter().enumerate() {
        let r = match r {
            Compiled::Code(c) => {
                PERFMAP_CELL.with(|c| c.set(Some((k, n))));
                let r = place_words(&c, &[], &body(k));
                PERFMAP_CELL.with(|c| c.set(None));
                r
            }
            Compiled::Placed(f, m) => Some((f, m)),
            Compiled::No => None,
        };
        match r {
            Some((f, m)) => {
                funcs.push(Some(f));
                keep.extend(m);
            }
            None => {
                funcs.push(None);
                interp.push((k, body(k)));
            }
        }
    }
    if diag() {
        eprintln!(
            "[dataflow] jit: {n} cells in {:.2} s, {} interpreted",
            t.elapsed().as_secs_f64(),
            interp.len()
        );
    }
    // An interpreted cell stores everything.
    let mut localized: Vec<(isize, usize)> = locals
        .iter()
        .enumerate()
        .filter(|(k, _)| funcs[*k].is_some())
        .flat_map(|(_, l)| l)
        .map(|&(at, nb)| (at, crate::ir::value_size(nb, config.use_4state)))
        .collect();
    localized.sort_unstable();
    let table: Box<[crate::FuncPtr]> = if interp.is_empty() && n > 0 {
        funcs.iter().flatten().copied().collect()
    } else {
        Box::new([])
    };
    let dispatch = if table.is_empty() {
        None
    } else {
        crate::backend::cranelift::runtime::build_cell_dispatcher(&table).map(|(f, m)| {
            keep.extend(m);
            f
        })
    };
    Some(DataflowJit {
        funcs,
        interp,
        localized,
        dispatch,
        whole: WholeSettle {
            stmts: all.clone(),
            config: config.clone(),
            // An interpreted cell reads what the others leave it.
            locals: match table.is_empty() {
                true => vec![Vec::new(); n],
                false => locals.clone(),
            },
            key: key.filter(|_| !table.is_empty()).map(|k| k.also("whole")),
            code: Default::default(),
        },
        _table: table,
        _keepalive: keep,
    })
}

/// Dataflow settles by the comb pipeline's structural key: a module converted
/// again (another test, another instance) reuses the plan and the compile.
#[cfg(not(target_family = "wasm"))]
static CACHE: std::sync::Mutex<Option<HashMap<u128, CacheSlot>>> = std::sync::Mutex::new(None);
#[cfg(not(target_family = "wasm"))]
static CACHE_READY: std::sync::Condvar = std::sync::Condvar::new();

#[cfg(not(target_family = "wasm"))]
enum CacheSlot {
    /// A build holds the `CacheClaim`; tests needing the same settle wait.
    Computing,
    Done(std::sync::Arc<DataflowRt>),
    /// The claimant produced no settle; each build now decides for itself.
    Abandoned,
}

/// Held by the build planning and compiling a settle until `cache_put`.
#[cfg(not(target_family = "wasm"))]
pub struct CacheClaim {
    key: u128,
}

#[cfg(not(target_family = "wasm"))]
impl Drop for CacheClaim {
    fn drop(&mut self) {
        if let Ok(mut c) = CACHE.lock()
            && let Some(slot) = c.as_mut().and_then(|m| m.get_mut(&self.key))
            && matches!(slot, CacheSlot::Computing)
        {
            *slot = CacheSlot::Abandoned;
            CACHE_READY.notify_all();
        }
    }
}

/// The `CACHE` key: the comb pipeline's key pins the statements and the plan,
/// so this adds what the compile reads besides them.  The cache outlives a
/// build session, so it sees every config a process builds with.
#[cfg(not(target_family = "wasm"))]
pub fn cache_key(
    comb_key: u128,
    config: &crate::ir::Config,
    localize: Option<&crate::backend::LocalizeInfo>,
) -> u128 {
    use std::hash::{Hash, Hasher};
    let mut h = std::collections::hash_map::DefaultHasher::new();
    // An async cell lands later, with Cranelift cells built to bridge the gap.
    config.aot_c_async.hash(&mut h);
    config.aot_c.hash(&mut h);
    // The FF layout the plan's FF spans and next-slot aliases come from.
    config.disable_ff_opt.hash(&mut h);
    // A dump comes from the compile that asked for it.
    config.dump_cranelift.hash(&mut h);
    config.dump_asm.hash(&mut h);
    // The bytes the emitter may keep in C locals.
    localize
        .map(|(block, ranges)| {
            let mut block: Vec<isize> = block.iter().copied().collect();
            block.sort_unstable();
            (block, ranges)
        })
        .hash(&mut h);
    comb_key ^ u128::from(h.finish())
}

/// The settle another build stored under `key`, waiting for one in flight.
/// `Err` carries the claim to compute it, or `None` when an earlier claimant
/// gave up and the caller must decide alone.
#[cfg(not(target_family = "wasm"))]
pub fn cache_get(key: u128) -> Result<std::sync::Arc<DataflowRt>, Option<CacheClaim>> {
    let Ok(mut c) = CACHE.lock() else {
        return Err(None);
    };
    loop {
        match c.get_or_insert_with(HashMap::default).get(&key) {
            Some(CacheSlot::Done(rt)) => return Ok(std::sync::Arc::clone(rt)),
            Some(CacheSlot::Abandoned) => return Err(None),
            Some(CacheSlot::Computing) => match CACHE_READY.wait(c) {
                Ok(g) => c = g,
                Err(_) => return Err(None),
            },
            None => {
                c.as_mut().unwrap().insert(key, CacheSlot::Computing);
                return Err(Some(CacheClaim { key }));
            }
        }
    }
}

/// Forget every settle `cache_put` kept, so the next build compiles again.
#[cfg(not(target_family = "wasm"))]
pub(crate) fn cache_clear() {
    if let Ok(mut c) = CACHE.lock() {
        *c = None;
    }
}

#[cfg(not(target_family = "wasm"))]
pub fn cache_put(key: u128, rt: std::sync::Arc<DataflowRt>) {
    if let Ok(mut c) = CACHE.lock() {
        c.get_or_insert_with(HashMap::default)
            .insert(key, CacheSlot::Done(rt));
        CACHE_READY.notify_all();
    }
}

/// A byte range `[lo, hi)` with the `(word, mask)` dirty bits of the cells
/// reading it.
pub type MarkSpan = (u32, u32, Vec<(u32, u64)>);
/// Mark spans sorted by start.
pub type MarkTable = Vec<MarkSpan>;

/// The marks event code sets: at comb stores, and at FF log pushes whose
/// value differs from the current one.
#[derive(Hash)]
pub struct EventMarks {
    pub comb: MarkTable,
    pub ff: MarkTable,
}

pub type StoreMarks = std::sync::Arc<EventMarks>;

/// The comb range a store statement can write, or `None` for anything else.
pub fn store_span(stmt: &ProtoStatement) -> Option<(u32, u32)> {
    match stmt {
        ProtoStatement::Assign(a) => match a.dst {
            VarOffset::Comb(off) if off >= 0 => Some((off as u32, off as u32 + 1)),
            _ => None,
        },
        ProtoStatement::AssignDynamic(a) => match a.dst_base {
            VarOffset::Comb(base) if base >= 0 => {
                let nb = crate::ir::native_bytes(a.dst_width).max(1);
                let (lo, hi) = crate::ir::strided_span(base, a.dst_stride, a.dst_num_elements, nb)?;
                Some((u32::try_from(lo.max(0)).ok()?, u32::try_from(hi).ok()?))
            }
            _ => None,
        },
        _ => None,
    }
}

/// The marked ranges `[lo, hi)` overlaps: their combined span and the dirty
/// bits of all of them.  `None` when it overlaps none.
pub fn store_hits(marks: &StoreMarks, lo: u32, hi: u32) -> Option<MarkSpan> {
    table_hits(&marks.comb, lo, hi)
}

/// `store_hits` for the FF bytes `[lo, hi)` a log push writes.
pub fn ff_push_hits(marks: &StoreMarks, lo: u32, hi: u32) -> Option<MarkSpan> {
    table_hits(&marks.ff, lo, hi)
}

fn table_hits(table: &MarkTable, lo: u32, hi: u32) -> Option<MarkSpan> {
    let first = table.partition_point(|t| t.1 <= lo);
    let hit: Vec<&MarkSpan> = table[first..].iter().take_while(|t| t.0 < hi).collect();
    let (a, b) = (hit.first()?.0, hit.last()?.1);
    let words = merge_word_masks(hit.iter().flat_map(|(_, _, c)| c.iter().copied()));
    Some((a, b, words))
}

/// Does `stmt` write a marked comb byte anywhere inside it?
pub fn writes_marked(stmt: &ProtoStatement, marks: &StoreMarks) -> bool {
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

/// Does `stmt` write FF storage, or run code compiled without the marks (a
/// `CompiledBlock` reused from another instance)?  The Cranelift event codegen
/// marks the FF pushes it emits itself, nothing else.
pub fn writes_ff_unmarked(stmt: &ProtoStatement) -> bool {
    if matches!(stmt, ProtoStatement::CompiledBlock(_)) {
        return true;
    }
    let (mut ins, mut outs) = (Vec::new(), Vec::new());
    stmt.gather_variable_offsets(&mut ins, &mut outs);
    outs.iter().any(|o| o.is_ff())
}

/// Does `s` contain a statement matching `leaf`?
fn contains(s: &ProtoStatement, leaf: &dyn Fn(&ProtoStatement) -> bool) -> bool {
    leaf(s)
        || match s {
            ProtoStatement::If(x) => x
                .true_side
                .iter()
                .chain(x.false_side.iter())
                .any(|s| contains(s, leaf)),
            ProtoStatement::Case(x) => x
                .arms
                .iter()
                .flat_map(|a| a.body.iter())
                .chain(x.default.iter())
                .any(|s| contains(s, leaf)),
            ProtoStatement::For(x) => x.body.iter().any(|s| contains(s, leaf)),
            ProtoStatement::SequentialBlock(v) => v.iter().any(|s| contains(s, leaf)),
            ProtoStatement::CompiledBlock(x) => x.originals().iter().any(|s| contains(s, leaf)),
            _ => false,
        }
}

/// `$readmemh` stores its elements directly, with no mark and no log push,
/// and `gather_variable_offsets` reports none of them.
fn is_readmemh(s: &ProtoStatement) -> bool {
    matches!(
        s,
        ProtoStatement::SystemFunctionCall(crate::ir::ProtoSystemFunctionCall::Readmemh { .. })
    )
}

/// Are all of `stmts`' FF writes log pushes the Cranelift event codegen marks?
pub fn ff_pushes_all_marked(stmts: &[ProtoStatement]) -> bool {
    !stmts.iter().any(|s| {
        contains(s, &|s| {
            matches!(s, ProtoStatement::CompiledBlock(_)) || is_readmemh(s)
        })
    })
}

/// Are all of `stmts`' marked comb writes stores that the Cranelift event
/// codegen wraps with a mark?
pub fn stores_all_marked(stmts: &[ProtoStatement], marks: &StoreMarks) -> bool {
    if stmts.iter().any(|s| contains(s, &is_readmemh)) {
        return false;
    }
    stmts.iter().all(|s| match s {
        ProtoStatement::Assign(_) | ProtoStatement::AssignDynamic(_) => {
            store_span(s).is_some() || !writes_marked(s, marks)
        }
        ProtoStatement::If(x) => {
            stores_all_marked(&x.true_side, marks) && stores_all_marked(&x.false_side, marks)
        }
        ProtoStatement::Case(x) => {
            x.arms.iter().all(|a| stores_all_marked(&a.body, marks))
                && stores_all_marked(&x.default, marks)
        }
        ProtoStatement::SequentialBlock(v) => stores_all_marked(v, marks),
        // The body's stores are marked one by one; the loop variable is
        // written without a mark.
        ProtoStatement::For(x) => {
            let var_marked = match x.var_offset {
                VarOffset::Comb(off) if off >= 0 => {
                    store_hits(marks, off as u32, off as u32 + 1).is_some()
                }
                VarOffset::Comb(_) => true,
                VarOffset::Ff(_) => false,
            };
            !var_marked && stores_all_marked(&x.body, marks)
        }
        _ => !writes_marked(s, marks),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::opt::owners::FfOwner;
    use crate::ir::{ExpressionContext, ProtoAssignDynamicStatement, ProtoAssignStatement};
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

    fn dynamic_store(base: isize, stride: isize, n: usize, width: usize) -> ProtoStatement {
        let index = ProtoExpression::Value {
            value: Value::U64(ValueU64 {
                payload: 0,
                mask_xz: 0,
                width: 8,
                signed: false,
            }),
            width: 8,
            expr_context: ExpressionContext {
                width: 8,
                signed: false,
            },
        };
        ProtoStatement::AssignDynamic(Box::new(ProtoAssignDynamicStatement {
            dst_base: VarOffset::Comb(base),
            dst_stride: stride,
            dst_num_elements: n,
            dst_index_expr: index.clone(),
            dst_width: width,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: index,
            dst_ff_current_base_offset: -1,
            comb_direct: false,
        }))
    }

    #[test]
    fn store_span_covers_every_element_for_either_stride() {
        // Four 2-byte elements, element 0 at 0x20.
        assert_eq!(
            store_span(&dynamic_store(0x20, 2, 4, 16)),
            Some((0x20, 0x28))
        );
        assert_eq!(
            store_span(&dynamic_store(0x20, -2, 4, 16)),
            Some((0x1a, 0x22))
        );
        // Elements padded apart: the span ends at the last element's bytes.
        assert_eq!(
            store_span(&dynamic_store(0x20, 8, 3, 32)),
            Some((0x20, 0x34))
        );
        assert_eq!(
            store_span(&dynamic_store(0x20, -8, 3, 32)),
            Some((0x10, 0x24))
        );
        assert_eq!(
            store_span(&dynamic_store(0x20, -2, 1, 16)),
            Some((0x20, 0x22))
        );
    }

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn cache_key_tells_compile_configs_apart() {
        let base = crate::ir::Config::default();
        let key = |config: &crate::ir::Config, localize| cache_key(7, config, localize);
        let block: crate::backend::LocalizeInfo = ([4, 12].into_iter().collect(), vec![]);
        let same: crate::backend::LocalizeInfo = ([12, 4].into_iter().collect(), vec![]);
        let other: crate::backend::LocalizeInfo = ([4].into_iter().collect(), vec![]);
        assert_eq!(key(&base, None), key(&base.clone(), None));
        assert_eq!(key(&base, Some(&block)), key(&base, Some(&same)));
        assert_ne!(key(&base, Some(&block)), key(&base, Some(&other)));
        assert_ne!(key(&base, None), key(&base, Some(&block)));
        for config in [
            crate::ir::Config {
                aot_c_async: true,
                ..base.clone()
            },
            crate::ir::Config {
                disable_ff_opt: true,
                ..base.clone()
            },
        ] {
            assert_ne!(key(&base, None), key(&config, None), "{config:?}");
        }
    }

    #[test]
    fn strided_span_is_symmetric_in_the_stride_sign() {
        assert_eq!(crate::ir::strided_span(100, 4, 5, 4), Some((100, 120)));
        assert_eq!(crate::ir::strided_span(100, -4, 5, 4), Some((84, 104)));
        assert_eq!(crate::ir::strided_span(100, 4, 0, 4), Some((100, 104)));
        assert_eq!(crate::ir::strided_span(0, isize::MAX, 3, 1), None);
    }

    fn cvar(off: isize) -> ProtoExpression {
        ProtoExpression::Variable {
            var_offset: VarOffset::Comb(off),
            select: None,
            dynamic_select: None,
            width: 8,
            var_full_width: 8,
            expr_context: ExpressionContext {
                width: 8,
                signed: false,
            },
        }
    }

    fn add(x: isize, y: isize) -> ProtoExpression {
        ProtoExpression::Binary {
            x: Box::new(cvar(x)),
            op: crate::ir::Op::Add,
            y: Box::new(cvar(y)),
            width: 8,
            expr_context: ExpressionContext {
                width: 8,
                signed: false,
            },
        }
    }

    fn assign_expr(dst: isize, expr: ProtoExpression) -> ProtoStatement {
        ProtoStatement::Assign(ProtoAssignStatement {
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

    fn assign(dst: isize, src: isize) -> ProtoStatement {
        ProtoStatement::Assign(ProtoAssignStatement {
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
            event_written_comb: Vec::new(),
            ff_next_alias: Vec::new(),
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
            e = ProtoExpression::Binary {
                x: Box::new(e),
                op: crate::ir::Op::Add,
                y: Box::new(cvar(v(i))),
                width: 8,
                expr_context: ExpressionContext {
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
    fn a_cell_weighs_the_statements_nested_in_it() {
        // A block of three writes is one top-level statement but three
        // statements of work, as an unrolled loop is.
        let v = |i: isize| i * 8;
        let stmts = vec![
            ProtoStatement::SequentialBlock(vec![
                assign(v(3), v(0)),
                assign(v(4), v(1)),
                assign(v(5), v(2)),
            ]),
            assign(v(6), v(3)),
        ];
        let p = plan(&stmts, &inputs(7)).expect("plannable");
        let total: u32 = p.cell_weight.iter().sum();
        assert_eq!(p.cell_weight.len(), p.cells.len());
        assert_eq!(total, 4, "{:?} {:?}", p.cells, p.cell_weight);
        assert!(p.cell_weight[cell_of(&p, 0)] >= 3);
    }

    #[test]
    fn a_heavy_node_shares_a_cell_only_with_its_exact_inputs() {
        let v = |i: isize| i * 8;
        let block = |base: isize, rhs: &dyn Fn() -> ProtoExpression| {
            let n = CELL_CALL_COST as isize;
            ProtoStatement::SequentialBlock(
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
        let part = |off: isize, h: usize, l: usize| ProtoExpression::Variable {
            var_offset: VarOffset::Comb(off),
            select: Some((h, l)),
            dynamic_select: None,
            width: h - l + 1,
            var_full_width: 8,
            expr_context: ExpressionContext {
                width: h - l + 1,
                signed: false,
            },
        };
        let read = assign_expr(b, part(a, 4, 4));
        let concat = ProtoExpression::Concatenation {
            elements: vec![
                (Box::new(part(a, 7, 4)), 1, 4),
                (Box::new(part(x, 3, 0)), 1, 4),
            ],
            width: 8,
            expr_context: ExpressionContext {
                width: 8,
                signed: false,
            },
        };
        let stmts = vec![read, assign_expr(a, concat)];
        assert!(plan(&stmts, &inputs(3)).is_some());
        // Copying the bits to another position changes them.
        let shifted = ProtoExpression::Concatenation {
            elements: vec![
                (Box::new(part(x, 3, 0)), 1, 4),
                (Box::new(part(a, 7, 4)), 1, 4),
            ],
            width: 8,
            expr_context: ExpressionContext {
                width: 8,
                signed: false,
            },
        };
        let stmts = vec![assign_expr(b, part(a, 4, 4)), assign_expr(a, shifted)];
        assert!(plan(&stmts, &inputs(3)).is_none());
    }

    fn ctx(width: usize) -> ExpressionContext {
        ExpressionContext {
            width,
            signed: false,
        }
    }

    fn konst(v: u64, width: usize) -> ProtoExpression {
        ProtoExpression::Value {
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
        x: ProtoExpression,
        op: crate::ir::Op,
        y: ProtoExpression,
        width: usize,
    ) -> ProtoExpression {
        ProtoExpression::Binary {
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
    fn row_read(row: u64, sel_width: usize) -> ProtoExpression {
        let sel = ProtoExpression::Variable {
            var_offset: VarOffset::Comb(40),
            select: None,
            dynamic_select: None,
            width: sel_width,
            var_full_width: sel_width,
            expr_context: ctx(sel_width),
        };
        let sel = ProtoExpression::Resize {
            x: Box::new(sel),
            width: 32,
            sign_extend: false,
            expr_context: ctx(32),
        };
        let index = ProtoExpression::Ternary {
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
        ProtoExpression::DynamicVariable {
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
        let sel = ProtoExpression::Variable {
            var_offset: VarOffset::Comb(40),
            select: None,
            dynamic_select: None,
            width: 2,
            var_full_width: 2,
            expr_context: ctx(2),
        };
        let index = binary(sel, crate::ir::Op::BitAnd, konst(1, 0), 2);
        assert!(value_range(&index).is_none_or(|(_, hi)| hi >= 3));

        let read = ProtoExpression::DynamicVariable {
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
        let wide = ProtoStatement::Assign(ProtoAssignStatement {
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
            comb_marked: std::sync::Arc::new(comb),
            ff_marked: std::sync::Arc::new(ff),
            always_run: always,
            ..Default::default()
        }
    }

    #[test]
    fn a_lone_instance_at_the_origin_shares_its_plan_tables() {
        let p = plan_with(3, vec![(4, 8, vec![1])], vec![(0, 2, vec![2])], vec![0]);
        let l = CellLayout::new(&[PartitionSpec::root(&p, 0)]);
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
    fn instances_mark_their_own_words_at_their_own_bytes() {
        let a = plan_with(70, vec![(4, 8, vec![65])], vec![(0, 2, vec![3])], vec![]);
        let b = plan_with(2, vec![(0, 4, vec![0, 1])], vec![(0, 1, vec![1])], vec![1]);
        let l = CellLayout::new(&[
            PartitionSpec::root(&a, 0),
            PartitionSpec {
                ff_base: 0x100,
                comb_base: 0x200,
                ..PartitionSpec::root(&b, 1)
            },
        ]);
        // `a`: two cell words and a 70 * 9 byte shadow.
        let b_word = 2 + (70 * 9usize).div_ceil(8);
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
