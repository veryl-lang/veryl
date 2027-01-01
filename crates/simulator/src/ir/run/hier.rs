//! The instances of a hierarchy template, run by their cells.

use crate::HashMap;
use crate::ir::hier::cells::HierCells;
use crate::ir::interp;
use crate::sim_status::SimStatus;
use crate::switches::Check;
use std::sync::Arc;

/// The class runs of a module by their `HierRef::run` number.
pub(crate) type Runs = Vec<Option<HierClassRun>>;

/// One class of one instance, as the settle runs it.
#[derive(Clone)]
pub struct HierClassRun {
    pub(crate) cells: Arc<HierCells>,
    pub(crate) class: u32,
    pub(crate) run: u32,
    /// A batch already ran this class this settle, so its own cell skips it.
    pub(crate) pre_ran: std::cell::Cell<bool>,
    /// The instance's partition of the dataflow cell layout.
    pub(crate) partition: u32,
    pub(crate) ff: *const u8,
    pub(crate) comb: *const u8,
    /// The instance's partition of the dirty buffer, set by the `Ir`.
    pub(crate) bits: *mut u64,
    pub(crate) log_buf: *mut u8,
    /// Whether the class compares the inputs its parent writes; off once
    /// the parent's own cells mark the readers of what they store.
    pub(crate) compare_inputs: bool,
    /// The compiled cells, and the statements of those that did not compile,
    /// by cell; set by the `Ir`.
    pub(crate) code: Option<Arc<crate::backend::cells::DataflowRt>>,
    pub(crate) interp: std::rc::Rc<HashMap<usize, Vec<interp::Statement>>>,
}

/// `a[..n] == b[..n]`, without a call for the short ranges cells mostly have.
///
/// # Safety
/// Both pointers address `n` readable bytes.
#[inline(always)]
unsafe fn same(a: *const u8, b: *const u8, n: usize) -> bool {
    unsafe {
        let mut i = 0;
        while i + 8 <= n {
            if (a.add(i) as *const u64).read_unaligned()
                != (b.add(i) as *const u64).read_unaligned()
            {
                return false;
            }
            i += 8;
        }
        while i < n {
            if *a.add(i) != *b.add(i) {
                return false;
            }
            i += 1;
        }
        true
    }
}

thread_local! {
    /// Run every cell regardless of its clean bit (the check's rerun).
    pub(crate) static FORCE_ALL: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// `VERYL_SIM_CHECK=hier-cells`: rerun every cell after each settle and fail on
/// any difference.
pub(crate) fn check_enabled() -> bool {
    Check::HierCells.on()
}

impl HierClassRun {
    /// # Safety
    /// The pointers address this instance's live buffers.
    pub(crate) unsafe fn run(&self, status: &mut SimStatus) {
        // SAFETY: the caller's.
        unsafe {
            if self.compare_inputs {
                self.mark_changed_inputs();
            }
            let force = FORCE_ALL.with(|f| f.get());
            for w in self.cells.class_words[self.class as usize].clone() {
                self.run_word(w, force, status);
            }
        }
    }

    /// Marks the readers of what the parent wrote since the last run.
    ///
    /// # Safety
    /// As `run`.
    unsafe fn mark_changed_inputs(&self) {
        let cells = &*self.cells;
        let bits = self.bits;
        // SAFETY: the caller's.
        unsafe {
            let copies = bits.add(cells.copy_word) as *mut u8;
            for &e in &cells.class_ext[self.class as usize] {
                let x = &cells.ext[e as usize];
                let src = self.comb.offset(x.start);
                let dst = copies.add(x.copy as usize);
                if !same(src, dst, x.len as usize) {
                    std::ptr::copy_nonoverlapping(src, dst, x.len as usize);
                    for &r in &x.readers {
                        *bits.add(r as usize / 64) |= 1u64 << (r % 64);
                    }
                }
            }
        }
    }

    /// Runs the cells in dirty word `w`, which is one of the class's.
    ///
    /// # Safety
    /// As `run`.
    #[inline]
    unsafe fn run_word(&self, w: usize, force: bool, status: &mut SimStatus) {
        #[cfg(target_family = "wasm")]
        unreachable!(
            "templates run compiled: {w} {force} {}",
            status.stop_requested()
        );
        #[cfg(not(target_family = "wasm"))]
        // SAFETY: the caller's.
        unsafe {
            let bits = self.bits;
            *bits.add(w) |= if force {
                u64::MAX >> (63 - (self.cells.plan.cells.len() - 1 - w * 64).min(63))
            } else {
                self.cells.always_bits[w]
            };
            if *bits.add(w) == 0 {
                return;
            }
            let code = self.code.as_ref().expect("a class run without its cells");
            if let Some(run) = code.jit.loops.get(w) {
                return run(self.ff, self.comb, self.log_buf, bits as isize);
            }
            code.run_word(w, [self.ff, self.comb], self.log_buf, bits, &mut |k| {
                crate::ir::run::settle::interpret_cell(
                    &code.plan,
                    k,
                    &self.interp[&k],
                    self.comb,
                    bits,
                    status,
                )
            });
        }
    }
}

/// What the instances of one template run, for better cells.
#[cfg(not(target_family = "wasm"))]
pub(crate) struct Record {
    cells: Arc<HierCells>,
    of: crate::ir::opt::regroup::Recorder,
    /// The first dirty word of each instance.
    words: Vec<u32>,
}

#[cfg(not(target_family = "wasm"))]
pub(crate) fn records(runs: &Runs, layout: &crate::ir::opt::dataflow::CellLayout) -> Vec<Record> {
    let mut found: Vec<(Arc<HierCells>, Vec<u32>)> = Vec::new();
    for run in runs.iter().flatten() {
        let at = found.iter().position(|(c, _)| Arc::ptr_eq(c, &run.cells));
        let at = at.unwrap_or_else(|| {
            found.push((run.cells.clone(), Vec::new()));
            found.len() - 1
        });
        found[at].1.push(run.partition);
    }
    let record = |(cells, mut of): (Arc<HierCells>, Vec<u32>)| {
        of.sort_unstable();
        of.dedup();
        let of: Option<Vec<_>> = of
            .iter()
            .map(|&p| layout.hier_partition(p as usize))
            .collect();
        let of = of?;
        let at = of.iter().map(|p| (p.ff_base, p.comb_base)).collect();
        let regroup = cells.regroup.clone()?;
        Some(Record {
            of: crate::ir::opt::regroup::Recorder::new(regroup, at, &[]),
            words: of.iter().map(|p| p.word_base).collect(),
            cells,
        })
    };
    found.into_iter().filter_map(record).collect()
}

#[cfg(not(target_family = "wasm"))]
impl Record {
    /// Called before every settle, with the dirty words when they can be
    /// relied on, and whether they mark nothing.
    pub(crate) fn settling(&mut self, dirty: Option<(&[u64], bool)>) {
        let base = self.words[self.of.instance()] as usize;
        let cells = &self.cells;
        self.of.settling(|to| {
            let Some((dirty, rests)) = dirty else {
                return false;
            };
            for w in 0..cells.plan.words() {
                let mut left = dirty[base + w];
                while left != 0 {
                    let k = w * 64 + left.trailing_zeros() as usize;
                    left &= left - 1;
                    let Some(c) = cells.plan_cell[k] else {
                        continue;
                    };
                    let c = c as usize;
                    if to.len() <= c / 64 {
                        to.resize(c / 64 + 1, 0);
                    }
                    to[c / 64] |= 1 << (c % 64);
                }
            }
            rests
        });
    }

    /// Called after every settle.
    pub(crate) fn settled(&mut self, comb: &[u8], ff: &[u8]) {
        self.of.settled(comb, ff);
        if let Some((samples, _)) = self.of.take_due()
            && let Some(regroup) = self.cells.regroup.clone()
        {
            let leave = move || {
                let _ = regroup.better(&samples, None);
            };
            // A run that ends first leaves nothing.
            let thread = crate::backend::cell_swap::beside_the_run(leave);
            if self.of.waits() {
                let _ = thread.map(|t| t.join());
            }
        }
    }
}

#[cfg(test)]
thread_local! {
    /// Class runs that went together with others on this thread.
    pub(crate) static BATCHED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// Class runs handed to the pool from this thread.
    pub(crate) static POOLED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

thread_local! {
    /// The class runs of the `Ir` whose dataflow cells are running.
    static ACTIVE: std::cell::Cell<*const Runs> = const { std::cell::Cell::new(std::ptr::null()) };
    /// Where that settle reports.
    static STATUS: std::cell::Cell<*mut SimStatus> =
        const { std::cell::Cell::new(std::ptr::null_mut()) };
    /// The runs whose `pre_ran` a batch set this settle.
    static PRE_RAN: std::cell::RefCell<Vec<*const HierClassRun>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// Make `runs` the class runs compiled cells reach through
/// `hier_run` until the next call, reporting to `status`.
pub(crate) fn set_active(runs: *const Runs, status: *mut SimStatus) {
    ACTIVE.with(|a| a.set(runs));
    STATUS.with(|s| s.set(status));
}

crate::helper::helper_fn! {
/// Callback a compiled dataflow cell makes to run one class of one instance.
///
/// # Safety
/// What `set_active` installed must be alive, the runs holding `run`.
pub unsafe fn hier_run(run: u32) {
    let runs = ACTIVE.with(|a| a.get());
    debug_assert!(!runs.is_null(), "a hierarchy class ran outside a settle");
    let runs = unsafe { &*runs };
    let run = runs[run as usize]
        .as_ref()
        .expect("a compiled call names a class run the module lacks");
    if run.pre_ran.replace(false) {
        return;
    }
    // SAFETY: the settle lends its status to the runs one at a time.
    unsafe { run.run(&mut *STATUS.with(|s| s.get())) };
}
}

/// Forget the batch runs of the previous settle.
pub(crate) fn begin_settle() {
    PRE_RAN.with(|p| {
        let mut p = p.borrow_mut();
        for &r in p.iter() {
            // SAFETY: the settle that ran the batch keeps its runs alive.
            unsafe { (*r).pre_ran.set(false) };
        }
        p.clear();
    });
}

/// Forgets the batch runs when the settle that made them ends, so no other
/// path running class calls skips one.
pub(crate) struct SettleEnd;

impl Drop for SettleEnd {
    fn drop(&mut self) {
        begin_settle();
    }
}

/// Run `runs` in order on this thread.
unsafe fn run_each(runs: &[*const HierClassRun], force: bool, status: &mut SimStatus) {
    let prev = FORCE_ALL.with(|f| f.replace(force));
    for &r in runs {
        unsafe { (*r).run(status) };
    }
    FORCE_ALL.with(|f| f.set(prev));
}

/// Independent instances of one class traverse a dirty word together so its
/// cell functions stay hot across instances: `false` where they cannot.
#[cfg(not(target_family = "wasm"))]
unsafe fn run_template_batch(
    runs: &[*const HierClassRun],
    force: bool,
    status: &mut SimStatus,
) -> bool {
    let Some(&first) = runs.first().filter(|_| runs.len() > 1) else {
        return false;
    };
    let first = unsafe { &*first };
    for &run in runs {
        let run = unsafe { &*run };
        if run.compare_inputs || run.class != first.class || !Arc::ptr_eq(&run.cells, &first.cells)
        {
            return false;
        }
    }
    #[cfg(test)]
    BATCHED.set(BATCHED.get() + runs.len());
    for w in first.cells.class_words[first.class as usize].clone() {
        for &run in runs {
            unsafe { (*run).run_word(w, force, status) };
        }
    }
    true
}

crate::helper::helper_fn! {
/// Callback a compiled dataflow cell makes to run `n` independent class runs
/// at once; each run's own cell then skips it.
///
/// # Safety
/// As `hier_run`, for each of the runs.
pub unsafe fn hier_run_batch(n: u32, run_ids: *const u32) {
    let all = unsafe { &*ACTIVE.with(|a| a.get()) };
    let ids = unsafe { std::slice::from_raw_parts(run_ids, n as usize) };
    let force = FORCE_ALL.with(|f| f.get());
    let status = unsafe { &mut *STATUS.with(|s| s.get()) };
    let pool = crate::sim_threads::pool();
    let mut parallel = BATCH_RUNS.with(|b| std::mem::take(&mut *b.borrow_mut()));
    parallel.clear();
    let mut here = smallvec::SmallVec::<[*const HierClassRun; 16]>::new();
    for &id in ids {
        let run = all[id as usize]
            .as_ref()
            .expect("a compiled call names a class run the module lacks");
        // The interpreter reports to the settle on this thread.
        if pool.is_some() && run.interp.is_empty() {
            parallel.push(run as *const HierClassRun);
        } else {
            here.push(run);
        }
    }
    // On threads, one run per task: the instances' work is too uneven for a
    // class's runs to keep together.  The largest classes go first so the
    // last tasks to finish are short ones.
    let pooled = pool.filter(|_| parallel.len() > 1).and_then(|pool| {
        parallel.sort_by_key(|&r| {
            // SAFETY: as the caller's.
            let r = unsafe { &*r };
            std::cmp::Reverse(r.cells.class_stmt_cell[r.class as usize].len())
        });
        let runs = crate::sim_threads::Shared::new(parallel.as_slice());
        pool.run(
            parallel.len(),
            // SAFETY: the runs address buffers of the settle that waits here.
            &|i, _| unsafe { run_each(&runs.get()[i..=i], force, &mut SimStatus::default()) },
            || (),
        )
    });
    #[cfg(test)]
    if pooled.is_some() {
        POOLED.set(POOLED.get() + parallel.len());
    }
    if pooled.is_none() {
        here.extend_from_slice(&parallel);
    }
    // The runs are independent, so the instances of one class may go together
    // whatever templates the batch mixes.
    here.sort_by_key(|&r| {
        // SAFETY: as the caller's.
        let r = unsafe { &*r };
        (Arc::as_ptr(&r.cells), r.class)
    });
    for group in here.chunk_by(|&a, &b| {
        // SAFETY: as the caller's.
        let (a, b) = unsafe { (&*a, &*b) };
        Arc::ptr_eq(&a.cells, &b.cells) && a.class == b.class
    }) {
        #[cfg(not(target_family = "wasm"))]
        let batched = unsafe { run_template_batch(group, force, status) };
        #[cfg(target_family = "wasm")]
        let batched = false;
        if !batched {
            unsafe { run_each(group, force, status) };
        }
    }
    PRE_RAN.with(|p| {
        let mut p = p.borrow_mut();
        for &id in ids {
            let run = all[id as usize]
                .as_ref()
                .expect("a compiled call names a class run the module lacks");
            run.pre_ran.set(true);
            p.push(run as *const HierClassRun);
        }
    });
    BATCH_RUNS.with(|b| *b.borrow_mut() = parallel);
}
}

thread_local! {
    /// The run list of the last batch, kept for its allocation.
    static BATCH_RUNS: std::cell::RefCell<Vec<*const HierClassRun>> =
        const { std::cell::RefCell::new(Vec::new()) };
}
