//! The settle: the comb statements run to their values, by cells or all.

#[cfg(not(target_family = "wasm"))]
use crate::backend::cell_swap;
#[cfg(not(target_family = "wasm"))]
use crate::ir::interp;
use crate::ir::*;
use crate::marks::mark_readers;

impl Ir {
    /// Run the master clocks' cone on a settled comb; `false` when there is
    /// none, and the caller must settle in full.
    pub fn settle_master_cone(&self, mask_cache: &mut MaskCache, status: &mut SimStatus) -> bool {
        let Some(cone) = &self.master_cone else {
            return false;
        };
        // A dataflow settle leaves chunk-local bytes stale in storage.
        #[cfg(not(target_family = "wasm"))]
        if self
            .dataflow
            .as_ref()
            .is_some_and(|d| d.root_set().is_some())
        {
            return false;
        }
        for x in cone {
            dispatch_stmt_fast(x, mask_cache, status);
        }
        // The cone rewrote these cells' bytes behind their dirty bits.
        let mut dirty = self.dataflow_dirty.borrow_mut();
        for &k in &self.master_cone_marks {
            dirty[k as usize / 64] |= 1u64 << (k % 64);
        }
        true
    }

    /// Settle the comb: through the dataflow cells when the module has a
    /// ready dataflow settle (only the cells something marked run, once), else
    /// every comb statement for `required_comb_passes` passes.
    ///
    /// Real combinational loops are rejected by `analyze_dependency`
    /// (error: `combinational_loop`), so neither path tests for convergence:
    /// the cells run once in topological order, the whole settle runs its
    /// precomputed pass count.
    pub fn settle_comb(
        &self,
        mask_cache: &mut MaskCache,
        status: &mut SimStatus,
        profile: &mut SimProfile,
    ) {
        #[cfg(feature = "profile")]
        {
            profile.settle_comb_count += 1;
        }
        #[cfg(not(target_family = "wasm"))]
        if let Some(r) = &mut *self.dataflow_record.borrow_mut() {
            r.settling(|to| {
                let Some(df) = self.dataflow.as_ref().filter(|_| self.dataflow_live.get()) else {
                    return false;
                };
                // The root cells come first.
                let words = df.root_set().map_or(0, |rt| rt.plan.words());
                let dirty = self.dataflow_dirty.borrow();
                to.extend_from_slice(&dirty[..words]);
                df.layout.rests(&dirty)
            });
        }
        #[cfg(not(target_family = "wasm"))]
        for r in &mut *self.hier_records.borrow_mut() {
            let df = self.dataflow.as_ref().filter(|_| self.dataflow_live.get());
            let dirty = self.dataflow_dirty.borrow();
            r.settling(df.map(|df| (&dirty[..], df.layout.rests(&dirty))));
        }
        #[cfg(not(target_family = "wasm"))]
        let settled = self.settle_dataflow(status);
        #[cfg(target_family = "wasm")]
        let settled = false;
        #[cfg(not(target_family = "wasm"))]
        if settled && let Some(r) = &mut *self.dataflow_record.borrow_mut() {
            r.settled(&self.comb_values, &self.ff_values);
        }
        #[cfg(not(target_family = "wasm"))]
        for r in &mut *self.hier_records.borrow_mut() {
            r.settled(&self.comb_values, &self.ff_values);
        }
        if !settled {
            self.seed_hier_partitions();
            let before = self
                .reference
                .as_ref()
                .is_some_and(|r| r.settle_due(self.validate_stride))
                .then(|| self.snapshot());
            self.run_whole_settle(mask_cache, status, profile);
            if let Some(before) = before {
                self.check_whole_settle(&before);
            }
        }
        if settle_converge_check() && !self.settle_converge_check_skipped {
            self.check_settled(mask_cache, settled);
        }
        // A dataflow settle leaves chunk-local bytes stale on purpose.
        if self.hier_shared_blocks > 0 && !settled && crate::ir::run::hier::check_enabled() {
            self.check_hier_cells(mask_cache);
        }
    }

    /// Other cells for the run, when some are ready; starts making them when
    /// it is time to.
    #[cfg(not(target_family = "wasm"))]
    #[inline]
    pub(crate) fn new_cells(&mut self) -> Option<cell_swap::Swap> {
        use cell_swap::{Making, Stage};
        match &mut self.dataflow_next {
            Stage::Looking => {}
            Stage::Making(making) if !making.done() => return None,
            Stage::Counting(c) if c.settles != 0 => {
                c.settles -= 1;
                return None;
            }
            next => {
                return match std::mem::take(next) {
                    Stage::Making(making) => making.take(),
                    Stage::Counting(c) => {
                        if let Some(making) = Making::lay_out(c.counted) {
                            self.dataflow_next = Stage::Making(making);
                        }
                        Some(*c.back)
                    }
                    Stage::Looking => None,
                };
            }
        }
        let record = self.dataflow_record.get_mut().as_mut()?;
        let (samples, settles) = record.take_due()?;
        let making = Making::count(cell_swap::Request {
            space: self.dataflow.clone()?,
            events: self
                .event_statements
                .iter()
                .flat_map(|(e, stmts)| {
                    stmts.iter().enumerate().filter_map(|(i, s)| match s {
                        interp::Statement::Event(x) => Some((e.clone(), i, x.code.clone())),
                        _ => None,
                    })
                })
                .collect(),
            samples,
            settles,
        })?;
        self.dataflow_next = Stage::Making(making);
        None
    }

    /// Goes on with the cells and events of `swap`; the next settle runs
    /// every cell.
    #[cfg(not(target_family = "wasm"))]
    pub(crate) fn take_cells(&mut self, swap: cell_swap::Swap) {
        for (e, i, code) in swap.events {
            if let Some(interp::Statement::Event(x)) =
                self.event_statements.get_mut(&e).and_then(|s| s.get_mut(i))
            {
                x.code = code;
            }
        }
        let dirty = self.dataflow_dirty.get_mut();
        *dirty = vec![0; swap.space.layout.words];
        self.write_log_buffer.df_dirty = dirty.as_mut_ptr();
        self.dataflow_live.set(false);
        if let Some(r) = self.dataflow_record.get_mut() {
            r.regrouped(swap.recorder);
        }
        self.dataflow = Some(swap.space);
        self.run_every_gate();
        if let Some(counting) = swap.counting {
            self.dataflow_next = cell_swap::Stage::Counting(counting);
        }
    }

    /// Outside the dataflow settle the template instances' cells all run
    /// once whenever the marks cannot be trusted: always under a root set,
    /// whose cells would have marked what the parent stores.
    fn seed_hier_partitions(&self) {
        if !self.has_hier_templates {
            return;
        }
        let Some(space) = self.dataflow.as_ref() else {
            return;
        };
        if space.root_set().is_none() && self.dataflow_live.replace(true) {
            return;
        }
        let mut dirty = self.dataflow_dirty.borrow_mut();
        for p in space
            .layout
            .partitions
            .iter()
            .filter(|p| p.template.is_some())
        {
            fill_cell_bits(&mut dirty, p);
        }
    }

    /// See `run::hier::check_enabled`.
    fn check_hier_cells(&self, mask_cache: &mut MaskCache) {
        let logic = self.gate_state_base as usize;
        let before = self.comb_values[..logic].to_vec();
        let mut status = SimStatus::default();
        crate::ir::run::hier::FORCE_ALL.with(|f| f.set(true));
        for x in &self.comb_statements {
            dispatch_stmt_fast(x, mask_cache, &mut status);
        }
        crate::ir::run::hier::FORCE_ALL.with(|f| f.set(false));
        if let Some(i) = before
            .iter()
            .zip(self.comb_values[..logic].iter())
            .position(|(a, b)| a != b)
        {
            panic!(
                "hierarchy cells left comb byte {i} stale ({:?})",
                self.var_name_at(VarOffset::Comb(i as isize))
            );
        }
    }

    /// `VERYL_SIM_CHECK=settle`: one extra pass must change nothing.
    /// `dataflow` says the settle just checked ran through the dataflow cells.
    ///
    /// Every side effect of the extra pass is rewound.
    fn check_settled(&self, mask_cache: &mut MaskCache, dataflow: bool) {
        let before = self.comb_values.clone();
        // The extra pass has side effects -- the is_ff refinement pushes
        // write-log entries and `$display` writes the output buffer -- so
        // rewind both.
        let ff_before = self.ff_values.clone();
        let narrow_before = self.write_log_buffer.narrow_count();
        let wide_before = self.write_log_buffer.wide_count();
        let out_mark = crate::output_buffer::mark();
        // Nor can the extra pass stop or fail the run.
        let mut status = SimStatus::default();
        for x in &self.comb_statements {
            dispatch_stmt_fast(x, mask_cache, &mut status);
        }
        let after = self.comb_values.clone();
        // Restore before reporting, so a run under the check that survives the
        // first divergence still simulates what it would have without it.
        unsafe {
            std::ptr::copy_nonoverlapping(
                before.as_ptr(),
                self.comb_values.as_ptr() as *mut u8,
                before.len(),
            );
            std::ptr::copy_nonoverlapping(
                ff_before.as_ptr(),
                self.ff_values.as_ptr() as *mut u8,
                ff_before.len(),
            );
            let buf =
                (&*self.write_log_buffer) as *const _ as *mut crate::write_log::WriteLogBuffer;
            (*buf).narrow_count = narrow_before;
            (*buf).wide_count = wide_before;
        }
        crate::output_buffer::truncate_to(out_mark);
        // Bytes the dataflow module leaves deliberately stale (chunk-local, no
        // external reader), so a difference there is this check's artefact.
        // The dataflow CHECK skips the same set.
        let stale = self
            .dataflow
            .as_ref()
            .and_then(|d| d.root_set())
            .map(|d| d.localized.as_slice())
            .unwrap_or(&[]);
        let localized = |i: usize| {
            stale
                .iter()
                .any(|&(off, nb)| off >= 0 && i >= off as usize && i < off as usize + nb)
        };
        for (i, (a, b)) in before.iter().zip(after.iter()).enumerate() {
            if a != b && !localized(i) {
                if dataflow {
                    panic!(
                        "dataflow settle did not converge ({}): comb byte {i} ({:?}) changed \
                         {a:#x} -> {b:#x} on an extra pass{READ_AHEAD_HINT}",
                        self.name,
                        self.var_name_at(VarOffset::Comb(i as isize)),
                    );
                }
                panic!(
                    "settle did not converge in {} pass(es) ({}): comb byte {i} ({:?}) changed \
                     {a:#x} -> {b:#x} on an extra pass -- required_comb_passes is too low\
                     {READ_AHEAD_HINT}",
                    self.required_comb_passes,
                    self.name,
                    self.var_name_at(VarOffset::Comb(i as isize)),
                );
            }
        }
    }

    /// Run the dirty cells through the dataflow module.  `false` when there is
    /// none or it has not landed yet; the caller then settles everything.
    #[cfg(not(target_family = "wasm"))]
    fn settle_dataflow(&self, status: &mut SimStatus) -> bool {
        let Some(space) = self.dataflow.as_ref() else {
            return false;
        };
        let _end = self.has_hier_templates.then(|| {
            crate::ir::run::hier::begin_settle();
            crate::ir::run::hier::SettleEnd
        });
        let layout = &space.layout;
        let (Some(df), Some(root)) = (space.root_set(), layout.root()) else {
            return false;
        };
        static LANDED: std::sync::Once = std::sync::Once::new();
        LANDED.call_once(|| {
            if crate::ir::opt::dataflow::diag() {
                eprintln!("[dataflow] {} cells live", df.plan.cells.len());
            }
        });
        let mut dirty = self.dataflow_dirty.borrow_mut();
        let diag = crate::ir::opt::dataflow::diag();
        static N: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        static FULL: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        static SEEDED: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        static NANOS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let t0 = if diag {
            if !self.dataflow_live.get() {
                FULL.fetch_add(1, Ordering::Relaxed);
            }
            let marked = dirty[root.cell_words()].iter();
            let seeded: u32 = marked.map(|w| w.count_ones()).sum();
            SEEDED.fetch_add(seeded as u64, Ordering::Relaxed);
            Some(std::time::Instant::now())
        } else {
            None
        };
        if !self.dataflow_live.replace(true) {
            for p in &layout.partitions {
                fill_cell_bits(&mut dirty, p);
            }
        }
        for &k in &layout.always_run {
            dirty[k as usize / 64] |= 1u64 << (k % 64);
        }
        // A sampled check sees a missed mark only while the stale value
        // lasts: a later mark of the same cell can repair it between samples.
        let stride = self.dataflow_check.get();
        let check = stride != 0 && {
            let n = self.dataflow_check_settles.get();
            self.dataflow_check_settles.set(n.wrapping_add(1));
            n.is_multiple_of(stride)
        };
        let pre = if check {
            Some((
                gather_ranges(&self.comb_values, &df.plan.written),
                gather_ranges(&self.ff_values, &df.plan.written_ff),
                dirty.clone(),
            ))
        } else {
            None
        };
        let bits = dirty.as_mut_ptr();
        self.run_root(df, root, bits, status);
        drop(dirty);
        if self.gated {
            self.turn_gates();
        }
        if let Some(t0) = t0 {
            NANOS.fetch_add(t0.elapsed().as_nanos() as u64, Ordering::Relaxed);
            let n = N.fetch_add(1, Ordering::Relaxed) + 1;
            if n.is_power_of_two() && n >= 1024 {
                eprintln!(
                    "[dataflow] settles {n}: every cell in {}, seeded cells/settle {:.1}, ns/settle {:.0}",
                    FULL.load(Ordering::Relaxed),
                    SEEDED.load(Ordering::Relaxed) as f64 / n as f64,
                    NANOS.load(Ordering::Relaxed) as f64 / n as f64,
                );
            }
        }
        // The buffer now holds the reference values, which the cells' boundary
        // shadows have not seen.
        if let Some((pre, pre_ff, bits)) = pre
            && self.check_dataflow(df, &pre, &pre_ff, &bits) != 0
        {
            self.dataflow_mark_all();
        }
        true
    }

    /// Every cell of a settle no marks lead; `false` where there is none.
    #[cfg(not(target_family = "wasm"))]
    fn run_whole(&self, status: &mut SimStatus) -> bool {
        let Some(space) = &self.dataflow else {
            return false;
        };
        let (Some(rt), Some(root)) = (space.whole_root(), space.layout.root()) else {
            return false;
        };
        let _end = self.has_hier_templates.then(|| {
            crate::ir::run::hier::begin_settle();
            crate::ir::run::hier::SettleEnd
        });
        let mut dirty = self.dataflow_dirty.borrow_mut();
        fill_cell_bits(&mut dirty, root);
        self.run_root(rt, root, dirty.as_mut_ptr(), status);
        true
    }

    /// Runs the marked cells of the root.
    #[cfg(not(target_family = "wasm"))]
    #[inline]
    fn run_root(
        &self,
        rt: &crate::backend::cells::DataflowRt,
        root: &opt::dataflow::Partition,
        bits: *mut u64,
        status: &mut SimStatus,
    ) {
        if self.has_hier_templates {
            crate::ir::run::hier::set_active(&self.hier_runs, status);
        }
        let ff_ptr = self.ff_values.as_ptr();
        let comb_ptr = self.comb_values.as_ptr();
        let log_ptr = (&*self.write_log_buffer as *const _ as *const u8) as *mut u8;
        if let [run] = rt.jit.loops[..] {
            // SAFETY: as for the cells it calls.
            unsafe { run(ff_ptr, comb_ptr, log_ptr, bits as isize) };
        } else {
            for w in root.cell_words() {
                // SAFETY: the words are the root's, whose cells run on this
                // simulation's storage.
                unsafe {
                    rt.run_word(w, [ff_ptr, comb_ptr], log_ptr, bits, &mut |k| {
                        let stmts = &self.dataflow_interp[&(0, k)];
                        interpret_cell(&rt.plan, k, stmts, comb_ptr, bits, status)
                    });
                }
            }
        }
    }

    /// `VERYL_SIM_CHECK=dataflow:N`: rerun every comb statement after putting
    /// back the settle's starting values of the ranges the plan says it
    /// writes (other bytes stay as the settle left them), and report each
    /// variable a cell writes that came out different.  The reference result
    /// is kept.  Returns the number of differing variables.
    #[cfg(not(target_family = "wasm"))]
    fn check_dataflow(
        &self,
        df: &crate::backend::cells::DataflowRt,
        pre: &[u8],
        pre_ff: &[u8],
        bits: &[u64],
    ) -> u64 {
        let mut mismatches = 0u64;
        static REPORTS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        static CHECKS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        // A settle writes only the ranges the plan tracks (anything else is a
        // declined plan), so those are all that go back and get compared.
        let (written, written_ff) = (&df.plan.written, &df.plan.written_ff);
        let got = gather_ranges(&self.comb_values, written);
        let got_ff = gather_ranges(&self.ff_values, written_ff);
        // SAFETY: the ranges lie inside the buffers they were gathered from.
        unsafe {
            scatter_ranges(self.comb_values.as_ptr() as *mut u8, written, pre);
            scatter_ranges(self.ff_values.as_ptr() as *mut u8, written_ff, pre_ff);
        }
        // The settle already ran the effect cells; the rerun is for values.
        // Template classes rerun every cell: the settle cleared their marks.
        if let Some(r) = &self.reference {
            r.run_comb();
        } else {
            let _mute = crate::output_buffer::Mute::begin();
            let mut mc = MaskCache::default();
            let mut status = SimStatus::default();
            crate::ir::run::hier::FORCE_ALL.with(|f| f.set(true));
            for x in &self.comb_statements {
                dispatch_stmt_fast(x, &mut mc, &mut status);
            }
            crate::ir::run::hier::FORCE_ALL.with(|f| f.set(false));
        }
        let mut pos = 0usize;
        for &(a, b) in written_ff {
            let (a, b) = (a as usize, b as usize);
            let mine = &got_ff[pos..pos + (b - a)];
            pos += b - a;
            if mine != &self.ff_values[a..b] {
                mismatches += 1;
                let n = REPORTS.fetch_add(1, Ordering::Relaxed);
                if n < 20 {
                    eprintln!(
                        "[dataflow] CHECK MISMATCH {} [ff {a:#x}..{b:#x}) dataflow={:02x?} reference={:02x?}",
                        self.var_name_at(VarOffset::new(true, a as isize))
                            .unwrap_or_default(),
                        &mine[..mine.len().min(16)],
                        &self.ff_values[a..b.min(a + 16)],
                    );
                }
            }
        }
        let local = |a: usize, b: usize| {
            df.localized
                .iter()
                .any(|&(o, w)| o >= 0 && (o as usize) < b && a < o as usize + w)
        };
        // A byte's value when the settle began: the saved copy where the
        // settle wrote, the buffer itself everywhere else.
        let at_start = |is_ff: bool, ia: usize, ib: usize| -> Vec<u8> {
            let (ranges, saved, buf) = if is_ff {
                (written_ff, pre_ff, &self.ff_values[..])
            } else {
                (written, pre, &self.comb_values[..])
            };
            let mut p = 0usize;
            for &(a, b) in ranges.iter() {
                let (a, b) = (a as usize, b as usize);
                if a <= ia && ib <= b {
                    return saved[p + ia - a..p + ib - a].to_vec();
                }
                p += b - a;
            }
            buf[ia..ib].to_vec()
        };
        let mut pos = 0usize;
        for (wi, &(a, b)) in written.iter().enumerate() {
            let (a, b) = (a as usize, b as usize);
            let mine = &got[pos..pos + (b - a)];
            pos += b - a;
            if mine != &self.comb_values[a..b] && !local(a, b) {
                mismatches += 1;
                let n = REPORTS.fetch_add(1, Ordering::Relaxed);
                if n < 20 {
                    let wc = df.plan.writer_cell[wi] as usize;
                    eprintln!(
                        "[dataflow] CHECK MISMATCH {} [{a:#x}..{b:#x}) dataflow={:02x?} reference={:02x?} writer cell {wc} dirty_at_start={}",
                        self.var_name_at(VarOffset::new(false, a as isize))
                            .unwrap_or_default(),
                        &mine[..mine.len().min(16)],
                        &self.comb_values[a..b.min(a + 16)],
                        bits[wc / 64] >> (wc % 64) & 1,
                    );
                    // Which of the writer cell's inputs differ from the last
                    // settle's end?  A changed input nobody marked is the hole.
                    if n < 3 {
                        for &(is_ff, ia, ib) in &df.plan.cell_inputs[wc] {
                            let (ia, ib) = (ia as usize, ib as usize);
                            let cur = if is_ff {
                                &self.ff_values[ia..ib]
                            } else {
                                &self.comb_values[ia..ib]
                            };
                            let prev = at_start(is_ff, ia, ib);
                            eprintln!(
                                "[dataflow]     input {} {} [{ia:#x}..{ib:#x}) at_start={:02x?} reference_end={:02x?}",
                                if is_ff { "ff" } else { "comb" },
                                self.var_name_at(VarOffset::new(is_ff, ia as isize))
                                    .unwrap_or_default(),
                                &prev[..prev.len().min(8)],
                                &cur[..cur.len().min(8)],
                            );
                        }
                    }
                }
            }
        }
        self.dataflow_check_mismatches
            .set(self.dataflow_check_mismatches.get() + mismatches);
        if mismatches != 0 && self.dataflow_check_panic.get() {
            panic!("[dataflow] CHECK MISMATCH");
        }
        let c = CHECKS.fetch_add(1, Ordering::Relaxed) + 1;
        if c.is_power_of_two() {
            eprintln!(
                "[dataflow] checked {c} settles, {} mismatching variables",
                REPORTS.load(Ordering::Relaxed)
            );
        }
        mismatches
    }

    /// Mark the cells reading or writing comb bytes `[a, b)`.
    pub(crate) fn dataflow_mark_comb(&self, a: usize, b: usize) {
        if let Some(df) = self.dataflow.as_ref() {
            mark_readers(
                &df.layout.comb_marked,
                &mut self.dataflow_dirty.borrow_mut(),
                a,
                b,
            );
        }
    }

    /// Mark the cells reading or writing FF bytes `[a, b)`.
    pub(crate) fn dataflow_mark_ff(&self, a: usize, b: usize) {
        if let Some(df) = self.dataflow.as_ref() {
            mark_readers(
                &df.layout.ff_marked,
                &mut self.dataflow_dirty.borrow_mut(),
                a,
                b,
            );
        }
    }

    /// The gates nothing marked since they ran.
    #[cfg(test)]
    pub(crate) fn idle_gates(&self) -> usize {
        let Some(df) = &self.dataflow else { return 0 };
        let at = df.layout.gates;
        let dirty = self.dataflow_dirty.borrow();
        let set = |g: u32| {
            (dirty[(at.first + g / 64) as usize] | dirty[(at.first + at.words + g / 64) as usize])
                >> (g % 64)
                & 1
                != 0
        };
        let gates = self.event_gates.values().flat_map(|r| r.0..r.1);
        gates.filter(|&g| !set(g)).count()
    }

    /// Has the gates see what is marked so far.  Kept out of the settle and the
    /// commit, which most designs run without gates.
    #[inline(never)]
    pub(crate) fn turn_gates(&self) {
        if let Some(df) = &self.dataflow {
            df.layout.gates.turn(&mut self.dataflow_dirty.borrow_mut());
        }
    }

    /// The derived clock and reset nets that may have changed since the last
    /// call, a bit each from `DerivedClockSchedule::first_gate` on.
    pub(crate) fn take_net_marks(&self, out: &mut [u64]) {
        #[cfg(not(target_family = "wasm"))]
        if let Some(df) = self.dataflow.as_ref().filter(|d| d.root_set().is_some()) {
            let gates = df.layout.gates;
            let at = gates.first + gates.words + self.derived_clock_schedule.first_gate / 64;
            let mut dirty = self.dataflow_dirty.borrow_mut();
            let marks = &mut dirty[at as usize..][..out.len()];
            out.copy_from_slice(marks);
            marks.fill(0);
            return;
        }
        out.fill(u64::MAX);
    }

    /// Has every event gate run what it covers at the next fire.
    pub(crate) fn run_every_gate(&self) {
        if self.gated
            && let Some(df) = &self.dataflow
        {
            df.layout
                .gates
                .set_all(&mut self.dataflow_dirty.borrow_mut());
        }
    }

    /// Run every cell on the next dataflow settle, and every event gate.
    #[track_caller]
    pub(crate) fn dataflow_mark_all(&self) {
        if self.dataflow.is_some() && crate::ir::opt::dataflow::diag() {
            static SITES: std::sync::Mutex<Vec<(String, u64)>> = std::sync::Mutex::new(Vec::new());
            let here = std::panic::Location::caller().to_string();
            let mut v = SITES.lock().unwrap();
            let n = match v.iter_mut().find(|x| x.0 == here) {
                Some(x) => {
                    x.1 += 1;
                    x.1
                }
                None => {
                    v.push((here.clone(), 1));
                    1
                }
            };
            if n.is_power_of_two() && n >= 64 {
                eprintln!("[dataflow] mark_all from {here}: {n}");
            }
        }
        self.dataflow_live.set(false);
        self.run_every_gate();
    }

    /// The marks `dataflow_mark_ptr` would set for `len` bytes at `ptr`,
    /// resolved ahead for a write that repeats.
    pub(crate) fn dataflow_output_marks(
        &self,
        ptr: *const u8,
        len: usize,
    ) -> crate::component::runtime::OutputMarks {
        use crate::component::runtime::OutputMarks;
        let Some(df) = self.dataflow.as_ref() else {
            return OutputMarks::None;
        };
        let p = ptr as usize;
        let comb = self.comb_values.as_ptr() as usize;
        let ff = self.ff_values.as_ptr() as usize;
        let (table, a) = if (comb..comb + self.comb_values.len()).contains(&p) {
            (&df.layout.comb_marked, p - comb)
        } else if (ff..ff + self.ff_values.len()).contains(&p) {
            (&df.layout.ff_marked, p - ff)
        } else {
            return OutputMarks::All;
        };
        let mut dirty = vec![0u64; self.dataflow_dirty.borrow().len()];
        mark_readers(table, &mut dirty, a, a + len);
        OutputMarks::Words(
            dirty
                .iter()
                .enumerate()
                .filter(|(_, bits)| **bits != 0)
                .map(|(w, bits)| (w as u32, *bits))
                .collect(),
        )
    }

    /// Mark the readers of `len` bytes stored at `ptr`, in whichever buffer
    /// holds them; anywhere else marks everything.
    pub(crate) fn dataflow_mark_ptr(&self, ptr: *const u8, len: usize) {
        if self.dataflow.is_none() {
            return;
        }
        let p = ptr as usize;
        let comb = self.comb_values.as_ptr() as usize;
        let ff = self.ff_values.as_ptr() as usize;
        if (comb..comb + self.comb_values.len()).contains(&p) {
            self.dataflow_mark_comb(p - comb, p - comb + len);
        } else if (ff..ff + self.ff_values.len()).contains(&p) {
            self.dataflow_mark_ff(p - ff, p - ff + len);
        } else {
            self.dataflow_mark_all();
        }
    }

    /// The whole settle: every comb statement, once per required pass.
    fn run_whole_settle(
        &self,
        mask_cache: &mut MaskCache,
        status: &mut SimStatus,
        profile: &mut SimProfile,
    ) {
        let _ = profile;

        for _ in 0..self.required_comb_passes {
            self.eval_comb_full(mask_cache, status, profile);
            #[cfg(feature = "profile")]
            {
                profile.comb_eval_count += 1;
            }
        }
    }

    /// Evaluate unified comb once: one pass of the whole settle.
    pub fn eval_comb_full(
        &self,
        mask_cache: &mut MaskCache,
        status: &mut SimStatus,
        profile: &mut SimProfile,
    ) {
        let _ = profile;
        #[cfg(feature = "profile")]
        let start = std::time::Instant::now();

        #[cfg(not(target_family = "wasm"))]
        let ran = self.run_whole(status);
        #[cfg(target_family = "wasm")]
        let ran = false;
        if !ran {
            for x in &self.comb_statements {
                dispatch_stmt_fast(x, mask_cache, status);
            }
        }

        #[cfg(feature = "profile")]
        {
            profile.eval_comb_full_ns += start.elapsed().as_nanos() as u64;
        }
    }
}

/// A cell that did not compile: its statements through the interpreter, with
/// the boundary watch the compiled cells carry.
///
/// # Safety
/// `comb` and `bits` point at the storage and the dirty words of the cell's
/// instance.
#[cfg(not(target_family = "wasm"))]
pub(crate) unsafe fn interpret_cell(
    plan: &opt::dataflow::DataflowPlan,
    k: usize,
    stmts: &[interp::Statement],
    comb: *const u8,
    bits: *mut u64,
    status: &mut SimStatus,
) {
    let watched = || -> Vec<u8> {
        let ranges = plan.boundary[k].iter();
        ranges
            // SAFETY: the caller's.
            .flat_map(|&(a, b)| unsafe {
                std::slice::from_raw_parts(comb.add(a as usize), (b - a) as usize)
            })
            .copied()
            .collect()
    };
    let before = watched();
    let mut mc = MaskCache::default();
    for x in stmts {
        dispatch_stmt_fast(x, &mut mc, status);
    }
    let mark = |marks: &[(u32, u64)]| {
        for &(w, m) in marks {
            // SAFETY: the dirty words cover every reader.
            unsafe { *bits.add(w as usize) |= m };
        }
    };
    if plan.mark_always[k] || before != watched() {
        mark(&plan.consumers[k]);
    }
    mark(plan.on_run.get(k).map_or(&[], |v| &v[..]));
}

/// The bytes of `ranges` in `buf`, back to back.
fn gather_ranges(buf: &[u8], ranges: &[(u32, u32)]) -> Vec<u8> {
    let mut out = Vec::with_capacity(ranges.iter().map(|&(a, b)| (b - a) as usize).sum());
    for &(a, b) in ranges {
        out.extend_from_slice(&buf[a as usize..b as usize]);
    }
    out
}

/// The inverse of `gather_ranges`.
///
/// # Safety
/// Every range lies inside the buffer `buf` points to.
unsafe fn scatter_ranges(buf: *mut u8, ranges: &[(u32, u32)], data: &[u8]) {
    let mut p = 0usize;
    for &(a, b) in ranges {
        let n = (b - a) as usize;
        // SAFETY: the caller guarantees the range is in bounds.
        unsafe { std::ptr::copy_nonoverlapping(data[p..p + n].as_ptr(), buf.add(a as usize), n) };
        p += n;
    }
}

/// Mark every cell of `p`.
fn fill_cell_bits(dirty: &mut [u64], p: &crate::ir::opt::dataflow::Partition) {
    if p.cells == 0 {
        return;
    }
    let words = p.cell_words();
    let last = words.end - 1;
    dirty[words].fill(u64::MAX);
    let tail = p.cells % 64;
    if tail != 0 {
        dirty[last] = (1u64 << tail) - 1;
    }
}
