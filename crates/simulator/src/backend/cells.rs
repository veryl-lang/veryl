//! Compiles the cells of a dataflow plan, and keeps the settles made.

#[cfg(not(target_family = "wasm"))]
use crate::HashMap;
#[cfg(not(target_family = "wasm"))]
use crate::backend::native::{
    Code,
    runs::{Counters, Runs},
};
use crate::ir::opt::dataflow::{CellLayout, DataflowPlan, Partition};
#[cfg(not(target_family = "wasm"))]
use crate::ir::opt::dataflow::{GateReads, diag, plan_given};
#[cfg(not(target_family = "wasm"))]
use crate::ir::opt::owners::OwnerInputs;
#[cfg(not(target_family = "wasm"))]
use crate::ir::sir;

/// A module's dataflow settle: its compiled cells, those of its templates,
/// and the layout of the root and the template instances.  Without a root,
/// only the instances use the marks.
pub struct CellSpace {
    pub root: Option<std::sync::Arc<DataflowRt>>,
    pub templates: Vec<std::sync::Arc<DataflowRt>>,
    pub layout: CellLayout,
}

impl CellSpace {
    /// The cells at the storage origin, where the settle follows their marks.
    pub fn root_set(&self) -> Option<&DataflowRt> {
        self.root.as_deref().filter(|rt| !rt.plan.whole)
    }

    /// The same where it runs them all.
    pub fn whole_root(&self) -> Option<&DataflowRt> {
        self.root.as_deref().filter(|rt| rt.plan.whole)
    }

    /// The cells of a partition; `None` where the root's did not compile.
    pub fn cells_of(&self, p: &Partition) -> Option<&std::sync::Arc<DataflowRt>> {
        match p.template {
            None => self.root.as_ref(),
            Some(t) => Some(&self.templates[t as usize]),
        }
    }
}

/// A planned dataflow settle and its compiled cells.
pub struct DataflowRt {
    pub plan: std::sync::Arc<DataflowPlan>,
    /// `(offset, bytes)` the cells keep in registers, never stored.
    pub localized: Vec<(isize, usize)>,
    #[cfg(not(target_family = "wasm"))]
    pub jit: DataflowJit,
    #[cfg(not(target_family = "wasm"))]
    pub source: std::sync::Arc<Source>,
    /// Whether each cell is laid out by what a run counted.
    #[cfg(not(target_family = "wasm"))]
    pub laid_out: Vec<bool>,
}

/// What a compile of cells knows of the runs of their blocks.
#[cfg(not(target_family = "wasm"))]
#[derive(Clone, Copy)]
pub enum CellRuns<'a> {
    Unknown,
    /// These cells are to count them.
    Count(&'a [bool]),
    /// What each cell of such a compile counted; one that did not count
    /// stays as it is.
    Counted(&'a [Option<Code>]),
}

/// What a dataflow settle is planned and compiled from.
#[cfg(not(target_family = "wasm"))]
pub struct Source {
    pub stmts: std::sync::Arc<Vec<sir::Statement>>,
    pub inputs: Option<std::sync::Arc<OwnerInputs>>,
    pub localize: Option<crate::ir::plan::planned::LocalizeInfo>,
    pub gates: Vec<GateReads>,
    pub config: crate::ir::Config,
    /// Where the last build of the design left its cells' code.
    pub last: crate::ir::keep::last_build::LastBuild,
    /// Where the settle is kept for other builds.
    pub key: u128,
    /// Whether each dirty word is run on its own, as those of a template's
    /// classes are.
    pub by_word: bool,
}

#[cfg(not(target_family = "wasm"))]
impl DataflowRt {
    /// Runs the marked cells of dirty word `w`, `interpret` those that did not
    /// compile.
    ///
    /// # Safety
    /// The pointers address the storage of one of the cells' instances, its
    /// log and its dirty words.
    pub unsafe fn run_word(
        &self,
        w: usize,
        [ff, comb]: [*const u8; 2],
        log: *mut u8,
        bits: *mut u64,
        interpret: &mut dyn FnMut(usize),
    ) {
        // SAFETY: a cell only sets bits of the instance, through the same
        // pointer.
        unsafe {
            loop {
                let b = *bits.add(w);
                if b == 0 {
                    break;
                }
                *bits.add(w) = b & (b - 1);
                let k = w * 64 + b.trailing_zeros() as usize;
                match self.jit.funcs[k] {
                    Some(f) => *bits.add(w) |= f.call(ff, comb, log, bits as isize),
                    None => interpret(k),
                }
            }
        }
    }
}

#[cfg(not(target_family = "wasm"))]
impl Source {
    /// The cells of `regroup`, which came from another plan of the same.
    pub fn plan_again(&self, regroup: crate::ir::opt::regroup::Regroup) -> Option<DataflowPlan> {
        plan_given(&self.stmts, self.inputs.as_deref()?, &self.gates, regroup)
    }
}

/// How a compile runs.
#[cfg(not(target_family = "wasm"))]
pub struct Limits {
    pub threads: usize,
    /// Set when nobody wants the result any more.
    pub stop: std::sync::Arc<std::sync::atomic::AtomicBool>,
}

#[cfg(not(target_family = "wasm"))]
impl Default for Limits {
    fn default() -> Self {
        let threads = std::thread::available_parallelism().map_or(1, |p| p.get());
        Limits {
            threads: threads.clamp(1, 8),
            stop: Default::default(),
        }
    }
}

#[cfg(not(target_family = "wasm"))]
impl Limits {
    pub fn stopped(&self) -> bool {
        self.stop.load(std::sync::atomic::Ordering::Relaxed)
    }
}

/// One function per cell, indexed like `DataflowPlan::cells`.
#[cfg(not(target_family = "wasm"))]
pub struct DataflowJit {
    /// `None` for a cell that did not compile; `interp` holds it.
    pub funcs: Vec<Option<crate::FuncPtr>>,
    /// The cells the dispatcher interprets, with their statements.
    pub interp: Vec<(usize, Vec<sir::Statement>)>,
    /// The settle loops over `table`, when every cell compiled: one of all
    /// words, or one of each (see `Source::by_word`).
    pub loops: Vec<crate::backend::native::entry::Settle>,
    _table: Box<[crate::FuncPtr]>,
    /// What the cells count in, if they do.
    _counters: Vec<Counters>,
    _keepalive: Vec<memmap2::Mmap>,
}

/// Compile every cell of `planned`, in parallel. The code comes back too when
/// some of it counts.
#[cfg(not(target_family = "wasm"))]
pub fn compile(
    source: std::sync::Arc<Source>,
    planned: DataflowPlan,
    limits: &Limits,
    runs: CellRuns,
) -> Option<(DataflowRt, Vec<Option<Code>>)> {
    let plan = &planned;
    let config = &source.config;
    let stmts = &source.stmts[..];
    use crate::backend::code_cache;
    use crate::backend::runtime::{
        CellWatch, PERFMAP_CELL, build_cell_dispatcher, class_cell, no_cell, place_words, word_cell,
    };
    let t = std::time::Instant::now();
    let n = plan.cells.len();
    let locals: Vec<Vec<(isize, usize)>> = match &source.localize {
        Some(info) => crate::backend::cell_locals::cell_locals(stmts, plan, info),
        None => vec![Vec::new(); n],
    };
    let locals = &locals;
    // Where each comparing cell's range shadows start, past the dirty words.
    let shadows: Vec<Option<u32>> = {
        let bits = (plan.bit_words() * 8) as u32;
        let compares = |k: usize| !plan.boundary[k].is_empty() && !plan.mark_always[k];
        let places = plan.shadows().0.into_iter().enumerate();
        places
            .map(|(k, at)| compares(k).then_some(bits + at))
            .collect()
    };
    let shadows = &shadows;
    let body = |k: usize| -> Vec<sir::Statement> {
        plan.cells[k]
            .iter()
            .map(|&i| stmts[i as usize].clone())
            .collect()
    };
    let is_call = |s: &sir::Statement| matches!(s, sir::Statement::TemplateCall(_));
    let class_calls = {
        if stmts.iter().any(is_call) {
            let cells: Vec<Vec<&sir::Statement>> = plan
                .cells
                .iter()
                .map(|c| c.iter().map(|&i| &stmts[i as usize]).collect())
                .collect();
            crate::ir::hier::cells::call_batches(&cells, plan)
        } else {
            HashMap::default()
        }
    };
    let class_call = |k: usize| -> Option<crate::backend::lir::ClassCall> {
        let [i] = plan.cells[k][..] else {
            return None;
        };
        let sir::Statement::TemplateCall(c) = &stmts[i as usize] else {
            return None;
        };
        let batch = class_calls.get(&k).map_or(&[][..], |m| &m[1..]);
        Some(crate::backend::lir::ClassCall {
            run: c.hier.run,
            batch: batch.iter().map(|m| (m.0 as u32, m.3)).collect(),
        })
    };
    let class_call = &class_call;
    let per = n.div_ceil(limits.threads).max(1);
    // A call is known by the number of what it runs, not by its statement,
    // which holds the address of code.
    let calls: Vec<_> = (0..n).filter_map(|k| Some((k, class_call(k)?))).collect();
    let at: Vec<usize> = (0..stmts.len()).filter(|&i| is_call(&stmts[i])).collect();
    let own: std::borrow::Cow<[sir::Statement]> = if at.is_empty() {
        stmts.into()
    } else {
        stmts.iter().filter(|s| !is_call(s)).cloned().collect()
    };
    let rest = (plan, locals, config.use_4state, calls, at);
    let key = code_cache::key("cells", &own, rest);
    let kept = |key: Option<code_cache::Key>| {
        let key = key.filter(|_| matches!(runs, CellRuns::Unknown))?;
        code_cache::load(key).filter(|c| c.len() == n)
    };
    let found = kept(key.map(code_cache::Key::laid_out));
    let all_laid = found.is_some();
    let found = found.or_else(|| kept(key));
    let hit = found.is_some();
    // One of the last build's cells is found by all that `word_cell` and
    // `class_cell` read.
    let last = source.last;
    let follows = !hit && key.is_some() && last.is_kept();
    let made_from = |k: usize, watch: &CellWatch| {
        let body = plan.cells[k].iter().map(|&i| &stmts[i as usize]);
        let body: Vec<_> = body.filter(|s| !is_call(s)).collect();
        let four = config.use_4state;
        code_cache::Key::of((body, watch, &locals[k], four, class_call(k)))
    };
    let made_from = &made_from;
    let old = match runs {
        CellRuns::Counted(_) => Default::default(),
        _ if follows => last.load_code(),
        _ => Default::default(),
    };
    let old = &old;
    // Each with what it was made from and whether counts laid it out.
    type Made = (Option<Code>, Option<code_cache::Key>, bool);
    let found = found.map(|f| {
        let laid = (!all_laid).then(|| last.laid_out(key?)).flatten();
        let laid = laid.filter(|l| l.len() == n);
        let laid = laid.unwrap_or_else(|| vec![all_laid; n]);
        let made = f.into_iter().zip(laid);
        made.map(|(c, laid)| (c, None, laid)).collect()
    });
    let made: Vec<Made> = found.unwrap_or_else(|| {
        std::thread::scope(|sc| {
            let handles: Vec<_> = (0..n)
                .step_by(per)
                .map(|lo| {
                    std::thread::Builder::new()
                        .stack_size(crate::IR_WALK_STACK_BYTES)
                        .spawn_scoped(sc, move || {
                            (lo..(lo + per).min(n))
                                .take_while(|_| !limits.stopped())
                                .map(|k| {
                                    if plan.cells[k].is_empty() {
                                        let nothing = follows.then(|| code_cache::Key::of(()));
                                        return (None, nothing, true);
                                    }
                                    let watch = CellWatch {
                                        boundary: &plan.boundary[k],
                                        consumers: &plan.consumers[k],
                                        always: plan.mark_always[k],
                                        shadow: shadows[k].map(|at| {
                                            let r = plan.range_consumers.get(k);
                                            (r.map_or(&[][..], |v| v.as_slice()), at)
                                        }),
                                        on_run: plan.on_run.get(k).map_or(&[], |v| &v[..]),
                                        own: (k / 64) as u32,
                                    };
                                    let from = follows.then(|| made_from(k, &watch));
                                    let counts = matches!(runs, CellRuns::Count(of) if of[k]);
                                    if let Some((code, laid)) = from.and_then(|f| old.get(f))
                                        && (laid || !counts)
                                    {
                                        return (code, from, laid);
                                    }
                                    let counted;
                                    let mut laid = false;
                                    let runs = match runs {
                                        CellRuns::Unknown => Runs::Unknown,
                                        CellRuns::Count(of) if of[k] => Runs::Count,
                                        CellRuns::Count(_) => Runs::Unknown,
                                        CellRuns::Counted(by) => {
                                            let Some(code) = &by[k] else {
                                                return (None, from, true);
                                            };
                                            let Some(n) = &code.counters else {
                                                return (Some(code.clone()), from, true);
                                            };
                                            laid = true;
                                            counted = n.read();
                                            Runs::Known(&counted)
                                        }
                                    };
                                    if let Some(call) = class_call(k) {
                                        return (class_cell(call, &watch), from, true);
                                    }
                                    let body = body(k);
                                    let code = word_cell(config, &body, &watch, &locals[k], runs);
                                    (code, from, laid)
                                })
                                .collect::<Vec<Made>>()
                        })
                })
                .collect();
            handles
                .into_iter()
                .flat_map(|h| h.ok().and_then(|h| h.join().ok()).unwrap_or_default())
                .collect()
        })
    });
    if made.len() != n {
        return None;
    }
    let laid_out: Vec<bool> = made.iter().map(|m| m.2).collect();
    let made_from: Option<Vec<_>> = made.iter().map(|m| Some((m.1?, m.2))).collect();
    let mut results: Vec<Option<Code>> = made.into_iter().map(|m| m.0).collect();
    let to = match runs {
        CellRuns::Unknown => key.filter(|_| !hit),
        CellRuns::Count(_) => None,
        CellRuns::Counted(_) => key.map(code_cache::Key::laid_out),
    };
    if let Some(key) = to {
        code_cache::save(key, &results.iter().map(Option::as_ref).collect::<Vec<_>>());
    }
    if let (Some(key), Some(made_from), false) =
        (key, &made_from, matches!(runs, CellRuns::Count(_)))
    {
        last.save_code(key, made_from);
    }
    let mut funcs = Vec::with_capacity(n);
    let mut interp = Vec::new();
    let mut keep = Vec::new();
    for (k, r) in results.iter().enumerate() {
        if plan.cells[k].is_empty() {
            funcs.push(Some(no_cell()));
            continue;
        }
        let placed = r.as_ref().and_then(|c| {
            PERFMAP_CELL.with(|c| c.set(Some((k, n))));
            let r = place_words(c, &[], &body(k));
            PERFMAP_CELL.with(|c| c.set(None));
            r
        });
        match placed {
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
            "[dataflow] jit: {n} cells in {:.2} s, {} of the last build, {} interpreted",
            t.elapsed().as_secs_f64(),
            old.used(),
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
    let words = table.len().div_ceil(64);
    let per = if source.by_word { 1 } else { words.max(1) };
    let made = (0..words).step_by(per).map(|w| {
        let (f, m) = build_cell_dispatcher(&table, w..w + per)?;
        keep.extend(m);
        Some(f)
    });
    let loops = made.collect::<Option<Vec<_>>>().unwrap_or_default();
    let jit = DataflowJit {
        funcs,
        interp,
        loops,
        _table: table,
        _counters: results
            .iter()
            .flatten()
            .filter_map(|c| c.counters.clone())
            .collect(),
        _keepalive: keep,
    };
    let rt = DataflowRt {
        plan: planned.into(),
        localized,
        jit,
        source,
        laid_out,
    };
    if !matches!(runs, CellRuns::Count(_)) {
        results.clear();
    }
    // Only the counters of these are of use from here on.
    for c in results
        .iter_mut()
        .flatten()
        .filter(|c| c.counters.is_some())
    {
        c.bytes = Vec::new();
    }
    Some((rt, results))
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

/// Has the builds to come use `new` where they would have used `old`.
#[cfg(not(target_family = "wasm"))]
pub fn cache_replace(old: &DataflowRt, new: &std::sync::Arc<DataflowRt>) {
    if let Ok(mut c) = CACHE.lock()
        && let Some(CacheSlot::Done(rt)) = c.as_mut().and_then(|m| m.get_mut(&old.source.key))
        && std::ptr::eq(&**rt, old)
    {
        *rt = new.clone();
    }
}
