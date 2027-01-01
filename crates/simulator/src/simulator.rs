use crate::component::loader::ComponentError;
use crate::component::runtime::{RuntimeComponent, build_components};
use crate::edge_levels::{EdgeLevels, NetSet};
use crate::ir::run::reference::LogMark;
use crate::ir::{
    Event, Ir, ModuleVariables, Snapshot, Value, VarId, VarOffset, VarPath, dispatch_stmt_fast,
    interp, read_native_value, write_native_value,
};
use crate::sim_status::SimStatus;
use crate::switches::{Check, Diag};
use crate::wave_dumper::{DumpVar, WaveDumper};
use crate::write_log::{
    clear_event_write_log, ff_commit_from_log, ff_commit_from_log_marking, set_event_write_log,
};
use smallvec::SmallVec;
use std::collections::{BTreeSet, HashMap};
use std::env;
use std::str::FromStr;
use std::sync::Arc;
#[cfg(feature = "profile")]
use std::time::Instant;
use veryl_analyzer::value::MaskCache;

#[cfg(feature = "profile")]
#[derive(Default, Debug)]
pub struct SimProfile {
    pub step_count: u64,
    pub settle_comb_count: u64,
    pub comb_eval_count: u64,
    pub extra_pass_count: u64,
    pub converged_first_try: u64,
    pub settle_comb_ns: u64,
    pub event_eval_ns: u64,
    pub ff_swap_ns: u64,
    pub eval_comb_full_ns: u64,
}

#[cfg(not(feature = "profile"))]
#[derive(Default, Debug)]
pub struct SimProfile;

/// A reset held across a clock edge: `clock`'s step evaluates under the
/// asserted level, and the first step of the window also fires `reset`'s
/// assertion edge.
#[derive(Clone, Debug)]
pub struct ResetWindow {
    pub clock: Event,
    pub reset: Event,
    pub assertion_edge: bool,
}

/// How to evaluate an event and mark what it changed.
struct EventFacts {
    event: Event,
    /// Its entry of `Ir::event_statements`, whose vectors never move once the
    /// `Ir` is built; null where it has none.
    stmts: *const Vec<interp::Statement>,
    /// Whether it is in `Simulator::dirty_events`.
    writes_comb: bool,
    /// Its slice of `Simulator::watch_pool`.
    watch: Option<(u32, u32)>,
    blind: Option<Arc<Vec<(u32, u64)>>>,
    /// Whether its own code marks the readers (`Ir::marking_events`).
    marks: bool,
}

/// What evaluating an event did, before its commit.
struct EventResult {
    comb: Vec<u8>,
    /// The FF bytes a commit would now write, those of the events evaluated
    /// before this one included: a commit takes the last write of a byte.
    committed: crate::HashMap<u32, u8>,
}

pub struct Simulator {
    pub ir: Ir,
    pub time: u64,
    pub dump: Option<WaveDumper>,
    dump_vars: Vec<DumpVar>,
    wave_clock_levels: SmallVec<[(VarId, bool); 4]>,
    pub mask_cache: MaskCache,
    /// The end requests and assertion failures raised so far.
    pub status: SimStatus,
    comb_dirty: bool,
    /// Rising edges settled through the master clocks' cone alone.
    pub(crate) master_cone_settles: u64,
    pub profile: SimProfile,
    /// Which testbench statements are known not to invalidate the comb.
    /// Empty (the default) settles after every testbench statement.
    pub(crate) tb_dirty: crate::tb_dirty::TbDirtyFilter,
    /// What evaluating an event takes, looked up once per event.
    event_facts: Vec<EventFacts>,
    event_slots: HashMap<Event, usize>,
    /// The slot of the event evaluated last.
    last_slot: usize,
    /// The slot of each derived clock's event, once it has one.
    clock_slots: Vec<Option<u32>>,
    edges: EdgeLevels,
    /// Env-gated `VERYL_SIM_DIAG=write-log` diagnostics for the write-log
    /// commit path.  Accumulated across the run; `dump` is invoked
    /// automatically when the cycle counter crosses a logarithmic
    /// checkpoint (doubling cadence, capped at 1 M cycles).
    pub write_log_diag: WriteLogDiag,
    /// Env-gated `VERYL_SIM_DIAG=event` per-statement time attribution for
    /// event evaluation: (event, stmt index) → (cumulative ns, fires).
    pub event_diag: Option<HashMap<(Event, usize), (u64, u64)>>,
    /// Env-gated `VERYL_STEP_WATCH=path1,path2` debug watch: resolved
    /// variable pointers printed at each phase of `step_with_derived_clocks`.
    watch_vars: Vec<WatchVar>,
    /// User-defined component instances, created by `init_components`.
    pub components: Vec<RuntimeComponent>,
    /// `VERYL_SIM_THREADS`: the clock events an edge may run on threads.
    #[cfg(not(target_family = "wasm"))]
    event_threads: Option<crate::event_threads::EventThreads>,
    /// True while the IR declares components but `init_components` has not
    /// run; stepping in that state would silently skip every hook.
    components_pending: bool,
    /// Waveform handles for component trace variables:
    /// (handle, component index, trace variable index).
    trace_dump_vars: Vec<(crate::wave_dumper::VarHandle, usize, usize)>,
    /// Dataflow: events whose writes outside the FF log can reach a comb
    /// read and cannot be value-compared (unboundable, unresolvable, or over
    /// the watch cap), classified from `Ir::event_comb_writes` against the
    /// span table.
    dirty_events: crate::HashSet<Event>,
    /// Dataflow: per event, the comb byte ranges `(offset, len)` its
    /// statements can write and the comb can read, mostly FF-like registers
    /// held in comb storage (divided clock waves, misclassified FFs).
    /// Snapshotted before the event fires and compared after, so only a
    /// changed range marks its readers.  Disjoint from `dirty_events`.
    event_comb_watch: crate::HashMap<Event, (u32, u32)>,
    /// Flat storage behind `event_comb_watch`: each entry is a
    /// `(start, len)` slice of this pool.  Immutable after `new`, and the
    /// cache below holds indices — not pointers — so a future map insert
    /// cannot invalidate anything.
    watch_pool: Vec<(u32, u32)>,
    /// Scratch for the pre-fire snapshot (sized to the largest watch).
    comb_watch_scratch: Vec<u8>,
    /// Dataflow: per event with no watch but bounded writes, the readers of
    /// everything it can write, marked on every fire without a compare.
    dataflow_blind: crate::HashMap<Event, std::sync::Arc<Vec<(u32, u64)>>>,
    /// Dataflow: an event ran since the last commit without marking at its
    /// log pushes, so the commit must compare entry by entry.
    df_unmarked_push: bool,
    /// `VERYL_SIM_DIAG=state-digest`: a running hash of the FF storage after every
    /// step, printed on drop, to compare two runs' whole flop history.
    state_digest: Option<(u64, u64)>,
}

/// Disjoint cover of comb-buffer element byte ranges, as runs of equally
/// sized elements `(start, end, elem_len)`, for resolving an event's
/// static comb write offset to the bytes a change can occupy.  An unpacked
/// array lays its elements out consecutively and coalesces into one run —
/// an entry per element would scale with total memory depth.  Overlapping
/// runs (aliased storage) collapse into a single-element run; mere
/// adjacency is kept separate so a watch range stays one element wide.
fn comb_element_cover(ir: &Ir) -> Vec<(usize, usize, usize)> {
    let comb_base = ir.comb_values.as_ptr() as usize;
    let comb_end = comb_base + ir.comb_values.len();
    let mut v: Vec<(usize, usize, usize)> = Vec::new();
    ir.module_variables
        .for_each_storage(|_, native_bytes, ptrs| {
            // A 4-state element stores its mask bytes after the payload.
            let len = crate::ir::value_size(native_bytes, ir.use_4state);
            let from = v.len();
            for &ptr in ptrs {
                let p = ptr as usize;
                if !(comb_base..comb_end).contains(&p) {
                    continue;
                }
                let s = p - comb_base;
                let e = (s + len).min(comb_end - comb_base);
                match v[from..].last_mut() {
                    Some(run) if run.1 == s && run.2 == len => run.1 = e,
                    _ => v.push((s, e, len)),
                }
            }
        });
    v.sort_unstable();
    let mut out: Vec<(usize, usize, usize)> = Vec::with_capacity(v.len());
    for (s, e, l) in v {
        match out.last_mut() {
            Some(p) if s < p.1 => {
                p.1 = p.1.max(e);
                p.2 = p.1 - p.0;
            }
            _ => out.push((s, e, l)),
        }
    }
    out
}

/// `VERYL_SIM_DIAG=dataflow`: count the runtime paths where Rust stands in for
/// marks the compiled code did not set, reported at powers of two.
fn dataflow_fallback(kind: usize) {
    use std::sync::atomic::{AtomicU64, Ordering};
    static N: [AtomicU64; 2] = [AtomicU64::new(0), AtomicU64::new(0)];
    if !crate::ir::opt::dataflow::diag() {
        return;
    }
    let n = N[kind].fetch_add(1, Ordering::Relaxed) + 1;
    if n.is_power_of_two() && n >= 64 {
        let what = ["marking commit", "event comb watch"][kind];
        eprintln!("[dataflow] fallback {what}: {n}");
    }
}

/// The dataflow settle's counterpart: past this an event marks the readers of
/// everything it can write.  The compare is the only signal the readers get,
/// so it pays a larger one.
const DATAFLOW_WATCH_CAP_BYTES: usize = 64 * 1024;

/// The dataflow settle's instantiation-invariant products: span table and
/// the per-event comb-write classification (scratch no comb statement reads
/// is invisible; a bounded comb-reaching write is value-compared per fire;
/// everything else marks its readers, or all of the comb, on every fire).
/// Cached in `Ir::settle_info`, one build per module.
fn build_settle_info(ir: &Ir) -> crate::tb_dirty::SettleInfo {
    let diag = crate::ir::opt::dataflow::diag();
    let cap = DATAFLOW_WATCH_CAP_BYTES;
    let table = crate::tb_dirty::SpanTable::build(ir, &ir.comb_touched_offsets);
    let cover = comb_element_cover(ir);
    let elem_of = |off: usize| -> Option<(usize, usize)> {
        let i = cover.partition_point(|&(s, _, _)| s <= off);
        let &(s, e, l) = cover.get(i.checked_sub(1)?)?;
        if off >= e {
            return None;
        }
        let k = (off - s) / l;
        Some((s + k * l, (s + (k + 1) * l).min(e)))
    };
    let mut max_watch = 0usize;
    let mut dirty_events: crate::HashSet<Event> = Default::default();
    let mut event_comb_watch: crate::HashMap<Event, (u32, u32)> = Default::default();
    let mut watch_pool: Vec<(u32, u32)> = Vec::new();
    for (event, writes) in &ir.event_comb_writes {
        let Some(offs) = writes else {
            dirty_events.insert(event.clone());
            continue;
        };
        let mut ranges: Vec<(usize, usize)> = Vec::new();
        let mut unresolved = false;
        for &(lo, hi) in offs {
            if lo < 0 || hi < lo {
                unresolved = true;
                break;
            }
            let (lo, hi) = (lo as usize, hi as usize);
            if !table.comb_change_may_reach_comb(lo, hi - lo + 1) {
                continue;
            }
            match (elem_of(lo), elem_of(hi)) {
                (Some(a), Some(b)) => ranges.push((a.0, b.1.max(a.1))),
                _ => {
                    unresolved = true;
                    break;
                }
            }
        }
        if unresolved {
            if diag {
                eprintln!("[dataflow] event {event:?}: DIRTY (unresolved offset)");
            }
            dirty_events.insert(event.clone());
            continue;
        }
        if ranges.is_empty() {
            if diag {
                eprintln!("[dataflow] event {event:?}: CLEAN");
            }
            continue;
        }
        ranges.sort_unstable();
        let mut merged: Vec<(usize, usize)> = Vec::with_capacity(ranges.len());
        for (s, e) in ranges {
            match merged.last_mut() {
                Some(p) if s < p.1 => p.1 = p.1.max(e),
                _ => merged.push((s, e)),
            }
        }
        let total: usize = merged.iter().map(|&(s, e)| e - s).sum();
        if total > cap {
            if diag {
                eprintln!("[dataflow] event {event:?}: DIRTY (watch {total} bytes over cap)");
            }
            dirty_events.insert(event.clone());
            continue;
        }
        max_watch = max_watch.max(total);
        if diag {
            eprintln!(
                "[dataflow] event {event:?}: WATCH {total} bytes in {} ranges",
                merged.len()
            );
        }
        let start = watch_pool.len() as u32;
        watch_pool.extend(merged.iter().map(|&(s, e)| (s as u32, (e - s) as u32)));
        event_comb_watch.insert(event.clone(), (start, merged.len() as u32));
    }
    crate::tb_dirty::SettleInfo {
        table,
        dirty_events,
        event_comb_watch,
        watch_pool,
        max_watch,
    }
}

struct WatchVar {
    label: String,
    ptr: *const u8,
    native_bytes: usize,
    width: u32,
    /// Raw byte snapshot (payload + optional 4-state mask) for the
    /// change-only reporting used by `step_legacy`.
    last: Vec<u8>,
}

#[derive(Default)]
pub struct WriteLogDiag {
    pub enabled: bool,
    pub total_cycles: u64,
    pub total_entries: u64,
    pub max_entries_per_cycle: u32,
    pub cycles_with_entries: u64,
    /// Distinct `(offset, bytes)` destinations per cycle: all but the LAST
    /// entry to one is overwritten, so entries/destinations is the redundancy.
    pub total_destinations: u64,
    /// Scratch for the per-cycle distinct count; kept to avoid reallocating.
    dests: Vec<(u32, u8)>,
    next_print_cycle: u64,
}

impl WriteLogDiag {
    fn maybe_print(&mut self) {
        if !self.enabled {
            return;
        }
        if self.total_cycles >= self.next_print_cycle {
            // Doubling from 1 so a short workload reports at all: the old
            // schedule started at 1,000,000 and never fired under it.
            self.next_print_cycle = self.next_print_cycle.saturating_mul(2).max(1);
            self.dump();
        }
    }

    pub fn dump(&self) {
        let avg = if self.cycles_with_entries > 0 {
            self.total_entries as f64 / self.cycles_with_entries as f64
        } else {
            0.0
        };
        let redundancy = if self.total_destinations > 0 {
            self.total_entries as f64 / self.total_destinations as f64
        } else {
            0.0
        };
        eprintln!(
            "[write_log_diag] cycles={} cycles_with_entries={} total_entries={} max_per_cycle={} \
             avg_per_active_cycle={:.2} distinct_destinations={} redundancy={:.1}x",
            self.total_cycles,
            self.cycles_with_entries,
            self.total_entries,
            self.max_entries_per_cycle,
            avg,
            self.total_destinations,
            redundancy,
        );
    }
}

/// `VERYL_SIM_CHECK=master-cone`: follow every cone settle with a full settle
/// and fail on any difference.
fn master_cone_check() -> bool {
    Check::MasterCone.on()
}

impl Simulator {
    pub fn new(ir: Ir, dump: Option<WaveDumper>) -> Self {
        let n_derived = ir.derived_clock_schedule.clocks.len();
        let n_derived_resets = ir.derived_clock_schedule.resets.len();
        let components_pending = !ir.external_components.is_empty();
        let edges = EdgeLevels::new(&ir);
        let mut ret = Self {
            ir,
            time: 0,
            dump: None,
            dump_vars: Vec::new(),
            wave_clock_levels: SmallVec::new(),
            mask_cache: MaskCache::default(),
            status: SimStatus::default(),
            comb_dirty: true,
            master_cone_settles: 0,
            profile: Default::default(),
            tb_dirty: Default::default(),
            event_facts: Vec::new(),
            event_slots: HashMap::new(),
            last_slot: 0,
            clock_slots: vec![None; n_derived],
            edges,
            write_log_diag: WriteLogDiag {
                enabled: Diag::WriteLog.on(),
                next_print_cycle: 1,
                ..Default::default()
            },
            event_diag: (Diag::Event.on()).then(HashMap::default),
            watch_vars: Vec::new(),
            components: Vec::new(),
            #[cfg(not(target_family = "wasm"))]
            event_threads: None,
            components_pending,
            trace_dump_vars: Vec::new(),
            dirty_events: Default::default(),
            event_comb_watch: Default::default(),
            watch_pool: Vec::new(),
            comb_watch_scratch: Vec::new(),
            dataflow_blind: Default::default(),
            df_unmarked_push: false,
            state_digest: (Diag::StateDigest.on()).then_some((0xcbf2_9ce4_8422_2325, 0)),
        };

        #[cfg(not(target_family = "wasm"))]
        {
            ret.event_threads = crate::sim_threads::pool()
                .and_then(|pool| crate::event_threads::EventThreads::new(&ret.ir, pool));
        }

        if ret.ir.dataflow.is_some() {
            // An event's comb writes are compared per fire to mark their
            // readers.
            let info = Arc::clone(
                ret.ir
                    .settle_info
                    .get_or_init(|| Arc::new(build_settle_info(&ret.ir))),
            );
            ret.dirty_events = info.dirty_events.clone();
            ret.event_comb_watch = info.event_comb_watch.clone();
            ret.watch_pool = info.watch_pool.clone();
            ret.comb_watch_scratch = vec![0u8; info.max_watch];
            ret.mark_unwatched_events();
        }

        // Reset nets start DEASSERTED: zeroed storage reads as ASSERTED on an
        // active-low reset and would hold every `if_reset` block from time 0.
        // A driven net is overwritten by the first comb settle, so this decides
        // only the nets an external driver owns.
        let reset_ids: Vec<VarId> = ret
            .ir
            .module_variables
            .variables
            .iter()
            .chain(&ret.ir.tb_variables)
            .filter(|(_, x)| x.r#type.is_reset())
            .map(|(id, _)| *id)
            .collect();
        for id in reset_ids {
            ret.set_reset_level(&id, false);
        }

        if Diag::DerivedClock.on() {
            let resets = &ret.ir.derived_clock_schedule.resets;
            eprintln!(
                "[derived_reset] {} resets on {} nets",
                resets.iter().map(|r| r.members.len()).sum::<usize>(),
                resets.len()
            );
            fn find_var_by_ptr(
                module: &ModuleVariables,
                ptr: *const u8,
                prefix: &str,
            ) -> Option<String> {
                for v in module.variables.values() {
                    if v.current_values.first().copied() == Some(ptr as *mut u8) {
                        return Some(format!("{prefix}{}", v.path));
                    }
                }
                for child in module.children() {
                    if let Some(n) = find_var_by_ptr(
                        &child,
                        ptr,
                        &format!("{prefix}{}.", child.qualified_name()),
                    ) {
                        return Some(n);
                    }
                }
                None
            }
            for (i, clk) in ret.ir.derived_clock_schedule.clocks.iter().enumerate() {
                let raw = clk.current_offset.raw();
                let ptr = if raw >= 0 {
                    if clk.current_offset.is_ff() {
                        unsafe { ret.ir.ff_values.as_ptr().add(raw as usize) }
                    } else {
                        unsafe { ret.ir.comb_values.as_ptr().add(raw as usize) }
                    }
                } else {
                    std::ptr::null()
                };
                let name = find_var_by_ptr(&ret.ir.module_variables, ptr, "")
                    .unwrap_or_else(|| format!("{:?}@{raw}", clk.var_id));
                eprintln!(
                    "[derived_clock] [{i}] {name} is_ff={} master_gated={} has_events={}",
                    clk.current_offset.is_ff(),
                    clk.master_gated,
                    ret.ir
                        .event_statements
                        .contains_key(&Event::clock(clk.var_id)),
                );
            }
        }

        if Diag::Variables.on() {
            fn dump_tree(module: &ModuleVariables, prefix: &str) {
                for var in module.variables.values() {
                    eprintln!("[step_watch_list] {prefix}{}", var.path);
                }
                for child in module.children() {
                    dump_tree(&child, &format!("{prefix}{}.", child.qualified_name()));
                }
            }
            dump_tree(&ret.ir.module_variables, "");
        }

        if let Ok(watch) = env::var("VERYL_STEP_WATCH") {
            for path in watch.split(',').filter(|s| !s.is_empty()) {
                // Optional unpacked-array element selector: `a.b.gpr[4]`.
                let (base, elem) = match path.rfind('[') {
                    Some(pos) if path.ends_with(']') => {
                        match path[pos + 1..path.len() - 1].parse::<usize>() {
                            Ok(i) => (&path[..pos], Some(i)),
                            Err(_) => (path, None),
                        }
                    }
                    _ => (path, None),
                };
                // ALL matches: one path can resolve to several storages (see
                // `find_variables`).
                let found: Vec<(*const u8, usize, u32)> = ret
                    .ir
                    .module_variables
                    .find_variables(&VarPath::from_str(base).unwrap())
                    .iter()
                    .filter_map(|x| {
                        let ptr = *x.current_values.get(elem.unwrap_or(0))?;
                        Some((ptr as *const u8, x.native_bytes, x.width as u32))
                    })
                    .collect();
                if found.is_empty() {
                    eprintln!("[step_watch] UNRESOLVED: {path}");
                }
                let multi = found.len() > 1;
                for (k, (ptr, native_bytes, width)) in found.into_iter().enumerate() {
                    let label = if multi {
                        format!("{path}#{k}")
                    } else {
                        path.to_string()
                    };
                    ret.watch_vars.push(WatchVar {
                        label,
                        ptr,
                        native_bytes,
                        width,
                        last: Vec::new(),
                    });
                }
            }
        }

        if let Some(dumper) = dump {
            ret.setup_dump(dumper);
        }

        // Seed prev values from the initial post-settle state.
        if n_derived > 0 || n_derived_resets > 0 {
            ret.do_settle_comb();
            ret.edges.refresh(&ret.ir);
            ret.edges.prev_clocks.copy_from(&ret.edges.clocks);
            ret.edges.prev_resets.copy_from(&ret.edges.resets);
        }

        ret
    }

    fn derived_reset_members(&self, resets: &NetSet) -> SmallVec<[VarId; 4]> {
        resets
            .iter()
            .flat_map(|i| {
                self.ir.derived_clock_schedule.resets[i]
                    .members
                    .iter()
                    .copied()
            })
            .collect()
    }

    /// Re-arm every derived reset against the state as it now reads.
    fn snapshot_derived_reset_levels(&mut self) {
        self.edges.refresh(&self.ir);
        self.edges.prev_resets.copy_from(&self.edges.resets);
    }

    /// Fire `Event::Clock` for a batch of derived clocks that reached their
    /// active level together, as one event region.  The caller must have
    /// settled first.
    ///
    /// `fired` is the step's record of which clocks have already fired, shared
    /// with `step_with_derived_clocks`: one clock fires at most once per step,
    /// wherever in the step it was detected.
    fn fire_derived_clock_batch(&mut self, batch: &NetSet, fired: &mut NetSet) {
        for i in batch.iter() {
            fired.insert(i);
        }
        self.fire_derived_clock_batch_once(batch);
        self.do_settle_comb();
        // A clock that rose BECAUSE this batch committed reaches its own
        // blocks here, in the same half period -- the rule the reset chain
        // below already follows.  It cannot be left to the next step: the
        // end-of-step snapshot records the new level, so the post-commit
        // chain loop would see no edge and the domain would never run.
        //
        // `prev_clocks` alone cannot express "rose because of
        // this batch": it is refreshed once per step, AFTER this call, so a
        // clock the post-commit loop already fired still reads `prev == 0`
        // here and its level is still 1.  `fired` is what separates the two.
        let n = self.ir.derived_clock_schedule.clocks.len();
        for _ in 0..n {
            // Master-gated combinational clocks are the caller's to fire.
            let chained = self.risen_clocks(fired);
            if chained.is_empty() {
                break;
            }
            for i in chained.iter() {
                fired.insert(i);
            }
            self.fire_derived_clock_batch_once(&chained);
            self.do_settle_comb();
        }
        // The batch can have asserted an async reset; that reaches its
        // blocks here, in the same half period.
        self.fire_asserted_derived_resets();
    }

    /// The clocks that are not master-gated, have not `fired` and rose since
    /// the previous step.
    fn risen_clocks(&mut self, fired: &NetSet) -> NetSet {
        self.edges.refresh(&self.ir);
        let e = &self.edges;
        let risen = e.clocks.minus(&e.prev_clocks);
        risen.minus(&e.master_gated).minus(fired)
    }

    fn fire_derived_clock_batch_once(&mut self, batch: &NetSet) {
        let watch_enabled = !self.watch_vars.is_empty();
        let has_components = !self.components.is_empty();
        for i in batch.iter() {
            let vid = self.ir.derived_clock_schedule.clocks[i].var_id;
            if has_components {
                self.stage_components(&Event::clock(vid));
            }
        }
        if watch_enabled {
            self.dump_watch("before_negedge_batch");
        }
        for i in batch.iter() {
            self.eval_derived_clock(i);
        }
        self.commit_event_log();
        if watch_enabled {
            self.dump_watch("after_negedge_batch");
        }
        for i in batch.iter() {
            let vid = self.ir.derived_clock_schedule.clocks[i].var_id;
            if has_components {
                self.fire_components(&Event::clock(vid));
            }
        }
    }

    /// Fire `Event::Reset` for every derived reset that has just reached its
    /// asserted level, then settle and look again (an assertion can produce
    /// another).  The caller must have settled first.
    fn fire_asserted_derived_resets(&mut self) {
        let n = self.ir.derived_clock_schedule.resets.len();
        for _ in 0..=n {
            self.edges.refresh(&self.ir);
            let fired = self.edges.resets.minus(&self.edges.prev_resets);
            self.edges.prev_resets.copy_from(&self.edges.resets);
            if fired.is_empty() {
                return;
            }
            let has_components = !self.components.is_empty();
            let fired = self.derived_reset_members(&fired);
            if has_components {
                for &vid in &fired {
                    self.stage_components(&Event::reset(vid));
                }
            }
            for &vid in &fired {
                self.eval_event_stmts(&Event::reset(vid));
            }
            self.commit_event_log();
            for &vid in &fired {
                if has_components {
                    self.fire_components(&Event::reset(vid));
                }
            }
            self.do_settle_comb();
        }
    }

    fn set_input_clock_bit(&mut self, var_id: VarId, value: u8) {
        let Some(var) = self.ir.variable(&var_id) else {
            return;
        };
        let ptr = var.current_values[0];
        let native_bytes = var.native_bytes;
        if ptr.is_null() {
            return;
        }
        // SAFETY: ptr is heap-stable for `self.ir`'s lifetime.
        // Writes LSB only (clocks are 1-bit).
        unsafe {
            let v = if value != 0 { 1u8 } else { 0u8 };
            *ptr = v;
            if self.ir.use_4state {
                *ptr.add(native_bytes) = 0;
            }
        }
        // Clocks toggle every step: marking only the clock's readers keeps
        // the settle from rerunning every cell each step.
        self.ir
            .dataflow_mark_ptr(ptr, crate::ir::value_size(native_bytes, self.ir.use_4state));
        self.comb_dirty = true;
    }

    /// One step's flop state into the running digest (`VERYL_SIM_DIAG=state-digest`).
    #[cold]
    #[inline(never)]
    fn fold_state_digest(&mut self) {
        let Some((h, n)) = self.state_digest.as_mut() else {
            return;
        };
        let mut x = *h;
        for chunk in self.ir.ff_values.chunks(8) {
            let mut w = [0u8; 8];
            w[..chunk.len()].copy_from_slice(chunk);
            x = (x ^ u64::from_le_bytes(w)).wrapping_mul(0x0000_0100_0000_01b3);
            x ^= x >> 29;
        }
        *h = x;
        *n += 1;
    }

    /// Settle the comb list with whichever engine is configured.
    #[inline]
    fn do_settle_comb(&mut self) {
        #[cfg(not(target_family = "wasm"))]
        if let Some(swap) = self.ir.new_cells() {
            self.take_cells(swap);
        }
        self.ir
            .settle_comb(&mut self.mask_cache, &mut self.status, &mut self.profile);
        self.comb_dirty = false;
    }

    /// Goes on with new cells: everything that names cells by number follows.
    #[cfg(not(target_family = "wasm"))]
    #[cold]
    fn take_cells(&mut self, swap: crate::backend::cell_swap::Swap) {
        self.ir.take_cells(swap);
        self.forget_event_facts();
        self.mark_unwatched_events();
        // What is in the log marked the old cells.
        self.df_unmarked_push |= self.ir.write_log_buffer.count() != 0;
        if let Some(threads) = &mut self.event_threads {
            threads.take_cells(&self.ir);
        }
        for c in &mut self.components {
            c.resolve_output_marks(self.ir.use_4state, |ptr, len| {
                self.ir.dataflow_output_marks(ptr, len)
            });
        }
    }

    /// Lists the cells reading what each event may write, for the events
    /// `dataflow_blind` is about.
    fn mark_unwatched_events(&mut self) {
        let Some(df) = self.ir.dataflow.clone() else {
            return;
        };
        for (event, writes) in &self.ir.event_comb_writes {
            let Some(offs) = writes else { continue };
            if self.event_comb_watch.contains_key(event) || !self.dirty_events.contains(event) {
                continue;
            }
            if offs.iter().any(|&(lo, hi)| lo < 0 || hi < lo) {
                continue;
            }
            // Thousands of events each touch a few words of a bitmap
            // sized by the whole design, so build the words directly.
            let mut list: Vec<(u32, u64)> = Vec::new();
            for &(lo, hi) in offs {
                crate::marks::for_each_reader(
                    &df.layout.comb_marked,
                    lo as usize,
                    hi as usize + 1,
                    |c| list.push((c / 64, 1 << (c % 64))),
                );
            }
            list.sort_unstable_by_key(|w| w.0);
            list.dedup_by(|next, kept| {
                let same = next.0 == kept.0;
                if same {
                    kept.1 |= next.1;
                }
                same
            });
            self.dataflow_blind
                .insert(event.clone(), std::sync::Arc::new(list));
        }
    }

    /// Dump the `VERYL_SIM_DIAG=event` per-statement event-eval time
    /// attribution: top entries by cumulative time plus per-kind totals.
    /// No-op when the diagnostic is disabled.
    pub fn dump_event_diag(&self) {
        let Some(diag) = &self.event_diag else {
            return;
        };
        let classify = |event: &Event, idx: usize| -> String {
            let Some(stmts) = self.ir.event_statements.get(event) else {
                return "?".into();
            };
            match stmts.get(idx) {
                Some(interp::Statement::Event(_)) => "event".into(),
                Some(interp::Statement::HierClass(_)) => "hier".into(),
                Some(interp::Statement::Assign(_)) => "assign".into(),
                Some(interp::Statement::AssignDynamic(_)) => "assign_dyn".into(),
                Some(interp::Statement::If(_)) => "if".into(),
                Some(interp::Statement::Case(_)) => "case".into(),
                Some(interp::Statement::For(_)) => "for".into(),
                Some(interp::Statement::SequentialBlock(_)) => "seq".into(),
                Some(interp::Statement::SystemFunctionCall(_)) => "sysfn".into(),
                Some(interp::Statement::TbMethodCall { .. }) => "tbcall".into(),
                Some(interp::Statement::Break) => "break".into(),
                None => "?".into(),
            }
        };
        let mut rows: Vec<_> = diag.iter().collect();
        rows.sort_by_key(|(_, (ns, _))| std::cmp::Reverse(*ns));
        let total_ns: u64 = rows.iter().map(|(_, (ns, _))| ns).sum();
        let total_fires: u64 = rows.iter().map(|(_, (_, f))| f).sum();
        eprintln!(
            "=== event diag: {} entries, total {:.1}ms, {} fires ===",
            rows.len(),
            total_ns as f64 / 1e6,
            total_fires
        );
        let mut by_kind: HashMap<String, (u64, u64)> = HashMap::default();
        for (k, v) in diag {
            let kind = classify(&k.0, k.1);
            let coarse = kind.split('(').next().unwrap_or("?").to_string();
            let e = by_kind.entry(coarse).or_insert((0, 0));
            e.0 += v.0;
            e.1 += v.1;
        }
        let mut kinds: Vec<_> = by_kind.into_iter().collect();
        kinds.sort_by_key(|(_, (ns, _))| std::cmp::Reverse(*ns));
        for (kind, (ns, fires)) in &kinds {
            eprintln!(
                "  kind {:10} {:8.1}ms {:>9} fires ({:.0}ns/fire)",
                kind,
                *ns as f64 / 1e6,
                fires,
                *ns as f64 / (*fires).max(1) as f64
            );
        }
        for ((event, idx), (ns, fires)) in rows.iter().take(40) {
            eprintln!(
                "  {:8.2}ms {:>9} fires ({:>5.0}ns/f) {:24} {:?}[{}]",
                *ns as f64 / 1e6,
                fires,
                *ns as f64 / (*fires).max(1) as f64,
                classify(event, *idx),
                event,
                idx
            );
        }
    }

    pub fn set(&mut self, port: &str, value: Value) {
        let port = VarPath::from_str(port).unwrap();
        if let Some(id) = self.ir.ports.get(&port).copied() {
            self.set_var_by_id(&id, value);
        }
    }

    pub fn get(&mut self, port: &str) -> Option<Value> {
        self.ensure_comb_updated();

        let port = VarPath::from_str(port).unwrap();

        if let Some(id) = self.ir.ports.get(&port)
            && let Some(x) = self.ir.module_variables.variables.get(id)
        {
            let value = unsafe {
                read_native_value(
                    x.current_values[0],
                    x.native_bytes,
                    self.ir.use_4state,
                    x.width as u32,
                    false,
                )
            };
            Some(value)
        } else {
            None
        }
    }

    /// Get a variable value by hierarchical path (e.g., "dut.cnt").
    /// Searches all module variables including children.
    pub fn get_var(&mut self, path: &str) -> Option<Value> {
        self.ensure_comb_updated();

        let path = VarPath::from_str(path).unwrap();
        let found = self.ir.module_variables.find_variables(&path);
        let var = found.first()?;
        Some(unsafe {
            read_native_value(
                var.current_values[0],
                var.native_bytes,
                self.ir.use_4state,
                var.width as u32,
                false,
            )
        })
    }

    fn dump_watch(&self, tag: &str) {
        if self.watch_vars.is_empty() {
            return;
        }
        let mut line = format!("[step_watch] t={} {tag}:", self.time);
        for w in &self.watch_vars {
            let value = unsafe {
                read_native_value(w.ptr, w.native_bytes, self.ir.use_4state, w.width, false)
            };
            line.push_str(&format!(" {}={:x?}", w.label, value));
        }
        eprintln!("{line}");
    }

    /// Change-only watch used by `step_legacy`: prints a line per watched
    /// var whose raw storage bytes changed since the previous call.
    fn dump_watch_changes(&mut self, tag: &str) {
        let time = self.time;
        let use_4state = self.ir.use_4state;
        for w in &mut self.watch_vars {
            let span = w.native_bytes * (1 + use_4state as usize);
            let cur = unsafe { std::slice::from_raw_parts(w.ptr, span) };
            if w.last.as_slice() != cur {
                let value =
                    unsafe { read_native_value(w.ptr, w.native_bytes, use_4state, w.width, false) };
                eprintln!("[step_watch] t={time} {tag}: {}={:x?}", w.label, value);
                w.last = cur.to_vec();
            }
        }
    }

    pub fn ensure_comb_updated(&mut self) {
        if self.comb_dirty {
            #[cfg(feature = "profile")]
            let start = Instant::now();

            self.do_settle_comb();

            #[cfg(feature = "profile")]
            {
                self.profile.settle_comb_ns += start.elapsed().as_nanos() as u64;
            }
        }
    }

    #[track_caller]
    pub fn mark_comb_dirty(&mut self) {
        self.comb_dirty = true;
        self.ir.dataflow_mark_all();
    }

    /// `mark_comb_dirty` for a testbench store that may reach FF storage.
    #[track_caller]
    pub fn mark_ff_written(&mut self) {
        self.comb_dirty = true;
        self.ir.dataflow_mark_all();
        self.ir.run_every_gate();
    }

    pub fn get_clock(&self, port: &str) -> Option<Event> {
        let port = VarPath::from_str(port).unwrap();
        self.ir.ports.get(&port).map(|id| Event::clock(*id))
    }

    pub fn get_reset(&self, port: &str) -> Option<Event> {
        let port = VarPath::from_str(port).unwrap();
        let id = self.ir.ports.get(&port)?;
        let var = self.ir.module_variables.variables.get(id)?;
        var.r#type.is_reset().then_some(Event::reset(*id))
    }

    /// Drives a reset net to its asserted or deasserted level — all it takes
    /// to put the design in or out of reset, since `if_reset` samples the
    /// level at the next clock edge.
    pub fn set_reset_level(&mut self, id: &VarId, asserted: bool) {
        let high = asserted != self.ir.reset_active_low(id);
        self.set_var_by_id(id, Value::new(high as u64, 1, false));
    }

    /// One clock edge with `reset` asserted around it, for driving a design
    /// directly.  A testbench instead holds the level across the whole
    /// assertion window and calls `step_in_reset` per edge.
    pub fn step_reset(&mut self, clock: &Event, reset: &Event) {
        let id = reset.var_id();
        if let Some(ref id) = id {
            self.set_reset_level(id, true);
        }
        self.step_in_reset(clock, reset, true);
        if let Some(ref id) = id {
            self.set_reset_level(id, false);
        }
    }

    /// One clock edge taken while `reset` is asserted by the caller.
    ///
    /// `assertion_edge` also fires the reset's own event in the same step,
    /// which is what reaches a block whose clock is not running (an async
    /// reset asserting into a gated-off domain).  Components have a reset
    /// hook of their own, so they are staged and fired with the reset event.
    pub fn step_in_reset(&mut self, clock: &Event, reset: &Event, assertion_edge: bool) {
        let window = ResetWindow {
            clock: clock.clone(),
            reset: reset.clone(),
            assertion_edge,
        };
        self.step_events(std::slice::from_ref(clock), std::slice::from_ref(&window));
    }

    /// Event whose component hooks `event` fires: inside a reset window the
    /// RTL takes an ordinary clock edge while components keep their own
    /// reset hook.
    fn component_event<'a>(event: &'a Event, resets: &'a [ResetWindow]) -> &'a Event {
        resets
            .iter()
            .find(|window| window.clock == *event)
            .map_or(event, |window| &window.reset)
    }

    pub fn step(&mut self, event: &Event) {
        self.step_events(std::slice::from_ref(event), &[]);
    }

    /// Take one instant's edges: every event in `events` is evaluated
    /// against the same pre-edge state and the write log commits once, so
    /// domains whose clocks rise together read each other's old values (NBA).
    /// `resets` are the reset windows the instant lies in.
    ///
    /// Always inlined, with the derived-clock path kept out of line, so
    /// `step`'s one-event, no-reset call folds the loops away.
    #[inline(always)]
    pub fn step_events(&mut self, events: &[Event], resets: &[ResetWindow]) {
        // A missing init_components call would let the run pass vacuously
        // (no hook ever fires); catch that bug in debug builds without
        // paying an assert on every step.
        debug_assert!(
            !self.components_pending,
            "simulator has user-defined components but init_components was not called"
        );

        #[cfg(feature = "profile")]
        {
            self.profile.step_count += 1;
        }

        // Common case (no derived clocks) skips the edge-detect loop.
        if self.ir.derived_clock_schedule.is_empty() {
            self.step_legacy(events, resets);
        } else {
            self.step_with_derived_clocks(events, resets);
        }
    }

    /// Folds with `step_events`.
    #[inline(always)]
    fn step_legacy(&mut self, events: &[Event], resets: &[ResetWindow]) {
        // Install before settle_comb so comb-scope FF writes
        // (`--disable-ff-opt` path) hit a live log.
        // SAFETY: buffer outlives every dispatch_stmt_fast call below
        // and is cleared before this frame returns.
        unsafe {
            set_event_write_log(&mut self.ir.write_log_buffer);
        }

        if self.comb_dirty {
            #[cfg(feature = "profile")]
            let start = Instant::now();

            self.do_settle_comb();

            #[cfg(feature = "profile")]
            {
                self.profile.settle_comb_ns += start.elapsed().as_nanos() as u64;
            }
        }

        self.step_event_inner(events, resets);

        clear_event_write_log();
        self.comb_dirty = true;

        if !self.watch_vars.is_empty() {
            let tag = match events.first() {
                Some(Event::Clock(..)) => "clk",
                Some(Event::Reset(..)) => "rst",
                _ => "evt",
            };
            self.dump_watch_changes(tag);
        }

        if self.state_digest.is_some() {
            self.fold_state_digest();
        }
        self.status.latch();
        self.dump_variables();
    }

    /// Fire `event_statements[event]` then `ff_commit_from_log`.  The
    /// caller is responsible for `set_event_write_log`, `settle_comb`,
    /// and `dump_variables`.  Folds with `step_events`.
    #[inline(always)]
    fn step_event_inner(&mut self, events: &[Event], resets: &[ResetWindow]) {
        let has_components = !self.components.is_empty();
        if has_components {
            for event in events {
                self.stage_components(Self::component_event(event, resets));
            }
        }
        for event in events {
            self.eval_event_stmts(event);
        }
        self.eval_assertion_edges(resets);
        self.commit_event_log();
        if has_components {
            for event in events {
                self.fire_components(Self::component_event(event, resets));
            }
        }
    }

    /// Fire the assertion edges among `resets`; the caller commits them with
    /// the clock events.
    fn eval_assertion_edges(&mut self, resets: &[ResetWindow]) {
        for window in resets {
            if window.assertion_edge {
                self.eval_event_stmts(&window.reset);
            }
        }
    }

    /// Loads and creates every user-defined component in the IR, then runs
    /// `on_init` so initial output values are visible from the first
    /// settle. A returned error is a test failure.
    pub fn init_components(
        &mut self,
        seed_base: u64,
        test_name: &str,
    ) -> Result<(), ComponentError> {
        self.components_pending = false;
        if self.ir.external_components.is_empty() {
            return Ok(());
        }
        let mut components = build_components(&self.ir, seed_base, test_name)?;
        for c in &mut components {
            c.resolve_output_marks(self.ir.use_4state, |ptr, len| {
                self.ir.dataflow_output_marks(ptr, len)
            });
            c.on_init();
            c.drain_logs();
            if c.apply_outputs(self.ir.use_4state) && self.dump.is_some() {
                crate::wave_dumper::note_direct_write();
            }
        }
        self.comb_dirty = true;
        self.ir.dataflow_mark_all();
        for c in &components {
            if c.host.failed() {
                let mut msgs = vec![];
                for c in &mut components {
                    msgs.extend(c.host.take_failures());
                }
                return Err(ComponentError::InitFailed {
                    messages: msgs.join("\n"),
                });
            }
        }
        self.components = components;
        Ok(())
    }

    /// Stages pre-edge input values for every component listening to
    /// `event`. Must run before `commit_event_log`.
    fn stage_components(&mut self, event: &Event) {
        if self.components.is_empty() {
            return;
        }
        let mut components = std::mem::take(&mut self.components);
        for c in &mut components {
            if c.listens_to(event) {
                c.stage_inputs(&mut self.mask_cache);
            }
        }
        self.components = components;
    }

    /// Fires component hooks for `event` and writes dirty outputs back.
    /// Must run after `commit_event_log` (the same edge's RTL then never
    /// observes component outputs — NBA semantics).
    fn fire_components(&mut self, event: &Event) {
        if self.components.is_empty() {
            return;
        }
        let mut components = std::mem::take(&mut self.components);
        let mut wrote = false;
        let ir = &self.ir;
        let mut all = false;
        for c in &mut components {
            if c.listens_to(event) {
                c.fire(event, self.time);
                c.drain_logs();
                wrote |= c.apply_outputs_marking(
                    ir.use_4state,
                    &mut ir.dataflow_dirty.borrow_mut(),
                    &mut all,
                );
                if c.host.failed() || c.host.finish_requested() {
                    self.status.request_stop();
                }
            }
        }
        self.components = components;
        if all {
            self.ir.dataflow_mark_all();
        }
        if wrote {
            self.comb_dirty = true;
            // A waveform's gate hears about writes only through the log.  The
            // test is what keeps a run without one off this path entirely.
            if self.dump.is_some() {
                crate::wave_dumper::note_direct_write();
            }
        }
    }

    pub fn components_failed(&self) -> bool {
        self.components.iter().any(|c| c.host.failed())
    }

    pub fn take_component_failures(&mut self) -> Vec<String> {
        let mut msgs = vec![];
        for c in &mut self.components {
            msgs.extend(c.host.take_failures());
        }
        msgs
    }

    /// Hands the ports of a reference argument to a component instance for
    /// a method call; see [`crate::component::runtime::RuntimeComponent::hand_over_refs`].
    pub fn hand_over_component_refs(
        &mut self,
        inst: veryl_parser::resource_table::StrId,
        kind: u32,
        connects: &[u32],
    ) -> Result<crate::component::host::HostValue, String> {
        let Some(c) = self.components.iter_mut().find(|c| c.name_id == inst) else {
            let name = veryl_parser::resource_table::get_str_value(inst).unwrap_or_default();
            return Err(format!("unknown component instance `{name}`"));
        };
        Ok(c.hand_over_refs(kind, connects, &mut self.mask_cache))
    }

    /// Zero-time method call on a component instance. An `Err` carries the
    /// failure messages the component reported (the test fails
    /// immediately).
    pub fn call_component_method(
        &mut self,
        inst: veryl_parser::resource_table::StrId,
        method: veryl_parser::resource_table::StrId,
        args: &[crate::component::host::HostValue],
    ) -> Result<crate::component::host::HostValue, String> {
        let Some(idx) = self.components.iter().position(|c| c.name_id == inst) else {
            let name = veryl_parser::resource_table::get_str_value(inst).unwrap_or_default();
            return Err(format!("unknown component instance `{name}`"));
        };
        let method_name = veryl_parser::resource_table::get_str_value(method).unwrap_or_default();
        let mut components = std::mem::take(&mut self.components);
        let c = &mut components[idx];
        c.host.time = self.time;
        let result = c.instance.call_method(&mut c.host, &method_name, args);
        c.drain_logs();
        let failures = c.host.take_failures();
        // A finish asked for in the call ends the run at the end of the cycle.
        if c.host.finish_requested() {
            self.status.request_stop();
        }
        self.components = components;
        match result {
            Some(value) if failures.is_empty() => Ok(value),
            // Both `ctx.fail` during the call and a component error stop
            // the test immediately.
            None if failures.is_empty() => Err(format!("component method `{method_name}` failed")),
            _ => Err(failures.join("\n")),
        }
    }

    /// Fires `on_finish` on every component (end-of-test checks may still
    /// fail the test).
    pub fn finish_components(&mut self) {
        let mut components = std::mem::take(&mut self.components);
        for c in &mut components {
            c.on_finish();
            c.drain_logs();
        }
        self.components = components;
    }

    /// Evaluate `event_statements[event]` into the write log without
    /// committing, so simultaneous events (master + gated clocks) share
    /// one pre-commit state and one commit.
    fn eval_event_stmts(&mut self, event: &Event) {
        let slot = self.event_slot(event);
        self.eval_event_slot(slot);
    }

    /// `eval_event_stmts` for the `i`th derived clock.
    fn eval_derived_clock(&mut self, i: usize) {
        let slot = match self.clock_slots[i] {
            Some(slot) => slot as usize,
            None => {
                let clk = &self.ir.derived_clock_schedule.clocks[i];
                let slot = self.event_slot(&Event::clock(clk.var_id));
                self.clock_slots[i] = Some(slot as u32);
                slot
            }
        };
        self.eval_event_slot(slot);
    }

    fn event_slot(&mut self, event: &Event) -> usize {
        let last = self.event_facts.get(self.last_slot);
        if last.is_none_or(|f| f.event != *event) {
            self.last_slot = match self.event_slots.get(event) {
                Some(&slot) => slot,
                None => self.look_up_event(event),
            };
        }
        self.last_slot
    }

    #[cold]
    fn look_up_event(&mut self, event: &Event) -> usize {
        let stmts = self.ir.event_statements.get(event);
        let stmts = stmts.map_or(std::ptr::null(), |v| v as *const Vec<interp::Statement>);
        // An event absent from the classification fails closed: it marks
        // every reader rather than none.
        let classified = self.ir.event_comb_writes.contains_key(event);
        debug_assert!(
            classified || stmts.is_null(),
            "event {event:?} has code but no comb-write classification"
        );
        self.event_facts.push(EventFacts {
            event: event.clone(),
            stmts,
            writes_comb: !classified || self.dirty_events.contains(event),
            watch: self.event_comb_watch.get(event).copied(),
            blind: self.dataflow_blind.get(event).cloned(),
            marks: self.ir.marking_events.contains(event),
        });
        let slot = self.event_facts.len() - 1;
        self.event_slots.insert(event.clone(), slot);
        slot
    }

    /// Looks every event up again: which cells read what one writes changed.
    #[cfg(not(target_family = "wasm"))]
    fn forget_event_facts(&mut self) {
        self.event_facts.clear();
        self.event_slots.clear();
        self.clock_slots.fill(None);
    }

    fn eval_event_slot(&mut self, slot: usize) {
        let facts = &self.event_facts[slot];
        let (stmts_ptr, marks, watch) = (facts.stmts, facts.marks, facts.watch);
        if !matches!(facts.event, Event::Clock(..)) {
            self.ir.run_every_gate();
        }
        #[cfg(feature = "profile")]
        let event_start = Instant::now();

        let reference = self.run_reference_event(slot);

        // Snapshot the event's comb-reaching writes (`event_comb_watch`) so
        // an unchanged fire (a divided clock wave on its flat tick) marks no
        // reader.
        let dataflow = self.ir.dataflow.is_some();
        // Code built with the marks sets the readers' bits at each store, so
        // the fire needs no snapshot.
        let marked = dataflow && marks;
        let watch: Option<(u32, u32)> = if dataflow && !marked { watch } else { None };
        if let Some((ws, wl)) = watch {
            let mut pos = 0usize;
            for &(off, len) in &self.watch_pool[ws as usize..(ws + wl) as usize] {
                let (off, len) = (off as usize, len as usize);
                self.comb_watch_scratch[pos..pos + len]
                    .copy_from_slice(&self.ir.comb_values[off..off + len]);
                pos += len;
            }
        }

        if !stmts_ptr.is_null() {
            // SAFETY: only `take_cells` changes event_statements, between
            // settles.
            let statements: &Vec<interp::Statement> = unsafe { &*stmts_ptr };
            for x in statements {
                dispatch_stmt_fast(x, &mut self.mask_cache, &mut self.status);
            }
            if dataflow && !marked {
                self.df_unmarked_push = true;
                // What it stored may be read by a gate and no cell.
                self.ir.run_every_gate();
            }
        }
        if marked {
            // The code that ran set the readers' bits itself.
        } else if dataflow {
            match watch {
                Some((ws, wl)) => {
                    dataflow_fallback(1);
                    let mut pos = 0usize;
                    for &(off, len) in &self.watch_pool[ws as usize..(ws + wl) as usize] {
                        let (off, len) = (off as usize, len as usize);
                        if self.comb_watch_scratch[pos..pos + len]
                            != self.ir.comb_values[off..off + len]
                        {
                            self.ir.dataflow_mark_comb(off, off + len);
                        }
                        pos += len;
                    }
                }
                // An event with no statements writes nothing.
                None if stmts_ptr.is_null() => {}
                None if self.event_facts[slot].writes_comb => match &self.event_facts[slot].blind {
                    Some(list) => {
                        let mut dirty = self.ir.dataflow_dirty.borrow_mut();
                        for &(w, m) in list.iter() {
                            dirty[w as usize] |= m;
                        }
                    }
                    None => {
                        if crate::ir::opt::dataflow::diag() {
                            let event = &self.event_facts[slot].event;
                            static SEEN: std::sync::Mutex<Vec<String>> =
                                std::sync::Mutex::new(Vec::new());
                            let e = format!("{event:?}");
                            let mut seen = SEEN.lock().unwrap();
                            if !seen.contains(&e) {
                                let writes = self.ir.event_comb_writes.get(event);
                                eprintln!(
                                    "[dataflow] event {e} marks everything: writes={} stmts={}",
                                    match writes {
                                        None => "unclassified".to_string(),
                                        Some(None) => "unbounded".to_string(),
                                        Some(Some(v)) =>
                                            format!("{} ranges, first {:?}", v.len(), v.first()),
                                    },
                                    self.ir.event_statements.get(event).map_or(0, |v| v.len()),
                                );
                                seen.push(e);
                            }
                        }
                        self.ir.dataflow_mark_all()
                    }
                },
                None => {}
            }
        }
        if let Some((before, after)) = reference {
            self.check_event(&self.event_facts[slot].event, &before, &after, marked);
        }

        #[cfg(feature = "profile")]
        {
            self.profile.event_eval_ns += event_start.elapsed().as_nanos() as u64;
        }
    }

    /// Evaluate the master `events` and the derived clocks of `pre_fire` with
    /// the independent ones on threads; `false`, having run nothing, when
    /// fewer than two can.  The rest run in order on this thread meanwhile:
    /// an independent event shares no access with any other, so where it
    /// runs among them does not matter.
    #[cfg(not(target_family = "wasm"))]
    fn eval_events_on_threads(&mut self, events: &[Event], pre_fire: &NetSet) -> bool {
        use crate::event_threads::InOrder;
        if self.event_threads.is_none() {
            return false;
        }
        let dataflow = self.ir.dataflow.is_some();
        let threads = self.event_threads.as_mut().unwrap();
        let all: SmallVec<[Event; 8]> = events
            .iter()
            .cloned()
            .chain(
                pre_fire
                    .iter()
                    .map(|i| Event::clock(self.ir.derived_clock_schedule.clocks[i].var_id)),
            )
            .collect();
        let why = if all.iter().any(|e| !matches!(e, Event::Clock(..))) {
            Some(InOrder::NotAllClocks)
        } else if all.iter().any(|e| !threads.bounded(e)) {
            Some(InOrder::Unbounded)
        } else if all.iter().filter(|e| threads.runs(e)).count() < 2 {
            Some(InOrder::FewIndependent)
        } else {
            None
        };
        if let Some(why) = why {
            threads.in_order(why);
            return false;
        }
        let (parallel, serial): (SmallVec<[Event; 8]>, SmallVec<[Event; 8]>) =
            all.into_iter().partition(|e| threads.runs(e));
        let pool = threads.pool();
        // SAFETY: until `fold`, only the serial events below touch the
        // buffers besides the job, and they share no access with its events.
        let job = unsafe {
            threads.job(
                &parallel,
                self.ir.ff_values.as_ptr(),
                self.ir.comb_values.as_mut_ptr(),
                dataflow
                    .then(|| self.ir.dataflow_dirty.borrow())
                    .as_deref()
                    .map(|d| &d[..]),
            )
        };
        let job = crate::sim_threads::Shared::new(job);
        #[cfg(feature = "profile")]
        let (start, before) = (Instant::now(), self.profile.event_eval_ns);
        let ran = pool.run(
            job.get().len(),
            // SAFETY: as above; the pool gives each running task its own thread.
            &|i, thread| unsafe { job.get().run(i, thread) },
            || {
                for event in &serial {
                    self.eval_event_stmts(event);
                }
            },
        );
        let threads = self.event_threads.as_mut().unwrap();
        if ran.is_none() {
            threads.in_order(InOrder::PoolBusy);
            return false;
        }
        let mut dirty = self.ir.dataflow_dirty.borrow_mut();
        threads.fold(&mut self.ir.write_log_buffer, &mut dirty);
        drop(dirty);
        #[cfg(feature = "profile")]
        {
            self.profile.event_eval_ns = before + start.elapsed().as_nanos() as u64;
        }
        true
    }

    /// Evaluate independent clock events on a pool of `n` threads of their
    /// own.
    #[cfg(test)]
    pub(crate) fn use_event_threads(&mut self, n: usize) {
        self.event_threads = crate::sim_threads::Pool::start(n)
            .and_then(|pool| crate::event_threads::EventThreads::new(&self.ir, pool));
    }

    #[cfg(test)]
    pub(crate) fn event_thread_fires(&self) -> u64 {
        self.event_threads.as_ref().map_or(0, |t| t.fires)
    }

    #[cfg(target_family = "wasm")]
    fn eval_events_on_threads(&mut self, _: &[Event], _: &NetSet) -> bool {
        false
    }

    /// Apply the accumulated write log to FF storage and reset the buffer.
    fn commit_event_log(&mut self) {
        #[cfg(feature = "profile")]
        let ff_start = Instant::now();

        if let Some(dump) = self.dump.as_mut() {
            // Every changed byte is reported so the dump's gate hears about it.
            ff_commit_from_log_marking(
                &mut self.ir.ff_values,
                &self.ir.write_log_buffer,
                &mut |off, len| dump.mark_ff(off, len),
            );
            self.ir.dataflow_live.set(false);
            if std::mem::take(&mut self.df_unmarked_push) {
                self.ir.run_every_gate();
            }
        } else if self.ir.dataflow.is_some() && !std::mem::take(&mut self.df_unmarked_push) {
            // Every push since the last commit marked its own readers.
            ff_commit_from_log(&mut self.ir.ff_values, &self.ir.write_log_buffer);
        } else if let Some(df) = self.ir.dataflow.clone() {
            dataflow_fallback(0);
            let dirty = &self.ir.dataflow_dirty;
            ff_commit_from_log_marking(
                &mut self.ir.ff_values,
                &self.ir.write_log_buffer,
                &mut |off, len| {
                    crate::marks::mark_readers(
                        &df.layout.ff_marked,
                        &mut dirty.borrow_mut(),
                        off,
                        off + len,
                    );
                },
            );
        } else {
            ff_commit_from_log(&mut self.ir.ff_values, &self.ir.write_log_buffer);
        }
        if self.ir.gated {
            self.ir.turn_gates();
        }

        if self.write_log_diag.enabled {
            let n = self.ir.write_log_buffer.count();
            self.write_log_diag.total_cycles += 1;
            if n > 0 {
                self.write_log_diag.total_entries += n as u64;
                self.write_log_diag.cycles_with_entries += 1;
                if n > self.write_log_diag.max_entries_per_cycle {
                    self.write_log_diag.max_entries_per_cycle = n;
                }
                // Distinct destinations this cycle: what the commit actually
                // had to write, against the entries it walked to do it.
                let buf = &self.ir.write_log_buffer;
                let d = &mut self.write_log_diag.dests;
                d.clear();
                for e in buf
                    .narrow_entries_slice()
                    .iter()
                    .take(buf.narrow_count as usize)
                {
                    d.push((e.offset, (e.width_class as u8).min(8)));
                }
                for e in buf
                    .wide_entries_slice()
                    .iter()
                    .take(buf.wide_count as usize)
                {
                    d.push((e.offset, e.native_bytes));
                }
                d.sort_unstable();
                d.dedup();
                self.write_log_diag.total_destinations += d.len() as u64;
            }
            self.write_log_diag.maybe_print();
        }
        self.ir.write_log_buffer.reset();

        #[cfg(feature = "profile")]
        {
            self.profile.ff_swap_ns += ff_start.elapsed().as_nanos() as u64;
        }
    }

    /// Toggles master 0→1, fires the event + chained derived-clock
    /// events, then restores master=0 so `EdgeLevels::prev_clocks`
    /// samples on a consistent baseline.
    #[inline(never)]
    fn step_with_derived_clocks(&mut self, events: &[Event], resets: &[ResetWindow]) {
        // SAFETY: same as `step_legacy`; one install covers settle_comb
        // plus every step_event_inner fire in this step.
        unsafe {
            set_event_write_log(&mut self.ir.write_log_buffer);
        }

        // Hoisted so loops test a local bool.
        let watch_enabled = !self.watch_vars.is_empty();

        let masters: SmallVec<[VarId; 2]> = events
            .iter()
            .filter_map(|event| match event {
                Event::Clock(id, _) | Event::Reset(id, _)
                    if self
                        .ir
                        .derived_clock_schedule
                        .master_input_clocks
                        .contains(id) =>
                {
                    Some(*id)
                }
                _ => None,
            })
            .collect();

        // Masters high → gated-clock exprs see the rising edge.  One settle
        // covers both this and whatever the previous step left stale.
        // Raising a master marks the comb dirty; what matters is whether
        // anything else changed since the last settle.
        let settled_before = !self.comb_dirty;
        for &id in &masters {
            self.set_input_clock_bit(id, 1);
        }
        let coned = settled_before
            && !masters.is_empty()
            && self
                .ir
                .settle_master_cone(&mut self.mask_cache, &mut self.status);
        if !coned {
            self.do_settle_comb();
        } else {
            self.master_cone_settles += 1;
            if master_cone_check() {
                // Past the logic storage is bookkeeping a settle mutates.
                let logic = self.ir.gate_state_base as usize;
                let after_cone = self.ir.comb_values[..logic].to_vec();
                self.do_settle_comb();
                if let Some(i) = after_cone
                    .iter()
                    .zip(self.ir.comb_values[..logic].iter())
                    .position(|(a, b)| a != b)
                {
                    panic!(
                        "master cone diverges from the full settle at comb byte {i} ({:?})",
                        self.ir.var_name_at(crate::ir::VarOffset::Comb(i as isize))
                    );
                }
            }
        }
        if watch_enabled {
            self.dump_watch("after_settle");
        }

        // Two-phase firing.  A master-gated clock's edge IS the master
        // edge qualified by the pre-commit enable (ICG semantics), so
        // those clocks fire here with the master event, sharing its
        // pre-commit state and write-log commit; a same-cycle enable
        // change waits for the next edge (the post-commit loop skips
        // them).  FF-driven clocks fire post-commit instead, matching
        // SV's NBA-driven edge propagation.
        let mut fired = self.edges.no_clocks();
        // Master-gated values WHILE THE MASTER IS HIGH.  A clock the master
        // inverts is low here and rises when the master falls, so that edge
        // needs this baseline -- `prev_clocks` is the previous step's low
        // phase, where an inversion already reads 1.
        let mut high = self.edges.no_clocks();
        if !masters.is_empty() {
            self.edges.refresh(&self.ir);
            high = self.edges.clocks.and(&self.edges.master_gated);
        }
        let pre_fire = high.minus(&self.edges.prev_clocks);

        for event in events {
            self.stage_components(Self::component_event(event, resets));
        }
        for i in pre_fire.iter() {
            let vid = self.ir.derived_clock_schedule.clocks[i].var_id;
            self.stage_components(&Event::clock(vid));
        }
        if !watch_enabled && self.eval_events_on_threads(events, &pre_fire) {
            fired.copy_from(&pre_fire);
        } else {
            for event in events {
                self.eval_event_stmts(event);
            }
            for i in pre_fire.iter() {
                if watch_enabled {
                    self.dump_watch(&format!("pre_fire[{i}]"));
                }
                self.eval_derived_clock(i);
            }
            fired.copy_from(&pre_fire);
        }
        // Rides the master event's commit so a domain whose clock is gated off
        // still takes its reset values.
        self.eval_assertion_edges(resets);
        self.commit_event_log();
        for event in events {
            self.fire_components(Self::component_event(event, resets));
        }
        for i in pre_fire.iter() {
            let vid = self.ir.derived_clock_schedule.clocks[i].var_id;
            self.fire_components(&Event::clock(vid));
        }
        if watch_enabled {
            self.dump_watch("after_master_event");
        }

        // Detect remaining 0→1 edges (caused by this step's FF commits)
        // and chain-fire one at a time, re-evaluating after each fire so
        // NBA glitch suppression works (a transient edge cancelled by a
        // same-cycle FF write must not trigger).
        // Convergence: each clock fires at most once (`fired`) and
        // `analyze_dependency` rejects comb cycles, so n+1 iterations
        // suffice; the debug_assert catches bookkeeping regressions.
        let n = self.ir.derived_clock_schedule.clocks.len();
        let n_rst = self.ir.derived_clock_schedule.resets.len();
        let max_iters = n + n_rst + 1;
        let mut iters = 0;
        // Only FF-driven clocks and derived resets can gain an edge from a
        // commit.  A schedule of master-gated comb clocks alone has nothing
        // to detect, so on a master step the settle is left to the master=0
        // pass below.
        let post_commit_sources = n_rst > 0 || masters.is_empty() || !self.edges.all_master_gated;
        // When only derived resets can gain an edge from the commit and none
        // reads the master, the master=0 settle below serves both.
        let low_first = !masters.is_empty()
            && !self.ir.derived_clock_schedule.resets_read_master
            && self.edges.all_master_gated;
        if low_first {
            for &id in &masters {
                self.set_input_clock_bit(id, 0);
            }
        }
        // Whether comb reflects every event fired so far.
        let mut settled = false;
        loop {
            if !post_commit_sources {
                break;
            }
            self.do_settle_comb();
            settled = true;
            // Unfired clocks with a real 0→1 edge.  An edge on a
            // master-gated comb clock here is a committed enable change,
            // which must not pulse (see the pre-commit phase above).
            //
            // ALL of them, not the first: clocks that rose from the same
            // settled state are edges at one instant, so every `always_ff` on
            // them samples pre-edge values.  Firing one at a time commits the
            // first domain before the second reads it.  A clock that rises
            // only BECAUSE an earlier fire committed is a genuine chain and
            // waits for the next iteration.
            let batch = self.risen_clocks(&fired);

            // Resets that have just reached their asserted level, from the
            // same settled state.  A reset asserts BECAUSE a commit put
            // it there, so it belongs in this loop and not once per step.
            let rst_batch = self.edges.resets.minus(&self.edges.prev_resets);

            if batch.is_empty() && rst_batch.is_empty() {
                break;
            }

            // Record every reset level before firing: an assertion is then
            // seen once, and a level that fell back re-arms.  This is also
            // what makes the loop terminate.
            self.snapshot_derived_reset_levels();
            settled = false;

            iters += 1;
            debug_assert!(
                iters <= max_iters,
                "derived clock fixpoint exceeded n+n_rst+1 iterations (n={n}, n_rst={n_rst})",
            );
            // `low_first` lowered the masters for the detection only: the
            // reset fires at their high phase, where the components it stages
            // may read comb that follows them.
            let raised = low_first && !rst_batch.is_empty();
            if raised {
                for &id in &masters {
                    self.set_input_clock_bit(id, 1);
                }
                self.do_settle_comb();
            }

            // One event region for the whole batch: stage, evaluate every
            // domain against the pre-edge state, then commit once.
            let has_components = !self.components.is_empty();
            for i in batch.iter() {
                let vid = self.ir.derived_clock_schedule.clocks[i].var_id;
                if has_components {
                    self.stage_components(&Event::clock(vid));
                }
            }
            let rst_batch = self.derived_reset_members(&rst_batch);
            if has_components {
                for &vid in &rst_batch {
                    self.stage_components(&Event::reset(vid));
                }
            }
            for i in batch.iter() {
                if watch_enabled {
                    self.dump_watch(&format!("before_derived[{i}]"));
                }
                self.eval_derived_clock(i);
            }
            // Resets last, so a net that both clocks and resets this
            // instant takes the reset value SV gives it.
            for &vid in &rst_batch {
                self.eval_event_stmts(&Event::reset(vid));
            }
            self.commit_event_log();
            for &vid in &rst_batch {
                if has_components {
                    self.fire_components(&Event::reset(vid));
                }
            }
            for i in batch.iter() {
                let vid = self.ir.derived_clock_schedule.clocks[i].var_id;
                if has_components {
                    self.fire_components(&Event::clock(vid));
                }
                if watch_enabled {
                    self.dump_watch(&format!("after_derived[{i}]"));
                }
                fired.insert(i);
            }
            if raised {
                for &id in &masters {
                    self.set_input_clock_bit(id, 0);
                }
            }
        }

        // master=0 + resettle so the prev snapshot matches the next
        // step's starting baseline.
        if !masters.is_empty() {
            if !(low_first && settled) {
                for &id in &masters {
                    self.set_input_clock_bit(id, 0);
                }
                self.do_settle_comb();
                settled = true;
            }
            // A clock the master inverts -- `~clk`, or a `clock_negedge`
            // whose active level `EdgeLevels` inverts -- reaches
            // its active level HERE.  The pre-commit phase fires on the
            // master's rising edge, where an inversion falls, and the
            // post-commit loop skips master-gated clocks, so this is the only
            // place such a flop can fire.  It fires in place, not next step:
            // the fall is at `time + high_time`, inside this step, so a
            // testbench reading between two `clk.next(1)` calls is reading
            // after it.
            self.edges.refresh(&self.ir);
            let e = &self.edges;
            let fall = e.clocks.and(&e.master_gated).minus(&high);
            if !fall.is_empty() {
                self.fire_derived_clock_batch(&fall, &mut fired);
                settled = false;
            }
        }

        self.snapshot_derived_reset_levels();
        self.edges.prev_clocks.copy_from(&self.edges.clocks);

        clear_event_write_log();
        self.comb_dirty = !settled;
        if self.state_digest.is_some() {
            self.fold_state_digest();
        }
        self.status.latch();
        self.dump_variables();
    }

    /// Under `--backend-validate`, evaluate the event of `slot` through the interpreter
    /// and put everything back: the state the event starts from, and the one
    /// it must leave.
    fn run_reference_event(&mut self, slot: usize) -> Option<(Snapshot, EventResult)> {
        let reference = self.ir.reference.as_ref()?;
        let event = &self.event_facts[slot].event;
        if !reference.event_due(self.ir.validate_stride) {
            return None;
        }
        let before = self.ir.snapshot();
        if !reference.run_event(event) {
            return None;
        }
        let after = self.event_result();
        self.ir.restore(&before);
        Some((before, after))
    }

    /// What the event just evaluated did.  FF storage is left out:
    /// only the write log decides what it holds after the commit.
    fn event_result(&self) -> EventResult {
        EventResult {
            comb: self.ir.comb_values[..self.ir.logic_len()].to_vec(),
            committed: LogMark::default().committed(&self.ir.write_log_buffer),
        }
    }

    /// Panics when the event that just ran from `before` did not do what the
    /// interpreter did, or left a dataflow cell reading (or co-writing) a byte
    /// it changed unmarked.  FF bytes count for the marks only with
    /// `ff_marked`: otherwise the commit marks them.
    fn check_event(
        &self,
        event: &Event,
        before: &Snapshot,
        reference: &EventResult,
        ff_marked: bool,
    ) {
        let compiled = self.event_result();
        let what = format!("{} {event:?}", self.ir.name);
        let mut differ = self.ir.report_bytes(&what, &compiled.comb, &reference.comb);
        let value = |r: &EventResult, at: u32| {
            r.committed
                .get(&at)
                .or_else(|| before.ff.get(at as usize))
                .copied()
        };
        let offsets: BTreeSet<u32> = compiled
            .committed
            .keys()
            .chain(reference.committed.keys())
            .copied()
            .collect();
        for &at in &offsets {
            let (a, b) = (value(&compiled, at), value(reference, at));
            if a != b {
                let name = self.ir.var_name_at(VarOffset::Ff(at as isize));
                eprintln!(
                    "[validate] {what}: ff {at:#x} {} compiled={a:02x?} interpreter={b:02x?}",
                    name.unwrap_or_default(),
                );
                differ = true;
            }
        }
        if differ {
            panic!("the compiled event differs from the interpreter (see above)");
        }

        let Some(df) = &self.ir.dataflow else {
            return;
        };
        // Otherwise the next settle runs every cell.
        if !self.ir.dataflow_live.get() {
            return;
        }
        let mut need = vec![0u64; df.layout.words];
        for (at, (a, b)) in before.comb.iter().zip(&compiled.comb).enumerate() {
            if a != b {
                crate::marks::mark_readers(&df.layout.comb_marked, &mut need, at, at + 1);
            }
        }
        if ff_marked {
            for (&at, &v) in &before.log.committed(&self.ir.write_log_buffer) {
                let at = at as usize;
                if before.ff.get(at) != Some(&v) {
                    crate::marks::mark_readers(&df.layout.ff_marked, &mut need, at, at + 1);
                }
            }
        }
        let marks = self.ir.dataflow_dirty.borrow();
        let missing: Vec<usize> = (0..need.len() * 64)
            .filter(|k| need[k / 64] & !marks[k / 64] & (1 << (k % 64)) != 0)
            .collect();
        if !missing.is_empty() {
            eprintln!(
                "[validate] {what}: unmarked cells {:?}",
                &missing[..missing.len().min(32)],
            );
            panic!("the event left cells it changed unmarked (see above)");
        }
    }

    /// Width and signedness of a top-level variable.
    pub fn var_shape_by_id(&self, var_id: &VarId) -> Option<(usize, bool)> {
        self.ir
            .module_variables
            .variables
            .get(var_id)
            .map(|x| (x.width, x.r#type.signed))
    }

    /// Set a variable value by VarId. Used to write clock/reset signal values
    /// into the variable storage so they appear in wave dumps.
    pub fn set_var_by_id(&mut self, var_id: &VarId, val: Value) {
        let Some(x) = self.ir.variable(var_id) else {
            return;
        };
        let (ptr, nb) = (x.current_values[0], x.native_bytes);
        let mut val = val;
        val.trunc(x.width);
        unsafe {
            write_native_value(ptr, nb, self.ir.use_4state, &val);
        }
        self.comb_dirty = true;
        let len = crate::ir::value_size(nb, self.ir.use_4state);
        self.ir.dataflow_mark_ptr(ptr, len);
        // An FF store from outside any event; its own writer's gate may not read it.
        let ff = self.ir.ff_values.as_ptr() as usize;
        let in_ff = (ff..ff + self.ir.ff_values.len()).contains(&(ptr as usize));
        if in_ff {
            self.ir.run_every_gate();
            // Outside the arena a waveform compares the bytes anyway, which
            // is why this rides on the test above rather than its own.
            if let Some(dump) = &mut self.dump {
                dump.mark_written(ptr, if self.ir.use_4state { nb * 2 } else { nb });
            }
        }
    }

    pub fn dump_start(&mut self) {
        if let Some(dump) = &mut self.dump {
            dump.begin_dumpvars();
            dump.dump_all_vars(&self.dump_vars, self.ir.use_4state, true);
            Self::dump_trace_vars(dump, &self.trace_dump_vars, &self.components);
            dump.end_dumpvars();
        }
    }

    pub(crate) fn set_wave_clock(&mut self, id: VarId, high: bool) {
        if let Some((_, level)) = self
            .wave_clock_levels
            .iter_mut()
            .find(|(clock, _)| *clock == id)
        {
            *level = high;
        } else {
            self.wave_clock_levels.push((id, high));
        }
    }

    pub fn dump_variables(&mut self) {
        if self.dump.is_none() {
            return;
        }

        // The testbench supplies clock levels for the trace. Restore the
        // simulator's clock inputs so waveform sampling cannot drive the design.
        let mut saved_clocks = SmallVec::<[(VarId, Value); 4]>::new();
        for i in 0..self.wave_clock_levels.len() {
            let (id, high) = self.wave_clock_levels[i];
            let Some(var) = self.ir.variable(&id) else {
                continue;
            };
            let saved = unsafe {
                read_native_value(
                    var.current_values[0],
                    var.native_bytes,
                    self.ir.use_4state,
                    var.width as u32,
                    false,
                )
            };
            let level = Value::new(u64::from(high), 1, false);
            if saved != level {
                saved_clocks.push((id, saved));
                self.set_var_by_id(&id, level);
            }
        }

        if self.comb_dirty {
            // Sampling can refresh the values, but a normal settle
            // still has to run the combinational effects.
            let _mute = crate::output_buffer::Mute::begin();
            let mut sample_status = SimStatus::default();
            self.ir
                .settle_comb(&mut self.mask_cache, &mut sample_status, &mut self.profile);
        }
        let dump = self.dump.as_mut().unwrap();
        dump.timestamp(self.time);
        dump.dump_all_vars(&self.dump_vars, self.ir.use_4state, false);
        Self::dump_trace_vars(dump, &self.trace_dump_vars, &self.components);

        for (id, value) in saved_clocks.into_iter().rev() {
            self.set_var_by_id(&id, value);
        }
    }

    fn dump_trace_vars(
        dump: &mut WaveDumper,
        trace_dump_vars: &[(crate::wave_dumper::VarHandle, usize, usize)],
        components: &[RuntimeComponent],
    ) {
        for &(handle, comp_idx, trace_idx) in trace_dump_vars {
            let var = &components[comp_idx].host.trace_vars[trace_idx];
            let mut value = crate::component::runtime::words_to_value(&var.words, var.width);
            // Excess high bits written by the component must not leak
            // into the waveform.
            value.trunc(var.width as usize);
            dump.change_vector(handle, &value);
        }
    }

    /// Sets up waveform dumping. Called via `Simulator::new` when no
    /// components are involved; the native-test flow calls `attach_dump`
    /// after `init_components` instead, so component trace variables
    /// (registered during `create`) make it into the header.
    fn setup_dump(&mut self, mut dumper: WaveDumper) {
        dumper.timescale();
        dumper.setup_module(&self.ir.module_variables, &mut self.dump_vars);
        for (comp_idx, comp) in self.components.iter().enumerate() {
            if comp.host.trace_vars.is_empty() {
                continue;
            }
            dumper.add_module(&comp.name);
            for (trace_idx, var) in comp.host.trace_vars.iter().enumerate() {
                let handle = dumper.add_wire(var.width, &var.name);
                self.trace_dump_vars.push((handle, comp_idx, trace_idx));
            }
            dumper.upscope();
        }
        dumper.finish_header();
        dumper.set_gate_arena(&self.ir.ff_values);
        self.dump = Some(dumper);
    }

    /// See `setup_dump`; the public entry used after `init_components`.
    pub fn attach_dump(&mut self, dumper: WaveDumper) {
        self.setup_dump(dumper);
    }
}

impl Drop for Simulator {
    fn drop(&mut self) {
        if let Some((h, n)) = self.state_digest {
            eprintln!(
                "[state_digest] module={} steps={n} ff={h:016x}",
                self.ir.name
            );
        }
    }
}
