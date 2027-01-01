//! New cells for a run already going.
//!
//! What a run has shown so far is grouped into cells on another thread,
//! which also compiles them and the events that mark them, at first to count
//! the runs of their blocks. The run goes through some settles with that,
//! then back to the code it had while the thread compiles once more, laid
//! out by the counts. The simulator changes code between two settles and
//! runs every cell once after it.

use super::CompiledEvent;
use super::cells::{self, CellRuns, CellSpace, DataflowRt, Limits};
use super::native::Code;
use super::runtime::hold_dirty_sink;
use crate::ir::Event;
use crate::ir::opt::dataflow::{CellLayout, DataflowPlan, PartitionSpec, diag};
use crate::ir::opt::regroup::Recorder;
use crate::marks::Readers;
use std::sync::Arc;
use std::sync::atomic::Ordering;
use std::thread::JoinHandle;

/// Code of events: the event, the statement of it, and its function.
type EventCode = Vec<(Event, usize, Arc<dyn CompiledEvent>)>;

pub struct Swap {
    pub space: Arc<CellSpace>,
    pub recorder: Recorder,
    pub events: EventCode,
    /// Set when the code counts: what to do after so many settles.
    pub counting: Option<Counting>,
}

/// What follows a time of counting.
pub struct Counting {
    pub settles: u64,
    /// The code from before.
    pub back: Box<Swap>,
    pub counted: Counted,
}

/// Code that has counted.
pub struct Counted {
    space: Arc<CellSpace>,
    events: EventCode,
    cells: Vec<Option<Code>>,
    /// What the run uses meanwhile.
    old: Arc<DataflowRt>,
}

/// How far the run is on the way to new cells.
#[derive(Default)]
pub enum Stage {
    #[default]
    Looking,
    Making(Making),
    Counting(Counting),
}

/// A swap being made.
pub struct Making {
    thread: Option<JoinHandle<Option<Swap>>>,
    limits: Arc<Limits>,
    /// The run waits for it.
    waited: bool,
}

/// Where a swap starts from.
pub struct Request {
    pub space: Arc<CellSpace>,
    pub events: EventCode,
    /// The units each settle looked at ran.
    pub samples: Vec<Vec<u32>>,
    /// Settles so far.
    pub settles: u64,
}

impl Making {
    /// Better cells for `request`, or the same, to count with.
    pub fn count(request: Request) -> Option<Making> {
        let waited = waits(&request.space);
        Self::start(waited, move |limits| to_count(request, limits))
    }

    /// The code `counted` asks for.
    pub fn lay_out(counted: Counted) -> Option<Making> {
        let waited = waits(&counted.space);
        Self::start(waited, move |limits| laid_out(counted, limits))
    }

    fn start(
        waited: bool,
        make: impl FnOnce(&Limits) -> Option<Swap> + Send + 'static,
    ) -> Option<Making> {
        let limits = Arc::new(Limits {
            threads: (processors() / 2).clamp(1, 8),
            stop: Default::default(),
        });
        let of = limits.clone();
        let thread = beside_the_run(move || make(&of));
        Some(Making {
            thread: Some(thread?),
            limits,
            waited,
        })
    }

    /// Whether `take` is to be called now.
    pub fn done(&self) -> bool {
        self.waited || self.thread.as_ref().is_none_or(|t| t.is_finished())
    }

    /// The swap, waited for; `None` when the cells stay.
    pub fn take(mut self) -> Option<Swap> {
        self.thread.take()?.join().ok()?
    }
}

impl Drop for Making {
    fn drop(&mut self) {
        self.limits.stop.store(true, Ordering::Relaxed);
    }
}

/// Runs `f` on a thread of its own.
pub fn beside_the_run<T: Send + 'static>(
    f: impl FnOnce() -> T + Send + 'static,
) -> Option<JoinHandle<T>> {
    #[cfg(test)]
    let saved_to = crate::backend::code_cache::TEST_DIR.with(|d| d.borrow().clone());
    let thread = std::thread::Builder::new().stack_size(crate::IR_WALK_STACK_BYTES);
    let run = move || {
        #[cfg(test)]
        crate::backend::code_cache::TEST_DIR.set(saved_to);
        f()
    };
    thread.spawn(run).ok()
}

/// Times the work a compile must repay where it takes the run's processor.
const ALONE: u64 = 10;

fn processors() -> usize {
    std::thread::available_parallelism().map_or(1, |p| p.get())
}

fn waits(space: &CellSpace) -> bool {
    let regroup = space.root_set().and_then(|rt| rt.plan.regroup.as_ref());
    regroup.is_some_and(|r| r.waits())
}

fn to_count(from: Request, limits: &Limits) -> Option<Swap> {
    let t = std::time::Instant::now();
    let old = from.space.root.as_ref()?;
    if !from.space.templates.is_empty() {
        return None;
    }
    let regroup = old.plan.regroup.as_ref()?;
    let settles = Some(match processors() {
        1 => from.settles / ALONE,
        _ => from.settles,
    });
    let better = regroup.better(&from.samples, settles);
    let grouped = t.elapsed();
    let plan = match better {
        // What did not compile would not now, and a swap needs it all.
        Some(_) if !old.jit.interp.is_empty() => return None,
        Some(regroup) => {
            let plan = old.source.plan_again(regroup)?;
            let layout = CellLayout::new(&[PartitionSpec::root(&plan)]);
            if !same_bytes(&from.space.layout, &layout) {
                return None;
            }
            plan
        }
        None if old.laid_out.iter().all(|&l| l) => return None,
        None if !old.jit.interp.is_empty() => return None,
        None if !regroup.worth_counting(&from.samples, settles, &old.laid_out) => return None,
        None => (*old.plan).clone(),
    };
    let regroup = plan.regroup.clone()?;
    let mut ran = regroup.ran(&from.samples, plan.cells.len());
    plan.always_run.iter().for_each(|&k| ran[k as usize] = true);
    let runs = CellRuns::Count(&ran);
    let (swap, cells) = compile(old, plan, &from.events, limits, runs)?;
    if diag() {
        eprintln!(
            "[dataflow] counting cells after {} settles: {:.2} s, {:.2} s of it to group, {} of {} cells count",
            from.settles,
            t.elapsed().as_secs_f64(),
            grouped.as_secs_f64(),
            ran.iter().filter(|&&r| r).count(),
            ran.len(),
        );
    }
    let recorder = Recorder::new(old.plan.regroup.clone()?, vec![(0, 0)], &old.localized);
    let counted = Counted {
        space: swap.space.clone(),
        events: swap.events.clone(),
        cells,
        old: old.clone(),
    };
    let back = Swap {
        space: from.space,
        recorder,
        events: from.events,
        counting: None,
    };
    Some(Swap {
        counting: Some(Counting {
            settles: regroup.counted(),
            back: Box::new(back),
            counted,
        }),
        ..swap
    })
}

fn laid_out(from: Counted, limits: &Limits) -> Option<Swap> {
    let t = std::time::Instant::now();
    let plan = (*from.space.root_set()?.plan).clone();
    let runs = CellRuns::Counted(&from.cells);
    let (swap, _) = compile(&from.old, plan, &from.events, limits, runs)?;
    let rt = swap.space.root.as_ref()?;
    if let Some(regroup) = &rt.plan.regroup {
        regroup.save();
    }
    cells::cache_replace(&from.old, rt);
    if diag() {
        eprintln!(
            "[dataflow] new cells laid out by the counts: {:.2} s",
            t.elapsed().as_secs_f64(),
        );
    }
    Some(swap)
}

/// The cells of `plan` in place of `old`, with the events that mark them, and
/// the code of the cells when they count.
fn compile(
    old: &DataflowRt,
    plan: DataflowPlan,
    events: &EventCode,
    limits: &Limits,
    runs: CellRuns,
) -> Option<(Swap, Vec<Option<Code>>)> {
    let layout = CellLayout::new(&[PartitionSpec::root(&plan)]);
    hold_dirty_sink(layout.words);
    let marks = layout.event_marks();
    let counts = matches!(runs, CellRuns::Count(_));
    let (events, rt) = std::thread::scope(|s| {
        let remark = || {
            let made = events.iter().map(|(e, i, code)| {
                let code = (!limits.stopped()).then(|| code.remarked(&marks, counts))??;
                Some((e.clone(), *i, code))
            });
            let made = made.collect::<Option<EventCode>>();
            if made.is_none() {
                limits.stop.store(true, Ordering::Relaxed);
            }
            made
        };
        let events = std::thread::Builder::new()
            .stack_size(crate::IR_WALK_STACK_BYTES)
            .spawn_scoped(s, remark)
            .ok()?;
        let rt = cells::compile(old.source.clone(), plan, limits, runs);
        Some((events.join().ok()??, rt?))
    })?;
    let (rt, cells) = rt;
    // The interpreter would need the statements bound to this run's storage.
    if !rt.jit.interp.is_empty() {
        return None;
    }
    let recorder = Recorder::new(rt.plan.regroup.clone()?, vec![(0, 0)], &rt.localized);
    let space = Arc::new(CellSpace {
        root: Some(Arc::new(rt)),
        templates: Vec::new(),
        layout,
    });
    let swap = Swap {
        space,
        recorder,
        events,
        counting: None,
    };
    Some((swap, cells))
}

/// Whether both layouts mark the same bytes: an event that marked all it
/// changed then still does.
fn same_bytes(a: &CellLayout, b: &CellLayout) -> bool {
    fn bytes(r: &Readers) -> Vec<(u32, u32)> {
        let mut out: Vec<(u32, u32)> = Vec::new();
        for &(a, b, _) in r {
            match out.last_mut() {
                Some(l) if a <= l.1 => l.1 = l.1.max(b),
                _ => out.push((a, b)),
            }
        }
        out
    }
    bytes(&a.comb_marked) == bytes(&b.comb_marked) && bytes(&a.ff_marked) == bytes(&b.ff_marked)
}
