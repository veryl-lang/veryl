//! Clock events that fire on the same edge, evaluated on the shared threads.
//!
//! The events of one edge all read the state before it and push their FF
//! writes to the log, which nothing reads until the edge commits.  Their comb
//! stores land at once, though, so two events interact through the FF bytes
//! both push (the later push wins) and through comb bytes one stores and the
//! other reads or stores.  An event sharing neither with any other event of
//! the design may run beside the others.  Each thread pushes to a log of its
//! own and marks a dirty buffer of its own; both are folded into the
//! simulator's afterwards.

use crate::backend::CompiledEvent;
use crate::ir::Event;
use crate::ir::analysis::event_access::EventAccess;
use crate::sim_threads::Pool;
use crate::switches::Diag;
use crate::write_log::WriteLogBuffer;
use std::cell::UnsafeCell;
use std::collections::HashMap;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

/// `VERYL_SIM_DIAG=event-threads`: why events stay in order, at build and per
/// edge.
pub(crate) fn diag() -> bool {
    Diag::EventThreads.on()
}

/// Why an edge ran its events in order, counted for the diagnostics.
#[derive(Clone, Copy)]
pub(crate) enum InOrder {
    NotAllClocks,
    Unbounded,
    FewIndependent,
    PoolBusy,
}

/// An event that may run beside the others of its edge.
struct Independent {
    code: Arc<dyn CompiledEvent>,
    /// The dirty words its stores and pushes can mark.
    words: Vec<u32>,
    /// The words and bits of its gates.
    gates: Vec<(u32, u64)>,
    /// Its last run, to start the longest first.
    nanos: AtomicU64,
}

/// What a thread owns while it runs events.
#[derive(Default)]
struct Slot {
    log: Box<WriteLogBuffer>,
    dirty: Vec<u64>,
    ran: Vec<*const Independent>,
}

/// One edge's events handed to the threads.
pub(crate) struct Job {
    tasks: Vec<*const Independent>,
    /// Per task, which of its gates are to run.
    due: Vec<Vec<(u32, u64)>>,
    slots: *const UnsafeCell<Slot>,
    ff: *const u8,
    comb: *mut u8,
    marking: bool,
}

impl Job {
    pub(crate) fn len(&self) -> usize {
        self.tasks.len()
    }

    /// Run task `i` as thread `thread`.
    ///
    /// # Safety
    /// As [`EventThreads::job`]'s; no other task runs as `thread` meanwhile.
    pub(crate) unsafe fn run(&self, i: usize, thread: usize) {
        // SAFETY: the events and slots outlive the job, and slot `thread`
        // is this thread's alone.
        let (event, slot) = unsafe { (&*self.tasks[i], &mut *(*self.slots.add(thread)).get()) };
        slot.log.df_dirty = if self.marking {
            for &(w, m) in &self.due[i] {
                slot.dirty[w as usize] |= m;
            }
            slot.dirty.as_mut_ptr()
        } else {
            std::ptr::null_mut()
        };
        let start = std::time::Instant::now();
        let log = &mut *slot.log as *mut WriteLogBuffer as *mut u8;
        event.code.run(self.ff, self.comb, log);
        event
            .nanos
            .store(start.elapsed().as_nanos() as u64, Ordering::Relaxed);
        slot.ran.push(event);
    }
}

/// Inclusive ranges sorted, with the overlapping and adjacent ones joined.
fn merged(mut v: Vec<(isize, isize)>) -> Vec<(isize, isize)> {
    v.sort_unstable();
    let mut out: Vec<(isize, isize)> = Vec::with_capacity(v.len());
    for (lo, hi) in v {
        match out.last_mut() {
            Some(last) if lo <= last.1 + 1 => last.1 = last.1.max(hi),
            _ => out.push((lo, hi)),
        }
    }
    out
}

/// The first byte both merged lists hold.
fn overlap(a: &[(isize, isize)], b: &[(isize, isize)]) -> Option<isize> {
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        let lo = a[i].0.max(b[j].0);
        if lo <= a[i].1.min(b[j].1) {
            return Some(lo);
        }
        if a[i].1 < b[j].1 {
            i += 1;
        } else {
            j += 1;
        }
    }
    None
}

/// Where an event meets another: the other's index, the byte, and whether it
/// is an FF byte.
type Meet = (usize, isize, bool);

/// For each event, the first other event it shares an access with: an FF
/// byte both push, or a comb byte one stores and the other reads or stores.
fn meetings(access: &[&EventAccess]) -> Vec<Option<Meet>> {
    let ff: Vec<_> = access.iter().map(|a| merged(a.ff_writes.clone())).collect();
    let stores: Vec<_> = access
        .iter()
        .map(|a| merged(a.comb_writes.clone()))
        .collect();
    let touches: Vec<_> = access
        .iter()
        .map(|a| merged(a.comb_writes.iter().chain(&a.comb_reads).copied().collect()))
        .collect();
    let mut met: Vec<Option<Meet>> = vec![None; access.len()];
    for i in 0..access.len() {
        for j in i + 1..access.len() {
            let at = overlap(&ff[i], &ff[j]).map(|b| (b, true)).or_else(|| {
                overlap(&stores[i], &touches[j])
                    .or_else(|| overlap(&stores[j], &touches[i]))
                    .map(|b| (b, false))
            });
            if let Some((b, is_ff)) = at {
                met[i].get_or_insert((j, b, is_ff));
                met[j].get_or_insert((i, b, is_ff));
            }
        }
    }
    met
}

/// The dirty words the stores and pushes of `access` can mark.
fn marked_words(ir: &crate::ir::Ir, event: &Event, access: &EventAccess) -> Vec<u32> {
    let mut words: Vec<u32> = Vec::new();
    if let Some(space) = &ir.dataflow {
        let layout = &space.layout;
        for (table, ranges) in [
            (&layout.comb_marked, &access.comb_writes),
            (&layout.ff_marked, &access.ff_writes),
        ] {
            for &(lo, hi) in ranges {
                crate::marks::for_each_reader(table, lo as usize, hi as usize + 1, |c| {
                    words.push(c / 64)
                });
            }
        }
        words.extend(gate_bits(ir, event).iter().map(|g| g.0));
        words.sort_unstable();
        words.dedup();
    }
    words
}

/// The words and bits the gates of `event` look at.
fn gate_bits(ir: &crate::ir::Ir, event: &Event) -> Vec<(u32, u64)> {
    let (Some(space), Some(&(a, b))) = (&ir.dataflow, ir.event_gates.get(event)) else {
        return Vec::new();
    };
    let at = space.layout.gates;
    crate::marks::merge_word_masks((a..b).map(|g| (at.first + at.words + g / 64, 1 << (g % 64))))
}

pub(crate) struct EventThreads {
    independent: HashMap<Event, Independent>,
    /// Events whose accesses could not be bounded: an edge firing one runs
    /// every event in order.
    unbounded: crate::HashSet<Event>,
    pool: &'static Pool,
    /// One per thread of the pool, the caller's first.
    slots: Vec<UnsafeCell<Slot>>,
    marking: bool,
    /// How far a gate's bit is past where marks set it.
    gate_words: u32,
    /// Edges run on threads, then per `InOrder`, for the diagnostics.
    counts: [u64; 5],
    #[cfg(test)]
    pub(crate) fires: u64,
}

impl EventThreads {
    /// The independent events of `ir` on `pool`, or `None` when fewer than
    /// two are.
    pub(crate) fn new(ir: &crate::ir::Ir, pool: &'static Pool) -> Option<Self> {
        if ir.reference.is_some() {
            return None;
        }
        // An edge firing anything but clocks runs in order, so only clocks
        // can meet on threads.
        let mut events: Vec<&Event> = Vec::new();
        let mut access: Vec<&EventAccess> = Vec::new();
        let mut unbounded = crate::HashSet::default();
        for (e, a) in &ir.event_access {
            if !matches!(e, Event::Clock(..)) {
                continue;
            }
            match a {
                Some(a)
                    if a.ff_writes
                        .iter()
                        .chain(&a.comb_writes)
                        .chain(&a.comb_reads)
                        .all(|&(lo, hi)| lo >= 0 && hi >= lo) =>
                {
                    events.push(e);
                    access.push(a);
                }
                _ => {
                    unbounded.insert(e.clone());
                }
            }
        }
        let met = meetings(&access);
        let space = ir.dataflow.as_ref();
        let mut independent = HashMap::default();
        for (i, e) in events.iter().enumerate() {
            let code = ir.event_code(e);
            let why = if access[i].effects {
                Some("prints, stops or calls the testbench".to_string())
            } else if let Some((j, off, is_ff)) = met[i] {
                let at = if is_ff {
                    crate::ir::VarOffset::Ff(off)
                } else {
                    crate::ir::VarOffset::Comb(off)
                };
                Some(format!(
                    "shares {} with {:?}",
                    ir.var_name_at(at).unwrap_or_else(|| format!("{at:?}")),
                    events[j]
                ))
            } else if code.is_none() {
                Some("not one function".to_string())
            } else if space.is_some() && !code.is_some_and(|c| c.marks()) {
                Some("does not mark its readers".to_string())
            } else {
                None
            };
            if diag() {
                eprintln!(
                    "[event_threads] {e:?}: {}",
                    why.as_deref().unwrap_or("independent")
                );
            }
            if let (None, Some(code)) = (why, code) {
                let words = marked_words(ir, e, access[i]);
                independent.insert(
                    (*e).clone(),
                    Independent {
                        code: Arc::clone(code),
                        words,
                        gates: gate_bits(ir, e),
                        nanos: AtomicU64::new(0),
                    },
                );
            }
        }
        if diag() {
            for e in &unbounded {
                eprintln!("[event_threads] {e:?}: unbounded");
            }
        }
        if independent.len() < 2 {
            return None;
        }
        let dirty_words = space.map_or(0, |s| s.layout.words);
        let slots = (0..pool.threads())
            .map(|_| {
                UnsafeCell::new(Slot {
                    log: Box::new(WriteLogBuffer::with_capacity(4096, 64)),
                    dirty: vec![0; dirty_words],
                    ..Default::default()
                })
            })
            .collect();
        Some(Self {
            independent,
            unbounded,
            pool,
            slots,
            marking: false,
            gate_words: space.map_or(0, |s| s.layout.gates.words),
            counts: [0; 5],
            #[cfg(test)]
            fires: 0,
        })
    }

    /// Follows `ir` to its new cells.
    pub(crate) fn take_cells(&mut self, ir: &crate::ir::Ir) {
        for (e, event) in &mut self.independent {
            if let (Some(code), Some(Some(access))) = (ir.event_code(e), ir.event_access.get(e)) {
                event.code = Arc::clone(code);
                event.words = marked_words(ir, e, access);
                event.gates = gate_bits(ir, e);
            }
        }
        let words = ir.dataflow.as_ref().map_or(0, |s| s.layout.words);
        for slot in &mut self.slots {
            slot.get_mut().dirty = vec![0; words];
        }
    }

    pub(crate) fn pool(&self) -> &'static Pool {
        self.pool
    }

    /// Whether `event` may run beside the others.
    pub(crate) fn runs(&self, event: &Event) -> bool {
        self.independent.contains_key(event)
    }

    pub(crate) fn bounded(&self, event: &Event) -> bool {
        !self.unbounded.contains(event)
    }

    pub(crate) fn in_order(&mut self, why: InOrder) {
        self.counts[1 + why as usize] += 1;
    }

    /// The job running `events`, all of which `runs`, against `ff`/`comb`,
    /// marking the threads' dirty buffers when there is a `dirty`, longest
    /// first.
    ///
    /// # Safety
    /// Until [`fold`](Self::fold), the pointers stay valid and nothing but
    /// the job and events sharing no access with these touches the buffers.
    pub(crate) unsafe fn job(
        &mut self,
        events: &[Event],
        ff: *const u8,
        comb: *mut u8,
        dirty: Option<&[u64]>,
    ) -> Job {
        let mut tasks: Vec<*const Independent> = events
            .iter()
            .map(|e| &self.independent[e] as *const Independent)
            .collect();
        // SAFETY: the events live in `self.independent`.
        tasks.sort_by_key(|&t| std::cmp::Reverse(unsafe { &*t }.nanos.load(Ordering::Relaxed)));
        self.marking = dirty.is_some();
        // A mark not turned yet makes the gate run as well.
        let turned = |g: &(u32, u64), dirty: &[u64], words: u32| {
            (
                g.0,
                g.1 & (dirty[g.0 as usize] | dirty[(g.0 - words) as usize]),
            )
        };
        let due = |t: &*const Independent| -> Vec<(u32, u64)> {
            // SAFETY: as above.
            let gates = &unsafe { &**t }.gates;
            let Some(dirty) = dirty else {
                return Vec::new();
            };
            gates
                .iter()
                .map(|g| turned(g, dirty, self.gate_words))
                .collect()
        };
        Job {
            due: tasks.iter().map(due).collect(),
            tasks,
            slots: self.slots.as_ptr(),
            ff,
            comb,
            marking: self.marking,
        }
    }

    /// Fold what the threads pushed and marked into `log` and `dirty`.
    pub(crate) fn fold(&mut self, log: &mut WriteLogBuffer, dirty: &mut [u64]) {
        #[cfg(test)]
        {
            self.fires += 1;
        }
        self.counts[0] += 1;
        if self.marking {
            // Before any mark is back: a word has the gates of several events.
            for slot in &mut self.slots {
                for &event in &slot.get_mut().ran {
                    // SAFETY: the events live in `self.independent`.
                    for &(w, m) in &unsafe { &*event }.gates {
                        dirty[w as usize] &= !m;
                    }
                }
            }
        }
        for slot in &mut self.slots {
            let slot = slot.get_mut();
            if slot.ran.is_empty() {
                continue;
            }
            log.append(&slot.log);
            slot.log.reset();
            if self.marking {
                for &event in &slot.ran {
                    // SAFETY: the events live in `self.independent`.
                    for &w in &unsafe { &*event }.words {
                        let w = w as usize;
                        dirty[w] |= slot.dirty[w];
                        slot.dirty[w] = 0;
                    }
                }
                debug_assert!(
                    slot.dirty.iter().all(|&w| w == 0),
                    "an event marked a dirty word beyond its reach"
                );
            }
            slot.ran.clear();
        }
    }
}

impl Drop for EventThreads {
    fn drop(&mut self) {
        if diag() {
            let [threads, clocks, unbounded, few, busy] = self.counts;
            eprintln!(
                "[event_threads] edges on threads {threads}, in order: not all clocks {clocks}, unbounded event {unbounded}, under two independent {few}, threads busy {busy}"
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn access(
        ff: &[(isize, isize)],
        stores: &[(isize, isize)],
        reads: &[(isize, isize)],
    ) -> EventAccess {
        EventAccess {
            ff_writes: ff.to_vec(),
            comb_writes: stores.to_vec(),
            comb_reads: reads.to_vec(),
            effects: false,
        }
    }

    #[test]
    fn a_comb_store_another_event_reads_joins_them() {
        let a = access(&[(0, 3)], &[(100, 103)], &[]);
        let b = access(&[(8, 11)], &[], &[(102, 102)]);
        let c = access(&[(16, 19)], &[(200, 203)], &[(300, 303)]);
        let met = meetings(&[&a, &b, &c]);
        assert_eq!(met[0], Some((1, 102, false)));
        assert_eq!(met[1], Some((0, 102, false)));
        assert_eq!(met[2], None);
    }

    #[test]
    fn reads_alone_and_distinct_pushes_stay_apart() {
        let a = access(&[(0, 3)], &[], &[(100, 103)]);
        let b = access(&[(4, 7)], &[], &[(100, 103)]);
        assert_eq!(meetings(&[&a, &b]), vec![None, None]);
        let c = access(&[(6, 9)], &[], &[]);
        assert_eq!(meetings(&[&b, &c])[0], Some((1, 6, true)));
    }
}
