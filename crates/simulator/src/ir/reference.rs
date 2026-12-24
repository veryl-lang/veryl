//! `--backend-validate`: the design's statements kept uncompiled beside the
//! code built from them, so the interpreter can say what that code must do.
//!
//! The interpreter runs first, silently and on the live storage, which is
//! then put back; the compiled code runs exactly as it would without the
//! check, and its result is the one the simulation keeps.

use super::statement::{ProtoStatement, Statement, patch_stmt_log_buf};
use super::write_log::WriteLogBuffer;
use super::{Event, dispatch_stmt_fast};
use crate::HashMap;
use crate::sim_status::SimStatus;
use std::cell::Cell;
use std::sync::Arc;
use veryl_analyzer::value::MaskCache;

pub struct ProtoReference {
    comb: Vec<ProtoStatement>,
    events: Vec<(Event, Vec<ProtoStatement>)>,
}

/// `stmts` with every compiled block back in the statements it was built from.
fn uncompiled(stmts: &[ProtoStatement]) -> Vec<ProtoStatement> {
    let mut out = Vec::with_capacity(stmts.len());
    for s in stmts {
        match s {
            ProtoStatement::CompiledBlock(cb) if cb.has_originals() => {
                out.extend(uncompiled(&cb.originals()))
            }
            _ => out.push(s.clone()),
        }
    }
    out
}

impl ProtoReference {
    pub(crate) fn new(
        comb: &[ProtoStatement],
        events: &HashMap<Event, Vec<ProtoStatement>>,
    ) -> Arc<Self> {
        Arc::new(Self {
            comb: uncompiled(comb),
            // Testbench blocks have effects no second run may repeat, and
            // little of them is compiled.
            events: events
                .iter()
                .filter(|(e, _)| !e.is_initial() && **e != Event::Final)
                .map(|(e, s)| (e.clone(), uncompiled(s)))
                .collect(),
        })
    }

    pub(crate) fn bind(
        &self,
        ff: (*mut u8, usize),
        comb: (*mut u8, usize),
        use_4state: bool,
    ) -> Reference {
        let bind = |stmts: &[ProtoStatement]| -> Vec<Statement> {
            stmts
                .iter()
                // SAFETY: the buffers the module's own statements are bound to.
                .map(|s| unsafe { s.apply_values_ptr(ff.0, ff.1, comb.0, comb.1, use_4state) })
                .collect()
        };
        Reference {
            comb: bind(&self.comb),
            events: self
                .events
                .iter()
                .map(|(e, s)| (e.clone(), bind(s)))
                .collect(),
            fires: Cell::new(0),
            settles: Cell::new(0),
            compared: Default::default(),
        }
    }
}

pub struct Reference {
    pub(crate) comb: Vec<Statement>,
    pub(crate) events: HashMap<Event, Vec<Statement>>,
    fires: Cell<u64>,
    settles: Cell<u64>,
    /// `[settles, events]` compared so far.
    compared: [Cell<u64>; 2],
}

fn due(count: &Cell<u64>, stride: u64) -> bool {
    let n = count.get();
    count.set(n.wrapping_add(1));
    n.is_multiple_of(stride.max(1))
}

impl Reference {
    pub(crate) fn settle_due(&self, stride: u64) -> bool {
        due(&self.settles, stride)
    }

    pub(crate) fn event_due(&self, stride: u64) -> bool {
        due(&self.fires, stride)
    }

    pub(crate) fn set_log_buf(&mut self, log_buf: *mut u8) {
        for s in self
            .events
            .values_mut()
            .chain([&mut self.comb])
            .flat_map(|v| v.iter_mut())
        {
            patch_stmt_log_buf(s, log_buf);
        }
    }

    /// Settle the comb in one pass, on the storage as it stands.
    pub(crate) fn run_comb(&self) {
        self.compared[0].set(self.compared[0].get() + 1);
        run(&self.comb);
    }

    /// Evaluate `event`, or say there is nothing to evaluate.
    pub(crate) fn run_event(&self, event: &Event) -> bool {
        let Some(stmts) = self.events.get(event) else {
            return false;
        };
        self.compared[1].set(self.compared[1].get() + 1);
        run(stmts);
        true
    }
}

impl Drop for Reference {
    fn drop(&mut self) {
        let [settles, events] = [&self.compared[0], &self.compared[1]].map(Cell::get);
        if settles + events != 0 {
            eprintln!("[validate] compared {settles} settles and {events} events");
        }
    }
}

fn run(stmts: &[Statement]) {
    let _mute = crate::output_buffer::Mute::begin();
    let mut mask_cache = MaskCache::default();
    let mut status = SimStatus::default();
    for s in stmts {
        dispatch_stmt_fast(s, &mut mask_cache, &mut status);
    }
}

/// How full the write log was.
#[derive(Clone, Copy, Default)]
pub(crate) struct LogMark {
    narrow: usize,
    wide: usize,
}

impl LogMark {
    pub(crate) fn of(log: &WriteLogBuffer) -> Self {
        Self {
            narrow: log.narrow_count as usize,
            wide: log.wide_count as usize,
        }
    }

    /// # Safety
    /// `log` is live, and nothing else holds a reference into it.
    pub(crate) unsafe fn rewind(self, log: *mut WriteLogBuffer) {
        unsafe {
            (*log).narrow_count = self.narrow as u32;
            (*log).wide_count = self.wide as u32;
        }
    }

    /// What committing the entries pushed since then writes.  A value may go
    /// through either pool, and a partial write may log its neighbours' old
    /// bytes, so only these bytes over the old storage are comparable, not
    /// the entries.
    pub(crate) fn committed(self, log: &WriteLogBuffer) -> HashMap<u32, u8> {
        let mut bytes: HashMap<u32, u8> = Default::default();
        let mut push = |offset: u32, data: &[u8]| {
            for (i, &b) in data.iter().enumerate() {
                bytes.insert(offset + i as u32, b);
            }
        };
        for e in &log.narrow_entries_slice()[self.narrow..log.narrow_count as usize] {
            let n = (e.width_class as usize).min(8);
            push(e.offset, &e.payload.to_le_bytes()[..n]);
        }
        for e in &log.wide_entries_slice()[self.wide..log.wide_count as usize] {
            let n = (e.native_bytes as usize).min(e.payload.len());
            push(e.offset, &e.payload[..n]);
        }
        bytes
    }
}
