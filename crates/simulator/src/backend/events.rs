//! Events, or runs of their statements, as native functions.

use crate::backend::native::Code;
use crate::backend::native::runs::{Counters, Runs};
use crate::backend::runtime;
use crate::backend::shared_events::SharedEvents;
use crate::backend::{CompiledEvent, code_cache, lir};
use crate::ir::sir;
use crate::marks::StoreMarks;
use std::hash::{Hash, Hasher};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

/// An event with its template nodes whole, and the bodies for the nodes.
pub type EventNodes<'a> = (&'a [sir::Statement], &'a Arc<SharedEvents>);

/// A stretch of an event on its way to native code.
pub enum Piece {
    /// Left to the interpreter.
    Interpreted(Vec<sir::Statement>),
    Placed(Arc<dyn CompiledEvent>),
    Waiting(Box<Waiting>),
}

/// A stretch of an event where it runs.
pub enum EventBlock {
    Interpreted(Vec<sir::Statement>),
    Code(Arc<dyn CompiledEvent>),
}

/// Statements that become one function if they compile together.
pub struct Waiting {
    event: WordEvent,
    key: Option<code_cache::Key>,
    made: Option<Made>,
}

impl Waiting {
    fn new(event: WordEvent, marks: Option<&(StoreMarks, u128)>) -> Waiting {
        let key = event.key(&[], &event.stmts, marks);
        Waiting {
            made: key.and_then(|k| kept_event(k, event.is_small())),
            event,
            key,
        }
    }

    pub fn is_made(&self) -> bool {
        self.made.is_some()
    }

    pub fn mass(&self) -> usize {
        self.event.stmts.iter().map(|s| s.statement_mass()).sum()
    }

    /// Compiles what the files did not hold, on any thread.
    pub fn make(&mut self, marks: Option<&(StoreMarks, u128)>) {
        self.made = self.event.make(&[], marks, Runs::Unknown);
    }
}

/// An event taken apart for native code: one function where the backend takes
/// every statement, and otherwise one per run of those it takes, the others
/// left to the interpreter.  The functions mark the readers of what they
/// change.
pub fn prepare_event(
    stmts: Vec<sir::Statement>,
    marks: Option<&(StoreMarks, u128)>,
    nodes: Option<EventNodes>,
    four: bool,
) -> Vec<Piece> {
    let takes = |s: &sir::Statement| lir::may_convert(s, true);
    let whole = stmts.iter().all(takes);
    let nodes = nodes.filter(|_| whole);
    let shared = nodes.and_then(|(s, bodies)| WordEvent::with_calls(s, bodies, four));
    if let Some(pieces) = shared.and_then(|e| e.place(marks)) {
        return pieces;
    }
    let mut pieces = Vec::new();
    for run in stmts.chunk_by(|a, b| takes(a) == takes(b)) {
        if !takes(&run[0]) {
            pieces.push(Piece::Interpreted(run.to_vec()));
            continue;
        }
        let event = WordEvent {
            stmts: run.to_vec(),
            calls: Vec::new(),
            shared: None,
            four,
        };
        for part in event.cut() {
            let piece = Waiting::new(part, marks);
            pieces.push(Piece::Waiting(Box::new(piece)));
        }
    }
    pieces
}

/// The least worth a function, and a file, of its own.
const SMALL: usize = if cfg!(test) { 16 } else { 4096 };

/// How much code `s` becomes: a template node is a call.
fn mass(s: &sir::Statement) -> usize {
    match s {
        sir::Statement::HierEvents(_) => 1,
        _ => s.statement_mass(),
    }
}

/// Where to cut an event into functions, which compile side by side and stay
/// as they are when an edit changes another. What a statement is decides
/// whether a cut goes before it, so that the cuts stay too.
fn cuts(stmts: &[sir::Statement]) -> Vec<usize> {
    const PIECES: usize = 32;
    let mass: Vec<usize> = stmts.iter().map(mass).collect();
    let all: usize = mass.iter().sum();
    let usual = (all.next_power_of_two() / PIECES).max(SMALL);
    let mut cuts = vec![0];
    let mut held = 0;
    for (at, (s, &next)) in stmts.iter().zip(&mass).enumerate() {
        let draw = || {
            let mut h = crate::fingerprint::Fp128::new();
            s.hash(&mut h);
            h.finish() as usize % usual
        };
        if held >= usual / 4 && (held >= usual * 4 || draw() < next) {
            cuts.push(at);
            held = 0;
        }
        held += next;
    }
    cuts.push(stmts.len());
    cuts
}

/// The code of `pieces`, all of which have been made, where it runs.
pub fn place_event(pieces: Vec<Piece>, marks: Option<&(StoreMarks, u128)>) -> Vec<EventBlock> {
    let mut out = Vec::new();
    for p in pieces {
        match p {
            Piece::Interpreted(stmts) => interpret(&stmts, &mut out),
            Piece::Placed(code) => out.push(EventBlock::Code(code)),
            Piece::Waiting(w) => place_waiting(*w, marks, &mut out),
        }
    }
    out
}

/// In halves where it did not compile together.
fn place_waiting(w: Waiting, marks: Option<&(StoreMarks, u128)>, out: &mut Vec<EventBlock>) {
    if let Some(made) = &w.made {
        made.save(w.key);
    }
    let event = match w.made {
        Some(made) => match w.event.placed(made.code, marks) {
            Ok(code) => return out.push(EventBlock::Code(code)),
            Err(event) => event,
        },
        None => w.event,
    };
    let stmts = &event.stmts;
    if stmts.len() == 1 {
        return interpret(stmts, out);
    }
    let mid = stmts.len() / 2;
    for (lo, hi) in [(0, mid), (mid, stmts.len())] {
        let half = WordEvent {
            stmts: stmts[lo..hi].to_vec(),
            calls: Vec::new(),
            shared: None,
            four: event.four,
        };
        let mut half = Waiting::new(half, marks);
        if !half.is_made() {
            half.make(marks);
        }
        place_waiting(half, marks, out);
    }
}

/// The code of a piece of an event.
struct Made {
    code: Code,
    /// Where it is kept: under the word IR it was made from, as an edit
    /// elsewhere in the event leaves that alone, or for a small one, soon
    /// made again, under the event's key.
    at: Option<code_cache::Key>,
    kept: bool,
}

impl Made {
    /// Leaves the code, and `key`, by which it is found without making the
    /// word IR.
    fn save(&self, key: Option<code_cache::Key>) {
        if let (Some(at), false) = (self.at, self.kept) {
            code_cache::save(at, &[Some(&self.code)]);
        }
        self.point(key);
    }

    fn point(&self, key: Option<code_cache::Key>) {
        if let (Some(at), Some(key)) = (self.at, key)
            && at != key
        {
            code_cache::save_words(key, &at.words());
        }
    }
}

/// The code an earlier run left for the event `key`.
fn kept_event(key: code_cache::Key, small: bool) -> Option<Made> {
    let at = match small {
        true => key,
        false => code_cache::Key::from_words(code_cache::load_words(key)?.try_into().ok()?),
    };
    Some(Made {
        code: kept(at)?,
        at: Some(at),
        kept: true,
    })
}

/// What an earlier run laid out by its counts, else what one made.
fn kept(key: code_cache::Key) -> Option<Code> {
    code_cache::load_one(key.laid_out()).or_else(|| code_cache::load_one(key))
}

fn interpret(stmts: &[sir::Statement], out: &mut Vec<EventBlock>) {
    match out.last_mut() {
        Some(EventBlock::Interpreted(v)) => v.extend_from_slice(stmts),
        _ => out.push(EventBlock::Interpreted(stmts.to_vec())),
    }
}

/// A function with what keeps it, and where it counts.
type Built = (
    (crate::backend::FuncPtr, Option<memmap2::Mmap>),
    Option<Counters>,
);

/// What an event's function is compiled from.
struct WordEvent {
    /// The statements, a template node standing where `calls` has a call.
    stmts: Vec<sir::Statement>,
    calls: Vec<Call>,
    /// The bodies the calls are to.
    shared: Option<Arc<SharedEvents>>,
    four: bool,
}

/// The statement at `at` as a call of `body` for its `instance`.
struct Call {
    at: usize,
    body: usize,
    instance: u32,
}

impl WordEvent {
    /// `None` where no node has a body to call.
    fn with_calls(
        nodes: &[sir::Statement],
        shared: &Arc<SharedEvents>,
        four: bool,
    ) -> Option<WordEvent> {
        let mut stmts = nodes.to_vec();
        let keep = |h: &sir::HierEvents| {
            let found = shared.find(h);
            found.is_some_and(|(body, _)| shared.func(body).is_some())
        };
        crate::ir::hier::expand_unless(&mut stmts, keep);
        let calls: Vec<Call> = stmts
            .iter()
            .enumerate()
            .filter_map(|(at, s)| match s {
                sir::Statement::HierEvents(h) => {
                    let (body, instance) = shared.find(h)?;
                    Some(Call { at, body, instance })
                }
                _ => None,
            })
            .collect();
        (!calls.is_empty()).then(|| WordEvent {
            stmts,
            calls,
            shared: Some(Arc::clone(shared)),
            four,
        })
    }

    /// The event as functions to run one after another; `None` where one of
    /// them does not compile.
    fn place(self, marks: Option<&(StoreMarks, u128)>) -> Option<Vec<Piece>> {
        let parts = self.cut();
        let threads = crate::parallel::parallelism().clamp(1, 8).min(parts.len());
        let made = crate::parallel::spread(parts, threads, |e| {
            let code = e.code(marks, Runs::Unknown)?;
            Some((e, code))
        });
        let place = |(event, code): (WordEvent, Code)| {
            let (func, _keepalive) = event.named(|e| e.placed_code(&code))?;
            Some(Piece::Placed(Arc::new(NativeEvent {
                func,
                marks: marks.is_some(),
                source: Arc::new(event),
                counters: code.counters,
                _keepalive,
            })))
        };
        let made: Vec<_> = made.into_iter().collect::<Option<_>>()?;
        made.into_iter().map(place).collect()
    }

    /// See `cuts`.
    fn cut(self) -> Vec<WordEvent> {
        let part = |w: &[usize]| {
            let (lo, hi) = (w[0], w[1]);
            let calls = self.calls.iter().filter(|c| (lo..hi).contains(&c.at));
            WordEvent {
                stmts: self.stmts[lo..hi].to_vec(),
                calls: calls
                    .map(|c| Call {
                        at: c.at - lo,
                        ..*c
                    })
                    .collect(),
                shared: self.shared.clone(),
                four: self.four,
            }
        };
        cuts(&self.stmts).windows(2).map(part).collect()
    }

    /// `code`, made of this event without calls, where it runs; the event
    /// again where there is no memory for it.
    fn placed(
        self,
        code: Code,
        marks: Option<&(StoreMarks, u128)>,
    ) -> Result<Arc<dyn CompiledEvent>, WordEvent> {
        let Some((func, _keepalive)) = self.named(|e| runtime::place_words(&code, &[], &e.stmts))
        else {
            return Err(self);
        };
        Ok(Arc::new(NativeEvent {
            func,
            marks: marks.is_some(),
            source: Arc::new(self),
            counters: code.counters,
            _keepalive,
        }))
    }

    /// `f` with a name for the diagnostics.
    fn named<T>(&self, f: impl FnOnce(&WordEvent) -> T) -> T {
        static SERIAL: AtomicUsize = AtomicUsize::new(0);
        let tag = format!("ev{}", SERIAL.fetch_add(1, Ordering::Relaxed));
        runtime::PERFMAP_TAG.with(|t| *t.borrow_mut() = Some(tag));
        let out = f(self);
        runtime::PERFMAP_TAG.with(|t| *t.borrow_mut() = None);
        out
    }

    /// The statements outside the calls.
    fn own(&self) -> std::borrow::Cow<'_, [sir::Statement]> {
        if self.calls.is_empty() {
            return (&self.stmts[..]).into();
        }
        let own = |s: &&sir::Statement| !matches!(s, sir::Statement::HierEvents(_));
        self.stmts.iter().filter(own).cloned().collect()
    }

    fn is_small(&self) -> bool {
        self.stmts.iter().map(mass).sum::<usize>() < SMALL
    }

    /// The key of the code for `calls`, `own` being the statements outside
    /// them.
    fn key(
        &self,
        calls: &[(usize, u32, u32)],
        own: &[sir::Statement],
        marks: Option<&(StoreMarks, u128)>,
    ) -> Option<code_cache::Key> {
        let reads = (self.four, calls, marks.map(|m| m.1));
        code_cache::key("event", own, reads)
    }

    fn make(
        &self,
        calls: &[(usize, u32, u32)],
        marks: Option<&(StoreMarks, u128)>,
        runs: Runs,
    ) -> Option<Made> {
        let whole = marks;
        let marks = marks.map(|m| m.0.clone());
        let words = runtime::event_words(&self.stmts, calls, marks, self.four)?;
        let at = match self.is_small() {
            true => self.key(calls, &self.own(), whole),
            false => code_cache::key("event words", &[], &words),
        };
        let found = match runs {
            Runs::Unknown => at.and_then(kept),
            // Nothing is left to count for.
            Runs::Count => at.and_then(|at| code_cache::load_one(at.laid_out())),
            Runs::Known(_) => None,
        };
        let kept = found.is_some();
        let code = match found {
            Some(code) => code,
            None => runtime::compile_event(words, runs)?,
        };
        Some(Made { code, at, kept })
    }

    /// The function, marking the readers in `marks`, and where it counts.
    fn build(&self, marks: Option<&(StoreMarks, u128)>, runs: Runs) -> Option<Built> {
        let code = self.code(marks, runs)?;
        Some((self.placed_code(&code)?, code.counters))
    }

    /// The bodies called, and each call with the number of its body among
    /// them.
    fn numbered_calls(&self) -> (Vec<usize>, Vec<(usize, u32, u32)>) {
        let mut bodies: Vec<usize> = Vec::new();
        let mut calls: Vec<(usize, u32, u32)> = Vec::new();
        for c in &self.calls {
            let k = match bodies.iter().position(|&b| b == c.body) {
                Some(k) => k,
                None => {
                    bodies.push(c.body);
                    bodies.len() - 1
                }
            };
            calls.push((c.at, k as u32, c.instance));
        }
        (bodies, calls)
    }

    fn placed_code(&self, code: &Code) -> Option<(crate::backend::FuncPtr, Option<memmap2::Mmap>)> {
        let given = self.numbered_calls().0.into_iter();
        let given = given.map(|b| Some(self.shared.as_ref()?.func(b)?.addr() as u64));
        runtime::place_words(code, &given.collect::<Option<Vec<_>>>()?, &self.stmts)
    }

    /// The code, which with `runs` unknown may be what an earlier run left.
    fn code(&self, marks: Option<&(StoreMarks, u128)>, runs: Runs) -> Option<Code> {
        let calls = self.numbered_calls().1;
        let key = self.key(&calls, &self.own(), marks);
        Some(match runs {
            Runs::Unknown => match key.and_then(|k| kept_event(k, self.is_small())) {
                Some(made) => made.code,
                None => {
                    let made = self.make(&calls, marks, runs)?;
                    made.save(key);
                    made.code
                }
            },
            Runs::Count => self.make(&calls, marks, runs)?.code,
            Runs::Known(_) => {
                let made = self.make(&calls, marks, runs)?;
                if let Some(at) = made.at {
                    code_cache::save(at.laid_out(), &[Some(&made.code)]);
                }
                made.point(key);
                made.code
            }
        })
    }
}

struct NativeEvent {
    func: crate::backend::FuncPtr,
    marks: bool,
    source: Arc<WordEvent>,
    /// What `func` counts in.
    counters: Option<Counters>,
    _keepalive: Option<memmap2::Mmap>,
}

// SAFETY: the code is immutable once built.
unsafe impl Send for NativeEvent {}
unsafe impl Sync for NativeEvent {}

impl CompiledEvent for NativeEvent {
    fn run(&self, ff: *const u8, comb: *mut u8, log: *mut u8) {
        // SAFETY: the caller passes the buffers the statements address; the
        // marks are read from the log header, so the fourth argument is the
        // (zero) FF relocation of event code.
        unsafe { self.func.call(ff, comb, log, 0) };
    }

    fn marks(&self) -> bool {
        self.marks
    }

    fn remarked(&self, marks: &(StoreMarks, u128), counts: bool) -> Option<Arc<dyn CompiledEvent>> {
        // The bodies it calls would keep their marks.
        if !self.source.calls.is_empty() {
            return None;
        }
        let counted = self.counters.as_ref().map(Counters::read);
        let runs = match &counted {
            _ if counts => Runs::Count,
            // One that never ran shows nothing.
            Some(n) if n.iter().any(|&n| n != 0) => Runs::Known(n),
            _ => Runs::Unknown,
        };
        let ((func, _keepalive), counters) = self.source.build(Some(marks), runs)?;
        Some(Arc::new(NativeEvent {
            func,
            marks: true,
            source: self.source.clone(),
            counters,
            _keepalive,
        }))
    }
}
