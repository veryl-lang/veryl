//! What compiled code is made with and calls back into: the ways from
//! statements to machine code, and the pieces a simulation runs it by.

use crate::backend::code_memory::{place, publish};
use crate::backend::lir::{self, Step};
use crate::backend::native::entry::{Caller, Settle};
use crate::backend::native::runs::Runs;
use crate::backend::native::{self, Code};
use crate::ir::sir::{self, contains_template_call};
use crate::ir::{Config, VarOffset};
use crate::switches::Diag;

pub use crate::backend::FuncPtr;

/// Refusal point for a function's explicit stack slots — an eighth of the
/// simulation thread's stack, leaving room for the frame and its callees.
const MAX_FRAME_BYTES: u64 = (crate::IR_WALK_STACK_BYTES / 8) as u64;

/// The dirty words, and the bits in them, of the cells reading a range.
pub type Readers = Vec<(u32, u64)>;

/// What a dataflow cell watches: the comb ranges other cells read, and the
/// dirty bits to set when any of them changed.
#[derive(Hash)]
pub struct CellWatch<'a> {
    pub boundary: &'a [(u32, u32)],
    pub consumers: &'a [(u32, u64)],
    /// Mark the consumers on every run, without comparing.
    pub always: bool,
    /// Per boundary range, its readers, and the byte offset from the dirty
    /// words of the range shadows: each range is compared with the value it
    /// had at this cell's last run and marks only its own readers.
    pub shadow: Option<(&'a [Readers], u32)>,
    /// Dirty bits a `word_cell` sets on every run.
    pub on_run: &'a [(u32, u64)],
    /// The cell's own dirty word, whose marks it returns instead of storing.
    pub own: u32,
}

/// Above this many bytes, a cell's boundary marks its readers whenever
/// it runs instead of comparing.
pub(crate) const MARK_COMPARE_MAX_BYTES: u32 = 64;

/// Every plane of the comb ranges `locals`.
fn dead_ranges(locals: &[(isize, usize)], four: bool) -> Vec<lir::Loc> {
    let planes = |&(o, nb): &(isize, usize)| {
        (0..1 + four as usize).map(move |k| lir::Loc {
            ff: false,
            off: (o as usize + k * nb) as u32,
            nb: nb as u32,
        })
    };
    locals.iter().flat_map(planes).collect()
}

/// A cell compiled through the low-level IR, laid out by `runs`.
pub fn word_cell(
    config: &Config,
    stmts: &[sir::Statement],
    watch: &CellWatch,
    locals: &[(isize, usize)],
    runs: Runs,
) -> Option<Code> {
    if !lir::enabled() || contains_template_call(stmts) {
        return None;
    }
    let four = config.use_4state;
    let dead = dead_ranges(locals, four);
    let declined = |what: &str, why: &str| {
        if native::diag() {
            eprintln!("[lir] {what} decline {why}");
        }
    };
    let body = match lir::convert(stmts, four) {
        Ok(mut f) => {
            f.finish(&dead);
            lir::Body::Merged(Box::new(f))
        }
        Err(why) => {
            declined("merged", why);
            let parts = lir::convert_code(stmts, &dead, four).and_then(|p| {
                let quiet = lir::logs_nothing(&p);
                quiet.then_some(p).ok_or("logs")
            });
            lir::Body::Code(parts.map_err(|why| declined("cell", why)).ok()?)
        }
    };
    compile_words(lir::cell(&body, watch, watch.own), runs)
}

/// Stands for a cell of no statements, wherever one keeps a place.
pub fn no_cell() -> FuncPtr {
    static MADE: std::sync::OnceLock<(FuncPtr, Option<memmap2::Mmap>)> = std::sync::OnceLock::new();
    let make = || {
        let (mut words, _) = native::build::Words::new();
        let nothing = words.word(0);
        let code = compile_words(words.finish(Some(nothing)), Runs::Unknown);
        place_words(&code.expect("no cell"), &[], &[]).expect("no executable memory")
    };
    MADE.get_or_init(make).0
}

/// A cell calling one class of a template instance.
pub fn class_cell(call: lir::ClassCall, watch: &CellWatch) -> Option<Code> {
    if !lir::enabled() {
        return None;
    }
    let words = lir::cell(&lir::Body::Class(call), watch, watch.own);
    compile_words(words, Runs::Unknown)
}

/// An event through the low-level IR as one function. In place of the
/// statement at each index in `calls`, it calls a shared body for one of its
/// instances.
pub fn event_words(
    stmts: &[sir::Statement],
    calls: &[(usize, u32, u32)],
    marks: Option<crate::marks::StoreMarks>,
    four: bool,
) -> Option<native::wir::Func> {
    let gates = has_gates(marks.as_ref());
    let mut steps = Vec::new();
    let mut at = 0;
    for next in calls.iter().map(Some).chain([None]) {
        let end = next.map_or(stmts.len(), |c| c.0);
        match lir::convert_event(&stmts[at..end], four, gates) {
            Ok(parts) => steps.extend(parts.into_iter().map(|f| Step::Code(Box::new(f)))),
            Err(why) => {
                if native::diag() {
                    eprintln!("[lir] event decline {why}");
                }
                return None;
            }
        }
        if let Some(c) = next {
            steps.push(Step::Call(c.1, c.2));
        }
        at = end + 1;
    }
    lir::event(&steps, marks)
}

/// Nothing tells a gate what changed without the marks.
fn has_gates(marks: Option<&crate::marks::StoreMarks>) -> bool {
    marks.is_some_and(|m| m.gates.words != 0)
}

pub fn compile_event(words: native::wir::Func, runs: Runs) -> Option<Code> {
    compile_words(words, runs)
}

/// An event's statements in one template, as a function for all instances in
/// `of`; it finds its inputs at `input_at`.
pub fn word_shared_event(
    stmts: &[sir::Statement],
    of: &lir::Shared,
    marks: Option<crate::marks::StoreMarks>,
    four: bool,
) -> Option<Code> {
    let parts = lir::convert_event(stmts, four, has_gates(marks.as_ref()));
    let parts = parts.map_err(|why| {
        if native::diag() {
            eprintln!("[lir] shared event decline {why}");
        }
    });
    let words = lir::shared_event(&parts.ok()?, of, marks)?;
    compile_words(words, Runs::Unknown)
}

fn compile_words(words: native::wir::Func, runs: Runs) -> Option<Code> {
    let frame: u64 = words.slots.iter().map(|s| s.0 as u64).sum();
    if frame > MAX_FRAME_BYTES {
        return None;
    }
    let text = std::env::var_os("VERYL_DIAG_CODE_DIR").map(|_| words.to_string());
    let made_up = crate::ir::opt::regroup::made_up();
    let made_up = made_up.map(|seed| native::runs::made_up(&words, seed));
    let runs = match (runs, &made_up) {
        (Runs::Unknown, Some(n)) => Runs::Known(n),
        _ => runs,
    };
    let code = native::generate(words, runs)?;
    Some(Code { text, ..code })
}

/// Makes `code`, compiled from `stmts`, executable; `given` are the addresses
/// of the bodies it calls.
pub fn place_words(
    code: &Code,
    given: &[u64],
    stmts: &[sir::Statement],
) -> Option<(FuncPtr, Option<memmap2::Mmap>)> {
    let (at, keep) = place(code, given)?;
    emit_perfmap(at, code.bytes.len(), stmts);
    if let (Ok(dir), Some(text)) = (std::env::var("VERYL_DIAG_CODE_DIR"), &code.text) {
        let _ = std::fs::write(format!("{dir}/{:x}.bin", at as usize), &code.bytes);
        let _ = std::fs::write(format!("{dir}/{:x}.wir", at as usize), text);
    }
    Some((FuncPtr::new(at), keep))
}

/// The loads covering the watched byte ranges, each with the mask of its
/// watched bytes.  Ranges a few bytes apart share loads: the bytes between
/// them are masked off, so a change there marks nothing.
pub(crate) fn watch_pieces(boundary: &[(u32, u32)]) -> Vec<(u32, u32, u64)> {
    let mut r: Vec<(u32, u32)> = boundary.to_vec();
    r.sort_unstable();
    let mut spans: Vec<(u32, u32)> = Vec::new();
    for (a, b) in r {
        match spans.last_mut() {
            Some(l) if a <= l.1 + 8 => l.1 = l.1.max(b),
            _ => spans.push((a, b)),
        }
    }
    let inside = |x: u32| boundary.iter().any(|&(a, b)| a <= x && x < b);
    let mut out = Vec::new();
    for (a, b) in spans {
        for (o, nb) in load_pieces(a, b) {
            let mut m = 0u64;
            for k in 0..nb {
                if inside(o + k) {
                    m |= 0xffu64 << (8 * k);
                }
            }
            let full = if nb == 8 {
                u64::MAX
            } else {
                (1u64 << (8 * nb)) - 1
            };
            out.push((o, nb, if m == full { u64::MAX } else { m }));
        }
    }
    out
}

/// The loads covering `[a, b)`, widest first: where each is, and its bytes.
pub(crate) fn load_pieces(a: u32, b: u32) -> Vec<(u32, u32)> {
    let mut out = Vec::new();
    let mut o = a;
    while o < b {
        let nb = 1 << (b - o).min(8).ilog2();
        out.push((o, nb));
        o += nb;
    }
    out
}

/// (statement count incl. nested, max destination bit-width) for a function, used to
/// label its `perf` map entry so hot wide ones stand out by shape.
fn code_shape(stmts: &[sir::Statement]) -> (usize, usize) {
    let mut count = 0;
    let mut max_w = 0;
    for s in stmts {
        count += 1;
        match s {
            sir::Statement::Assign(a) => max_w = max_w.max(a.dst_width),
            sir::Statement::AssignDynamic(a) => max_w = max_w.max(a.dst_width),
            sir::Statement::If(x) => {
                let (tc, tw) = code_shape(&x.true_side);
                let (fc, fw) = code_shape(&x.false_side);
                count += tc + fc;
                max_w = max_w.max(tw).max(fw);
            }
            sir::Statement::For(x) => {
                let (bc, bw) = code_shape(&x.body);
                count += bc;
                max_w = max_w.max(bw);
            }
            sir::Statement::SequentialBlock(b) | sir::Statement::Gated(_, b) => {
                let (bc, bw) = code_shape(b);
                count += bc;
                max_w = max_w.max(bw);
            }
            _ => {}
        }
    }
    (count, max_w)
}

/// Anchor for the perf-map name: the first assignment destination, or
/// None where the statements carry no plain destination.
fn first_dst(stmts: &[sir::Statement]) -> Option<VarOffset> {
    for s in stmts {
        let d = match s {
            sir::Statement::Assign(a) => Some(a.dst),
            sir::Statement::AssignDynamic(a) => Some(a.dst_base),
            sir::Statement::If(x) => first_dst(&x.true_side).or_else(|| first_dst(&x.false_side)),
            sir::Statement::Case(c) => c
                .arms
                .iter()
                .find_map(|arm| first_dst(&arm.body))
                .or_else(|| first_dst(&c.default)),
            sir::Statement::For(f) => first_dst(&f.body),
            sir::Statement::SequentialBlock(b) | sir::Statement::Gated(_, b) => first_dst(b),
            _ => None,
        };
        if d.is_some() {
            return d;
        }
    }
    None
}

thread_local! {
    /// The event being compiled, named in the perf map.
    pub static PERFMAP_TAG: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
    /// The dataflow cell being compiled, named in the perf map.
    pub static PERFMAP_CELL: std::cell::Cell<Option<(usize, usize)>> = const { std::cell::Cell::new(None) };
}

/// Append a `/tmp/perf-<pid>.map` entry so `perf` can symbolize this function
/// (which otherwise samples as an anonymous-mmap address). Gated by
/// `VERYL_SIM_DIAG=perfmap`. The destination offset in the name joins to a
/// `VERYL_SIM_DIAG=varmap` line, which attributes the samples to a module; the
/// serial keeps identically shaped functions from sharing one symbol.
/// Best-effort — a failed diagnostic write never aborts a compile.
fn emit_perfmap(addr: *const u8, size: usize, stmts: &[sir::Statement]) {
    use std::sync::atomic::{AtomicUsize, Ordering};
    if !perfmap_enabled() {
        return;
    }
    static SERIAL: AtomicUsize = AtomicUsize::new(0);
    let serial = SERIAL.fetch_add(1, Ordering::Relaxed);
    let (count, max_w) = code_shape(stmts);
    let anchor = match first_dst(stmts) {
        Some(VarOffset::Ff(o)) => format!("_ff{o:x}"),
        Some(VarOffset::Comb(o)) => format!("_cb{o:x}"),
        None => String::new(),
    };
    let anchor = match PERFMAP_CELL.with(|c| c.get()) {
        Some((k, n)) => format!("{anchor}_k{k}of{n}"),
        None => match PERFMAP_TAG.with(|t| t.borrow().clone()) {
            Some(t) => format!("{anchor}_{t}"),
            None => anchor,
        },
    };
    let name = format!("veryl_jit_c{serial}_{count}s_w{max_w}{anchor}");
    emit_perfmap_named(addr, size, &name);
}

fn perfmap_enabled() -> bool {
    Diag::Perfmap.on()
}

fn emit_perfmap_named(addr: *const u8, size: usize, name: &str) {
    if !perfmap_enabled() {
        return;
    }
    let line = format!("{:x} {size:x} {name}\n", addr as usize);
    if let Ok(mut f) = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(format!("/tmp/perf-{}.map", std::process::id()))
    {
        use std::io::Write;
        let _ = f.write_all(line.as_bytes());
    }
}

/// Where event code marks when no dataflow settle runs, written and never
/// read: its address and words.
static DIRTY_SINK: std::sync::Mutex<(usize, usize)> = std::sync::Mutex::new((0, 0));

/// Has the sink hold a dirty buffer of `words`. Code placed before keeps the
/// smaller one it was compiled for.
pub(crate) fn hold_dirty_sink(words: usize) {
    let mut sink = DIRTY_SINK.lock().unwrap();
    if sink.1 < words {
        let at = Box::leak(vec![0u64; words].into_boxed_slice()).as_mut_ptr();
        *sink = (at as usize, words);
    }
}

pub(crate) fn dirty_sink() -> *mut u64 {
    DIRTY_SINK.lock().unwrap().0 as *mut u64
}

pub(crate) fn dirty_sink_words() -> usize {
    DIRTY_SINK.lock().unwrap().1
}

/// How the program calls a compiled function.
#[inline(always)]
pub fn caller() -> Caller {
    static CALLER: std::sync::OnceLock<(Caller, Option<memmap2::Mmap>)> =
        std::sync::OnceLock::new();
    let make = || {
        let (at, keep) =
            publish(&native::entry::caller(native::host())).expect("no executable memory");
        // SAFETY: generated for this signature.
        (
            unsafe { std::mem::transmute::<*const u8, Caller>(at) },
            keep,
        )
    };
    CALLER.get_or_init(make).0
}

/// The settle loop over compiled cells: each dirty word is drained lowest
/// bit first, clearing the bit before the cell runs, and reread after each
/// call because a cell marks only later cells, possibly in the same word.
/// `table` holds one entry per cell and must outlive the returned code, which
/// runs the cells with bits in `words` of the dirty words.
pub fn build_cell_dispatcher(
    table: &[FuncPtr],
    words: std::ops::Range<usize>,
) -> Option<(Settle, Option<memmap2::Mmap>)> {
    let bytes = native::entry::dispatcher(table, words, native::host())?;
    let (code, keepalive) = publish(&bytes)?;
    emit_perfmap_named(code, bytes.len(), "veryl_jit_dispatcher");
    Some((
        // SAFETY: generated for this signature.
        unsafe { std::mem::transmute::<*const u8, Settle>(code) },
        keepalive,
    ))
}
