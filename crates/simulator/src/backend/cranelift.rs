//! Cranelift JIT backend.  Per-chunk: each jittable group of
//! `ProtoStatement`s becomes one function.  Stateless — all
//! configuration flows through `CompileCtx` per compile call.

pub(crate) mod expression;
pub(crate) mod helpers;
pub(crate) mod runtime;
mod selection;
pub(crate) mod statement;

use crate::backend::{Backend, ChunkArtifact, CompileCtx, code_cache};
use crate::ir::ProtoStatement;
use std::sync::Arc;

#[derive(Default)]
pub struct CraneliftBackend {
    /// Chunks go through the low-level IR.
    lir_chunks: bool,
    four: bool,
}

impl CraneliftBackend {
    pub fn new(use_4state: bool) -> Self {
        Self {
            lir_chunks: crate::backend::lir::events_enabled(),
            four: use_4state,
        }
    }
}

impl Backend for CraneliftBackend {
    fn name(&self) -> &str {
        "cranelift"
    }

    fn supports_4state(&self) -> bool {
        true
    }

    fn supports_stmt(&self, stmt: &ProtoStatement) -> bool {
        stmt.can_build_binary()
            || self.four && self.lir_chunks && crate::backend::lir::may_convert(stmt, false)
    }

    fn compile_chunk(
        &mut self,
        ctx: &CompileCtx,
        stmts: &[ProtoStatement],
    ) -> Option<Arc<ChunkArtifact>> {
        // Disable load-cache CSE when the chunk may contain nested
        // CompiledBlock helpers that mutate comb storage.
        let marks = || ctx.df_marks.map(|m| m.0.clone());
        let through_lir = self.lir_chunks && !runtime::proto_contains_compiled_block(stmts);
        let result = through_lir
            .then(|| {
                let four = ctx.config.use_4state;
                let key = code_cache::key("chunk", stmts, (four, ctx.df_marks.map(|m| m.1)));
                let make = || runtime::word_event(stmts, &[], marks(), four, true);
                runtime::place_words(&code_cache::through(key, make)?, &[], stmts)
            })
            .flatten()
            .or_else(|| {
                if !stmts.iter().all(ProtoStatement::can_build_binary) {
                    return None;
                }
                runtime::build_binary_marked(
                    ctx.config,
                    stmts.to_vec(),
                    ctx.contains_compiled_block,
                    marks(),
                )
            });
        let (func, mmap) = result?;
        Some(Arc::new(ChunkArtifact {
            func,
            // Arena-allocated code needs no keepalive (blocks are never
            // unmapped); only the fallback private mapping does.
            keepalive: mmap.map(|m| Box::new(m) as Box<dyn Send + Sync>),
            content_fp: None,
        }))
    }
}

/// Whether events compile to one native function each
/// (`VERYL_NATIVE_WHOLE=0` keeps the per-statement chunks).
pub fn native_whole_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    crate::backend::native::enabled()
        && *ON.get_or_init(|| std::env::var("VERYL_NATIVE_WHOLE").as_deref() != Ok("0"))
}

/// The whole event as one function through the native backend: the same
/// statements and marks the per-statement chunks would get, without their
/// dispatch.  Declines what the chunks would interpret.
pub fn compile_native_whole(
    config: &crate::ir::Config,
    event: &crate::ir::Event,
    stmts: &[ProtoStatement],
    gates: &[crate::ir::opt::event_gate::EventGate],
    marks: Option<&(crate::ir::opt::dataflow::StoreMarks, u128)>,
) -> Option<Arc<dyn crate::backend::CompiledWhole>> {
    let four = config.use_4state;
    let lir = crate::backend::lir::events_enabled();
    let plain = stmts.iter().all(ProtoStatement::can_build_binary);
    if (four && !lir)
        || stmts.is_empty()
        || event.is_initial()
        || *event == crate::ir::Event::Final
        || !stmts
            .iter()
            .all(|s| s.can_build_binary() || lir && crate::backend::lir::may_convert(s, true))
    {
        return None;
    }
    let compiled_block = runtime::proto_contains_compiled_block(stmts);
    // The gates keep their rules in `RtEventGate`, which the function calls
    // at each gated range, on the state bytes the other paths share.
    let gates = Box::new(crate::ir::opt::event_gate::RtEventGates::new(
        gates.iter().map(|g| (g, (g.lo, g.hi))),
    ));
    let regions: Vec<(usize, usize, i64)> = gates
        .gates
        .iter()
        .map(|g| (g.lo, g.hi, g as *const _ as i64))
        .collect();
    static SERIAL: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let tag = format!(
        "ev{}",
        SERIAL.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    );
    crate::backend::native::census::record(&tag, stmts);
    runtime::PERFMAP_TAG.with(|t| *t.borrow_mut() = Some(tag));
    let marked = || marks.map(|m| m.0.clone());
    let words = crate::backend::lir::events_enabled() && !compiled_block;
    let key = words
        .then(|| {
            let ranges: Vec<_> = regions.iter().map(|g| (g.0, g.1)).collect();
            code_cache::key("event", stmts, (four, ranges, marks.map(|m| m.1)))
        })
        .flatten();
    let built = words
        .then(|| build_gated(key, stmts, &regions, marked(), four))
        .flatten()
        .or_else(|| {
            // Its chunks leave to the interpreter only what they must.
            if four || !plain {
                return None;
            }
            runtime::WHOLE_GATES.with(|g| *g.borrow_mut() = regions.clone());
            runtime::build_binary_marked(config, stmts.to_vec(), compiled_block, marked())
        });
    runtime::WHOLE_GATES.with(|g| g.borrow_mut().clear());
    runtime::PERFMAP_TAG.with(|t| *t.borrow_mut() = None);
    let (func, mmap) = built?;
    let comb_marked =
        marks.is_some_and(|(m, _)| crate::ir::opt::dataflow::stores_all_marked(stmts, m));
    let ff_marked = marks.is_some() && crate::ir::opt::dataflow::ff_pushes_all_marked(stmts);
    let marks_nothing = marks.is_none() || !crate::backend::lir::events_enabled() || compiled_block;
    let unmarked = (!marks_nothing).then(|| Unmarked {
        stmts: stmts.to_vec(),
        regions,
        four,
        key: key.map(|k| k.also("unmarked")),
        code: Default::default(),
    });
    Some(Arc::new(NativeWhole {
        func,
        unmarked,
        _gates: gates,
        _keepalive: mmap,
        comb_marked,
        ff_marked,
    }))
}

/// The event without its marks, compiled when it first runs where nothing
/// reads them.
struct Unmarked {
    stmts: Vec<ProtoStatement>,
    /// Gate ranges with the addresses of their state.
    regions: Vec<(usize, usize, i64)>,
    four: bool,
    key: Option<code_cache::Key>,
    code: std::sync::OnceLock<Option<(crate::FuncPtr, Option<memmap2::Mmap>)>>,
}

/// An event with gates over `regions`, from the files under `key` if it is
/// there.
fn build_gated(
    key: Option<code_cache::Key>,
    stmts: &[ProtoStatement],
    regions: &[(usize, usize, i64)],
    marks: Option<crate::ir::opt::dataflow::StoreMarks>,
    four: bool,
) -> Option<(crate::FuncPtr, Option<memmap2::Mmap>)> {
    let code = code_cache::through(key, || {
        let ranges: Vec<_> = regions.iter().map(|g| (g.0, g.1)).collect();
        runtime::word_event(stmts, &ranges, marks, four, false)
    })?;
    let gates: Vec<u64> = regions.iter().map(|g| g.2 as u64).collect();
    runtime::place_words(&code, &gates, stmts)
}

impl Unmarked {
    fn func(&self) -> Option<crate::FuncPtr> {
        let build = || build_gated(self.key, &self.stmts, &self.regions, None, self.four);
        self.code.get_or_init(build).as_ref().map(|c| c.0)
    }
}

struct NativeWhole {
    func: crate::FuncPtr,
    unmarked: Option<Unmarked>,
    _gates: Box<crate::ir::opt::event_gate::RtEventGates>,
    _keepalive: Option<memmap2::Mmap>,
    comb_marked: bool,
    ff_marked: bool,
}

// SAFETY: the code is immutable once built.
unsafe impl Send for NativeWhole {}
unsafe impl Sync for NativeWhole {}

impl crate::backend::CompiledWhole for NativeWhole {
    fn try_dispatch(
        &self,
        ff: *const u8,
        comb: *mut u8,
        log: *mut u8,
    ) -> crate::backend::DispatchOutcome {
        // SAFETY: the caller passes the simulation's log.
        let marks = unsafe { (*(log as *const crate::ir::write_log::WriteLogBuffer)).df_dirty };
        let own = self.unmarked.as_ref().filter(|_| marks.is_null());
        let func = own.and_then(Unmarked::func).unwrap_or(self.func);
        // SAFETY: the caller passes the buffers the statements address; the
        // marks are read from the log header, so the fourth argument is the
        // (zero) FF relocation of event code.
        unsafe { func(ff, comb as *const u8, log, 0) };
        crate::backend::DispatchOutcome::Done
    }

    fn dataflow_marked(&self) -> bool {
        self.comb_marked
    }

    fn dataflow_ff_marked(&self) -> bool {
        self.ff_marked
    }

    fn ready(&self) -> bool {
        true
    }
}
