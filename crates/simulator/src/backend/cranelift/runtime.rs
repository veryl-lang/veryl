use super::helpers::WIDE_INLINE_NB;
use crate::ir::opt::load_cache_lookahead::{FutureReads, compute_read_positions};
use crate::ir::{Config, ProtoStatement, VarOffset};
use crate::{HashMap, HashSet};
use cranelift::codegen::control::ControlPlane;
use cranelift::codegen::ir::{AbiParam, Function, SigRef, Signature, StackSlotData, UserFuncName};
use cranelift::codegen::isa::CallConv;
use cranelift::codegen::{self, settings};
use cranelift::frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift::prelude::types::{I32, I64};
use cranelift::prelude::*;
use indent::indent_all_by;
use target_lexicon::Triple;

pub use crate::FuncPtr;

/// Signature kinds for `call_indirect` helper calls.
#[derive(Hash, Eq, PartialEq, Clone, Copy)]
pub enum HelperSig {
    /// `(dst, a, b/amount, nb) -> ()` — binary ops, shifts.
    BinaryOp,
    /// `(dst, a, nb) -> ()` — unary ops, copy.
    UnaryOp,
    /// `(a, b, nb) -> i64` — comparisons.
    Compare,
    /// `(a, b, a_packed, b_packed) -> i64` — asymmetric-width signed compare.
    Compare2,
    /// `(a, nb) -> i64` — reductions.
    Reduce,
    /// `(offset, payload, width_class) -> ()` — write-log push.
    WriteLogPushStatic,
    /// `(buf, offset, payload, width_class) -> ()` — write-log grow+push (narrow).
    WriteLogGrowPushNarrow,
    /// `(buf, offset, src_ptr, nb) -> ()` — write-log grow+push (wide).
    WriteLogGrowPushWide,
    /// `(log_buf, dst, src, amount, width | dst_width << 32, log_offset |
    /// in_place << 32) -> ()`: wide window store.
    WideWindowStore,
    SelectRead,
    SelectStore,
}

pub struct Context {
    pub use_4state: bool,
    pub ff_values: Value,
    pub comb_values: Value,
    /// Per-Ir `WriteLogBuffer` pointer (3rd JIT arg).
    pub log_buf: Value,
    /// FF byte delta (4th JIT arg, I32) added to baked write-log offsets so a
    /// relocated (cache-reused) chunk records absolute `ff_values` offsets.
    pub ff_delta: Value,
    pub zero: Value,
    pub zero_128: Value,
    /// Load CSE cache: VarOffset → (payload, mask_xz).
    pub load_cache: HashMap<VarOffset, (Value, Option<Value>)>,
    /// Offsets where stores can be skipped (forwarded via load_cache only).
    pub store_elim_offsets: HashSet<VarOffset>,
    /// Disabled inside If blocks.
    pub store_elim_enabled: bool,
    pub helper_sigs: HashMap<HelperSig, SigRef>,
    pub call_conv: CallConv,
    /// Force a fresh load on every access.  Set when the chunk contains
    /// CompiledBlock helpers that may mutate values between loads.
    pub disable_load_cache: bool,
    /// Pre-computed future read positions for Belady-optimal cache
    /// eviction.  `None` when eviction is disabled.
    pub future_reads: Option<FutureReads>,
    /// Eviction trigger; cache size ≤ capacity → no evict.  Defaults
    /// to ~physical GPR budget after ABI-reserved regs.
    pub lookahead_capacity: usize,
    /// Event code: comb stores into these ranges mark the dataflow cells
    /// reading them.
    pub df_marks: Option<crate::ir::opt::dataflow::StoreMarks>,
}

pub fn get_or_create_sig(
    context: &mut Context,
    builder: &mut FunctionBuilder,
    kind: HelperSig,
) -> SigRef {
    if let Some(&sig) = context.helper_sigs.get(&kind) {
        return sig;
    }

    let mut sig = Signature::new(context.call_conv);
    match kind {
        HelperSig::BinaryOp => {
            sig.params.push(AbiParam::new(I64)); // dst
            sig.params.push(AbiParam::new(I64)); // a
            sig.params.push(AbiParam::new(I64)); // b / amount
            sig.params.push(AbiParam::new(I32)); // nb
        }
        HelperSig::UnaryOp => {
            sig.params.push(AbiParam::new(I64)); // dst
            sig.params.push(AbiParam::new(I64)); // a
            sig.params.push(AbiParam::new(I32)); // nb
        }
        HelperSig::Compare => {
            sig.params.push(AbiParam::new(I64)); // a
            sig.params.push(AbiParam::new(I64)); // b
            sig.params.push(AbiParam::new(I32)); // nb
            sig.returns.push(AbiParam::new(I64));
        }
        HelperSig::Compare2 => {
            sig.params.push(AbiParam::new(I64)); // a
            sig.params.push(AbiParam::new(I64)); // b
            sig.params.push(AbiParam::new(I32)); // a_packed
            sig.params.push(AbiParam::new(I32)); // b_packed
            sig.returns.push(AbiParam::new(I64));
        }
        HelperSig::Reduce => {
            sig.params.push(AbiParam::new(I64)); // a
            sig.params.push(AbiParam::new(I32)); // nb
            sig.returns.push(AbiParam::new(I64));
        }
        HelperSig::WriteLogPushStatic => {
            sig.params.push(AbiParam::new(I32)); // offset
            sig.params.push(AbiParam::new(I64)); // payload
            sig.params.push(AbiParam::new(I32)); // width_class (caller-zext from u16)
        }
        HelperSig::WriteLogGrowPushNarrow => {
            sig.params.push(AbiParam::new(I64)); // buf
            sig.params.push(AbiParam::new(I32)); // offset
            sig.params.push(AbiParam::new(I64)); // payload
            sig.params.push(AbiParam::new(I32)); // width_class
        }
        HelperSig::WriteLogGrowPushWide => {
            sig.params.push(AbiParam::new(I64)); // buf
            sig.params.push(AbiParam::new(I32)); // offset
            sig.params.push(AbiParam::new(I64)); // src_ptr
            sig.params.push(AbiParam::new(I32)); // nb
        }
        HelperSig::SelectRead | HelperSig::SelectStore => {
            for _ in 0..if kind == HelperSig::SelectRead { 8 } else { 7 } {
                sig.params.push(AbiParam::new(I64));
            }
        }
        HelperSig::WideWindowStore => {
            for _ in 0..6 {
                sig.params.push(AbiParam::new(I64));
            }
        }
    }

    let sig_ref = builder.import_signature(sig);
    context.helper_sigs.insert(kind, sig_ref);
    sig_ref
}

pub fn call_helper_void(
    context: &mut Context,
    builder: &mut FunctionBuilder,
    kind: HelperSig,
    func_addr: usize,
    args: &[Value],
) {
    let sig_ref = get_or_create_sig(context, builder, kind);
    let ptr = builder.ins().iconst(I64, func_addr as i64);
    builder.ins().call_indirect(sig_ref, ptr, args);
}

pub fn call_helper_ret(
    context: &mut Context,
    builder: &mut FunctionBuilder,
    kind: HelperSig,
    func_addr: usize,
    args: &[Value],
) -> Value {
    let sig_ref = get_or_create_sig(context, builder, kind);
    let ptr = builder.ins().iconst(I64, func_addr as i64);
    let call = builder.ins().call_indirect(sig_ref, ptr, args);
    builder.inst_results(call)[0]
}

/// Inline write-log push: direct loads/stores into the `WriteLogBuffer`
/// at `context.log_buf` (mirrors `write_log::WriteLogBuffer` layout).
/// ~8 instructions vs ~30+ via helper call.  A full pool branches to the
/// out-of-line grow+push helper (fn pointer in the buffer header).
pub fn emit_inline_write_log_push(
    context: &mut Context,
    builder: &mut FunctionBuilder,
    offset: Value,
    payload: Value,
    width_class: Value,
) {
    use crate::ir::write_log::{
        WRITE_LOG_ENTRY_OFFSET_MASK_XZ, WRITE_LOG_ENTRY_OFFSET_OFFSET,
        WRITE_LOG_ENTRY_OFFSET_PAYLOAD, WRITE_LOG_ENTRY_OFFSET_WIDTH_CLASS, WRITE_LOG_ENTRY_SIZE,
        WRITE_LOG_NARROW_OFFSET_CAPACITY, WRITE_LOG_NARROW_OFFSET_COUNT,
        WRITE_LOG_NARROW_OFFSET_ENTRIES_PTR, WRITE_LOG_OFFSET_GROW_PUSH_NARROW,
    };
    let log_buf = context.log_buf;
    let flags = MemFlagsData::trusted();

    // Relocate the baked offset to an absolute ff_values offset: a cache-reused
    // chunk runs at a different base, so add the runtime ff_delta (0 otherwise).
    let offset = builder.ins().iadd(offset, context.ff_delta);

    let count = builder
        .ins()
        .load(I32, flags, log_buf, WRITE_LOG_NARROW_OFFSET_COUNT);
    let capacity = builder
        .ins()
        .load(I32, flags, log_buf, WRITE_LOG_NARROW_OFFSET_CAPACITY);
    let full = builder
        .ins()
        .icmp(IntCC::UnsignedGreaterThanOrEqual, count, capacity);

    let slow_block = builder.create_block();
    let fast_block = builder.create_block();
    let merge_block = builder.create_block();
    builder.set_cold_block(slow_block);
    builder.ins().brif(full, slow_block, &[], fast_block, &[]);

    builder.switch_to_block(slow_block);
    let grow_push = builder
        .ins()
        .load(I64, flags, log_buf, WRITE_LOG_OFFSET_GROW_PUSH_NARROW);
    let sig_ref = get_or_create_sig(context, builder, HelperSig::WriteLogGrowPushNarrow);
    builder
        .ins()
        .call_indirect(sig_ref, grow_push, &[log_buf, offset, payload, width_class]);
    builder.ins().jump(merge_block, &[]);

    builder.switch_to_block(fast_block);
    let one = builder.ins().iconst(I32, 1);
    let new_count = builder.ins().iadd(count, one);
    builder
        .ins()
        .store(flags, new_count, log_buf, WRITE_LOG_NARROW_OFFSET_COUNT);
    let entries_ptr = builder
        .ins()
        .load(I64, flags, log_buf, WRITE_LOG_NARROW_OFFSET_ENTRIES_PTR);
    // entry_slot = entries_ptr + count * ENTRY_SIZE
    let count_i64 = builder.ins().uextend(I64, count);
    let entry_size = builder.ins().iconst(I64, WRITE_LOG_ENTRY_SIZE as i64);
    let byte_offset = builder.ins().imul(count_i64, entry_size);
    let entry_slot = builder.ins().iadd(entries_ptr, byte_offset);
    // entry.offset (i32 @ +0) = offset
    builder
        .ins()
        .store(flags, offset, entry_slot, WRITE_LOG_ENTRY_OFFSET_OFFSET);
    // entry.mask_xz (i16 @ +4) = 0  — istore16 of zero
    let zero_i16 = builder.ins().iconst(I32, 0);
    builder
        .ins()
        .istore16(flags, zero_i16, entry_slot, WRITE_LOG_ENTRY_OFFSET_MASK_XZ);
    // entry.width_class (i16 @ +6) = width_class (i32, low 16 bits)
    builder.ins().istore16(
        flags,
        width_class,
        entry_slot,
        WRITE_LOG_ENTRY_OFFSET_WIDTH_CLASS,
    );
    // entry.payload (i64 @ +8) = payload
    builder
        .ins()
        .store(flags, payload, entry_slot, WRITE_LOG_ENTRY_OFFSET_PAYLOAD);
    builder.ins().jump(merge_block, &[]);

    builder.switch_to_block(merge_block);
}

/// Inline write-log push for a wide FF: writes a single `WriteLogWideEntry`
/// with offset, byte count, and `nb` bytes copied from `payload_ptr`.
/// Requires `nb <= WRITE_LOG_WIDE_ENTRY_PAYLOAD_BYTES` (= 56).  A full pool
/// branches to the out-of-line grow+push helper, like the narrow push.
pub fn emit_inline_write_log_push_wide(
    context: &mut Context,
    builder: &mut FunctionBuilder,
    offset: Value,
    payload_ptr: Value,
    nb: usize,
) {
    use crate::ir::write_log::{
        WRITE_LOG_OFFSET_GROW_PUSH_WIDE, WRITE_LOG_WIDE_ENTRY_OFFSET_NB,
        WRITE_LOG_WIDE_ENTRY_OFFSET_OFFSET, WRITE_LOG_WIDE_ENTRY_OFFSET_PAYLOAD,
        WRITE_LOG_WIDE_ENTRY_PAYLOAD_BYTES, WRITE_LOG_WIDE_ENTRY_SIZE,
        WRITE_LOG_WIDE_OFFSET_CAPACITY, WRITE_LOG_WIDE_OFFSET_COUNT,
        WRITE_LOG_WIDE_OFFSET_ENTRIES_PTR,
    };
    debug_assert!(nb > 0 && nb <= WRITE_LOG_WIDE_ENTRY_PAYLOAD_BYTES);
    let log_buf = context.log_buf;
    let flags = MemFlagsData::trusted();

    // Relocate the baked offset to an absolute ff_values offset (see narrow push).
    let offset = builder.ins().iadd(offset, context.ff_delta);

    let count = builder
        .ins()
        .load(I32, flags, log_buf, WRITE_LOG_WIDE_OFFSET_COUNT);
    let capacity = builder
        .ins()
        .load(I32, flags, log_buf, WRITE_LOG_WIDE_OFFSET_CAPACITY);
    let full = builder
        .ins()
        .icmp(IntCC::UnsignedGreaterThanOrEqual, count, capacity);

    let slow_block = builder.create_block();
    let fast_block = builder.create_block();
    let merge_block = builder.create_block();
    builder.set_cold_block(slow_block);
    builder.ins().brif(full, slow_block, &[], fast_block, &[]);

    builder.switch_to_block(slow_block);
    let grow_push = builder
        .ins()
        .load(I64, flags, log_buf, WRITE_LOG_OFFSET_GROW_PUSH_WIDE);
    let nb_arg = builder.ins().iconst(I32, nb as i64);
    let sig_ref = get_or_create_sig(context, builder, HelperSig::WriteLogGrowPushWide);
    builder
        .ins()
        .call_indirect(sig_ref, grow_push, &[log_buf, offset, payload_ptr, nb_arg]);
    builder.ins().jump(merge_block, &[]);

    builder.switch_to_block(fast_block);
    let one = builder.ins().iconst(I32, 1);
    let new_count = builder.ins().iadd(count, one);
    builder
        .ins()
        .store(flags, new_count, log_buf, WRITE_LOG_WIDE_OFFSET_COUNT);
    let entries_ptr = builder
        .ins()
        .load(I64, flags, log_buf, WRITE_LOG_WIDE_OFFSET_ENTRIES_PTR);
    let count_i64 = builder.ins().uextend(I64, count);
    let entry_size = builder.ins().iconst(I64, WRITE_LOG_WIDE_ENTRY_SIZE as i64);
    let byte_offset = builder.ins().imul(count_i64, entry_size);
    let entry_slot = builder.ins().iadd(entries_ptr, byte_offset);

    builder.ins().store(
        flags,
        offset,
        entry_slot,
        WRITE_LOG_WIDE_ENTRY_OFFSET_OFFSET,
    );
    let nb_val = builder.ins().iconst(I32, nb as i64);
    builder
        .ins()
        .istore8(flags, nb_val, entry_slot, WRITE_LOG_WIDE_ENTRY_OFFSET_NB);

    let payload_dst_base = WRITE_LOG_WIDE_ENTRY_OFFSET_PAYLOAD;
    let mut i: usize = 0;
    while i + 8 <= nb {
        let v = builder.ins().load(I64, flags, payload_ptr, i as i32);
        builder
            .ins()
            .store(flags, v, entry_slot, payload_dst_base + i as i32);
        i += 8;
    }
    while i < nb {
        let rem = nb - i;
        let chunk = if rem >= 4 {
            4
        } else if rem >= 2 {
            2
        } else {
            1
        };
        let v = builder.ins().load(I32, flags, payload_ptr, i as i32);
        match chunk {
            4 => builder
                .ins()
                .store(flags, v, entry_slot, payload_dst_base + i as i32),
            2 => builder
                .ins()
                .istore16(flags, v, entry_slot, payload_dst_base + i as i32),
            _ => builder
                .ins()
                .istore8(flags, v, entry_slot, payload_dst_base + i as i32),
        };
        i += chunk;
    }
    builder.ins().jump(merge_block, &[]);

    builder.switch_to_block(merge_block);
}

/// Pool of wide-value scratch slots for the function under construction.
/// Cranelift never merges `ExplicitSlot`s, so without reuse the frame grows
/// with the chunk's statement count.  Safe because no slot address outlives
/// its statement: `load_cache` never caches a wide pointer.
#[derive(Default)]
struct ScratchPool {
    /// Retired slots, keyed by byte size.
    free: HashMap<u32, Vec<cranelift::codegen::ir::StackSlot>>,
    /// Slots handed out and not yet retired, in allocation order.
    live: Vec<(u32, cranelift::codegen::ir::StackSlot)>,
}

thread_local! {
    static SCRATCH: std::cell::RefCell<ScratchPool> =
        std::cell::RefCell::new(ScratchPool::default());
}

#[cfg(test)]
thread_local! {
    /// (slot count, total slot bytes) of the last function built on this
    /// thread, so a test can assert the frame stays bounded.
    pub(crate) static LAST_FRAME_SLOTS: std::cell::Cell<(usize, u64)> =
        const { std::cell::Cell::new((0, 0)) };
}

/// `VERYL_JIT_SCRATCH_REUSE=0` allocates a fresh slot per temporary again
/// (one-binary A/B of the pool's cost; the frame is then unbounded).
fn scratch_reuse_enabled() -> bool {
    use std::sync::OnceLock;
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var("VERYL_JIT_SCRATCH_REUSE").as_deref() != Ok("0"))
}

/// Refusal point for a chunk's explicit stack slots — an eighth of the
/// simulation thread's stack, leaving room for the frame and its callees.
const MAX_CHUNK_FRAME_BYTES: u64 = (crate::IR_WALK_STACK_BYTES / 8) as u64;

/// `VERYL_JIT_FRAME_DIAG=1` reports chunks whose stack slots alone exceed a
/// megabyte — the shape that used to run the simulation thread off its stack.
fn frame_diag_enabled() -> bool {
    use std::sync::OnceLock;
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var("VERYL_JIT_FRAME_DIAG").as_deref() == Ok("1"))
}

thread_local! {
    /// (sites, scratch bytes not allocated) of static-window wide RMWs merged
    /// straight into their destination in the function under construction.
    static WIDE_RMW_INPLACE: std::cell::Cell<(usize, u64)> = const { std::cell::Cell::new((0, 0)) };
}

/// One static-window wide RMW landed in place instead of allocating `slots`
/// `nb`-byte scratch buffers.
pub(crate) fn note_wide_rmw_inplace(slots: usize, nb: usize) {
    if frame_diag_enabled() {
        WIDE_RMW_INPLACE.with(|c| {
            let (n, b) = c.get();
            c.set((n + 1, b + (slots * nb) as u64));
        });
    }
}

/// Drop every pooled slot.  MUST run before a new function is built: the
/// handles index the function they were created in and mean nothing in the
/// next one, and a chunk that bailed out mid-emit leaves live entries behind.
fn scratch_reset() {
    SCRATCH.with_borrow_mut(|p| {
        p.free.clear();
        p.live.clear();
    });
    WIDE_RMW_INPLACE.with(|c| c.set((0, 0)));
}

/// Watermark of the live set, to be handed back to [`scratch_release`].
pub(crate) fn scratch_mark() -> usize {
    SCRATCH.with_borrow(|p| p.live.len())
}

/// Retire every slot allocated since `mark` so later statements reuse them.
pub(crate) fn scratch_release(mark: usize) {
    SCRATCH.with_borrow_mut(|p| {
        if mark >= p.live.len() {
            return;
        }
        for (size, slot) in p.live.drain(mark..) {
            p.free.entry(size).or_default().push(slot);
        }
    });
}

/// Stack slot of `nb` bytes; returns its address as I64.  Reused from the
/// pool when a retired slot of that exact size is available.
pub fn alloc_wide_slot(builder: &mut FunctionBuilder, nb: usize) -> Value {
    let size = u32::try_from(nb).expect("alloc_wide_slot: nb exceeds u32::MAX");
    let pooled = scratch_reuse_enabled()
        .then(|| SCRATCH.with_borrow_mut(|p| p.free.get_mut(&size).and_then(Vec::pop)))
        .flatten();
    let slot = pooled.unwrap_or_else(|| {
        builder.create_sized_stack_slot(StackSlotData::new(
            cranelift::codegen::ir::StackSlotKind::ExplicitSlot,
            size,
            3, // log2 of the 8-byte alignment for wide-value limbs.
        ))
    });
    SCRATCH.with_borrow_mut(|p| p.live.push((size, slot)));
    builder.ins().stack_addr(I64, slot, 0)
}

/// Compile a chunk into a native function, its comb stores marking the
/// dataflow cells in `marks`.  Returns `(func, mmap)`; the caller must keep
/// `mmap` alive for as long as `func` is callable (typically by wrapping both
/// in `ChunkArtifact`).
pub fn build_binary_marked(
    config: &Config,
    proto: Vec<ProtoStatement>,
    no_cache: bool,
    marks: Option<crate::ir::opt::dataflow::StoreMarks>,
) -> Option<(FuncPtr, Option<memmap2::Mmap>)> {
    build_binary_inner(
        config,
        proto,
        HashSet::default(),
        no_cache,
        None,
        false,
        marks,
    )
}

/// What a dataflow cell watches: the comb ranges other cells read, and the
/// dirty bits to set when any of them changed.
pub struct CellWatch<'a> {
    pub boundary: &'a [(u32, u32)],
    pub consumers: &'a [(u32, u64)],
    /// Mark the consumers on every run, without comparing.
    pub always: bool,
    /// The readers of each boundary range.
    pub range_consumers: &'a [Vec<(u32, u64)>],
    /// Byte offset from the dirty words of the cell's range shadows: each
    /// range is compared with the value it had at the cell's last run and
    /// marks only its own readers.
    pub shadow: Option<u32>,
}

/// Above this many bytes, a boundary compared across one run or an event's
/// comb store marks its readers whenever it runs instead of comparing.
pub(super) const MARK_COMPARE_MAX_BYTES: u32 = 64;

/// A dataflow cell: `proto`, then its consumers' bits OR-ed into the `u64`
/// words the fourth argument points to when a boundary range changed.
pub fn build_cell_binary(
    config: &Config,
    proto: Vec<ProtoStatement>,
    watch: &CellWatch,
) -> Option<(FuncPtr, Option<memmap2::Mmap>)> {
    // The emitter does not re-check what `can_build_binary` turns away (a
    // wide `comb_direct` write would be logged instead of stored), so such a
    // cell is left to the interpreter like any other chunk.
    if !proto.iter().all(|s| s.can_build_binary()) {
        return None;
    }
    let no_cache = proto_contains_compiled_block(&proto);
    build_binary_inner(
        config,
        proto,
        HashSet::default(),
        no_cache,
        Some(watch),
        false,
        None,
    )
}

/// A chunk that returns nonzero when any `boundary` range of the comb changed
/// across its run, so the caller marks the readers.  The fourth argument
/// stays the FF delta, which lets one compile serve every instance of a
/// template.  `None` past `MARK_COMPARE_MAX_BYTES`.
pub fn build_reporting_binary(
    config: &Config,
    proto: Vec<ProtoStatement>,
    boundary: &[(u32, u32)],
) -> Option<(crate::ReportFuncPtr, Option<memmap2::Mmap>)> {
    let bytes: u32 = boundary.iter().map(|&(a, b)| b - a).sum();
    if bytes > MARK_COMPARE_MAX_BYTES || !proto.iter().all(|s| s.can_build_binary()) {
        return None;
    }
    let no_cache = proto_contains_compiled_block(&proto);
    let watch = CellWatch {
        boundary,
        consumers: &[],
        always: false,
        range_consumers: &[],
        shadow: None,
    };
    let (f, keep) = build_binary_inner(
        config,
        proto,
        HashSet::default(),
        no_cache,
        Some(&watch),
        true,
        None,
    )?;
    // SAFETY: compiled with an I64 return for this signature.
    Some((
        unsafe { std::mem::transmute::<FuncPtr, crate::ReportFuncPtr>(f) },
        keep,
    ))
}

/// Copies a boundary range over its shadow, and tells whether they differed.
unsafe extern "C" fn refresh_shadow(new: *const u8, shadow: *mut u8, nb: u32) -> i64 {
    // SAFETY: both hold `nb` bytes, in the comb and past the dirty words.
    let (new, shadow) = unsafe {
        (
            std::slice::from_raw_parts(new, nb as usize),
            std::slice::from_raw_parts_mut(shadow, nb as usize),
        )
    };
    let moved = new != &*shadow;
    if moved {
        shadow.copy_from_slice(new);
    }
    moved as i64
}

/// The load widths covering `[a, b)`, widest first.
pub(super) fn load_pieces(a: u32, b: u32) -> Vec<(u32, Type)> {
    let mut out = Vec::new();
    let mut o = a;
    while o < b {
        let (n, ty) = match b - o {
            r if r >= 8 => (8, I64),
            r if r >= 4 => (4, I32),
            r if r >= 2 => (2, types::I16),
            _ => (1, types::I8),
        };
        out.push((o, ty));
        o += n;
    }
    out
}

pub(crate) fn proto_contains_compiled_block(stmts: &[ProtoStatement]) -> bool {
    stmts.iter().any(|s| match s {
        ProtoStatement::CompiledBlock(_) => true,
        ProtoStatement::SequentialBlock(body) => proto_contains_compiled_block(body),
        ProtoStatement::If(if_stmt) => {
            proto_contains_compiled_block(&if_stmt.true_side)
                || proto_contains_compiled_block(&if_stmt.false_side)
        }
        ProtoStatement::Case(case_stmt) => {
            case_stmt
                .arms
                .iter()
                .any(|arm| proto_contains_compiled_block(&arm.body))
                || proto_contains_compiled_block(&case_stmt.default)
        }
        ProtoStatement::For(for_stmt) => proto_contains_compiled_block(&for_stmt.body),
        _ => false,
    })
}

/// (statement count incl. nested, max destination bit-width) for a chunk, used to
/// label its `perf` map entry so hot wide chunks stand out by shape.
fn chunk_shape(stmts: &[ProtoStatement]) -> (usize, usize) {
    let mut count = 0;
    let mut max_w = 0;
    for s in stmts {
        count += 1;
        match s {
            ProtoStatement::Assign(a) => max_w = max_w.max(a.dst_width),
            ProtoStatement::AssignDynamic(a) => max_w = max_w.max(a.dst_width),
            ProtoStatement::If(x) => {
                let (tc, tw) = chunk_shape(&x.true_side);
                let (fc, fw) = chunk_shape(&x.false_side);
                count += tc + fc;
                max_w = max_w.max(tw).max(fw);
            }
            ProtoStatement::For(x) => {
                let (bc, bw) = chunk_shape(&x.body);
                count += bc;
                max_w = max_w.max(bw);
            }
            ProtoStatement::SequentialBlock(b) => {
                let (bc, bw) = chunk_shape(b);
                count += bc;
                max_w = max_w.max(bw);
            }
            _ => {}
        }
    }
    (count, max_w)
}

/// Anchor for the perf-map name: the chunk's first assignment destination, or
/// None for a chunk whose statements carry no plain destination.
fn first_dst(stmts: &[ProtoStatement]) -> Option<VarOffset> {
    for s in stmts {
        let d = match s {
            ProtoStatement::Assign(a) => Some(a.dst),
            ProtoStatement::AssignDynamic(a) => Some(a.dst_base),
            ProtoStatement::If(x) => first_dst(&x.true_side).or_else(|| first_dst(&x.false_side)),
            ProtoStatement::Case(c) => c
                .arms
                .iter()
                .find_map(|arm| first_dst(&arm.body))
                .or_else(|| first_dst(&c.default)),
            ProtoStatement::For(f) => first_dst(&f.body),
            ProtoStatement::SequentialBlock(b) => first_dst(b),
            _ => None,
        };
        if d.is_some() {
            return d;
        }
    }
    None
}

/// Append a `/tmp/perf-<pid>.map` entry so `perf` can symbolize this JIT'd chunk
/// (which otherwise samples as an anonymous-mmap address). Gated by
/// `VERYL_JIT_PERFMAP=1`. The destination offset in the name joins to a
/// `VERYL_DUMP_VARMAP` line, which attributes the samples to a module; the
/// serial keeps identically shaped chunks from sharing one symbol.
/// Best-effort — a failed diagnostic write never aborts a compile.
fn emit_jit_perfmap(addr: *const u8, size: usize, proto: &[ProtoStatement]) {
    use std::sync::OnceLock;
    use std::sync::atomic::{AtomicUsize, Ordering};
    static ENABLED: OnceLock<bool> = OnceLock::new();
    if !*ENABLED.get_or_init(|| std::env::var("VERYL_JIT_PERFMAP").as_deref() == Ok("1")) {
        return;
    }
    static SERIAL: AtomicUsize = AtomicUsize::new(0);
    let serial = SERIAL.fetch_add(1, Ordering::Relaxed);
    let (count, max_w) = chunk_shape(proto);
    let anchor = match first_dst(proto) {
        Some(VarOffset::Ff(o)) => format!("_ff{o:x}"),
        Some(VarOffset::Comb(o)) => format!("_cb{o:x}"),
        None => String::new(),
    };
    let line = format!(
        "{:x} {:x} veryl_jit_c{serial}_{count}s_w{max_w}{anchor}\n",
        addr as usize, size
    );
    if let Ok(mut f) = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(format!("/tmp/perf-{}.map", std::process::id()))
    {
        use std::io::Write;
        let _ = f.write_all(line.as_bytes());
    }
}

fn build_binary_inner(
    config: &Config,
    proto: Vec<ProtoStatement>,
    store_elim: HashSet<VarOffset>,
    disable_load_cache: bool,
    watch: Option<&CellWatch>,
    report: bool,
    df_marks: Option<crate::ir::opt::dataflow::StoreMarks>,
) -> Option<(FuncPtr, Option<memmap2::Mmap>)> {
    scratch_reset();
    let mut settings_builder = settings::builder();
    settings_builder.set("opt_level", "speed").unwrap();
    if !config.dump_cranelift {
        settings_builder.set("enable_verifier", "false").unwrap();
    }
    let chunk_has_compiled_block = proto_contains_compiled_block(&proto);
    let force_disable_load_cache = std::env::var("VERYL_FORCE_DISABLE_LOAD_CACHE")
        .ok()
        .as_deref()
        == Some("1");
    // IR load-CSE: honor the caller's no-cache request unconditionally. A
    // sub-group split from a settle that embeds a CompiledBlock is flagged
    // disable_load_cache, and CSE across the (separately-compiled) CompiledBlock
    // boundary can forward a pre-CompiledBlock (uninitialized) value.
    let effective_disable_load_cache = disable_load_cache || force_disable_load_cache;
    // Cranelift alias analysis is only unsafe when this chunk embeds a
    // CompiledBlock (an opaque callee that may mutate comb storage between our
    // memory ops).  Fully-JIT chunks keep it on for speed.
    if (effective_disable_load_cache && chunk_has_compiled_block) || force_disable_load_cache {
        settings_builder
            .set("enable_alias_analysis", "false")
            .unwrap();
    }
    let flags = settings::Flags::new(settings_builder);

    // Host feature detection turns on BMI2 shifts, andn and lzcnt; a plain
    // lookup targets baseline x86-64.
    let isa = match cranelift_native::builder() {
        Err(err) => panic!("Error looking up target: {}", err),
        Ok(isa_builder) => isa_builder.finish(flags).unwrap(),
    };

    let ptr_type = isa.pointer_type();
    let call_conv = CallConv::triple_default(&Triple::host());

    let mut sig = Signature::new(call_conv);
    sig.params.push(AbiParam::new(ptr_type)); // *const u8 (ff base)
    sig.params.push(AbiParam::new(ptr_type)); // *const u8 (comb base)
    sig.params.push(AbiParam::new(ptr_type)); // *mut u8 (write_log buffer)
    sig.params.push(AbiParam::new(ptr_type)); // isize ff_delta, or a cell's *mut u64 dirty words
    if report {
        sig.returns.push(AbiParam::new(I64));
    }

    let mut func = Function::with_name_signature(UserFuncName::default(), sig);
    let mut func_ctx = FunctionBuilderContext::new();
    let mut builder = FunctionBuilder::new(&mut func, &mut func_ctx);

    let block = builder.create_block();
    builder.append_block_params_for_function_params(block);
    builder.switch_to_block(block);

    let ff_values = builder.block_params(block)[0];
    let comb_values = builder.block_params(block)[1];
    let log_buf = builder.block_params(block)[2];
    // 4th arg: the FF byte delta, reduced to I32 once since write-log offsets
    // are u32.  A dataflow cell gets its dirty words pointer there instead,
    // and the comb it runs is never relocated.
    let ff_delta_raw = builder.block_params(block)[3];
    let ff_delta = if watch.is_some() && !report {
        builder.ins().iconst(I32, 0)
    } else {
        builder.ins().ireduce(I32, ff_delta_raw)
    };
    let zero = builder.ins().iconst(I64, 0);
    let zero_lo = builder.ins().iconst(I64, 0);
    let zero_hi = builder.ins().iconst(I64, 0);
    let zero_128 = builder.ins().iconcat(zero_lo, zero_hi);

    let mut cranelift_context = Context {
        use_4state: config.use_4state,
        ff_values,
        comb_values,
        log_buf,
        ff_delta,
        zero,
        zero_128,
        load_cache: HashMap::default(),
        store_elim_offsets: store_elim,
        store_elim_enabled: true,
        helper_sigs: HashMap::default(),
        call_conv,
        disable_load_cache: effective_disable_load_cache,
        future_reads: None,
        lookahead_capacity: 0,
        df_marks,
    };

    // Belady-optimal load_cache eviction (opt-out via VERYL_STAGE7_LOOKAHEAD=0).
    // Caps resident entries to bound SSA live ranges and prevent regalloc
    // spill cascade.  See ir/load_cache_lookahead.rs.
    if !effective_disable_load_cache
        && std::env::var("VERYL_STAGE7_LOOKAHEAD").as_deref() != Ok("0")
    {
        cranelift_context.future_reads = Some(compute_read_positions(&proto));
        cranelift_context.lookahead_capacity = std::env::var("VERYL_STAGE7_LOOKAHEAD_CAP")
            .ok()
            .and_then(|s| s.parse::<usize>().ok())
            .unwrap_or(12);
    }

    // The watched values before the body, loaded past the load cache so they
    // are what memory holds.
    let wflags = MemFlagsData::trusted();
    let watch_bytes: u32 = watch.map_or(0, |w| w.boundary.iter().map(|&(a, b)| b - a).sum());
    let shadowed = watch.and_then(|w| w.shadow.filter(|_| !w.always && !report));
    let compare = watch_bytes <= MARK_COMPARE_MAX_BYTES
        && !watch.is_some_and(|w| w.always)
        && shadowed.is_none();
    let mut before: Vec<(u32, Type, Value)> = Vec::new();
    if let Some(w) = watch
        && compare
    {
        for &(a, b) in w.boundary {
            for (o, ty) in load_pieces(a, b) {
                let v = builder.ins().load(ty, wflags, comb_values, o as i32);
                before.push((o, ty, v));
            }
        }
    }

    let len = proto.len();
    for (i, x) in proto.iter().enumerate() {
        // `is_last` lets the final statement return directly; a watched
        // cell still has its compare to run.
        let is_last = (i + 1) == len && watch.is_none();
        x.build_binary(&mut cranelift_context, &mut builder, is_last)?;

        // Belady: while over capacity, evict the entry whose next read
        // is farthest in the future (None = never read again).
        if let Some(future) = cranelift_context.future_reads.take() {
            let cap = cranelift_context.lookahead_capacity;
            while cranelift_context.load_cache.len() > cap {
                let evict = cranelift_context
                    .load_cache
                    .keys()
                    .max_by_key(|off| match future.get(off) {
                        None => usize::MAX,
                        Some(positions) => match positions.iter().copied().find(|&p| p > i) {
                            None => usize::MAX,
                            Some(next) => next - i,
                        },
                    })
                    .copied();
                if let Some(off) = evict {
                    cranelift_context.load_cache.remove(&off);
                } else {
                    break;
                }
            }
            cranelift_context.future_reads = Some(future);
        }
    }

    if report {
        let mut acc = builder.ins().iconst(I64, 0);
        for &(o, ty, old) in &before {
            let new = builder.ins().load(ty, wflags, comb_values, o as i32);
            let x = builder.ins().bxor(old, new);
            let x = if ty == I64 {
                x
            } else {
                builder.ins().uextend(I64, x)
            };
            acc = builder.ins().bor(acc, x);
        }
        builder.ins().return_(&[acc]);
    } else if let (Some(w), Some(base)) = (watch, shadowed) {
        let dirty = ff_delta_raw;
        let mut at = base;
        for (r, &(a, b)) in w.boundary.iter().enumerate() {
            let sh = at;
            at += b - a;
            let mark = builder.create_block();
            let next = builder.create_block();
            if (b - a) as usize > WIDE_INLINE_NB {
                let new = builder.ins().iadd_imm_s(comb_values, a as i64);
                let shadow = builder.ins().iadd_imm_s(dirty, sh as i64);
                let nb = builder.ins().iconst(I32, (b - a) as i64);
                let moved = call_helper_ret(
                    &mut cranelift_context,
                    &mut builder,
                    HelperSig::Compare,
                    refresh_shadow as *const () as usize,
                    &[new, shadow, nb],
                );
                builder.ins().brif(moved, mark, &[], next, &[]);
                builder.switch_to_block(mark);
            } else {
                let pieces: Vec<(i32, Type, Value, Value)> = load_pieces(a, b)
                    .into_iter()
                    .map(|(o, ty)| {
                        let s = (sh + o - a) as i32;
                        let new = builder.ins().load(ty, wflags, comb_values, o as i32);
                        let old = builder.ins().load(ty, wflags, dirty, s);
                        (s, ty, new, old)
                    })
                    .collect();
                let mut acc = builder.ins().iconst(I64, 0);
                for &(_, ty, new, old) in &pieces {
                    let x = builder.ins().bxor(old, new);
                    let x = if ty == I64 {
                        x
                    } else {
                        builder.ins().uextend(I64, x)
                    };
                    acc = builder.ins().bor(acc, x);
                }
                builder.ins().brif(acc, mark, &[], next, &[]);
                builder.switch_to_block(mark);
                for &(s, _, new, _) in &pieces {
                    builder.ins().store(wflags, new, dirty, s);
                }
            }
            for &(word, m) in &w.range_consumers[r] {
                let off = (word * 8) as i32;
                let v = builder.ins().load(I64, wflags, dirty, off);
                let v = builder.ins().bor_imm_u(v, m as i64);
                builder.ins().store(wflags, v, dirty, off);
            }
            builder.ins().jump(next, &[]);
            builder.switch_to_block(next);
        }
    } else if let Some(w) = watch
        && !w.consumers.is_empty()
    {
        let dirty = ff_delta_raw;
        let mark = builder.create_block();
        let done = builder.create_block();
        if compare {
            let mut acc = builder.ins().iconst(I64, 0);
            for &(o, ty, old) in &before {
                let new = builder.ins().load(ty, wflags, comb_values, o as i32);
                let x = builder.ins().bxor(old, new);
                let x = if ty == I64 {
                    x
                } else {
                    builder.ins().uextend(I64, x)
                };
                acc = builder.ins().bor(acc, x);
            }
            builder.ins().brif(acc, mark, &[], done, &[]);
        } else {
            builder.ins().jump(mark, &[]);
        }
        builder.switch_to_block(mark);
        for &(word, m) in w.consumers {
            let off = (word * 8) as i32;
            let v = builder.ins().load(I64, wflags, dirty, off);
            let v = builder.ins().bor_imm_u(v, m as i64);
            builder.ins().store(wflags, v, dirty, off);
        }
        builder.ins().jump(done, &[]);
        builder.switch_to_block(done);
    }
    if !report {
        builder.ins().return_(&[]);
    }
    builder.seal_all_blocks();
    builder.finalize(isa.frontend_config());

    // A single statement is still user-authored: over budget, hand the
    // chunk back rather than let the prologue walk off the stack.
    let slot_bytes: u64 = func.sized_stack_slots.values().map(|d| d.size as u64).sum();
    let (rmw_sites, rmw_saved) = WIDE_RMW_INPLACE.with(|c| c.get());
    if frame_diag_enabled() && (slot_bytes > (1 << 20) || rmw_saved > (1 << 20)) {
        eprintln!(
            "[frame-diag] stmts={} slots={} slot_bytes={slot_bytes} \
             wide_rmw_inplace={rmw_sites} wide_rmw_scratch_avoided={rmw_saved}",
            proto.len(),
            func.sized_stack_slots.len(),
        );
    }
    if slot_bytes > MAX_CHUNK_FRAME_BYTES {
        log::warn!(
            "JIT chunk frame {slot_bytes} B exceeds the {MAX_CHUNK_FRAME_BYTES} B budget \
             ({} statements), falling back to the interpreter",
            proto.len(),
        );
        return None;
    }
    #[cfg(test)]
    LAST_FRAME_SLOTS.with(|c| {
        c.set((
            func.sized_stack_slots.len(),
            func.sized_stack_slots.values().map(|d| d.size as u64).sum(),
        ))
    });

    if config.dump_cranelift {
        println!("Cranelift IR");
        println!("{}", indent_all_by(2, func.display().to_string()));
    }

    let mut ctx = codegen::Context::for_function(func);
    if config.dump_asm {
        ctx.set_disasm(true);
    }

    let mut control_plane = ControlPlane::default();
    let code = match ctx.compile(&*isa, &mut control_plane) {
        Ok(code) => code,
        Err(err) => {
            log::warn!("JIT compilation failed, falling back to interpreter: {err:?}");
            return None;
        }
    };

    if config.dump_asm
        && let Some(disasm) = &code.vcode
    {
        println!("Assembly of {}", isa.name());
        println!("{}", indent_all_by(2, disasm.to_string()));
    }

    // Chunk code is packed tightly, in compile (≈ schedule) order, into a
    // shared executable arena: one page-per-chunk mmap scatters thousands
    // of small chunks across the address space, and the settle loop —
    // whose per-run cost is dominated by L1-icache misses — then gets no
    // spatial locality between consecutively dispatched chunks.  Falls
    // back to a private mapping if the arena is unavailable (e.g. W^X
    // policy).
    let (code_ptr, keepalive) = match code_arena::alloc(code.code_buffer()) {
        Some(p) => (p as *const u8, None),
        None => {
            let mut buffer = memmap2::MmapOptions::new()
                .len(code.code_buffer().len())
                .map_anon()
                .unwrap();
            buffer.copy_from_slice(code.code_buffer());
            let buffer = buffer.make_exec().unwrap();
            let p = buffer.as_ptr();
            (p, Some(buffer))
        }
    };

    let func_ptr: FuncPtr = unsafe { std::mem::transmute(code_ptr) };

    emit_jit_perfmap(code_ptr, code.code_buffer().len(), &proto);

    Some((func_ptr, keepalive))
}

/// Shared executable code arena (see the comment at the allocation site).
/// Blocks are never unmapped: artifacts cached across tests may outlive
/// any single simulator, and the whole arena stays far smaller than the
/// page-per-chunk scheme it replaces.
mod code_arena {
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    mod imp {
        use std::sync::Mutex;

        struct Arena {
            cur: *mut u8,
            remaining: usize,
        }
        // SAFETY: the raw pointer is only touched under the mutex.
        unsafe impl Send for Arena {}

        static ARENA: Mutex<Arena> = Mutex::new(Arena {
            cur: std::ptr::null_mut(),
            remaining: 0,
        });

        const BLOCK: usize = 8 << 20;

        pub fn alloc(code: &[u8]) -> Option<*mut u8> {
            let need = code.len().checked_add(15)? & !15;
            let mut a = ARENA.lock().unwrap();
            if a.remaining < need {
                let size = BLOCK.max(need.next_multiple_of(4096));
                // SAFETY: fresh anonymous mapping, error-checked below.
                let p = unsafe {
                    libc::mmap(
                        std::ptr::null_mut(),
                        size,
                        libc::PROT_READ | libc::PROT_WRITE | libc::PROT_EXEC,
                        libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
                        -1,
                        0,
                    )
                };
                if p == libc::MAP_FAILED {
                    return None;
                }
                // Huge pages keep the call-heavy settle loop off iTLB
                // walks; best-effort.
                unsafe {
                    libc::madvise(p, size, libc::MADV_HUGEPAGE);
                }
                a.cur = p as *mut u8;
                a.remaining = size;
            }
            let dst = a.cur;
            // SAFETY: dst..dst+need is inside the current block (checked
            // above) and nothing has been published there yet; x86 keeps
            // icache coherent with these stores once the pointer is
            // published through the artifact.
            unsafe {
                std::ptr::copy_nonoverlapping(code.as_ptr(), dst, code.len());
                a.cur = dst.add(need);
            }
            a.remaining -= need;
            Some(dst)
        }
    }

    #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
    mod imp {
        /// The arena is Linux/x86_64-only: it relies on `MADV_HUGEPAGE`
        /// (Linux-specific) and a persistent RWX mapping (macOS enforces
        /// W^X, non-x86 needs an icache flush). Everything else keeps the
        /// per-chunk mapping path.
        pub fn alloc(_code: &[u8]) -> Option<*mut u8> {
            None
        }
    }

    pub use imp::alloc;
}
