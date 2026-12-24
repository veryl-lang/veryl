use crate::backend::code_memory::{place, publish};
use crate::backend::native::Code;
use crate::ir::opt::load_cache_lookahead::{FutureReads, compute_read_positions};
use crate::ir::{Config, ProtoStatement, VarOffset};
use crate::{HashMap, HashSet};
use cranelift::codegen::control::ControlPlane;
use cranelift::codegen::ir::{
    AbiParam, Function, Inst, SigRef, Signature, StackSlotData, UserFuncName,
};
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
    /// `(buf, narrow, wide) -> ()`: bulk reserve.
    WriteLogReserve,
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
    /// Comb offsets held in SSA variables instead of the buffer.
    pub locals: HashMap<isize, Variable>,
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
    /// Event code: the dirty words, loaded once on entry, or a sink when
    /// there are none, so a mark needs no null check.
    pub dirty_ptr: Option<Value>,
    /// Native backend: one reserve on entry for the pushes outside loops.
    pub log_reserve: Option<LogReserve>,
}

/// The entry reserve and the per-push capacity checks it makes redundant.
/// Counts are known only once the body is built, so the reserve's operands
/// are placeholders patched afterwards; a push in a loop or a helper that
/// pushes by itself leaves every check in place.
pub struct LogReserve {
    narrow: Inst,
    wide: Inst,
    check: (Inst, Block),
    sites: Vec<(Inst, Block)>,
    n_narrow: u32,
    n_wide: u32,
    pub loop_depth: u32,
    pub unbounded: bool,
}

impl LogReserve {
    fn site(&mut self, br: Inst, fast: Block, wide: bool) {
        if self.loop_depth > 0 {
            self.unbounded = true;
        } else if wide {
            self.n_wide += 1;
        } else {
            self.n_narrow += 1;
        }
        self.sites.push((br, fast));
    }
}

fn emit_log_reserve(context: &mut Context, builder: &mut FunctionBuilder) -> LogReserve {
    use crate::ir::write_log::{
        WRITE_LOG_NARROW_OFFSET_CAPACITY, WRITE_LOG_NARROW_OFFSET_COUNT, WRITE_LOG_OFFSET_RESERVE,
        WRITE_LOG_WIDE_OFFSET_CAPACITY, WRITE_LOG_WIDE_OFFSET_COUNT,
    };
    let log_buf = context.log_buf;
    let flags = MemFlagsData::trusted();
    let n = builder.ins().iconst(I32, 0);
    let w = builder.ins().iconst(I32, 0);
    let mut short = |cnt, cap, need| {
        let c = builder.ins().load(I32, flags, log_buf, cnt);
        let k = builder.ins().load(I32, flags, log_buf, cap);
        let free = builder.ins().isub(k, c);
        builder.ins().icmp(IntCC::UnsignedLessThan, free, need)
    };
    let a = short(
        WRITE_LOG_NARROW_OFFSET_COUNT,
        WRITE_LOG_NARROW_OFFSET_CAPACITY,
        n,
    );
    let b = short(
        WRITE_LOG_WIDE_OFFSET_COUNT,
        WRITE_LOG_WIDE_OFFSET_CAPACITY,
        w,
    );
    let cond = builder.ins().bor(a, b);
    let slow = builder.create_block();
    let cont = builder.create_block();
    builder.set_cold_block(slow);
    let br = builder.ins().brif(cond, slow, &[], cont, &[]);
    builder.switch_to_block(slow);
    let f = builder
        .ins()
        .load(I64, flags, log_buf, WRITE_LOG_OFFSET_RESERVE);
    let sig = get_or_create_sig(context, builder, HelperSig::WriteLogReserve);
    builder.ins().call_indirect(sig, f, &[log_buf, n, w]);
    builder.ins().jump(cont, &[]);
    builder.switch_to_block(cont);
    let def = |v| builder.func.dfg.value_def(v).unwrap_inst();
    LogReserve {
        narrow: def(n),
        wide: def(w),
        check: (br, cont),
        sites: Vec::new(),
        n_narrow: 0,
        n_wide: 0,
        loop_depth: 0,
        unbounded: false,
    }
}

/// Settles the reserve once the body is built: either the counts go in and
/// every covered push branches straight to its fast path, or the entry check
/// is skipped.  The slow paths left unreachable are removed.
fn finish_log_reserve(func: &mut Function, r: LogReserve) {
    if std::env::var("VERYL_NATIVE_RESERVE_DIAG").is_ok() {
        eprintln!(
            "[reserve] unbounded={} narrow={} wide={} sites={}",
            r.unbounded,
            r.n_narrow,
            r.n_wide,
            r.sites.len()
        );
    }
    if r.unbounded || r.n_narrow + r.n_wide == 0 {
        let (br, cont) = r.check;
        func.replace(br).jump(cont, &[]);
    } else {
        func.replace(r.narrow).iconst(I32, r.n_narrow as i64);
        func.replace(r.wide).iconst(I32, r.n_wide as i64);
        for (br, fast) in r.sites {
            func.replace(br).jump(fast, &[]);
        }
    }
    prune_unreachable(func);
}

fn prune_unreachable(func: &mut Function) {
    let Some(entry) = func.layout.entry_block() else {
        return;
    };
    let mut seen = HashSet::default();
    let mut work = vec![entry];
    seen.insert(entry);
    while let Some(b) = work.pop() {
        let Some(t) = func.layout.last_inst(b) else {
            continue;
        };
        for bc in
            func.dfg.insts[t].branch_destination(&func.dfg.jump_tables, &func.dfg.exception_tables)
        {
            let s = bc.block(&func.dfg.value_lists);
            if seen.insert(s) {
                work.push(s);
            }
        }
    }
    let dead: Vec<Block> = func.layout.blocks().filter(|b| !seen.contains(b)).collect();
    for b in dead {
        while let Some(i) = func.layout.first_inst(b) {
            func.layout.remove_inst(i);
        }
        func.layout.remove_block(b);
    }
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
        HelperSig::WriteLogReserve => {
            sig.params.push(AbiParam::new(I64)); // buf
            sig.params.push(AbiParam::new(I32)); // narrow
            sig.params.push(AbiParam::new(I32)); // wide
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
    let br = builder.ins().brif(full, slow_block, &[], fast_block, &[]);
    if let Some(r) = &mut context.log_reserve {
        r.site(br, fast_block, false);
    }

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
    let br = builder.ins().brif(full, slow_block, &[], fast_block, &[]);
    if let Some(r) = &mut context.log_reserve {
        r.site(br, fast_block, true);
    }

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
        let v = builder.ins().uload32(flags, payload_ptr, i as i32);
        match chunk {
            4 => builder
                .ins()
                .istore32(flags, v, entry_slot, payload_dst_base + i as i32),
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

/// The dirty words, and the bits in them, of the cells reading a range.
pub type Readers = Vec<(u32, u64)>;

/// What a dataflow cell watches: the comb ranges other cells read, and the
/// dirty bits to set when any of them changed.
pub struct CellWatch<'a> {
    pub boundary: &'a [(u32, u32)],
    pub consumers: &'a [(u32, u64)],
    /// Mark the consumers on every run, without comparing.
    pub always: bool,
    /// Per boundary range, its readers, and the byte offset from the dirty
    /// words of the range shadows: each range is compared with the value it
    /// had at this cell's last run and marks only its own readers.
    pub shadow: Option<(&'a [Readers], u32)>,
    /// The cell's own dirty word, whose marks it returns instead of storing.
    pub own: Option<u32>,
}

/// Whether compiled cells return the marks of their own dirty word.
pub fn cells_return_marks() -> bool {
    crate::backend::native::enabled()
}

/// Above this many bytes, a dataflow cell's boundary or an event's comb store
/// marks its readers whenever it runs instead of comparing.
pub(crate) const MARK_COMPARE_MAX_BYTES: u32 = 64;

/// A dataflow cell: `proto`, then its consumers' bits OR-ed into the `u64`
/// words the fourth argument points to when a boundary range changed.
pub fn build_cell_binary(
    config: &Config,
    proto: Vec<ProtoStatement>,
    watch: &CellWatch,
    locals: &[(isize, usize)],
) -> Option<(FuncPtr, Option<memmap2::Mmap>)> {
    let no_cache = proto_contains_compiled_block(&proto);
    if let Some(cell) = word_cell(config, &proto, watch, locals) {
        return place_words(&cell, &[], &proto);
    }
    // The emitter does not re-check what `can_build_binary` turns away (a
    // wide `comb_direct` write would be logged instead of stored), so such a
    // cell is left to the interpreter like any other chunk.
    if !proto.iter().all(|s| s.can_build_binary()) {
        return None;
    }
    let mut locals = match config.use_4state {
        true => Vec::new(),
        false => locals.to_vec(),
    };
    if std::env::var("VERYL_NATIVE_LOCALS_DIAG").is_ok() {
        eprintln!("[locals] given {} stmts {}", locals.len(), proto.len());
    }
    loop {
        CELL_LOCALS.with(|c| *c.borrow_mut() = locals.clone());
        let r = build_binary_inner(
            config,
            proto.clone(),
            HashSet::default(),
            no_cache,
            Some(watch),
            false,
            None,
        );
        let clash = CELL_LOCAL_CLASH.with(|c| std::mem::take(&mut *c.borrow_mut()));
        if clash.is_empty() {
            if !locals.is_empty() && std::env::var("VERYL_NATIVE_LOCALS_DIAG").is_ok() {
                eprintln!(
                    "[locals] kept {} ok {} stmts {}",
                    locals.len(),
                    r.is_some(),
                    proto.len()
                );
            }
            return r;
        }
        if std::env::var("VERYL_NATIVE_LOCALS_DIAG").is_ok() {
            eprintln!(
                "[locals] clash {} of {} stmts {}",
                clash.len(),
                locals.len(),
                proto.len()
            );
        }
        // Some access the variables do not cover touches these bytes: keep
        // them in the buffer and lower again.
        locals.retain(|l| !clash.contains(&l.0));
    }
}

/// Every plane of the comb ranges `locals`.
fn dead_ranges(locals: &[(isize, usize)], four: bool) -> Vec<crate::backend::lir::Loc> {
    let planes = |&(o, nb): &(isize, usize)| {
        (0..1 + four as usize).map(move |k| crate::backend::lir::Loc {
            ff: false,
            off: (o as usize + k * nb) as u32,
            nb: nb as u32,
        })
    };
    locals.iter().flat_map(planes).collect()
}

/// A cell compiled through the low-level IR.
pub fn word_cell(
    config: &Config,
    proto: &[ProtoStatement],
    watch: &CellWatch,
    locals: &[(isize, usize)],
) -> Option<Code> {
    use crate::backend::{lir, native};
    let own = watch.own?;
    if !lir::enabled() || proto_contains_compiled_block(proto) {
        return None;
    }
    let four = config.use_4state;
    let dead = dead_ranges(locals, four);
    let declined = |what: &str, why: &str| {
        if lir::diag() {
            eprintln!("[lir] {what} decline {why}");
        }
    };
    let body = match lir::convert(proto, four) {
        Ok(mut f) => {
            f.finish(&dead);
            lir::Body::Merged(Box::new(f))
        }
        Err(why) => {
            declined("merged", why);
            let parts = lir::convert_code(proto, &dead, four).and_then(|p| {
                let quiet = lir::logs_nothing(&p);
                quiet.then_some(p).ok_or("logs")
            });
            lir::Body::Code(parts.map_err(|why| declined("cell", why)).ok()?)
        }
    };
    compile_words(lir::cell(&body, watch, own), native::Abi::Cell)
}

/// Whole dataflow cells one after another, without their marks: `locals` are
/// the comb ranges the cells keep to themselves.
pub fn word_settle(
    proto: &[ProtoStatement],
    locals: &[(isize, usize)],
    four: bool,
) -> Option<Code> {
    use crate::backend::lir::{self, Step};
    let parts = lir::convert_code(proto, &dead_ranges(locals, four), four).ok()?;
    if !lir::logs_nothing(&parts) {
        return None;
    }
    let steps: Vec<Step> = parts.into_iter().map(|f| Step::Code(Box::new(f))).collect();
    let words = lir::event(&steps, None, false)?;
    compile_words(words, crate::backend::native::Abi::Outer)
}

/// An event compiled through the low-level IR as one function, `gates` the
/// ranges of statements each gate covers. One that is `movable` finds its
/// registers in the log the distance in its fourth argument away.
pub fn word_event(
    proto: &[ProtoStatement],
    gates: &[(usize, usize)],
    marks: Option<crate::ir::opt::dataflow::StoreMarks>,
    four: bool,
    movable: bool,
) -> Option<Code> {
    use crate::backend::lir::{self, Step};
    let mut cuts: Vec<usize> = gates.iter().flat_map(|g| [g.0, g.1]).collect();
    cuts.extend([0, proto.len()]);
    cuts.sort_unstable();
    cuts.dedup();
    let mut steps = Vec::new();
    let mut open: Vec<usize> = Vec::new();
    for w in cuts.windows(2) {
        let (lo, hi) = (w[0], w[1]);
        for (n, g) in gates.iter().enumerate().filter(|(_, g)| g.0 == lo) {
            steps.push(Step::Open(n as u32));
            open.push(g.1);
        }
        match lir::convert_event(&proto[lo..hi], four, !movable) {
            Ok(parts) => steps.extend(parts.into_iter().map(|f| Step::Code(Box::new(f)))),
            Err(why) => {
                if lir::diag() {
                    eprintln!("[lir] event decline {why}");
                }
                return None;
            }
        }
        while open.last() == Some(&hi) {
            open.pop();
            steps.push(Step::Close);
        }
    }
    compile_words(
        lir::event(&steps, marks, movable)?,
        crate::backend::native::Abi::Outer,
    )
}

fn compile_words(
    words: crate::backend::native::wir::Func,
    abi: crate::backend::native::Abi,
) -> Option<Code> {
    let frame: u64 = words.slots.iter().map(|s| s.0 as u64).sum();
    if frame > MAX_CHUNK_FRAME_BYTES {
        return None;
    }
    let text = std::env::var_os("VERYL_DIAG_CODE_DIR").map(|_| words.to_string());
    let code = crate::backend::native::generate(words, abi)?;
    Some(Code { text, ..code })
}

/// Makes `code`, compiled from `proto`, executable; `gates` are the addresses
/// of its gates' state.
pub fn place_words(
    code: &Code,
    gates: &[u64],
    proto: &[ProtoStatement],
) -> Option<(FuncPtr, Option<memmap2::Mmap>)> {
    let (at, keep) = place(code, gates)?;
    emit_jit_perfmap(at, code.bytes.len(), proto);
    if let (Ok(dir), Some(text)) = (std::env::var("VERYL_DIAG_CODE_DIR"), &code.text) {
        let _ = std::fs::write(format!("{dir}/{:x}.bin", at as usize), &code.bytes);
        let _ = std::fs::write(format!("{dir}/{:x}.wir", at as usize), text);
    }
    Some((
        // SAFETY: the code is a complete function of this signature.
        unsafe { std::mem::transmute::<*const u8, FuncPtr>(at) },
        keep,
    ))
}

thread_local! {
    /// The comb ranges the next `build_binary_inner` keeps in variables.
    static CELL_LOCALS: std::cell::RefCell<Vec<(isize, usize)>> =
        const { std::cell::RefCell::new(Vec::new()) };
    /// The ones it found accessed in the buffer, so it compiled nothing.
    static CELL_LOCAL_CLASH: std::cell::RefCell<Vec<isize>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// The local ranges some instruction reaches in the comb buffer `comb`
/// directly: a load or store overlapping one, or the buffer pointer escaping
/// into anything else (then all of them).
fn local_clashes(func: &Function, comb: Value, locals: &[(isize, usize)]) -> Vec<isize> {
    use cranelift::codegen::ir::{InstructionData as D, Opcode};
    let hit = |lo: i64, n: i64, out: &mut Vec<isize>| {
        for &(o, nb) in locals {
            if lo < (o as i64) + (nb as i64) && (o as i64) < lo + n {
                out.push(o);
            }
        }
    };
    let mut out = Vec::new();
    for b in func.layout.blocks() {
        for i in func.layout.block_insts(b) {
            let data = &func.dfg.insts[i];
            let args = func.dfg.inst_args(i);
            if !args.iter().any(|&a| func.dfg.resolve_aliases(a) == comb) {
                continue;
            }
            match *data {
                D::Load {
                    arg,
                    offset,
                    opcode,
                    ..
                } if func.dfg.resolve_aliases(arg) == comb => {
                    let n = match opcode {
                        Opcode::Uload8 | Opcode::Sload8 => 1,
                        Opcode::Uload16 | Opcode::Sload16 => 2,
                        Opcode::Uload32 | Opcode::Sload32 => 4,
                        _ => func.dfg.value_type(func.dfg.first_result(i)).bytes() as i64,
                    };
                    hit(i64::from(i32::from(offset)), n, &mut out);
                }
                D::Store {
                    args: [v, p],
                    offset,
                    opcode,
                    ..
                } if func.dfg.resolve_aliases(p) == comb && func.dfg.resolve_aliases(v) != comb => {
                    let n = match opcode {
                        Opcode::Istore8 => 1,
                        Opcode::Istore16 => 2,
                        Opcode::Istore32 => 4,
                        _ => func.dfg.value_type(v).bytes() as i64,
                    };
                    hit(i64::from(i32::from(offset)), n, &mut out);
                }
                _ => {
                    // A constant displacement names one variable's start;
                    // anything else may reach any byte.
                    let k = args.iter().find_map(|&a| {
                        let a = func.dfg.resolve_aliases(a);
                        let d = func.dfg.value_def(a).inst()?;
                        match func.dfg.insts[d] {
                            D::UnaryImm {
                                opcode: Opcode::Iconst,
                                imm,
                            } => Some(imm.bits()),
                            _ => None,
                        }
                    });
                    match (data.opcode(), k) {
                        (Opcode::Iadd, Some(k)) => hit(k, 1, &mut out),
                        _ => out.extend(locals.iter().map(|l| l.0)),
                    }
                }
            }
        }
    }
    out.sort_unstable();
    out.dedup();
    out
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
        shadow: None,
        own: None,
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

/// The load widths covering `[a, b)`, widest first.
/// The loads covering the watched byte ranges, each with the mask of its
/// watched bytes.  Ranges a few bytes apart share loads: the bytes between
/// them are masked off, so a change there marks nothing.
pub(crate) fn watch_pieces(boundary: &[(u32, u32)]) -> Vec<(u32, Type, u64)> {
    if !crate::backend::native::enabled() {
        return boundary
            .iter()
            .flat_map(|&(a, b)| load_pieces(a, b))
            .map(|(o, ty)| (o, ty, u64::MAX))
            .collect();
    }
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
        for (o, ty) in load_pieces(a, b) {
            let mut m = 0u64;
            for k in 0..ty.bytes() {
                if inside(o + k) {
                    m |= 0xffu64 << (8 * k);
                }
            }
            let full = if ty.bytes() == 8 {
                u64::MAX
            } else {
                (1u64 << (8 * ty.bytes())) - 1
            };
            out.push((o, ty, if m == full { u64::MAX } else { m }));
        }
    }
    out
}

/// A load of `ty` as 64 bits.
pub(crate) fn load_word(
    builder: &mut FunctionBuilder,
    ty: Type,
    base: Value,
    offset: i32,
) -> Value {
    let flags = MemFlagsData::trusted();
    match ty {
        types::I8 => builder.ins().uload8(I64, flags, base, offset),
        types::I16 => builder.ins().uload16(I64, flags, base, offset),
        types::I32 => builder.ins().uload32(flags, base, offset),
        _ => builder.ins().load(I64, flags, base, offset),
    }
}

/// Nonzero when some pair of words differs in the bits of its mask.
pub(crate) fn words_differ(builder: &mut FunctionBuilder, words: &[(Value, Value, u64)]) -> Value {
    if let [(a, b, u64::MAX)] = *words {
        return builder.ins().icmp(IntCC::NotEqual, a, b);
    }
    let mut acc = None;
    for &(a, b, m) in words {
        let x = builder.ins().bxor(a, b);
        let x = if m == u64::MAX {
            x
        } else {
            builder.ins().band_imm_u(x, m as i64)
        };
        acc = Some(match acc {
            Some(y) => builder.ins().bor(y, x),
            None => x,
        });
    }
    acc.unwrap_or_else(|| builder.ins().iconst(I64, 0))
}

pub(crate) fn load_pieces(a: u32, b: u32) -> Vec<(u32, Type)> {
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

thread_local! {
    /// The event gates of a whole-event function being compiled:
    /// `(lo, hi, gate)` over its top-level statements, outer gates first.
    pub static WHOLE_GATES: std::cell::RefCell<Vec<(usize, usize, i64)>> =
        const { std::cell::RefCell::new(Vec::new()) };
    /// A whole-event function being compiled, named in the perf map.
    pub static PERFMAP_TAG: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
    /// The dataflow cell being compiled, named in the perf map.
    pub static PERFMAP_CELL: std::cell::Cell<Option<(usize, usize)>> = const { std::cell::Cell::new(None) };
}

/// Append a `/tmp/perf-<pid>.map` entry so `perf` can symbolize this JIT'd chunk
/// (which otherwise samples as an anonymous-mmap address). Gated by
/// `VERYL_JIT_PERFMAP=1`. The destination offset in the name joins to a
/// `VERYL_DUMP_VARMAP` line, which attributes the samples to a module; the
/// serial keeps identically shaped chunks from sharing one symbol.
/// Best-effort — a failed diagnostic write never aborts a compile.
fn emit_jit_perfmap(addr: *const u8, size: usize, proto: &[ProtoStatement]) {
    use std::sync::atomic::{AtomicUsize, Ordering};
    if !perfmap_enabled() {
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
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var("VERYL_JIT_PERFMAP").as_deref() == Ok("1"))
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

struct GateRegion {
    hi: usize,
    gate: i64,
    code: Value,
    n0: Value,
    w0: Value,
    join: Block,
    store_elim: bool,
}

/// `RtEventGate::enter` as a code: 0 runs unjudged, 1 skips, 2 and 3 run
/// and are judged, 3 when every read held.
pub(crate) extern "system" fn gate_enter(
    gate: i64,
    ff: *const u8,
    comb: *mut u8,
    log: *const u8,
) -> i64 {
    use crate::ir::opt::event_gate::{GateEntry, RtEventGate};
    // SAFETY: `gate` is a gate the whole-event function owns; the buffers
    // are the ones its statements address.
    let (g, log) = unsafe {
        (
            &*(gate as *const RtEventGate),
            &*(log as *const crate::ir::write_log::WriteLogBuffer),
        )
    };
    match unsafe { g.enter(ff, comb, log) } {
        GateEntry::Plain => 0,
        GateEntry::Skip => 1,
        GateEntry::Run { matched, .. } => 2 + i64::from(matched),
    }
}

/// `RtEventGate::exit` after a judged run (code 2 or 3).
pub(crate) extern "system" fn gate_exit(
    gate: i64,
    ff: *const u8,
    comb: *mut u8,
    log: *const u8,
    n0: i64,
    w0: i64,
    code: i64,
) {
    if code < 2 {
        return;
    }
    // SAFETY: as `gate_enter`.
    unsafe {
        let g = &*(gate as *const crate::ir::opt::event_gate::RtEventGate);
        let log = &*(log as *const crate::ir::write_log::WriteLogBuffer);
        g.exit(ff, comb, log, n0 as u32, w0 as u32, code == 3);
    }
}

fn call_gate_helper(
    builder: &mut FunctionBuilder,
    f: i64,
    args: &[Value],
    ret: bool,
) -> Option<Value> {
    let mut sig = Signature::new(CallConv::triple_default(&Triple::host()));
    for _ in args {
        sig.params.push(AbiParam::new(I64));
    }
    if ret {
        sig.returns.push(AbiParam::new(I64));
    }
    let sr = builder.import_signature(sig);
    let fp = builder.ins().iconst(I64, f);
    let call = builder.ins().call_indirect(sr, fp, args);
    builder.inst_results(call).first().copied()
}

fn open_gate(
    context: &mut Context,
    builder: &mut FunctionBuilder,
    _lo: usize,
    hi: usize,
    gate: i64,
) -> GateRegion {
    use crate::ir::write_log::WriteLogBuffer;
    let flags = MemFlagsData::trusted();
    let log = context.log_buf;
    let n0 = builder.ins().uload32(
        flags,
        log,
        std::mem::offset_of!(WriteLogBuffer, narrow_count) as i32,
    );
    let w0 = builder.ins().uload32(
        flags,
        log,
        std::mem::offset_of!(WriteLogBuffer, wide_count) as i32,
    );
    let g = builder.ins().iconst(I64, gate);
    let args = [g, context.ff_values, context.comb_values, log];
    let code = call_gate_helper(
        builder,
        gate_enter as *const () as usize as i64,
        &args,
        true,
    )
    .unwrap();
    let skip = builder.ins().icmp_imm_s(IntCC::Equal, code, 1);
    let body = builder.create_block();
    let join = builder.create_block();
    builder.ins().brif(skip, join, &[], body, &[]);
    builder.switch_to_block(body);
    context.load_cache.clear();
    let store_elim = context.store_elim_enabled;
    context.store_elim_enabled = false;
    GateRegion {
        hi,
        gate,
        code,
        n0,
        w0,
        join,
        store_elim,
    }
}

fn close_gate(context: &mut Context, builder: &mut FunctionBuilder, g: GateRegion) {
    let gp = builder.ins().iconst(I64, g.gate);
    let args = [
        gp,
        context.ff_values,
        context.comb_values,
        context.log_buf,
        g.n0,
        g.w0,
        g.code,
    ];
    call_gate_helper(
        builder,
        gate_exit as *const () as usize as i64,
        &args,
        false,
    );
    builder.ins().jump(g.join, &[]);
    builder.switch_to_block(g.join);
    context.load_cache.clear();
    context.store_elim_enabled = g.store_elim;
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
    let own = watch.and_then(|w| w.own.filter(|_| !report));
    if report || own.is_some() {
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
        locals: HashMap::default(),
        store_elim_offsets: store_elim,
        store_elim_enabled: true,
        helper_sigs: HashMap::default(),
        call_conv,
        disable_load_cache: effective_disable_load_cache,
        future_reads: None,
        lookahead_capacity: 0,
        dirty_ptr: None,
        df_marks,
        log_reserve: None,
    };
    let local_ranges = CELL_LOCALS.with(|c| std::mem::take(&mut *c.borrow_mut()));
    if !effective_disable_load_cache && !config.use_4state {
        for &(o, _) in &local_ranges {
            let v = builder.declare_var(I64);
            cranelift_context.locals.insert(o, v);
        }
    }
    if crate::backend::native::enabled() && crate::backend::native::log_reserve() {
        cranelift_context.log_reserve =
            Some(emit_log_reserve(&mut cranelift_context, &mut builder));
    }
    if crate::backend::native::enabled() && cranelift_context.df_marks.is_some() {
        use crate::ir::write_log::WRITE_LOG_OFFSET_DF_DIRTY;
        let flags = MemFlagsData::trusted();
        let d = builder
            .ins()
            .load(I64, flags, log_buf, WRITE_LOG_OFFSET_DF_DIRTY);
        let sink = builder
            .ins()
            .iconst(I64, super::statement::dirty_sink() as i64);
        cranelift_context.dirty_ptr = Some(builder.ins().select(d, d, sink));
    }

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
    let mut before: Vec<(u32, Type, Value, u64)> = Vec::new();
    if let Some(w) = watch
        && compare
    {
        for (o, ty, m) in watch_pieces(w.boundary) {
            let v = load_word(&mut builder, ty, comb_values, o as i32);
            before.push((o, ty, v, m));
        }
    }

    let len = proto.len();
    let gates = WHOLE_GATES.with(|g| g.borrow().clone());
    let mut open: Vec<GateRegion> = Vec::new();
    for (i, x) in proto.iter().enumerate() {
        while open.last().is_some_and(|g| g.hi == i) {
            let g = open.pop().unwrap();
            close_gate(&mut cranelift_context, &mut builder, g);
        }
        for &(lo, hi, gate) in gates.iter().filter(|g| g.0 == i) {
            let g = open_gate(&mut cranelift_context, &mut builder, lo, hi, gate);
            open.push(g);
        }
        // `is_last` lets the final statement return directly; a watched
        // cell still has its compare to run.
        let is_last = (i + 1) == len && watch.is_none() && gates.is_empty();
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

    while let Some(g) = open.pop() {
        close_gate(&mut cranelift_context, &mut builder, g);
    }

    let mut own_marks = builder.ins().iconst(I64, 0);
    if report {
        let words: Vec<(Value, Value, u64)> = before
            .iter()
            .map(|&(o, ty, old, m)| (old, load_word(&mut builder, ty, comb_values, o as i32), m))
            .collect();
        let acc = words_differ(&mut builder, &words);
        let acc = if builder.func.dfg.value_type(acc) == I64 {
            acc
        } else {
            builder.ins().uextend(I64, acc)
        };
        builder.ins().return_(&[acc]);
    } else if let (Some(w), Some((readers, base))) = (watch, shadowed) {
        let dirty = ff_delta_raw;
        let mut at = base;
        for (r, &(a, b)) in w.boundary.iter().enumerate() {
            let sh = at;
            at += b - a;
            let marks: &[(u32, u64)] = readers.get(r).map_or(w.consumers, |v| v.as_slice());
            if marks.is_empty() {
                continue;
            }
            let pieces: Vec<(i32, Type, Value, Value)> = load_pieces(a, b)
                .into_iter()
                .map(|(o, ty)| {
                    let s = (sh + o - a) as i32;
                    let new = load_word(&mut builder, ty, comb_values, o as i32);
                    let old = load_word(&mut builder, ty, dirty, s);
                    (s, ty, new, old)
                })
                .collect();
            let words: Vec<(Value, Value, u64)> = pieces
                .iter()
                .map(|&(_, _, new, old)| (new, old, u64::MAX))
                .collect();
            let acc = words_differ(&mut builder, &words);
            let mark = builder.create_block();
            let next = builder.create_block();
            let after = builder.append_block_param(next, I64);
            builder
                .ins()
                .brif(acc, mark, &[], next, &[own_marks.into()]);
            builder.switch_to_block(mark);
            for &(s, ty, new, _) in &pieces {
                match ty {
                    types::I8 => builder.ins().istore8(wflags, new, dirty, s),
                    types::I16 => builder.ins().istore16(wflags, new, dirty, s),
                    types::I32 => builder.ins().istore32(wflags, new, dirty, s),
                    _ => builder.ins().store(wflags, new, dirty, s),
                };
            }
            for &(word, m) in marks {
                if own == Some(word) {
                    own_marks = builder.ins().bor_imm_u(own_marks, m as i64);
                    continue;
                }
                let off = (word * 8) as i32;
                let v = builder.ins().load(I64, wflags, dirty, off);
                let v = builder.ins().bor_imm_u(v, m as i64);
                builder.ins().store(wflags, v, dirty, off);
            }
            builder.ins().jump(next, &[own_marks.into()]);
            builder.switch_to_block(next);
            own_marks = after;
        }
    } else if let Some(w) = watch
        && !w.consumers.is_empty()
    {
        let dirty = ff_delta_raw;
        let mark = builder.create_block();
        let done = builder.create_block();
        let after = builder.append_block_param(done, I64);
        if compare {
            let words: Vec<(Value, Value, u64)> = before
                .iter()
                .map(|&(o, ty, old, m)| {
                    (old, load_word(&mut builder, ty, comb_values, o as i32), m)
                })
                .collect();
            let acc = words_differ(&mut builder, &words);
            builder
                .ins()
                .brif(acc, mark, &[], done, &[own_marks.into()]);
        } else {
            builder.ins().jump(mark, &[]);
        }
        builder.switch_to_block(mark);
        for &(word, m) in w.consumers {
            if own == Some(word) {
                own_marks = builder.ins().bor_imm_u(own_marks, m as i64);
                continue;
            }
            let off = (word * 8) as i32;
            let v = builder.ins().load(I64, wflags, dirty, off);
            let v = builder.ins().bor_imm_u(v, m as i64);
            builder.ins().store(wflags, v, dirty, off);
        }
        builder.ins().jump(done, &[own_marks.into()]);
        builder.switch_to_block(done);
        own_marks = after;
    }
    if own.is_some() {
        builder.ins().return_(&[own_marks]);
    } else if !report {
        super::statement::emit_return(&mut cranelift_context, &mut builder);
    }
    builder.seal_all_blocks();
    builder.finalize(isa.frontend_config());
    if let Some(r) = cranelift_context.log_reserve.take() {
        finish_log_reserve(&mut func, r);
    }
    if !cranelift_context.locals.is_empty() {
        let clash = local_clashes(&func, comb_values, &local_ranges);
        if !clash.is_empty() {
            CELL_LOCAL_CLASH.with(|c| *c.borrow_mut() = clash);
            return None;
        }
    }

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

    if crate::backend::native::enabled() {
        let bytes = if own.is_some() {
            crate::backend::native::compile_cell(&func)
        } else {
            crate::backend::native::compile(&func)
        };
        if let Some(bytes) = bytes {
            let bytes = bytes.bytes;
            let (code_ptr, keepalive) = publish(&bytes)?;
            emit_jit_perfmap(code_ptr, bytes.len(), &proto);
            if let Ok(dir) = std::env::var("VERYL_DIAG_CODE_DIR") {
                let _ = std::fs::write(format!("{dir}/{:x}.bin", code_ptr as usize), &bytes);
                let _ = std::fs::write(
                    format!("{dir}/{:x}.clif", code_ptr as usize),
                    func.display().to_string(),
                );
            }
            let func_ptr: FuncPtr = unsafe { std::mem::transmute(code_ptr) };
            return Some((func_ptr, keepalive));
        }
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

    let (code_ptr, keepalive) = publish(code.code_buffer())?;
    let func_ptr: FuncPtr = unsafe { std::mem::transmute(code_ptr) };

    emit_jit_perfmap(code_ptr, code.code_buffer().len(), &proto);
    // Local diagnostic: keep each chunk's machine code, named by its load
    // address, so sampled IPs can be disassembled after the run.
    if let Ok(dir) = std::env::var("VERYL_DIAG_CODE_DIR") {
        let _ = std::fs::write(
            format!("{dir}/{:x}.bin", code_ptr as usize),
            code.code_buffer(),
        );
        if crate::backend::native::enabled() {
            let _ = std::fs::write(
                format!("{dir}/{:x}.refused.clif", code_ptr as usize),
                ctx.func.display().to_string(),
            );
        }
    }

    if own.is_some() && cells_return_marks() {
        // The settle loop calls every cell its own way.
        let (cell, more) = publish(&crate::backend::native::cell::adapter(
            code_ptr,
            crate::backend::native::host(),
        ))?;
        // The arena is never unmapped; without it neither mapping can be
        // dropped, and one keepalive is all the caller takes.
        std::mem::forget(keepalive);
        return Some((
            unsafe { std::mem::transmute::<*const u8, FuncPtr>(cell) },
            more,
        ));
    }

    Some((func_ptr, keepalive))
}

/// Runs one compiled cell, returning the marks of its own dirty word when
/// `cells_return_marks`.
///
/// # Safety
/// `f` is a cell from `build_cell_binary`, the others its arguments.
// On its own it would save every register around each call.
#[inline(always)]
pub unsafe fn call_cell(
    f: FuncPtr,
    ff: *const u8,
    comb: *const u8,
    log: *mut u8,
    dirty: isize,
) -> u64 {
    type Caller = unsafe extern "system" fn(*const u8, *const u8, *mut u8, isize, FuncPtr) -> u64;
    static CALLER: std::sync::OnceLock<(Caller, Option<memmap2::Mmap>)> =
        std::sync::OnceLock::new();
    if !cells_return_marks() {
        // SAFETY: an ordinary function without the native backend.
        unsafe { f(ff, comb, log, dirty) };
        return 0;
    }
    let (call, _) = CALLER.get_or_init(|| {
        let (p, keep) = publish(&crate::backend::native::cell::caller(
            crate::backend::native::host(),
        ))
        .expect("no executable memory");
        // SAFETY: generated for this signature.
        (unsafe { std::mem::transmute::<*const u8, Caller>(p) }, keep)
    });
    // SAFETY: the caller's contract.
    unsafe { call(ff, comb, log, dirty, f) }
}

/// The settle loop over compiled cells: each dirty word is drained lowest
/// bit first, clearing the bit before the cell runs, and reread after each
/// call because a cell marks only later cells, possibly in the same word.
/// `table` holds one entry per cell and must outlive the returned code.
pub fn build_cell_dispatcher(table: &[FuncPtr]) -> Option<(FuncPtr, Option<memmap2::Mmap>)> {
    let bytes = if cells_return_marks() {
        crate::backend::native::cell::dispatcher(table, crate::backend::native::host())?
    } else {
        outer_dispatcher(table)?
    };
    let (code, keepalive) = publish(&bytes)?;
    emit_perfmap_named(code, bytes.len(), "veryl_jit_dispatcher");
    Some((
        unsafe { std::mem::transmute::<*const u8, FuncPtr>(code) },
        keepalive,
    ))
}

/// The settle loop over cells following the platform's ABI.
fn outer_dispatcher(table: &[FuncPtr]) -> Option<Vec<u8>> {
    let mut settings_builder = settings::builder();
    settings_builder.set("opt_level", "speed").unwrap();
    settings_builder.set("enable_verifier", "false").unwrap();
    let flags = settings::Flags::new(settings_builder);
    let isa = cranelift_native::builder().ok()?.finish(flags).ok()?;
    let ptr = isa.pointer_type();
    let mut sig = Signature::new(CallConv::triple_default(&Triple::host()));
    for _ in 0..4 {
        sig.params.push(AbiParam::new(ptr));
    }
    let mut func = Function::with_name_signature(UserFuncName::default(), sig.clone());
    let mut fctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut func, &mut fctx);
    let callee = b.import_signature(sig);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    let args: Vec<Value> = b.block_params(entry).to_vec();
    let dirty = args[3];
    let base = b.ins().iconst(ptr, table.as_ptr() as i64);
    let flags = MemFlagsData::trusted();
    let mut head = b.create_block();
    b.ins().jump(head, &[]);
    for w in 0..table.len().div_ceil(64) {
        let body = b.create_block();
        let next = b.create_block();
        b.switch_to_block(head);
        let off = (w * 8) as i32;
        let bits = b.ins().load(I64, flags, dirty, off);
        b.ins().brif(bits, body, &[], next, &[]);
        b.switch_to_block(body);
        let low = b.ins().iadd_imm_s(bits, -1);
        let rest = b.ins().band(bits, low);
        b.ins().store(flags, rest, dirty, off);
        let k = b.ins().ctz(bits);
        let at = b.ins().ishl_imm_u(k, 3);
        let at = b.ins().iadd(base, at);
        let f = b.ins().load(ptr, flags, at, (w * 64 * 8) as i32);
        b.ins().call_indirect(callee, f, &args);
        b.ins().jump(head, &[]);
        head = next;
    }
    b.switch_to_block(head);
    b.ins().return_(&[]);
    b.seal_all_blocks();
    b.finalize(isa.frontend_config());
    let mut ctx = codegen::Context::for_function(func);
    let code = ctx.compile(&*isa, &mut ControlPlane::default()).ok()?;
    Some(code.code_buffer().to_vec())
}
