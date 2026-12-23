//! Cranelift codegen impl blocks for `ProtoStatement` and friends,
//! sibling to the IR-side impls in `crate::ir::statement`.

use super::helpers::*;
use super::runtime::{
    Context as CraneliftContext, MARK_COMPARE_MAX_BYTES, emit_inline_write_log_push,
    emit_inline_write_log_push_wide, load_pieces, load_word, scratch_mark, scratch_release,
    words_differ,
};
use crate::backend::eq_chain::{EqChain, case_as_eq_chain, collect_eq_chain};
use crate::ir::variable::native_bytes as calc_native_bytes;
use crate::ir::write_log::log_window_for_span;
use crate::ir::{
    ProtoAssignDynamicStatement, ProtoAssignStatement, ProtoCaseStatement, ProtoDynamicBitSelect,
    ProtoForBound, ProtoForRange, ProtoForStatement, ProtoIfStatement, ProtoStatement,
    index_may_exceed,
};
use cranelift::codegen::ir::{Block, BlockArg};
use cranelift::prelude::Value as CraneliftValue;
use cranelift::prelude::types::{I8, I16, I32, I64, I128};
use cranelift::prelude::{FunctionBuilder, InstBuilder, IntCC, MemFlagsData};
use veryl_analyzer::ir as air;
use veryl_analyzer::value::ValueU64;

/// Push an FF write-log entry for a post-RMW `payload` (+ optional 4-state
/// `mask_xz`). Narrow FFs (`nb <= 8`) push one I64 entry; wide FFs (`nb > 8`,
/// I128 payload) split into per-8-byte words — `emit_inline_write_log_push`
/// takes an I64, so passing a wide value directly panics cranelift.
///
/// `span` is the field's `(high, low)` BIT range when the destination is a
/// statically bounded slice of a wide FF.  A slice write only changes the
/// bytes it covers, so logging the whole element there costs `nb/8` entries
/// and `nb` bytes of traffic to deposit a couple of bits.  With a span the
/// wide path emits one entry over the field's aligned window instead; without
/// one (runtime index, or a genuine whole-element store) it keeps the split.
fn emit_ff_log_push(
    context: &mut CraneliftContext,
    builder: &mut FunctionBuilder,
    log_current_offset: i32,
    nb: usize,
    payload: CraneliftValue,
    mask_xz: Option<CraneliftValue>,
    span: Option<(usize, usize)>,
) {
    let nb_i32 = nb as i32;
    let off = builder.ins().iconst(I32, log_current_offset as i64);
    let elem = ff_static_span(log_current_offset, nb);
    emit_ff_push_mark(context, builder, off, nb, PushedBytes::Value(payload), elem);
    if nb > 8
        && let Some((start, w)) = span.and_then(|(hi, lo)| log_window_for_span(lo / 8, hi / 8, nb))
        && w < nb
    {
        let width_class_val = builder.ins().iconst(I32, w as i64);
        let shift = (start * 8) as i64;
        let shifted = if start == 0 {
            payload
        } else {
            builder.ins().ushr_imm_u(payload, shift)
        };
        let word = builder.ins().ireduce(I64, shifted);
        let entry_offset_val = builder
            .ins()
            .iconst(I32, (log_current_offset + start as i32) as i64);
        emit_inline_write_log_push(context, builder, entry_offset_val, word, width_class_val);
        if context.use_4state
            && let Some(m) = mask_xz
        {
            let m_shifted = if start == 0 {
                m
            } else {
                builder.ins().ushr_imm_u(m, shift)
            };
            let m_word = builder.ins().ireduce(I64, m_shifted);
            let mask_offset_val = builder
                .ins()
                .iconst(I32, (log_current_offset + nb_i32 + start as i32) as i64);
            emit_inline_write_log_push(context, builder, mask_offset_val, m_word, width_class_val);
        }
        return;
    }
    if nb <= 8 {
        let offset_val = builder.ins().iconst(I32, log_current_offset as i64);
        let width_class_val = builder.ins().iconst(I32, nb as i64);
        emit_inline_write_log_push(context, builder, offset_val, payload, width_class_val);
        if context.use_4state
            && let Some(m) = mask_xz
        {
            let mask_offset_val = builder
                .ins()
                .iconst(I32, (log_current_offset + nb_i32) as i64);
            emit_inline_write_log_push(context, builder, mask_offset_val, m, width_class_val);
        }
    } else {
        // Wide FF: split the I128 payload into per-8-byte words, one narrow
        // entry each (commit-side `ff_commit_from_log` writes 8 bytes per
        // width_class=8 entry).
        let n_words = nb / 8;
        let width_class_val = builder.ins().iconst(I32, 8);
        for i in 0..n_words {
            let shifted = if i == 0 {
                payload
            } else {
                builder.ins().ushr_imm_u(payload, (i * 64) as i64)
            };
            let word = builder.ins().ireduce(I64, shifted);
            let off = log_current_offset + (i * 8) as i32;
            let entry_offset_val = builder.ins().iconst(I32, off as i64);
            emit_inline_write_log_push(context, builder, entry_offset_val, word, width_class_val);
        }
        if context.use_4state
            && let Some(m) = mask_xz
        {
            for i in 0..n_words {
                let shifted = if i == 0 {
                    m
                } else {
                    builder.ins().ushr_imm_u(m, (i * 64) as i64)
                };
                let word = builder.ins().ireduce(I64, shifted);
                let off = log_current_offset + nb_i32 + (i * 8) as i32;
                let entry_offset_val = builder.ins().iconst(I32, off as i64);
                emit_inline_write_log_push(
                    context,
                    builder,
                    entry_offset_val,
                    word,
                    width_class_val,
                );
            }
        }
    }
}

/// Open the region a dynamic store runs only when its runtime index is in
/// range.  IEEE 1800-2023 11.5.1 gives an out-of-range write no effect,
/// where clamping the index overwrites the last element instead.  `None`
/// means the index cannot leave the array and no branch was emitted.
fn begin_oob_guard(
    builder: &mut FunctionBuilder,
    in_range: Option<CraneliftValue>,
) -> Option<Block> {
    let cond = in_range?;
    let body = builder.create_block();
    let merge = builder.create_block();
    builder.ins().brif(cond, body, &[], merge, &[]);
    builder.switch_to_block(body);
    Some(merge)
}

/// Close a [`begin_oob_guard`] region.  Safe to call after the body has
/// bailed: the half-built function is discarded by the caller.
fn end_oob_guard(builder: &mut FunctionBuilder, merge: Option<Block>) {
    if let Some(merge) = merge {
        builder.ins().jump(merge, &[]);
        builder.switch_to_block(merge);
    }
}

/// Combine an element index's range test with a bit-select's: either one
/// leaving its range puts the statement out of range.
fn and_in_range(
    builder: &mut FunctionBuilder,
    a: Option<CraneliftValue>,
    b: Option<CraneliftValue>,
) -> Option<CraneliftValue> {
    match (a, b) {
        (Some(x), Some(y)) => Some(builder.ins().band(x, y)),
        (x, y) => x.or(y),
    }
}

/// Zero a bit-select's field mask when the runtime index left the array.
///
/// The read-modify-write then puts the original value back and its log
/// entry repeats it, which is the no-effect IEEE 1800-2023 11.5.1 asks
/// for, without splitting the statement's load-cache forwarding across a
/// branch.  The destination byte offset is static here, so unlike a
/// dynamic ELEMENT index there is no wrong address to avoid.
fn mask_out_of_range(
    context: &CraneliftContext,
    builder: &mut FunctionBuilder,
    in_range: Option<CraneliftValue>,
    dyn_mask: CraneliftValue,
    wide: bool,
) -> CraneliftValue {
    match in_range {
        Some(c) => {
            let z = if wide { context.zero_128 } else { context.zero };
            builder.ins().select(c, dyn_mask, z)
        }
        None => dyn_mask,
    }
}

impl ProtoAssignDynamicStatement {
    /// `Some(cond)` when the element index may be unknown or outside the array.
    fn dst_in_range(
        &self,
        idx_payload: CraneliftValue,
        idx_mask_xz: Option<CraneliftValue>,
        context: &mut CraneliftContext,
        builder: &mut FunctionBuilder,
    ) -> Option<CraneliftValue> {
        let bounds =
            index_may_exceed(self.dst_index_expr.width(), self.dst_num_elements).then(|| {
                let n = builder.ins().iconst(I64, self.dst_num_elements as i64);
                builder.ins().icmp(IntCC::UnsignedLessThan, idx_payload, n)
            });
        let known = wide_any_xz(
            context,
            builder,
            idx_mask_xz,
            None,
            returns_wide_pointer(&self.dst_index_expr),
            false,
            self.dst_index_expr.width(),
            0,
        )
        .map(|unknown| builder.ins().icmp_imm_s(IntCC::Equal, unknown, 0));
        and_in_range(builder, bounds, known)
    }

    pub fn can_build_binary(&self) -> bool {
        if let Some(ds) = self
            .dynamic_select
            .as_ref()
            .filter(|d| d.row_elements.is_some() || (d.low_adjust != 0 && self.dst_width > 64))
        {
            return ds.index_expr.width() <= 64
                && ds.index_expr.can_build_binary()
                && self.dst_index_expr.width() <= 64
                && self.dst_index_expr.can_build_binary()
                && self.expr.can_build_binary();
        }
        if !self.expr.can_build_binary() || !self.dst_index_expr.can_build_binary() {
            return false;
        }
        // See the same gate on `ProtoAssignStatement`: only the narrow path
        // below honours `comb_direct`.
        if self.comb_direct && self.dst_width > 64 {
            return false;
        }
        // Sign-extension of a bare narrow signed RHS at the store is
        // handled only by the interpreter for dynamic-index destinations.
        if self.rhs_select.is_none() && self.expr.store_sign_extend_from(self.dst_width).is_some() {
            return false;
        }
        if let Some(dyn_sel) = &self.dynamic_select {
            if !dyn_sel.index_expr.can_build_binary() {
                return false;
            }
            // A wide element is the RMW in `build_binary_dynamic_wide_ff`;
            // `build_binary_dynamic_wide` (comb base) declines a dynamic bit
            // select, and the narrow path below needs the whole span in a
            // register.
            if self.dst_width > 64 {
                return self.dst_base.is_ff() && self.rhs_select.is_none();
            }
            return dyn_sel.storage_width() <= 64;
        }
        // build_binary's rhs_select slicing assumes a ≤64-bit scalar
        // payload; wider sources stay on the interpreter (rare).
        if self.rhs_select.is_some() && self.expr.width() > 64 {
            return false;
        }
        // Wide (>64-bit) comb-base dynamic-indexed store: a 65..128-bit
        // element is 16-byte storage the narrow path below cannot address,
        // and `build_binary_dynamic_wide` is width-generic.
        if self.dst_width > 64 && !self.dst_base.is_ff() && self.rhs_select.is_none() {
            return true;
        }
        // Wide (>64-bit) FF-base element store, whole or bit-selected:
        // `build_binary_dynamic_wide_ff`.  A 4-state dst bails there (→ module
        // falls back), so the gate here is optimistic.
        if self.dst_width > 64 && self.dst_base.is_ff() && self.rhs_select.is_none() {
            return true;
        }
        self.dst_width <= 64
    }

    pub fn build_binary(
        &self,
        context: &mut CraneliftContext,
        builder: &mut FunctionBuilder,
    ) -> Option<()> {
        if self
            .dynamic_select
            .as_ref()
            .is_some_and(|d| d.row_elements.is_some() || (d.low_adjust != 0 && self.dst_width > 64))
        {
            return super::selection::assign_dynamic(self, context, builder);
        }
        // The narrow path below assumes a native (≤8-byte) dst; route the
        // wide comb-base cases to their own emitter.  The 65..128-bit band
        // joins it only without `dynamic_select`, which that emitter declines.
        if !self.dst_base.is_ff()
            && (self.dst_width > 128 || (self.dst_width > 64 && self.dynamic_select.is_none()))
        {
            return self.build_binary_dynamic_wide(context, builder);
        }
        // Wide (>64-bit) FF-base element write, whole or bit-selected: see
        // `build_binary_dynamic_wide_ff`.
        if self.dst_width > 64 && self.dst_base.is_ff() && self.rhs_select.is_none() {
            return self.build_binary_dynamic_wide_ff(context, builder);
        }
        // The body can bail from inside the out-of-range guard, so the merge
        // block is closed here rather than on its way out.
        let mut guard = None;
        let result = self.build_binary_narrow(context, builder, &mut guard);
        end_oob_guard(builder, guard);
        result
    }

    fn build_binary_narrow(
        &self,
        context: &mut CraneliftContext,
        builder: &mut FunctionBuilder,
        guard: &mut Option<Block>,
    ) -> Option<()> {
        // Plain store re-masks the payload to dst_width (istoreN truncation
        // or the non-native band below), so the producer-side root mask is
        // redundant; select/dynamic_select shift the payload and need it.
        // Unlike the static `ProtoAssignStatement` path, no `dst_width <= 64`
        // guard is needed: a wide non-native dst bails (`return None`) below
        // and this dynamic path has no load-cache forwarding that could
        // observe an unmasked payload.
        let (mut payload, mut mask_xz) = if self.select.is_none() && self.dynamic_select.is_none() {
            self.expr.build_binary_root(context, builder)?
        } else {
            self.expr.build_binary(context, builder)?
        };
        let nb = calc_native_bytes(self.dst_width);
        let nb_i32 = nb as i32;

        if let Some((beg, end)) = self.rhs_select {
            let mask = ValueU64::gen_mask(beg - end + 1);

            payload = builder.ins().ushr_imm_u(payload, end as i64);
            payload = builder.ins().band_imm_u(payload, mask as i64);

            if let Some(mxz) = mask_xz {
                let mxz = builder.ins().ushr_imm_u(mxz, end as i64);
                let mxz = builder.ins().band_imm_u(mxz, mask as i64);
                mask_xz = Some(mxz);
            }
        }

        // Compute dynamic address
        let (idx_payload, idx_mask_xz) = self.dst_index_expr.build_binary(context, builder)?;
        let mut in_range = self.dst_in_range(idx_payload, idx_mask_xz, context, builder);

        let max_idx = builder
            .ins()
            .iconst(I64, (self.dst_num_elements as i64).saturating_sub(1));
        let in_bounds = builder
            .ins()
            .icmp(IntCC::UnsignedLessThan, idx_payload, max_idx);
        let clamped = builder.ins().select(in_bounds, idx_payload, max_idx);

        let stride_val = builder.ins().iconst(I64, self.dst_stride as i64);
        let byte_offset = builder.ins().imul(clamped, stride_val);

        let base_addr = if self.dst_base.is_ff() {
            context.ff_values
        } else {
            context.comb_values
        };
        let static_offset = builder.ins().iconst(I64, self.dst_base.raw() as i64);
        let addr = builder.ins().iadd(base_addr, static_offset);
        let addr = builder.ins().iadd(addr, byte_offset);

        // FF write log push: log offset = (canonical current base) +
        // runtime byte_offset, regardless of whether dst_base points to
        // the current slot (packed layout) or the next slot (dual-slot
        // multi-RMW).  The canonical `dst_ff_current_base_offset` always
        // reflects the current slot origin.
        // `comb_direct` lands in ff_values without being a flop write, so it
        // stores directly and logs nothing (see the IR-side field).
        let emit_log = self.dst_base.is_ff() && !self.comb_direct && self.dst_width <= 64;
        let is_packed_ff_dyn = emit_log && (self.dst_base.raw() == self.dst_ff_current_base_offset);
        let log_offset_i32 = if emit_log {
            let log_base = builder
                .ins()
                .iconst(I64, self.dst_ff_current_base_offset as i64);
            let log_offset_64 = builder.ins().iadd(log_base, byte_offset);
            Some(builder.ins().ireduce(I32, log_offset_64))
        } else {
            None
        };

        let load_mem_flag = MemFlagsData::trusted();
        let store_mem_flag = MemFlagsData::trusted();

        // Helpers covering the nb ∈ {1, 2, 4, 8} storage widths.
        // Use uload8/uload16/uload32 (fused load-and-zero-extend) for narrow
        // widths so each load lowers to one x86 movzbq instead of two.
        let load_native_to_i64 =
            |builder: &mut FunctionBuilder, addr: cranelift::prelude::Value, off: i32| match nb {
                1 => builder.ins().uload8(I64, load_mem_flag, addr, off),
                2 => builder.ins().uload16(I64, load_mem_flag, addr, off),
                4 => builder.ins().uload32(load_mem_flag, addr, off),
                _ => builder.ins().load(I64, load_mem_flag, addr, off),
            };
        let store_i64_to_native = |builder: &mut FunctionBuilder,
                                   v: cranelift::prelude::Value,
                                   addr: cranelift::prelude::Value,
                                   off: i32| match nb {
            1 => {
                builder.ins().istore8(store_mem_flag, v, addr, off);
            }
            2 => {
                builder.ins().istore16(store_mem_flag, v, addr, off);
            }
            4 => {
                builder.ins().istore32(store_mem_flag, v, addr, off);
            }
            _ => {
                builder.ins().store(store_mem_flag, v, addr, off);
            }
        };

        let array_span = dyn_ff_span(
            self.dst_ff_current_base_offset,
            self.dst_stride,
            self.dst_num_elements,
            nb,
        );
        let emit_log_push = |context: &mut CraneliftContext,
                             builder: &mut FunctionBuilder,
                             payload: cranelift::prelude::Value,
                             mask: Option<cranelift::prelude::Value>| {
            if let Some(offset_val) = log_offset_i32 {
                emit_ff_push_mark(
                    context,
                    builder,
                    offset_val,
                    nb,
                    PushedBytes::Value(payload),
                    array_span,
                );
                let width_class_val = builder.ins().iconst(I32, nb as i64);
                emit_inline_write_log_push(context, builder, offset_val, payload, width_class_val);
                if context.use_4state
                    && let Some(mask_v) = mask
                {
                    let mask_offset_val = builder.ins().iadd_imm_s(offset_val, nb as i64);
                    emit_inline_write_log_push(
                        context,
                        builder,
                        mask_offset_val,
                        mask_v,
                        width_class_val,
                    );
                }
            }
        };
        // The bit-select index is built before the guard so its own range
        // test can join the element one; both must hold for the store.
        let dyn_shift = match &self.dynamic_select {
            Some(dyn_sel) => {
                let (shift, sel_in_range, rhs_shift) =
                    build_dynamic_select_shift_checked(dyn_sel, context, builder)?;
                in_range = and_in_range(builder, in_range, sel_in_range);
                Some((shift, rhs_shift))
            }
            None => None,
        };
        *guard = begin_oob_guard(builder, in_range);

        if let Some(dyn_sel) = &self.dynamic_select {
            let (shift, rhs_shift) = dyn_shift?;

            // Clip mask and payload to the element width: a last-element
            // window can overhang, and RHS bits above the window must not
            // leak into neighbouring bits the interpreter leaves alone.
            let elem_mask = gen_mask_for_width(dyn_sel.window);
            let mask_val = builder.ins().iconst(I64, elem_mask as i64);
            let mask_val = builder.ins().ushr(mask_val, rhs_shift);
            let dyn_mask = builder.ins().ishl(mask_val, shift);
            let dyn_mask = band_const(builder, dyn_mask, gen_mask_for_width(self.dst_width), false);
            let not_mask = builder.ins().bnot(dyn_mask);

            let payload = builder.ins().ushr(payload, rhs_shift);
            let payload = builder.ins().ishl(payload, shift);
            let payload = builder.ins().band(payload, dyn_mask);

            let org = load_native_to_i64(builder, addr, 0);
            let org = builder.ins().band(org, not_mask);
            let result = builder.ins().bor(payload, org);
            if !is_packed_ff_dyn {
                store_i64_to_native(builder, result, addr, 0);
            }
            let mask_result = if let Some(mask_xz) = mask_xz {
                let mask_xz = builder.ins().ushr(mask_xz, rhs_shift);
                let mask_xz = builder.ins().ishl(mask_xz, shift);
                let mask_xz = builder.ins().band(mask_xz, dyn_mask);
                let org = load_native_to_i64(builder, addr, nb_i32);
                let org = builder.ins().band(org, not_mask);
                let result_m = builder.ins().bor(mask_xz, org);
                if !is_packed_ff_dyn {
                    store_i64_to_native(builder, result_m, addr, nb_i32);
                }
                Some(result_m)
            } else {
                None
            };
            emit_log_push(context, builder, result, mask_result);
        } else if let Some((beg, end)) = self.select {
            let mask = ValueU64::gen_mask_range(beg, end);

            // Clip the shifted payload to the [beg:end] window: the RHS is
            // evaluated at the assignment width (`s.f = ~x`), so bits above
            // `beg` would else leak into adjacent fields / the storage padding.
            let payload = builder.ins().ishl_imm_u(payload, end as i64);
            let payload = builder.ins().band_imm_u(payload, mask as i64);
            let org = load_native_to_i64(builder, addr, 0);
            let org = builder.ins().band_imm_u(org, !mask as i64);
            let result = builder.ins().bor(payload, org);
            if !is_packed_ff_dyn {
                store_i64_to_native(builder, result, addr, 0);
            }
            let mask_result = if let Some(mask_xz) = mask_xz {
                let mask_xz = builder.ins().ishl_imm_u(mask_xz, end as i64);
                let mask_xz = builder.ins().band_imm_u(mask_xz, mask as i64);
                let org = load_native_to_i64(builder, addr, nb_i32);
                let org = builder.ins().band_imm_u(org, !mask as i64);
                let result_m = builder.ins().bor(mask_xz, org);
                if !is_packed_ff_dyn {
                    store_i64_to_native(builder, result_m, addr, nb_i32);
                }
                Some(result_m)
            } else {
                None
            };
            emit_log_push(context, builder, result, mask_result);
        } else {
            // A 12-bit element has 2-byte storage, and its readers load all
            // of it trusting the bits above the width to be zero.
            let fills_storage = self.dst_width == nb * 8;
            let (payload_to_store, payload_for_log) = if fills_storage {
                (payload, payload)
            } else {
                if self.dst_width >= 64 {
                    return None;
                }
                let mask = (1u64 << self.dst_width) - 1;
                let masked = builder.ins().band_imm_u(payload, mask as i64);
                (masked, masked)
            };
            let mask_xz_for_log = if let Some(mask_xz_v) = mask_xz {
                let m = if !fills_storage {
                    let mask = (1u64 << self.dst_width) - 1;
                    builder.ins().band_imm_u(mask_xz_v, mask as i64)
                } else {
                    mask_xz_v
                };
                Some(m)
            } else {
                None
            };
            if !is_packed_ff_dyn {
                match nb {
                    1 => {
                        builder
                            .ins()
                            .istore8(store_mem_flag, payload_to_store, addr, 0);
                    }
                    2 => {
                        builder
                            .ins()
                            .istore16(store_mem_flag, payload_to_store, addr, 0);
                    }
                    4 => {
                        builder
                            .ins()
                            .istore32(store_mem_flag, payload_to_store, addr, 0);
                    }
                    _ => {
                        builder
                            .ins()
                            .store(store_mem_flag, payload_to_store, addr, 0);
                    }
                }
                if let Some(mask_v) = mask_xz_for_log {
                    match nb {
                        1 => {
                            builder.ins().istore8(store_mem_flag, mask_v, addr, nb_i32);
                        }
                        2 => {
                            builder.ins().istore16(store_mem_flag, mask_v, addr, nb_i32);
                        }
                        4 => {
                            builder.ins().istore32(store_mem_flag, mask_v, addr, nb_i32);
                        }
                        _ => {
                            builder.ins().store(store_mem_flag, mask_v, addr, nb_i32);
                        }
                    }
                }
            }
            // Simple-else log push: payload is the I64 value whose lower
            // `nb*8` bits match what istoreN deposited.  4-state appends
            // mask_xz at `offset + nb`.
            emit_log_push(context, builder, payload_for_log, mask_xz_for_log);
        }

        Some(())
    }

    /// Runtime byte-address of the dynamically-indexed element:
    /// `comb_values + dst_base + dst_stride * clamp(idx, num_elements-1)`.
    /// Opens the out-of-range guard, so everything the caller emits after
    /// this runs only for an index the array has an element for.
    fn dynamic_elem_addr(
        &self,
        context: &mut CraneliftContext,
        builder: &mut FunctionBuilder,
        guard: &mut Option<Block>,
    ) -> Option<cranelift::prelude::Value> {
        let (idx_payload, idx_mask_xz) = self.dst_index_expr.build_binary(context, builder)?;
        let in_range = self.dst_in_range(idx_payload, idx_mask_xz, context, builder);
        let max_idx = builder
            .ins()
            .iconst(I64, (self.dst_num_elements as i64).saturating_sub(1));
        let in_bounds = builder
            .ins()
            .icmp(IntCC::UnsignedLessThan, idx_payload, max_idx);
        let clamped = builder.ins().select(in_bounds, idx_payload, max_idx);
        let stride_val = builder.ins().iconst(I64, self.dst_stride as i64);
        let byte_offset = builder.ins().imul(clamped, stride_val);
        let static_offset = builder.ins().iconst(I64, self.dst_base.raw() as i64);
        let addr = builder.ins().iadd(context.comb_values, static_offset);
        let addr = builder.ins().iadd(addr, byte_offset);
        *guard = begin_oob_guard(builder, in_range);
        Some(addr)
    }

    /// Wide (>128-bit) comb-base dynamic-indexed store (`var arr[idx] <= wide`).
    /// Stores byte-for-byte to the comb buffer (no write-log) and masks to
    /// `dst_width`; a ≤64-bit `select` is a scalar field RMW. Mirrors the AOT-C
    /// wide AssignDynamic path. 4-state / `rhs_select` / `dynamic_select` bail.
    fn build_binary_dynamic_wide(
        &self,
        context: &mut CraneliftContext,
        builder: &mut FunctionBuilder,
    ) -> Option<()> {
        let mut guard = None;
        let result = self.build_binary_dynamic_wide_body(context, builder, &mut guard);
        end_oob_guard(builder, guard);
        result
    }

    fn build_binary_dynamic_wide_body(
        &self,
        context: &mut CraneliftContext,
        builder: &mut FunctionBuilder,
        guard: &mut Option<Block>,
    ) -> Option<()> {
        if context.use_4state || self.rhs_select.is_some() || self.dynamic_select.is_some() {
            return None;
        }
        if self.dst_base.is_ff() || self.dst_num_elements == 0 {
            return None;
        }
        let nb = calc_native_bytes(self.dst_width);
        let n_words = nb / 8;
        let flags = MemFlagsData::trusted();

        // Narrow-field (≤64-bit) bit-select: scalar 1-2 word RMW at the runtime
        // element address (the helper clamps the field to `dst_width`).
        if let Some((beg, end)) = self.select
            && (beg - end + 1) <= 64
        {
            let (raw, _mask_xz) = self.expr.build_binary(context, builder)?;
            // A `builds_wide_pointer` expr returns a pointer; the field is its
            // low word. A scalar IS that word. (cf. `wide_shift_amount`.)
            let sv = if returns_wide_pointer(&self.expr) {
                builder.ins().load(I64, MemFlagsData::trusted(), raw, 0)
            } else {
                raw
            };
            let addr = self.dynamic_elem_addr(context, builder, guard)?;
            emit_wide_narrow_field_store(builder, addr, 0, beg, end, self.dst_width, sv);
            return Some(());
        }

        // Build the wide RHS into a pointer (a register result is force-stored
        // into a fresh slot; `builds_wide_pointer()` is the gate, not `width`).
        let (payload, _mask_xz) = self.expr.build_binary(context, builder)?;
        let src_ptr = if returns_wide_pointer(&self.expr) {
            // The slot is sized to the expr's width, which may be NARROWER than
            // the dst element; the copy below reads `nb` (dst) bytes, so a
            // narrower source would read past it into uninitialised stack. When
            // sizes differ, marshal into a zeroed dst-sized slot copying only
            // min(src_nb, nb) bytes. Mirrors AOT-C's `emit_wide_operand`.
            let src_nb = calc_native_bytes(self.expr.width());
            if src_nb == nb {
                payload
            } else {
                let slot = alloc_wide_zero(builder, nb);
                let copy_words = src_nb.min(nb) / 8;
                for i in 0..copy_words {
                    let off = (i * 8) as i32;
                    let w = builder
                        .ins()
                        .load(I64, MemFlagsData::trusted(), payload, off);
                    builder.ins().store(MemFlagsData::trusted(), w, slot, off);
                }
                slot
            }
        } else {
            let slot = alloc_wide_zero(builder, nb);
            builder
                .ins()
                .store(MemFlagsData::trusted(), payload, slot, 0);
            slot
        };

        let addr = self.dynamic_elem_addr(context, builder, guard)?;

        // Wide (>64-bit) bit-select: merge the [end..=beg] range into the
        // element in place -- no whole-element temporary.
        if let Some((beg, end)) = self.select
            && wide_rmw_inplace_on()
        {
            // `rhs_select` bailed above, so the source window is the whole
            // value's low bits.
            let win = WideWindowStore {
                end,
                width: beg - end + 1,
                src_bit: 0,
                src_bits: beg - end + 1,
                nb,
                src_nb: nb,
                dst_width: self.dst_width,
                fused_rhs_select: false,
            };
            if win.fits_inline() {
                emit_wide_select_rmw_store(builder, addr, src_ptr, &win);
                return Some(());
            }
        }
        let store_ptr = if let Some((beg, end)) = self.select {
            emit_wide_select_rmw(context, builder, addr, src_ptr, end, beg - end + 1, nb)
        } else {
            src_ptr
        };

        // Word-copy into the element, then mask the DESTINATION (not the
        // source, which may alias a flat-buffer read) to dst_width.
        for i in 0..n_words {
            let off = (i * 8) as i32;
            let val = builder.ins().load(I64, flags, store_ptr, off);
            builder.ins().store(flags, val, addr, off);
        }
        emit_wide_apply_mask(context, builder, addr, nb, self.dst_width);

        Some(())
    }

    /// Wide (>64-bit) FF-base full-element dynamic-indexed write (dcache
    /// line-wide RAM RMW) — the FF analogue of `build_binary_dynamic_wide`.
    /// Pushes a wide write-log entry at the element's current slot to commit,
    /// and (matching the dynamic interpret path) also stores into `dst_base` so
    /// in-event readers forward.  Full-element 2-state only; select /
    /// dynamic_select / rhs_select / 4-state bail.
    fn build_binary_dynamic_wide_ff(
        &self,
        context: &mut CraneliftContext,
        builder: &mut FunctionBuilder,
    ) -> Option<()> {
        let mut guard = None;
        let result = self.build_binary_dynamic_wide_ff_body(context, builder, &mut guard);
        end_oob_guard(builder, guard);
        result
    }

    fn build_binary_dynamic_wide_ff_body(
        &self,
        context: &mut CraneliftContext,
        builder: &mut FunctionBuilder,
        guard: &mut Option<Block>,
    ) -> Option<()> {
        if context.use_4state || self.rhs_select.is_some() {
            return None;
        }
        if !self.dst_base.is_ff() || self.dst_num_elements == 0 {
            return None;
        }
        let nb = calc_native_bytes(self.dst_width);
        let n_words = nb / 8;
        let flags = MemFlagsData::trusted();

        let (payload, _mask_xz) = self.expr.build_binary(context, builder)?;

        let (idx_payload, idx_mask_xz) = self.dst_index_expr.build_binary(context, builder)?;
        let mut in_range = self.dst_in_range(idx_payload, idx_mask_xz, context, builder);
        let max_idx = builder
            .ins()
            .iconst(I64, (self.dst_num_elements as i64).saturating_sub(1));
        let in_bounds = builder
            .ins()
            .icmp(IntCC::UnsignedLessThan, idx_payload, max_idx);
        let clamped = builder.ins().select(in_bounds, idx_payload, max_idx);
        let stride_val = builder.ins().iconst(I64, self.dst_stride as i64);
        let byte_offset = builder.ins().imul(clamped, stride_val);

        // Packed: skip the in-place store; the wide log push below delivers it
        // read-OLD (NBA). Not "idempotent with the log" — it landed mid-event, so a
        // same-event reader saw read-NEW. Unpacked keeps it for multi-RMW forwarding.
        let ff_is_packed = self.dst_base.raw() == self.dst_ff_current_base_offset;

        // The window path below and the read-merge fallback share this, so it
        // is lowered once; a copy per path would leave the earlier one dead.
        // After the element index, so the two index expressions evaluate in
        // `AssignDynamicStatement::eval_step`'s order.
        let dyn_window = match self.dynamic_select.as_ref() {
            Some(dyn_sel) => {
                let (shift, sel_in_range, _) =
                    build_dynamic_select_shift_checked(dyn_sel, context, builder)?;
                in_range = and_in_range(builder, in_range, sel_in_range);
                Some((shift, dyn_sel.window))
            }
            None => None,
        };
        *guard = begin_oob_guard(builder, in_range);

        // A narrow source is held in a 16-byte slot rather than an
        // element-sized one (see the same case in `build_binary_wide`).
        if nb > WIDE_INLINE_NB
            && let Some((amount, width)) = dyn_window.or_else(|| {
                self.select
                    .map(|(beg, end)| (builder.ins().iconst(I64, end as i64), beg - end + 1))
            })
        {
            let need = width.div_ceil(64) * 8;
            let src = if returns_wide_pointer(&self.expr) {
                (calc_native_bytes(self.expr.width()) >= need).then_some(payload)
            } else if need <= 16 {
                let slot = alloc_wide_zero(builder, 16);
                builder.ins().store(flags, payload, slot, 0);
                Some(slot)
            } else {
                None
            };
            if let Some(src_ptr) = src {
                let base = builder.ins().iconst(I64, self.dst_base.raw() as i64);
                let old_ptr = builder.ins().iadd(context.ff_values, base);
                let old_ptr = builder.ins().iadd(old_ptr, byte_offset);
                let cur_base = builder
                    .ins()
                    .iconst(I64, self.dst_ff_current_base_offset as i64);
                let log_base = builder.ins().iadd(cur_base, byte_offset);
                let log_base = builder.ins().ireduce(I32, log_base);
                let log = builder.ins().iadd(log_base, context.ff_delta);
                let span = dyn_ff_span(
                    self.dst_ff_current_base_offset,
                    self.dst_stride,
                    self.dst_num_elements,
                    nb,
                );
                emit_ff_mark_readers(context, builder, span);
                emit_wide_window_store(
                    context,
                    builder,
                    old_ptr,
                    src_ptr,
                    amount,
                    width,
                    self.dst_width,
                    Some(log),
                    !ff_is_packed,
                );
                return Some(());
            }
        }

        // Materialize the RHS into an nb-sized slot, zero-extending a narrower
        // wide source.
        let src_ptr = if returns_wide_pointer(&self.expr) {
            let src_nb = calc_native_bytes(self.expr.width());
            if src_nb == nb {
                payload
            } else {
                let slot = alloc_wide_zero(builder, nb);
                let copy_words = src_nb.min(nb) / 8;
                for i in 0..copy_words {
                    let off = (i * 8) as i32;
                    let w = builder.ins().load(I64, flags, payload, off);
                    builder.ins().store(flags, w, slot, off);
                }
                slot
            }
        } else {
            let slot = alloc_wide_zero(builder, nb);
            builder.ins().store(flags, payload, slot, 0);
            slot
        };
        // Mask the source to dst_width (the source may alias a flat read).
        emit_wide_apply_mask(context, builder, src_ptr, nb, self.dst_width);

        // `arr[idx][hi:lo] <= v`: read the element back and merge the window
        // in, so the store/log below still deliver a whole element.  The read
        // source and the dynamic-over-static precedence follow
        // `AssignDynamicStatement::eval_step`.
        let src_ptr = if dyn_window.is_some() || self.select.is_some() {
            use super::helpers::{emit_wide_select_rmw, emit_wide_select_rmw_at};
            let base = builder.ins().iconst(I64, self.dst_base.raw() as i64);
            let old_ptr = builder.ins().iadd(context.ff_values, base);
            let old_ptr = builder.ins().iadd(old_ptr, byte_offset);
            let merged = match (dyn_window, self.select) {
                (Some((shift, window)), _) => {
                    emit_wide_select_rmw_at(context, builder, old_ptr, src_ptr, shift, window, nb)
                }
                (None, Some((beg, end))) => {
                    emit_wide_select_rmw(context, builder, old_ptr, src_ptr, end, beg - end + 1, nb)
                }
                (None, None) => src_ptr,
            };
            // `Value::assign` confines the result to the declared width: a
            // dynamic window on the last element can overhang, and the padding
            // above `dst_width` is cleared either way.
            emit_wide_apply_mask(context, builder, merged, nb, self.dst_width);
            merged
        } else {
            src_ptr
        };

        if !ff_is_packed {
            let base = builder.ins().iconst(I64, self.dst_base.raw() as i64);
            let addr = builder.ins().iadd(context.ff_values, base);
            let addr = builder.ins().iadd(addr, byte_offset);
            for i in 0..n_words {
                let off = (i * 8) as i32;
                let val = builder.ins().load(I64, flags, src_ptr, off);
                builder.ins().store(flags, val, addr, off);
            }
        }

        // Wide log push at the element's current slot.
        let cur_base = builder
            .ins()
            .iconst(I64, self.dst_ff_current_base_offset as i64);
        let log_base = builder.ins().iadd(cur_base, byte_offset);
        let log_base_i32 = builder.ins().ireduce(I32, log_base);
        let span = dyn_ff_span(
            self.dst_ff_current_base_offset,
            self.dst_stride,
            self.dst_num_elements,
            nb,
        );
        emit_ff_push_mark(
            context,
            builder,
            log_base_i32,
            nb,
            PushedBytes::Ptr(src_ptr),
            span,
        );
        emit_wide_log_chunks_dyn(context, builder, src_ptr, log_base_i32, nb);

        Some(())
    }
}
fn extend_i64(
    builder: &mut FunctionBuilder,
    v: CraneliftValue,
    width: usize,
    signed: bool,
) -> CraneliftValue {
    if width == 0 || width >= 64 {
        v
    } else if signed {
        let sh = (64 - width) as i64;
        let v = builder.ins().ishl_imm_u(v, sh);
        builder.ins().sshr_imm_u(v, sh)
    } else {
        band_const(builder, v, (1u128 << width) - 1, false)
    }
}

impl ProtoForStatement {
    pub fn can_build_binary(&self) -> bool {
        // A bound is JIT-able when it is a compile-time constant, or a runtime
        // expression that is itself JIT-able and fits an i64 counter (≤64 bits,
        // so its payload materialises as a scalar we can compare against).
        let bound_ok = |b: &ProtoForBound| match b {
            ProtoForBound::Const(..) => true,
            ProtoForBound::Dynamic(e) => e.can_build_binary() && e.width() <= 64,
        };
        let bounds_jittable = match &self.range {
            // Forward/Reverse advance by a fixed const step (≥1), so they always
            // make progress and terminate — safe with runtime bounds.
            ProtoForRange::Forward { start, end, .. }
            | ProtoForRange::Reverse { start, end, .. } => bound_ok(start) && bound_ok(end),
            // Stepped advances via an arbitrary op (e.g. `*= 2`), which can
            // stall (`0 * 2 == 0`) and spin forever.  The interpreter breaks on
            // a non-progressing step; const-bound stalls are rejected at
            // analysis, but runtime bounds have no such guard — so only JIT
            // const-bound Stepped loops (matching the pre-existing behaviour).
            ProtoForRange::Stepped { start, end, .. } => {
                matches!(start, ProtoForBound::Const(..)) && matches!(end, ProtoForBound::Const(..))
            }
        };
        bounds_jittable && self.body.iter().all(|s| s.can_build_binary())
    }

    pub fn build_binary(
        &self,
        context: &mut CraneliftContext,
        builder: &mut FunctionBuilder,
        _is_last: bool,
    ) -> Option<()> {
        let header_block = builder.create_block();
        let body_block = builder.create_block();
        let exit_block = builder.create_block();

        let base_addr = if self.var_offset.is_ff() {
            context.ff_values
        } else {
            context.comb_values
        };
        let var_mem_offset = self.var_offset.raw() as i32;
        let nb = self.var_native_bytes;

        let (start_bound, end_bound, inclusive, step_val, is_reverse) = match &self.range {
            ProtoForRange::Forward {
                start,
                end,
                inclusive,
                step,
            } => (start, end, *inclusive, *step, false),
            ProtoForRange::Reverse {
                start,
                end,
                inclusive,
                step,
            } => (start, end, *inclusive, *step, true),
            ProtoForRange::Stepped {
                start,
                end,
                inclusive,
                step,
                ..
            } => (start, end, *inclusive, *step, false),
        };

        // Evaluate the loop bounds once, here in the entry block, matching the
        // interpreter which reads `r.start`/`r.end` a single time before
        // looping (`Statement::For` in `ir::statement`), whose
        // `for_bound_reached` is the comparison this mirrors.
        let start_v = Self::bound_value(start_bound, context, builder)?;
        let end_v = Self::bound_value(end_bound, context, builder)?;

        // Reverse mirrors the emitted SV `for (int i = hi - 1; i >= lo;
        // i -= step)`, `hi` itself when inclusive.
        let init_i = if is_reverse && !inclusive {
            builder.ins().iadd_imm_s(end_v, -1)
        } else if is_reverse {
            end_v
        } else {
            start_v
        };
        let init_i = self.wrap_counter(builder, init_i);

        // The counter is stored straight into FF storage, with no log push to
        // mark at.
        if self.var_offset.is_ff() {
            let span = ff_static_span(var_mem_offset, nb);
            emit_ff_mark_readers(context, builder, span);
        }

        // Carry the counter in a block param (a register), mirroring the
        // interpreter's local `i`: `var_mem` is written only at the top of the
        // body. So after the loop `var_mem` holds the last body value (or its
        // prior value for a zero-iteration loop), matching the interpreter,
        // not the exit value the counter reaches when the guard fails.
        builder.append_block_param(header_block, I64);
        builder.append_block_param(body_block, I64);

        builder.ins().jump(header_block, &[BlockArg::Value(init_i)]);

        context.load_cache.clear();
        builder.switch_to_block(header_block);

        let i_val = builder.block_params(header_block)[0];

        let cond = if is_reverse {
            self.in_range(builder, i_val, start_v, start_bound, true, false)
        } else {
            self.in_range(builder, i_val, end_v, end_bound, false, inclusive)
        };
        builder
            .ins()
            .brif(cond, body_block, &[BlockArg::Value(i_val)], exit_block, &[]);

        context.load_cache.clear();
        let prev_store_elim = context.store_elim_enabled;
        context.store_elim_enabled = false;
        builder.switch_to_block(body_block);

        let i_cur = builder.block_params(body_block)[0];

        // Publish the counter to `var_mem` so the body reads the current `i`.
        Self::store_counter(context, builder, i_cur, base_addr, var_mem_offset, nb);
        context.load_cache.clear();

        if let Some(r) = &mut context.log_reserve {
            r.loop_depth += 1;
        }
        for s in &self.body {
            s.build_binary(context, builder, false)?;
        }
        if let Some(r) = &mut context.log_reserve {
            r.loop_depth -= 1;
        }

        let step_c = builder.ins().iconst(I64, step_val as i64);
        let new_i = if is_reverse {
            builder.ins().isub(i_cur, step_c)
        } else {
            match &self.range {
                ProtoForRange::Stepped { op, .. } => match op {
                    // Mirror `Op::eval` (op.rs): the counter is unsigned, so
                    // right shifts and div/rem are unsigned. Bail (None) for
                    // any unmodeled op instead of silently doing `i + step`.
                    air::Op::Add => builder.ins().iadd(i_cur, step_c),
                    air::Op::Sub => builder.ins().isub(i_cur, step_c),
                    air::Op::Mul => builder.ins().imul(i_cur, step_c),
                    air::Op::Div => builder.ins().udiv(i_cur, step_c),
                    air::Op::Rem => builder.ins().urem(i_cur, step_c),
                    air::Op::BitAnd => builder.ins().band(i_cur, step_c),
                    air::Op::BitOr => builder.ins().bor(i_cur, step_c),
                    air::Op::BitXor => builder.ins().bxor(i_cur, step_c),
                    air::Op::LogicShiftL | air::Op::ArithShiftL => {
                        builder.ins().ishl(i_cur, step_c)
                    }
                    air::Op::LogicShiftR | air::Op::ArithShiftR => {
                        builder.ins().ushr(i_cur, step_c)
                    }
                    _ => return None,
                },
                _ => builder.ins().iadd(i_cur, step_c),
            }
        };
        let new_i = self.wrap_counter(builder, new_i);

        builder.ins().jump(header_block, &[BlockArg::Value(new_i)]);

        context.load_cache.clear();
        context.store_elim_enabled = prev_store_elim;
        builder.switch_to_block(exit_block);

        Some(())
    }

    /// Callers gate on `can_build_binary`, so the payload is a scalar; the
    /// `None` arms are defensive (a type mismatch bails to the interpreter
    /// instead of panicking cranelift).
    fn bound_value(
        bound: &ProtoForBound,
        context: &mut CraneliftContext,
        builder: &mut FunctionBuilder,
    ) -> Option<CraneliftValue> {
        Some(match bound {
            ProtoForBound::Const(c, _) => builder.ins().iconst(I64, *c as i64),
            ProtoForBound::Dynamic(expr) => {
                let (payload, _mask) = expr.build_binary(context, builder)?;
                let ty = builder.func.dfg.value_type(payload);
                let raw = if ty == I64 {
                    payload
                } else if ty == I128 {
                    builder.ins().ireduce(I64, payload)
                } else if ty.is_int() && ty.bits() < 64 {
                    builder.ins().uextend(I64, payload)
                } else {
                    return None;
                };
                let (width, signed) = bound.shape();
                extend_i64(builder, raw, width, signed)
            }
        })
    }

    fn wrap_counter(&self, builder: &mut FunctionBuilder, v: CraneliftValue) -> CraneliftValue {
        extend_i64(builder, v, self.var_width, self.var_signed)
    }

    /// The loop's continue condition: the negation of `for_bound_reached`.
    fn in_range(
        &self,
        builder: &mut FunctionBuilder,
        i: CraneliftValue,
        bound: CraneliftValue,
        shape: &ProtoForBound,
        ge: bool,
        inclusive: bool,
    ) -> CraneliftValue {
        let (bound_width, bound_signed) = shape.shape();
        let (i, bound, cc) = if self.var_signed && bound_signed {
            let cc = match (ge, inclusive) {
                (true, _) => IntCC::SignedGreaterThanOrEqual,
                (false, true) => IntCC::SignedLessThanOrEqual,
                (false, false) => IntCC::SignedLessThan,
            };
            (i, bound, cc)
        } else {
            let i = extend_i64(builder, i, self.var_width, false);
            let bound = extend_i64(builder, bound, bound_width, false);
            let cc = match (ge, inclusive) {
                (true, _) => IntCC::UnsignedGreaterThanOrEqual,
                (false, true) => IntCC::UnsignedLessThanOrEqual,
                (false, false) => IntCC::UnsignedLessThan,
            };
            (i, bound, cc)
        };
        builder.ins().icmp(cc, i, bound)
    }

    fn store_counter(
        context: &CraneliftContext,
        builder: &mut FunctionBuilder,
        val_i64: cranelift::prelude::Value,
        base_addr: cranelift::prelude::Value,
        offset: i32,
        nb: usize,
    ) {
        if nb <= 4 {
            // A narrow slot's neighbour starts right after it.
            let ty = match nb {
                1 => I8,
                2 => I16,
                _ => I32,
            };
            let v = builder.ins().ireduce(ty, val_i64);
            builder
                .ins()
                .store(MemFlagsData::trusted(), v, base_addr, offset);
            if context.use_4state {
                let zero = builder.ins().iconst(ty, 0);
                builder
                    .ins()
                    .store(MemFlagsData::trusted(), zero, base_addr, offset + nb as i32);
            }
        } else if nb <= 8 {
            builder
                .ins()
                .store(MemFlagsData::trusted(), val_i64, base_addr, offset);
            if context.use_4state {
                let zero = builder.ins().iconst(I64, 0);
                builder
                    .ins()
                    .store(MemFlagsData::trusted(), zero, base_addr, offset + nb as i32);
            }
        } else {
            let v128 = builder.ins().uextend(I128, val_i64);
            builder
                .ins()
                .store(MemFlagsData::trusted(), v128, base_addr, offset);
            if context.use_4state {
                builder.ins().store(
                    MemFlagsData::trusted(),
                    context.zero_128,
                    base_addr,
                    offset + nb as i32,
                );
            }
        }
    }
}

impl ProtoStatement {
    pub fn can_build_binary(&self) -> bool {
        match self {
            ProtoStatement::Assign(x) => x.can_build_binary(),
            ProtoStatement::AssignDynamic(x) => x.can_build_binary(),
            ProtoStatement::If(x) => x.can_build_binary(),
            ProtoStatement::Case(x) => x.can_build_binary(),
            ProtoStatement::For(x) => x.can_build_binary(),
            ProtoStatement::SystemFunctionCall(_) => false,
            ProtoStatement::CompiledBlock(_) => false,
            ProtoStatement::SequentialBlock(body) => body.iter().all(|s| s.can_build_binary()),
            ProtoStatement::TbMethodCall { .. } => false,
            ProtoStatement::Break => false,
            &ProtoStatement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            &ProtoStatement::HierEvents(_) => {
                unreachable!("template events are expanded by expand_hier_events")
            }
        }
    }
    pub fn build_binary(
        &self,
        context: &mut CraneliftContext,
        builder: &mut FunctionBuilder,
        is_last: bool,
    ) -> Option<()> {
        // Retire this statement's wide scratch.  Compound statements release
        // only after their bodies, so an arm can never recycle its
        // condition's slots.
        let mark = scratch_mark();
        let result = match self.df_store_hits(context) {
            Some(hits) => self.build_binary_store_marked(context, builder, is_last, hits),
            None => self.build_binary_body(context, builder, is_last),
        };
        scratch_release(mark);
        result
    }

    /// The dataflow marks this comb store must set when it changes what
    /// readers see; `None` outside event code or when no reader is hit.
    fn df_store_hits(
        &self,
        context: &CraneliftContext,
    ) -> Option<crate::ir::opt::dataflow::MarkSpan> {
        let marks = context.df_marks.as_ref()?;
        let (lo, hi) = crate::ir::opt::dataflow::store_span(self)?;
        crate::ir::opt::dataflow::store_hits(marks, lo, hi)
    }

    /// The store, then the readers' bits set when the hit ranges changed.
    fn build_binary_store_marked(
        &self,
        context: &mut CraneliftContext,
        builder: &mut FunctionBuilder,
        is_last: bool,
        (a, b, words): crate::ir::opt::dataflow::MarkSpan,
    ) -> Option<()> {
        // Whole words of the store, so the new value is the one stored.
        let stored = match self {
            ProtoStatement::Assign(x) if !context.use_4state && x.dst.raw() >= 0 => {
                let lo = x.dst.raw() as u32;
                Some((lo, lo + calc_native_bytes(x.dst_width) as u32))
            }
            _ => None,
        };
        let (a, b) = stored.map_or((a, b), |(lo, hi)| (a.max(lo), b.min(hi)));
        let compare = b - a <= MARK_COMPARE_MAX_BYTES;
        let pieces: Vec<(u32, cranelift::prelude::Type, u64)> = match stored {
            _ if !compare => Vec::new(),
            None => load_pieces(a, b)
                .into_iter()
                .map(|(o, ty)| (o, ty, u64::MAX))
                .collect(),
            Some((lo, hi)) => load_pieces(lo, hi)
                .into_iter()
                .filter(|&(o, ty)| o < b && a < o + ty.bytes())
                .map(|(o, ty)| {
                    let read = |k: &u32| (a..b).contains(&(o + k));
                    let m = if (0..ty.bytes()).all(|k| read(&k)) {
                        u64::MAX
                    } else {
                        (0..ty.bytes())
                            .filter(read)
                            .fold(0, |m, k| m | 0xff << (8 * k))
                    };
                    (o, ty, m)
                })
                .collect(),
        };
        let before: Vec<CraneliftValue> = pieces
            .iter()
            .map(|&(o, ty, _)| load_word(builder, ty, context.comb_values, o as i32))
            .collect();
        self.build_binary_body(context, builder, is_last)?;
        let changed = compare.then(|| {
            // A store that fills its slot keeps whatever the value has above
            // it; the cached copy is the value as it reads back.
            let cached = match self {
                ProtoStatement::Assign(x)
                    if stored.is_some_and(|(lo, hi)| hi - lo <= 8)
                        && !context.disable_load_cache =>
                {
                    context.load_cache.get(&x.dst).map(|c| c.0)
                }
                _ => None,
            };
            let words: Vec<(CraneliftValue, CraneliftValue, u64)> = pieces
                .iter()
                .zip(&before)
                .map(|(&(o, ty, m), &old)| {
                    let new = cached
                        .unwrap_or_else(|| load_word(builder, ty, context.comb_values, o as i32));
                    (old, new, m)
                })
                .collect();
            words_differ(builder, &words)
        });
        emit_set_dirty(context, builder, changed, &words);
        Some(())
    }

    fn build_binary_body(
        &self,
        context: &mut CraneliftContext,
        builder: &mut FunctionBuilder,
        is_last: bool,
    ) -> Option<()> {
        match self {
            ProtoStatement::Assign(x) => x.build_binary(context, builder),
            ProtoStatement::AssignDynamic(x) => {
                let result = x.build_binary(context, builder);
                // Dynamic assigns write to runtime-computed addresses; invalidate all cached loads
                context.load_cache.clear();
                result
            }
            ProtoStatement::If(x) => x.build_binary(context, builder, is_last),
            ProtoStatement::Case(x) => x.build_binary(context, builder, is_last),
            ProtoStatement::For(x) => x.build_binary(context, builder, is_last),
            ProtoStatement::SystemFunctionCall(_) => None,
            ProtoStatement::CompiledBlock(_) => None,
            ProtoStatement::SequentialBlock(body) => {
                for (i, s) in body.iter().enumerate() {
                    s.build_binary(context, builder, is_last && i == body.len() - 1)?;
                }
                Some(())
            }
            ProtoStatement::TbMethodCall { .. } => None,
            ProtoStatement::Break => None,
            &ProtoStatement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            &ProtoStatement::HierEvents(_) => {
                unreachable!("template events are expanded by expand_hier_events")
            }
        }
    }
}

impl ProtoAssignStatement {
    /// Field width of a wide bit-select store whose sign extension this backend
    /// can materialize: it happens in an I64/I128 register and is clipped to
    /// the field, so both must fit.  Anything else stays on the interpreter.
    fn wide_select_sign_extend_field(&self, from_width: usize) -> Option<usize> {
        if from_width > 64 || self.rhs_select.is_some() || returns_wide_pointer(&self.expr) {
            return None;
        }
        // A dynamic index moves the field but not its width, so the window is
        // what the extension has to fit — and it takes precedence over a
        // static `select` here exactly as it does in the emitters.
        if let Some(dyn_sel) = &self.dynamic_select {
            return (dyn_sel.window <= 128).then_some(dyn_sel.window);
        }
        let (beg, end) = self.select?;
        let nbits = beg.checked_sub(end)?.checked_add(1)?;
        (nbits <= 128).then_some(nbits)
    }

    pub fn can_build_binary(&self) -> bool {
        if let Some(ds) = self
            .dynamic_select
            .as_ref()
            .filter(|d| d.row_elements.is_some() || (d.low_adjust != 0 && self.dst_width > 128))
        {
            return ds.index_expr.width() <= 64
                && ds.index_expr.can_build_binary()
                && self.expr.can_build_binary();
        }
        if !self.expr.can_build_binary() {
            return false;
        }
        // A combinational write into FF storage must not be logged, and the
        // wide (>128-bit) emitter threads its log pushes through too many
        // paths to gate one by one.  Rare enough to leave to the interpreter.
        if self.comb_direct && self.dst_width > 128 {
            return false;
        }
        // The wide (>128-bit) flat-buffer store path can't sign-extend a
        // narrow signed RHS; run on the interpreter instead.  A field no wider
        // than the RHS needs no extension (`visible_store_sign_extend`); one
        // that does is served by `wide_select_sign_extend_field`.
        if self.dst_width > 128
            && let Some(from_width) = self.visible_store_sign_extend()
            && self.wide_select_sign_extend_field(from_width).is_none()
        {
            return false;
        }
        if let Some(dyn_sel) = &self.dynamic_select {
            if !dyn_sel.index_expr.can_build_binary() {
                return false;
            }
            // Wider than a register → `build_binary_wide`'s width-generic
            // RMW; narrower → the register RMW below, which needs the whole
            // span in an I64/I128.
            if self.dst_width <= 128 && dyn_sel.storage_width() > 128 {
                return false;
            }
        }
        true
    }

    /// Gate for the limb form of a wide dynamic-index store, shared by the
    /// emitter and its caller so the two cannot drift.
    ///
    /// A window on the clamped last element can reach past `dst_width`; the
    /// limb form has no width mask to drop those bits, so that case is left
    /// to the general wide RMW, which masks to `dst_width`.  4-state bails
    /// at the top of `build_binary_wide` instead.
    fn wide_dynamic_limb_form(&self, dyn_sel: &ProtoDynamicBitSelect) -> bool {
        !self.dst.is_ff()
            && self.rhs_select.is_none()
            && dyn_sel.window > 0
            && dyn_sel.window <= 64
            && dyn_sel.num_elements > 0
            && dynamic_select_top_bit(dyn_sel) < self.dst_width
    }

    pub fn build_binary(
        &self,
        context: &mut CraneliftContext,
        builder: &mut FunctionBuilder,
    ) -> Option<()> {
        if self.dynamic_select.as_ref().is_some_and(|d| {
            d.row_elements.is_some() || (d.low_adjust != 0 && self.dst_width > 128)
        }) {
            return super::selection::assign(self, context, builder);
        }
        // Wide path: >128-bit destination
        if self.dst_width > 128 {
            return self.build_binary_wide(context, builder);
        }

        let known_bits = self.expr.effective_bits();
        let wide = self.dst_width > 64;

        // Plain store re-masks the payload to dst_width (istoreN truncation,
        // fwd_p, or the non-native band below), so the producer-side root
        // mask is redundant; select/dynamic_select shift it and need it.
        // Restricted to dst_width <= 64: wider dsts forward the unmasked
        // payload to the load cache (fwd_p only masks when dst_width < 64).
        let plain_root =
            self.select.is_none() && self.dynamic_select.is_none() && self.dst_width <= 64;
        let (mut payload, mut mask_xz) = if plain_root {
            self.expr.build_binary_root(context, builder)?
        } else {
            self.expr.build_binary(context, builder)?
        };
        let nb = calc_native_bytes(self.dst_width);
        let nb_i32 = nb as i32;

        // Apply rhs_select before the dst-width coercion, at the source's
        // natural representation: shifting after the I128→I64 truncation
        // would lose windows above bit 63, and a >128-bit source is a
        // pointer needing a word-window read.  A wide-pointer source with
        // no rhs_select is the implicit truncation `narrow = wide`, read
        // with window (dst_width-1, 0).
        let rhs_window = self.rhs_select.or_else(|| {
            if returns_wide_pointer(&self.expr) {
                Some((self.dst_width - 1, 0))
            } else {
                None
            }
        });
        if let Some((beg, end)) = rhs_window {
            let select_width = beg - end + 1;
            if returns_wide_pointer(&self.expr) {
                // Producers clamp windows to the source width, so these
                // reads stay inside its allocation.
                let read = |builder: &mut FunctionBuilder, ptr| {
                    if select_width <= 64 {
                        emit_wide_bit_select_read_narrow(builder, ptr, beg, end, select_width)
                    } else {
                        // 65-128-bit window: combine two ≤64-bit reads.
                        let lo = emit_wide_bit_select_read_narrow(builder, ptr, end + 63, end, 64);
                        let hi = emit_wide_bit_select_read_narrow(
                            builder,
                            ptr,
                            beg,
                            end + 64,
                            select_width - 64,
                        );
                        let lo = builder.ins().uextend(I128, lo);
                        let hi = builder.ins().uextend(I128, hi);
                        let hi = builder.ins().ishl_imm_u(hi, 64);
                        builder.ins().bor(lo, hi)
                    }
                };
                payload = read(builder, payload);
                if let Some(mxz) = mask_xz {
                    mask_xz = Some(read(builder, mxz));
                }
            } else {
                let slice = |builder: &mut FunctionBuilder, v| {
                    let bits = builder.func.dfg.value_type(v).bits() as usize;
                    if end >= bits {
                        // Window entirely above the source value: zero.
                        if bits > 64 {
                            iconst_128(builder, 0)
                        } else {
                            builder.ins().iconst(I64, 0)
                        }
                    } else {
                        let shifted = if end > 0 {
                            builder.ins().ushr_imm_u(v, end as i64)
                        } else {
                            v
                        };
                        band_const(
                            builder,
                            shifted,
                            gen_mask_for_width(select_width),
                            bits > 64,
                        )
                    }
                };
                payload = slice(builder, payload);
                if let Some(mxz) = mask_xz {
                    mask_xz = Some(slice(builder, mxz));
                }
            }
        }

        let known_bits = if let Some((beg, end)) = rhs_window {
            beg - end + 1
        } else {
            known_bits
        };

        // Coerce the (now always scalar) value to the dst representation.
        // Keyed on the value type, not expr.width(): a window read of a
        // wide source yields I64/I128 regardless of the declared width.
        if wide && builder.func.dfg.value_type(payload) != I128 {
            payload = builder.ins().uextend(I128, payload);
            if let Some(mxz) = mask_xz
                && builder.func.dfg.value_type(mxz) != I128
            {
                mask_xz = Some(builder.ins().uextend(I128, mxz));
            }
        } else if !wide && builder.func.dfg.value_type(payload) == I128 {
            // Narrow dst with a wide (I128) expression value: truncate to I64.
            payload = builder.ins().ireduce(I64, payload);
            if let Some(mxz) = mask_xz
                && builder.func.dfg.value_type(mxz) == I128
            {
                mask_xz = Some(builder.ins().ireduce(I64, mxz));
            }
        }

        // A bare narrow signed RHS sign-extends to the assignment width
        // (store_sign_extend_from; matches the interpreter and emitted SV).
        // Extend in-register, then re-mask so bits above dst_width stay clear.
        // A sign-extended mask_xz replicates an X sign bit, like Value::expand.
        if rhs_window.is_none()
            && let Some(from_w) = self.expr.store_sign_extend_from(self.dst_width)
        {
            let reg_bits: usize = if wide { 128 } else { 64 };
            let sh = (reg_bits - from_w) as i64;
            let mask = gen_mask_for_width(self.dst_width);
            let sext = |builder: &mut FunctionBuilder, v| {
                let v = builder.ins().ishl_imm_u(v, sh);
                let v = builder.ins().sshr_imm_u(v, sh);
                if self.dst_width < reg_bits {
                    band_const(builder, v, mask, wide)
                } else {
                    v
                }
            };
            payload = sext(builder, payload);
            if let Some(m) = mask_xz {
                mask_xz = Some(sext(builder, m));
            }
        }

        let load_mem_flag = MemFlagsData::trusted();
        let store_mem_flag = MemFlagsData::trusted();

        let base_addr = if self.dst.is_ff() {
            context.ff_values
        } else {
            context.comb_values
        };

        let dst_offset = self.dst.raw() as i32;
        let cache_key = self.dst;

        // FF write log push.  log_current_offset is always the canonical
        // FF current byte offset, regardless of whether `dst` points to
        // the current slot (packed layout, `dst.raw() == ff_current`) or
        // the next slot (dual-slot multi-RMW path, `dst.raw() == next`).
        // Use the canonical offset directly to make the layout choice
        // transparent to ff_commit_from_log.
        //
        // For packed FFs (`is_packed_ff`), the direct store and cache
        // insert are skipped — log-push-only path.  Multi-RMW FFs keep
        // the dual-slot dst=Ff(next) with cache forwarding for in-block
        // chain semantics.
        //
        // Wide FFs (65-128 bit, nb=16) emit a pair of 8-byte log entries
        // for the payload (and another pair for the 4-state mask).  See
        // the log push block below.
        // `comb_direct` lands in ff_values without being a flop write, so it
        // stores directly and logs nothing (see the IR-side field).
        let emit_log = self.dst.is_ff() && !self.comb_direct;
        let is_packed_ff = emit_log && (self.dst.raw() == self.dst_ff_current_offset);
        let log_current_offset = self.dst_ff_current_offset as i32;

        // Helpers covering nb ∈ {1, 2, 4, 8, 16} for the
        // dynamic_select / select / fallback paths below.  Use the fused
        // uload8/16/32 ops so narrow loads lower to a single movzbq.
        let load_native_to_native = |builder: &mut FunctionBuilder, off: i32| match nb {
            1 => builder.ins().uload8(I64, load_mem_flag, base_addr, off),
            2 => builder.ins().uload16(I64, load_mem_flag, base_addr, off),
            4 => builder.ins().uload32(load_mem_flag, base_addr, off),
            8 => builder.ins().load(I64, load_mem_flag, base_addr, off),
            _ => builder.ins().load(I128, load_mem_flag, base_addr, off),
        };
        let store_native_to_native =
            |builder: &mut FunctionBuilder, v: cranelift::prelude::Value, off: i32| match nb {
                1 => {
                    builder.ins().istore8(store_mem_flag, v, base_addr, off);
                }
                2 => {
                    builder.ins().istore16(store_mem_flag, v, base_addr, off);
                }
                4 => {
                    builder.ins().istore32(store_mem_flag, v, base_addr, off);
                }
                _ => {
                    builder.ins().store(store_mem_flag, v, base_addr, off);
                }
            };

        if let Some(dyn_sel) = &self.dynamic_select {
            let (shift, in_range, rhs_shift) =
                build_dynamic_select_shift_checked(dyn_sel, context, builder)?;

            // Clip mask and payload to the declared width: a last-element
            // window can overhang, and `clip_select_to_width` drops those
            // bits on the interpreter side.
            let elem_mask = gen_mask_for_width(dyn_sel.window);
            let mask_val = if wide {
                iconst_128(builder, elem_mask)
            } else {
                builder.ins().iconst(I64, elem_mask as i64)
            };
            let mask_val = builder.ins().ushr(mask_val, rhs_shift);
            let dyn_mask = builder.ins().ishl(mask_val, shift);
            let dyn_mask = band_const(builder, dyn_mask, gen_mask_for_width(self.dst_width), wide);
            let dyn_mask = mask_out_of_range(context, builder, in_range, dyn_mask, wide);
            let not_mask = builder.ins().bnot(dyn_mask);

            let payload = builder.ins().ushr(payload, rhs_shift);
            let payload = builder.ins().ishl(payload, shift);
            let payload = builder.ins().band(payload, dyn_mask);

            let (org_payload, org_mask_xz) = if !context.disable_load_cache
                && let Some(&(cached_p, cached_m)) = context.load_cache.get(&cache_key)
            {
                (cached_p, cached_m)
            } else {
                let p = load_native_to_native(builder, dst_offset);
                let m = if context.use_4state {
                    Some(load_native_to_native(builder, dst_offset + nb_i32))
                } else {
                    None
                };
                (p, m)
            };

            let org = builder.ins().band(org_payload, not_mask);
            let result = builder.ins().bor(payload, org);
            if !is_packed_ff {
                store_native_to_native(builder, result, dst_offset);
            }

            let result_mask_xz = if let Some(mask_xz) = mask_xz {
                let mask_xz = builder.ins().ushr(mask_xz, rhs_shift);
                let mask_xz = builder.ins().ishl(mask_xz, shift);
                let mask_xz = builder.ins().band(mask_xz, dyn_mask);
                let z = if wide { context.zero_128 } else { context.zero };
                let org_m = org_mask_xz.unwrap_or(z);
                let org_m = builder.ins().band(org_m, not_mask);
                let result_m = builder.ins().bor(mask_xz, org_m);
                if !is_packed_ff {
                    store_native_to_native(builder, result_m, dst_offset + nb_i32);
                }
                Some(result_m)
            } else {
                None
            };

            // Mask the forwarded value to dst_width (see the plain store path);
            // wide non-native (64<w<128) needs it, full native widths are exempt.
            let needs_fwd_mask = self.dst_width != 64 && self.dst_width < 128;
            let fwd = if needs_fwd_mask {
                let m = gen_mask_for_width(self.dst_width);
                band_const(builder, result, m, wide)
            } else {
                result
            };
            let fwd_m = if needs_fwd_mask {
                result_mask_xz.map(|v| {
                    let m = gen_mask_for_width(self.dst_width);
                    band_const(builder, v, m, wide)
                })
            } else {
                result_mask_xz
            };
            if !is_packed_ff {
                context.load_cache.insert(cache_key, (fwd, fwd_m));
            }

            // dynamic_select RMW log push.  dyn_sel selects bit ranges
            // within a packed FF dst whose byte offset stays static.  Wide
            // (nb > 8) dsts must split the I128 `fwd` into per-word entries —
            // `emit_ff_log_push` handles both.  4-state pushes the mask_xz
            // portion at `log_current_offset + nb` (matches the storage layout
            // `[payload][mask]` produced by write_native_value).
            if emit_log {
                emit_ff_log_push(context, builder, log_current_offset, nb, fwd, fwd_m, None);
            }
        } else if let Some((beg, end)) = self.select {
            // Absolute-position masks for the [beg:end] window.  The shifted
            // payload is clipped to it (`pos_mask`) since the RHS, evaluated at
            // the assignment width (`s.f = ~x`), can carry bits above the field.
            let (pos_mask, not_mask) = if wide {
                let mask = gen_mask_range_128(beg, end);
                (iconst_128(builder, mask), iconst_128(builder, !mask))
            } else {
                let mask = ValueU64::gen_mask_range(beg, end);
                (
                    builder.ins().iconst(I64, mask as i64),
                    builder.ins().iconst(I64, !mask as i64),
                )
            };

            // Read-modify-write with native width
            let payload = builder.ins().ishl_imm_u(payload, end as i64);
            let payload = builder.ins().band(payload, pos_mask);

            // Use cached value if available, otherwise load from memory
            let (org_payload, org_mask_xz) = if !context.disable_load_cache
                && let Some(&(cached_p, cached_m)) = context.load_cache.get(&cache_key)
            {
                (cached_p, cached_m)
            } else {
                let p = load_native_to_native(builder, dst_offset);
                let m = if context.use_4state {
                    Some(load_native_to_native(builder, dst_offset + nb_i32))
                } else {
                    None
                };
                (p, m)
            };

            let org = builder.ins().band(org_payload, not_mask);
            let result = builder.ins().bor(payload, org);
            if !is_packed_ff {
                store_native_to_native(builder, result, dst_offset);
            }

            let result_mask_xz = if let Some(mask_xz) = mask_xz {
                let mask_xz = builder.ins().ishl_imm_u(mask_xz, end as i64);
                let mask_xz = builder.ins().band(mask_xz, pos_mask);
                let z = if wide { context.zero_128 } else { context.zero };
                let org_m = org_mask_xz.unwrap_or(z);
                let org_m = builder.ins().band(org_m, not_mask);
                let result_m = builder.ins().bor(mask_xz, org_m);
                if !is_packed_ff {
                    store_native_to_native(builder, result_m, dst_offset + nb_i32);
                }
                Some(result_m)
            } else {
                None
            };

            // Mask the forwarded value to dst_width (see the plain store path);
            // wide non-native (64<w<128) needs it, full native widths are exempt.
            let needs_fwd_mask = self.dst_width != 64 && self.dst_width < 128;
            let fwd = if needs_fwd_mask {
                let m = gen_mask_for_width(self.dst_width);
                band_const(builder, result, m, wide)
            } else {
                result
            };
            let fwd_m = if needs_fwd_mask {
                result_mask_xz.map(|v| {
                    let m = gen_mask_for_width(self.dst_width);
                    band_const(builder, v, m, wide)
                })
            } else {
                result_mask_xz
            };
            if !is_packed_ff {
                context.load_cache.insert(cache_key, (fwd, fwd_m));
            }

            // Select RMW log push.  `fwd` is the post-RMW payload masked
            // to dst_width — pushed as the cycle's update to the FF
            // current slot via `ff_commit_from_log`.  Wide (nb > 8) dsts split
            // the I128 `fwd` into per-word entries; 4-state appends a mask_xz
            // entry at `log_current_offset + nb`.  `emit_ff_log_push` handles
            // both.
            if emit_log {
                emit_ff_log_push(
                    context,
                    builder,
                    log_current_offset,
                    nb,
                    fwd,
                    fwd_m,
                    self.select,
                );
            }
        } else {
            // Store elimination relies on load_cache forwarding to
            // serve subsequent reads; skip only when the cache is live.
            // Packed FF also skips the direct store and cache insert
            // — the FF current slot is owned by ff_commit_from_log
            // replay, and an intra-cycle write would corrupt OLD-value
            // reads (NBA violation).
            let local = match cache_key {
                crate::ir::VarOffset::Comb(o) if !emit_log && !wide => {
                    context.locals.get(&o).copied()
                }
                _ => None,
            };
            let skip_store = (context.store_elim_enabled
                && !context.disable_load_cache
                && context.store_elim_offsets.contains(&cache_key))
                || is_packed_ff
                || local.is_some();

            // Writer-side mask is redundant when the post-rhs_select
            // payload is provably narrow-clean.  Two cases:
            //   - rhs_select absent: RHS expr is clean to dst_width
            //     (see ProtoExpression::is_clean_to_width).
            //   - rhs_select present: the rhs_select block above has
            //     already band_const'd payload to select_width, so the
            //     fwd mask is redundant when select_width <= dst_width.
            let post_rhs_clean_bits = if let Some((beg, end)) = self.rhs_select {
                Some(beg - end + 1)
            } else if self.expr.is_clean_to_width(self.dst_width) {
                Some(self.dst_width)
            } else {
                None
            };
            let skip_writer_mask = post_rhs_clean_bits
                .map(|w| w <= self.dst_width)
                .unwrap_or(false);

            if !skip_store {
                let needs_trunc = known_bits > self.dst_width;

                match self.dst_width {
                    8 => {
                        builder
                            .ins()
                            .istore8(store_mem_flag, payload, base_addr, dst_offset);
                        if let Some(mask_xz) = mask_xz {
                            builder.ins().istore8(
                                store_mem_flag,
                                mask_xz,
                                base_addr,
                                dst_offset + nb_i32,
                            );
                        }
                    }
                    16 => {
                        builder
                            .ins()
                            .istore16(store_mem_flag, payload, base_addr, dst_offset);
                        if let Some(mask_xz) = mask_xz {
                            builder.ins().istore16(
                                store_mem_flag,
                                mask_xz,
                                base_addr,
                                dst_offset + nb_i32,
                            );
                        }
                    }
                    32 => {
                        builder
                            .ins()
                            .istore32(store_mem_flag, payload, base_addr, dst_offset);
                        if let Some(mask_xz) = mask_xz {
                            builder.ins().istore32(
                                store_mem_flag,
                                mask_xz,
                                base_addr,
                                dst_offset + nb_i32,
                            );
                        }
                    }
                    64 => {
                        builder
                            .ins()
                            .store(store_mem_flag, payload, base_addr, dst_offset);
                        if let Some(mask_xz) = mask_xz {
                            builder.ins().store(
                                store_mem_flag,
                                mask_xz,
                                base_addr,
                                dst_offset + nb_i32,
                            );
                        }
                    }
                    128 => {
                        builder
                            .ins()
                            .store(store_mem_flag, payload, base_addr, dst_offset);
                        if let Some(mask_xz) = mask_xz {
                            builder.ins().store(
                                store_mem_flag,
                                mask_xz,
                                base_addr,
                                dst_offset + nb_i32,
                            );
                        }
                    }
                    _ => {
                        if self.dst_width > 128 {
                            return None;
                        }
                        // Mask is needed in general: effective_bits() reports
                        // declared width and misses carry-out from Add and
                        // friends.  Skip only when is_clean_to_width proves
                        // the RHS is already narrow.
                        let _ = needs_trunc;
                        let mask = gen_mask_for_width(self.dst_width);
                        let payload = if skip_writer_mask {
                            payload
                        } else {
                            band_const(builder, payload, mask, wide)
                        };
                        store_native_to_native(builder, payload, dst_offset);
                        if let Some(mask_xz) = mask_xz {
                            let mask = gen_mask_for_width(self.dst_width);
                            let mask_xz = if skip_writer_mask {
                                mask_xz
                            } else {
                                band_const(builder, mask_xz, mask, wide)
                            };
                            store_native_to_native(builder, mask_xz, dst_offset + nb_i32);
                        }
                    }
                }
            }

            // Mask the cached value to dst_width like the store arm masks
            // memory, else a later read forwards unmasked upper bits.  Wide
            // non-native (64<w<128) needs it too; full native widths (64/128)
            // store the whole slot and are exempt.
            let needs_fwd_mask = !skip_writer_mask && self.dst_width != 64 && self.dst_width < 128;
            let fwd_p = if needs_fwd_mask {
                let m = gen_mask_for_width(self.dst_width);
                band_const(builder, payload, m, wide)
            } else {
                payload
            };
            let fwd_m = if needs_fwd_mask {
                mask_xz.map(|v| {
                    let m = gen_mask_for_width(self.dst_width);
                    band_const(builder, v, m, wide)
                })
            } else {
                mask_xz
            };
            if !is_packed_ff {
                context.load_cache.insert(cache_key, (fwd_p, fwd_m));
            }
            if let Some(var) = local {
                builder.def_var(var, fwd_p);
            }

            // Write-log push (dual-write for unpacked FFs).  fwd_p is
            // the width-masked payload that matches what istoreN would
            // actually deposit.  Narrow FFs emit one entry per payload
            // (+ one mask entry for 4-state).  Wide FFs (nb > 8) split
            // the I128 payload into low/high u64 words, emitting one
            // entry per word — the commit-side consumer in
            // `ff_commit_from_log` writes width_class=8 bytes per entry.
            if emit_log {
                emit_ff_log_push(context, builder, log_current_offset, nb, fwd_p, fwd_m, None);
            }
        }

        Some(())
    }

    /// Wide (>128-bit) store: copy from expression pointer to destination memory.
    fn build_binary_wide(
        &self,
        context: &mut CraneliftContext,
        builder: &mut FunctionBuilder,
    ) -> Option<()> {
        let mut guard = None;
        let result = self.build_binary_wide_body(context, builder, &mut guard);
        end_oob_guard(builder, guard);
        result
    }

    fn build_binary_wide_body(
        &self,
        context: &mut CraneliftContext,
        builder: &mut FunctionBuilder,
        guard: &mut Option<Block>,
    ) -> Option<()> {
        use super::helpers::emit_wide_apply_mask;

        // Wide-dst bit-select WRITE (RMW) in 4-state mode needs mask-aware
        // read-modify-write semantics; keep that on the interpreter (rare).
        // 2-state dst-select and any rhs_select are handled below.
        if (self.select.is_some() || self.dynamic_select.is_some()) && context.use_4state {
            return None;
        }

        // Fast path: ≤64-bit bit-select into a wide COMB value
        // (`wide_comb[hi:lo] <= narrow`). Collapse to a scalar 1-2 word RMW
        // instead of the full-width wide-op sequence — the dominant comb cost on
        // `--backend cranelift`. FF / `rhs_select` / `dynamic_select` / 4-state
        // keep the general wide path below.
        if !self.dst.is_ff()
            && self.dynamic_select.is_none()
            && self.rhs_select.is_none()
            && let Some((beg, end)) = self.select
            && (beg - end + 1) <= 64
        {
            let (raw, _mask_xz) = self.expr.build_binary(context, builder)?;
            // A `builds_wide_pointer` expr returns a pointer; the field is its
            // low word. A scalar IS that word. (cf. `wide_shift_amount`.)
            let sv = if returns_wide_pointer(&self.expr) {
                builder.ins().load(I64, MemFlagsData::trusted(), raw, 0)
            } else {
                raw
            };
            // The field is ≤64 bits and `emit_wide_narrow_field_store` clips
            // to it, so extending in I64 lands exactly the bits that survive.
            let sv = match self.visible_store_sign_extend() {
                Some(from_width) => {
                    let reg_bits = builder.func.dfg.value_type(sv).bits() as usize;
                    let sh = (reg_bits - from_width) as i64;
                    let v = builder.ins().ishl_imm_u(sv, sh);
                    builder.ins().sshr_imm_u(v, sh)
                }
                None => sv,
            };
            emit_wide_narrow_field_store(
                builder,
                context.comb_values,
                self.dst.raw() as i32,
                beg,
                end,
                self.dst_width,
                sv,
            );
            return Some(());
        }

        // Same collapse for a DYNAMIC ≤64-bit bit-select into a wide COMB
        // value: the index only moves the word the RMW lands on, so one or
        // two computed-address words replace the full-width wide-op sequence.
        if let Some(dyn_sel) = self.dynamic_select.as_ref()
            && self.wide_dynamic_limb_form(dyn_sel)
        {
            let (raw, _mask_xz) = self.expr.build_binary(context, builder)?;
            // A `builds_wide_pointer` expr returns a pointer; the field is its
            // low word. A scalar IS that word. (cf. `wide_shift_amount`.)
            let sv = if returns_wide_pointer(&self.expr) {
                builder.ins().load(I64, MemFlagsData::trusted(), raw, 0)
            } else {
                raw
            };
            // The field is ≤64 bits and `emit_wide_dynamic_field_store` clips
            // to it, so extending in I64 lands exactly the bits that survive.
            let sv = match self.visible_store_sign_extend() {
                Some(from_width) => {
                    let reg_bits = builder.func.dfg.value_type(sv).bits() as usize;
                    let sh = (reg_bits - from_width) as i64;
                    let v = builder.ins().ishl_imm_u(sv, sh);
                    builder.ins().sshr_imm_u(v, sh)
                }
                None => sv,
            };
            let (shift, in_range, _) =
                build_dynamic_select_shift_checked(dyn_sel, context, builder)?;
            *guard = begin_oob_guard(builder, in_range);
            emit_wide_dynamic_field_store(
                builder,
                context.comb_values,
                self.dst.raw() as i32,
                shift,
                dyn_sel,
                self.dst_width,
                sv,
            );
            return Some(());
        }

        let expr_width = self.expr.width();
        let (payload, mask_xz) = self.expr.build_binary(context, builder)?;
        // Only a bit-select destination reaches here (`can_build_binary` keeps
        // the rest on the interpreter) and its field fits an I64/I128 register,
        // so extend there and let the RMW below clip.  `payload` is a scalar.
        let payload = match self.visible_store_sign_extend() {
            Some(from_width) => {
                let field = self.wide_select_sign_extend_field(from_width)?;
                let reg_bits = if field > 64 { 128 } else { 64 };
                let v = if reg_bits == 128 {
                    if builder.func.dfg.value_type(payload) == I128 {
                        payload
                    } else {
                        builder.ins().uextend(I128, payload)
                    }
                } else if builder.func.dfg.value_type(payload) == I128 {
                    builder.ins().ireduce(I64, payload)
                } else {
                    payload
                };
                let sh = (reg_bits - from_width) as i64;
                let v = builder.ins().ishl_imm_u(v, sh);
                builder.ins().sshr_imm_u(v, sh)
            }
            None => payload,
        };
        let nb = calc_native_bytes(self.dst_width);
        let n_words = nb / 8;
        let flags = MemFlagsData::trusted();

        let base_addr = if self.dst.is_ff() {
            context.ff_values
        } else {
            context.comb_values
        };
        let dst_offset = self.dst.raw() as i32;

        // FF write log emit for wide FFs.  Packed FFs (dst.raw() ==
        // dst_ff_current_offset) skip the direct store entirely so
        // intra-cycle reads return the OLD current value (NBA correct);
        // unpacked FFs (dst.raw() == next_offset) keep the direct store
        // for in-block chain forwarding via load_cache, then emit log
        // entries against the canonical current_offset so
        // `ff_commit_from_log` applies them at cycle end.
        let is_ff = self.dst.is_ff();
        let ff_packed = is_ff && (self.dst.raw() == self.dst_ff_current_offset);
        let log_current_offset = if is_ff {
            self.dst_ff_current_offset as i32
        } else {
            0
        };

        // Both window paths below and the read-merge fallback share this, so
        // it is lowered once; a copy per path would leave the earlier ones
        // dead.
        let dyn_window = match self.dynamic_select.as_ref() {
            Some(dyn_sel) => {
                let (shift, in_range, _) =
                    build_dynamic_select_shift_checked(dyn_sel, context, builder)?;
                *guard = begin_oob_guard(builder, in_range);
                Some((shift, dyn_sel.window))
            }
            None => None,
        };
        let window = match (dyn_window, self.select) {
            (Some(w), _) => Some(w),
            (None, Some((beg, end))) => {
                Some((builder.ins().iconst(I64, end as i64), beg - end + 1))
            }
            (None, None) => None,
        };

        // The whole-value forms below walk every word per write, which turns a
        // `for` over the windows of a packed array into a quadratic cost.  A
        // narrow source is held in a 16-byte slot rather than a value-sized
        // one; a static window on an unpacked FF keeps its in-place merge.
        if nb > WIDE_INLINE_NB
            && mask_xz.is_none()
            && self.rhs_select.is_none()
            && (self.dynamic_select.is_some() || ff_packed)
            && let Some((amount, width)) = window
        {
            let need = width.div_ceil(64) * 8;
            let src = if returns_wide_pointer(&self.expr) {
                (calc_native_bytes(expr_width) >= need).then_some(payload)
            } else if need <= 16 {
                let slot = alloc_wide_zero(builder, 16);
                builder
                    .ins()
                    .store(MemFlagsData::trusted(), payload, slot, 0);
                Some(slot)
            } else {
                None
            };
            if let Some(src_ptr) = src {
                if is_ff {
                    let span = ff_static_span(log_current_offset, nb);
                    emit_ff_mark_readers(context, builder, span);
                }
                let old_ptr = builder.ins().iadd_imm_s(base_addr, dst_offset as i64);
                let log = is_ff.then(|| {
                    let base = builder.ins().iconst(I32, log_current_offset as i64);
                    builder.ins().iadd(base, context.ff_delta)
                });
                emit_wide_window_store(
                    context,
                    builder,
                    old_ptr,
                    src_ptr,
                    amount,
                    width,
                    self.dst_width,
                    log,
                    !ff_packed,
                );
                return Some(());
            }
        }

        // Source representation: build_binary returns a POINTER iff
        // `builds_wide_pointer()` (the keystone predicate), NOT simply when
        // width > 128.  A wide-WIDTH expression that build_binary still
        // returns as a register — a comparison/reduction over wide operands,
        // or any node whose declared width exceeds its build representation —
        // must be promoted into a slot, else `payload` (a scalar) is
        // dereferenced as a pointer (SIGSEGV).  `is_wide_ptr(expr_width)`
        // alone gets this wrong and crashed the v4 OoO core's wide datapath.
        //
        // A register is at most 16 bytes.  The in-place merge of a static
        // window reads only the source words it needs, so it takes the
        // register's own size; the whole-value paths get a value-sized slot.
        let reg_slot_nb = if self.select.is_some() && self.dynamic_select.is_none() && !ff_packed {
            16
        } else {
            nb
        };
        let src_ptr = if returns_wide_pointer(&self.expr) {
            payload
        } else {
            // Build produced a register (narrow or collapsed wide result):
            // force-store it into a fresh wide slot.  We do NOT call
            // ensure_wide_ptr_val here — its internal `is_wide_ptr(src_width)`
            // guard is fooled by an inflated `width` field (> 128 while the
            // build is actually a scalar) and would pass the register straight
            // through unstored, to be dereferenced as a pointer (SIGSEGV).
            let slot = alloc_wide_zero(builder, reg_slot_nb);
            builder
                .ins()
                .store(MemFlagsData::trusted(), payload, slot, 0);
            slot
        };

        // A wide-pointer source is sized to its expression width, which can be
        // narrower than the dst (`wide256 = concat129`); widen it so the
        // apply-mask / store / select-RMW below don't stride `nb` past its slot.
        // A wider source keeps its pointer (surplus high words ignored).
        let src_wide_nb = if returns_wide_pointer(&self.expr) {
            calc_native_bytes(expr_width)
        } else {
            reg_slot_nb // force-stored above into a zeroed slot of that size
        };
        // Static window merged straight into the destination.  Excludes a
        // packed FF, whose direct store is skipped so in-event readers still
        // see the old value.  Must precede the widen: unbacked window bits
        // take zero either way.
        if self.dynamic_select.is_none()
            && !ff_packed
            && mask_xz.is_none()
            && wide_rmw_inplace_on()
            && let Some((beg, end)) = self.select
        {
            let width = beg - end + 1;
            let (src_bit, src_bits) = match self.rhs_select {
                Some((rbeg, rend)) => (rend, rbeg - rend + 1),
                None => (0, width),
            };
            let win = WideWindowStore {
                end,
                width,
                src_bit,
                src_bits,
                nb,
                src_nb: src_wide_nb,
                dst_width: self.dst_width,
                fused_rhs_select: self.rhs_select.is_some(),
            };
            if win.fits_inline() {
                let dst_ptr = builder.ins().iadd_imm_s(base_addr, dst_offset as i64);
                emit_wide_select_rmw_store(builder, dst_ptr, src_ptr, &win);
                if is_ff {
                    emit_wide_log_chunks(
                        context,
                        builder,
                        dst_ptr,
                        log_current_offset,
                        nb,
                        self.select,
                    );
                }
                return Some(());
            }
        }

        let src_ptr = super::helpers::widen_wide_ptr(builder, src_ptr, src_wide_nb, nb);
        // `src_nb >= nb` after the widen; a wider source keeps its size so
        // `rhs_select`'s shift can reach the high bits it carries.
        let src_nb = src_wide_nb.max(nb);
        let extract_window = |context: &mut CraneliftContext,
                              builder: &mut FunctionBuilder,
                              ptr: CraneliftValue,
                              beg: usize,
                              end: usize| {
            use super::helpers::emit_wide_shift_right_mask;
            emit_wide_shift_right_mask(context, builder, ptr, end, beg - end + 1, src_nb)
        };

        let src_ptr = if let Some((beg, end)) = self.rhs_select {
            extract_window(context, builder, src_ptr, beg, end)
        } else {
            src_ptr
        };

        // select: `dst[beg:end] = src` — read the current dst value and
        // read-modify-write the [beg:end] range (2-state; 4-state bailed
        // above).  `src_ptr` becomes the full post-RMW wide value that the
        // store/log path below writes to the canonical dst.
        //
        // The read source per storage class matches the interpreter: comb =
        // live value, packed FF = last-cycle current slot, unpacked multi-RMW
        // FF = next slot with prior in-event writes forwarded.  Dynamic index
        // wins over static `select` as in `AssignStatement::eval_step`.
        // The windows the early path declined (a fused `rhs_select`, a source
        // narrower than the window, an unpacked static window) reach the same
        // helper here, from the widened source.
        if nb > WIDE_INLINE_NB
            && mask_xz.is_none()
            && let Some((amount, width)) = window
        {
            if is_ff {
                let span = ff_static_span(log_current_offset, nb);
                emit_ff_mark_readers(context, builder, span);
            }
            let old_ptr = builder.ins().iadd_imm_s(base_addr, dst_offset as i64);
            let log = is_ff.then(|| {
                let base = builder.ins().iconst(I32, log_current_offset as i64);
                builder.ins().iadd(base, context.ff_delta)
            });
            emit_wide_window_store(
                context,
                builder,
                old_ptr,
                src_ptr,
                amount,
                width,
                self.dst_width,
                log,
                !ff_packed,
            );
            return Some(());
        }

        let src_ptr = match (dyn_window, self.select) {
            (Some((shift, dst_window)), _) => {
                use super::helpers::emit_wide_select_rmw_at;
                let old_ptr = builder.ins().iadd_imm_s(base_addr, dst_offset as i64);
                emit_wide_select_rmw_at(context, builder, old_ptr, src_ptr, shift, dst_window, nb)
            }
            (None, Some((beg, end))) => {
                use super::helpers::emit_wide_select_rmw;
                let old_ptr = builder.ins().iadd_imm_s(base_addr, dst_offset as i64);
                emit_wide_select_rmw(context, builder, old_ptr, src_ptr, end, beg - end + 1, nb)
            }
            (None, None) => src_ptr,
        };

        // Apply width mask to the source to truncate extra bits
        emit_wide_apply_mask(context, builder, src_ptr, nb, self.dst_width);

        // Direct store (skip for packed FF — log push alone is enough).
        if !ff_packed {
            for i in 0..n_words {
                let off = (i * 8) as i32;
                let val = builder.ins().load(I64, flags, src_ptr, off);
                builder.ins().store(flags, val, base_addr, dst_offset + off);
            }
        }

        // FF write-log push: emit wide entries holding up to 56 bytes of
        // payload each.  For nb ≤ 56 a single entry suffices; wider FFs
        // chunk into multiple entries at canonical offsets.
        if is_ff {
            emit_wide_log_chunks(context, builder, src_ptr, log_current_offset, nb, None);
        }

        // 4-state mask: direct store (skip for packed FF) + parallel wide
        // log entries at `current_offset + nb`.
        if let Some(mask_xz) = mask_xz {
            let mask_ptr = if returns_wide_pointer(&self.expr) {
                mask_xz
            } else {
                // Force-store (see the payload src_ptr note above): the
                // width-field guard in ensure_wide_ptr_val is unreliable here.
                let slot = alloc_wide_zero(builder, reg_slot_nb);
                builder
                    .ins()
                    .store(MemFlagsData::trusted(), mask_xz, slot, 0);
                slot
            };
            // Widen the mask half like the payload above.
            let mask_ptr = super::helpers::widen_wide_ptr(builder, mask_ptr, src_wide_nb, nb);
            // rhs_select shifts the mask half in parallel with the payload
            // (4-state).  dst-select RMW only reaches here in 2-state, where
            // there is no mask half, so it never combines with this block.
            let mask_ptr = if let Some((beg, end)) = self.rhs_select {
                extract_window(context, builder, mask_ptr, beg, end)
            } else {
                mask_ptr
            };
            emit_wide_apply_mask(context, builder, mask_ptr, nb, self.dst_width);
            if !ff_packed {
                for i in 0..n_words {
                    let off = (i * 8) as i32;
                    let val = builder.ins().load(I64, flags, mask_ptr, off);
                    builder
                        .ins()
                        .store(flags, val, base_addr, dst_offset + nb as i32 + off);
                }
            }
            if is_ff {
                emit_wide_log_chunks(
                    context,
                    builder,
                    mask_ptr,
                    log_current_offset + nb as i32,
                    nb,
                    None,
                );
            }
        }

        Some(())
    }
}

impl ProtoIfStatement {
    pub fn can_build_binary(&self) -> bool {
        if let Some(cond) = &self.cond
            && !cond.can_build_binary()
        {
            return false;
        }
        self.true_side.iter().all(|s| s.can_build_binary())
            && self.false_side.iter().all(|s| s.can_build_binary())
    }
    pub fn build_binary(
        &self,
        context: &mut CraneliftContext,
        builder: &mut FunctionBuilder,
        is_last: bool,
    ) -> Option<()> {
        // Cranelift's egraph does not synthesize jump tables itself, so
        // recognize Eq-const chains here and emit `br_table` directly.
        if std::env::var("VERYL_SWITCH_LOWER_DISABLE").ok().as_deref() != Some("1")
            && let Some(chain) = collect_eq_chain(self, 2)
            && chain.arms.len() >= 4
            && let Some(()) = emit_switch_via_br_table(&chain, context, builder, is_last)
        {
            return Some(());
        }

        let true_block = builder.create_block();
        let false_block = builder.create_block();
        let final_block = builder.create_block();

        if cold_if_true_enabled() {
            builder.set_cold_block(true_block);
        }

        // Evaluate condition
        if let Some(x) = &self.cond {
            let (cond_payload, cond_mask_xz) = x.build_binary(context, builder)?;
            let effective_cond = if let Some(mask_xz) = cond_mask_xz {
                builder.ins().band_not(cond_payload, mask_xz)
            } else {
                cond_payload
            };
            builder
                .ins()
                .brif(effective_cond, true_block, &[], false_block, &[]);
        }

        context.load_cache.clear();
        // Disable store elimination inside If blocks: load_cache is cleared
        // at block boundaries, so eliminated stores would leave stale values.
        let prev_store_elim = context.store_elim_enabled;
        context.store_elim_enabled = false;

        builder.switch_to_block(true_block);
        let len = self.true_side.len();
        for (i, x) in self.true_side.iter().enumerate() {
            let is_last = is_last && (i + 1 == len);
            x.build_binary(context, builder, is_last)?;
        }
        if is_last {
            emit_return(context, builder);
        } else {
            builder.ins().jump(final_block, &[]);
        }

        context.load_cache.clear();

        builder.switch_to_block(false_block);
        let len = self.false_side.len();
        for (i, x) in self.false_side.iter().enumerate() {
            let is_last = is_last && (i + 1 == len);
            x.build_binary(context, builder, is_last)?;
        }
        if is_last {
            emit_return(context, builder);
        } else {
            builder.ins().jump(final_block, &[]);
        }

        builder.switch_to_block(final_block);

        context.load_cache.clear();
        context.store_elim_enabled = prev_store_elim;

        Some(())
    }
}

/// Scalar 1-2 word RMW of a ≤64-bit field `[lo..=hi]` of a wide value at
/// `base_addr + base_off` (`sv`'s low bits hold it), touching only the word(s)
/// the field spans instead of the full-width wide-op sequence — the dominant
/// `--backend cranelift` comb cost. Mirrors AOT-C's `emit_wide_narrow_field_store`.
/// 2-state, comb dst (no write-log); bits ≥ `dst_width` are clamped out.
fn emit_wide_narrow_field_store(
    builder: &mut FunctionBuilder,
    base_addr: cranelift::prelude::Value,
    base_off: i32,
    hi: usize,
    lo: usize,
    dst_width: usize,
    sv: cranelift::prelude::Value,
) {
    if lo >= dst_width {
        return; // whole field out of range → no-op
    }
    let hi = hi.min(dst_width - 1);
    let nbits = hi - lo + 1; // ≤ 64
    let flags = MemFlagsData::trusted();
    let k0 = lo / 64;
    let k1 = hi / 64;
    let b = (lo % 64) as i64;
    let base_mask: u64 = if nbits >= 64 {
        u64::MAX
    } else {
        (1u64 << nbits) - 1
    };
    // `sv` may be I128 (e.g. an unsized literal); the field is ≤64-bit so the
    // low word carries it.
    let sv = if builder.func.dfg.value_type(sv) == I128 {
        builder.ins().ireduce(I64, sv)
    } else {
        sv
    };
    if k0 == k1 {
        let m = base_mask << b;
        let off0 = base_off + (k0 * 8) as i32;
        let d = builder.ins().load(I64, flags, base_addr, off0);
        let cleared = builder.ins().band_imm_u(d, !m as i64);
        let shifted = builder.ins().ishl_imm_u(sv, b);
        let masked = builder.ins().band_imm_u(shifted, m as i64);
        let result = builder.ins().bor(cleared, masked);
        builder.ins().store(flags, result, base_addr, off0);
    } else {
        // Two adjacent words (k1 == k0+1).  b ∈ 1..=63 here: b==0 would keep a
        // ≤64-bit field within one word, so `sh = 64 - b` is never the UB `>>64`.
        let m0: u64 = u64::MAX << b;
        let hb = hi % 64;
        let m1: u64 = if hb >= 63 {
            u64::MAX
        } else {
            (1u64 << (hb + 1)) - 1
        };
        let sh = 64 - b;
        let off0 = base_off + (k0 * 8) as i32;
        let off1 = base_off + (k1 * 8) as i32;
        let d0 = builder.ins().load(I64, flags, base_addr, off0);
        let cleared0 = builder.ins().band_imm_u(d0, !m0 as i64);
        let shifted0 = builder.ins().ishl_imm_u(sv, b);
        let masked0 = builder.ins().band_imm_u(shifted0, m0 as i64);
        let result0 = builder.ins().bor(cleared0, masked0);
        builder.ins().store(flags, result0, base_addr, off0);

        let d1 = builder.ins().load(I64, flags, base_addr, off1);
        let cleared1 = builder.ins().band_imm_u(d1, !m1 as i64);
        let shifted1 = builder.ins().ushr_imm_u(sv, sh);
        let masked1 = builder.ins().band_imm_u(shifted1, m1 as i64);
        let result1 = builder.ins().bor(cleared1, masked1);
        builder.ins().store(flags, result1, base_addr, off1);
    }
}

/// Highest bit a dynamic bit-select can reach.  Both the interpreter and
/// [`build_dynamic_select_shift`] clamp the index to the last element, so the
/// top of the last window bounds every write.
fn dynamic_select_top_bit(dyn_sel: &ProtoDynamicBitSelect) -> usize {
    (dyn_sel.num_elements.saturating_sub(1)) * dyn_sel.elem_width + dyn_sel.window.saturating_sub(1)
}

/// Whether any reachable index puts the selected window across a 64-bit word
/// boundary.  `(i * elem_width) % 64` repeats with a period dividing 64, so the
/// first 64 indices already show every residue that can occur.
fn dynamic_select_spans_two_words(dyn_sel: &ProtoDynamicBitSelect) -> bool {
    (0..dyn_sel.num_elements.min(64)).any(|i| (i * dyn_sel.elem_width) % 64 + dyn_sel.window > 64)
}

/// Runtime-offset sibling of [`emit_wide_narrow_field_store`]: RMW a ≤64-bit
/// field at runtime low bit `lo_val` into the wide value at
/// `base_addr + base_off`.
///
/// When the field can span a word boundary, the upper word is updated
/// unconditionally with a mask that is zero for a non-spanning offset — the
/// write is then a read-back of what the lower-word store just deposited,
/// which is why it must come *after* it, with the index clamped to the last
/// word to stay inside the allocation.
///
/// 2-state, comb dst (no write-log).  The caller guarantees the highest
/// reachable bit is inside `dst_width`, so no width clamp is needed.
fn emit_wide_dynamic_field_store(
    builder: &mut FunctionBuilder,
    base_addr: cranelift::prelude::Value,
    base_off: i32,
    lo_val: cranelift::prelude::Value,
    dyn_sel: &ProtoDynamicBitSelect,
    dst_width: usize,
    sv: cranelift::prelude::Value,
) {
    let nbits = dyn_sel.window;
    let n_words = calc_native_bytes(dst_width) / 8;
    let flags = MemFlagsData::trusted();
    let base_mask: u64 = if nbits >= 64 {
        u64::MAX
    } else {
        (1u64 << nbits) - 1
    };
    // `sv` may be I128 (e.g. an unsized literal); the field is ≤64-bit so the
    // low word carries it.
    let sv = if builder.func.dfg.value_type(sv) == I128 {
        builder.ins().ireduce(I64, sv)
    } else {
        sv
    };
    let sv = builder.ins().band_imm_u(sv, base_mask as i64);

    let word = builder.ins().ushr_imm_u(lo_val, 6);
    let bit = builder.ins().band_imm_u(lo_val, 63);
    let byte_off = builder.ins().ishl_imm_u(word, 3);
    let addr0 = builder.ins().iadd(base_addr, byte_off);

    let mask_val = builder.ins().iconst(I64, base_mask as i64);
    let m0 = builder.ins().ishl(mask_val, bit);
    let s0 = builder.ins().ishl(sv, bit);
    let d0 = builder.ins().load(I64, flags, addr0, base_off);
    let not_m0 = builder.ins().bnot(m0);
    let cleared0 = builder.ins().band(d0, not_m0);
    let result0 = builder.ins().bor(cleared0, s0);
    builder.ins().store(flags, result0, addr0, base_off);

    if !dynamic_select_spans_two_words(dyn_sel) {
        return;
    }
    // `(x >> 1) >> (63 - bit)` is `x >> (64 - bit)` without the shift-amount
    // wraparound at `bit == 0`.
    let c63 = builder.ins().iconst(I64, 63);
    let sh = builder.ins().isub(c63, bit);
    let spill = |builder: &mut FunctionBuilder, x| {
        let x1 = builder.ins().ushr_imm_u(x, 1);
        builder.ins().ushr(x1, sh)
    };
    let m1 = spill(builder, mask_val);
    let s1 = spill(builder, sv);
    // Clamp to the last word: a field that does not actually span leaves
    // `m1 == 0`, so the store below is a no-op rewrite of whatever word it
    // lands on, and clamping keeps that inside the allocation.
    let next = builder.ins().iadd_imm_s(word, 1);
    let n_words_val = builder.ins().iconst(I64, n_words as i64);
    let last = builder.ins().iconst(I64, (n_words - 1) as i64);
    let in_range = builder
        .ins()
        .icmp(IntCC::UnsignedLessThan, next, n_words_val);
    let word1 = builder.ins().select(in_range, next, last);
    let byte_off1 = builder.ins().ishl_imm_u(word1, 3);
    let addr1 = builder.ins().iadd(base_addr, byte_off1);
    let d1 = builder.ins().load(I64, flags, addr1, base_off);
    let not_m1 = builder.ins().bnot(m1);
    let cleared1 = builder.ins().band(d1, not_m1);
    let result1 = builder.ins().bor(cleared1, s1);
    builder.ins().store(flags, result1, addr1, base_off);
}

/// Emit one or more wide write-log entries covering `nb` bytes starting
/// at `src_ptr`.  Each entry holds up to `WRITE_LOG_WIDE_ENTRY_PAYLOAD_BYTES`
/// (56) bytes; wider FFs are split into multiple entries at consecutive
/// FF offsets.
///
/// `span` is the `(high, low)` BIT range when the write is a statically
/// bounded slice: only those bytes changed, so logging the whole element
/// would spend `nb` bytes of entry payload to deposit a couple of bits.
fn emit_wide_log_chunks(
    context: &mut CraneliftContext,
    builder: &mut FunctionBuilder,
    src_ptr: cranelift::prelude::Value,
    base_offset: i32,
    nb: usize,
    span: Option<(usize, usize)>,
) {
    use crate::ir::write_log::{WRITE_LOG_WIDE_ENTRY_PAYLOAD_BYTES, static_field_byte_span};
    let (skip, nb) = match span.and_then(|(hi, lo)| static_field_byte_span(hi, lo, nb)) {
        Some((blo, blen)) => (blo, blen),
        None => (0, nb),
    };
    let src_ptr = if skip == 0 {
        src_ptr
    } else {
        builder.ins().iadd_imm_s(src_ptr, skip as i64)
    };
    let base_offset = base_offset + skip as i32;
    let off = builder.ins().iconst(I32, base_offset as i64);
    let elem = ff_static_span(base_offset, nb);
    emit_ff_push_mark(context, builder, off, nb, PushedBytes::Ptr(src_ptr), elem);
    let mut written: usize = 0;
    while written < nb {
        let chunk = std::cmp::min(WRITE_LOG_WIDE_ENTRY_PAYLOAD_BYTES, nb - written);
        let entry_offset_val = builder
            .ins()
            .iconst(I32, (base_offset as i64) + written as i64);
        let chunk_ptr = if written == 0 {
            src_ptr
        } else {
            builder.ins().iadd_imm_s(src_ptr, written as i64)
        };
        emit_inline_write_log_push_wide(context, builder, entry_offset_val, chunk_ptr, chunk);
        written += chunk;
    }
}

/// Like `emit_wide_log_chunks` but the entry base offset is a runtime I32
/// `Value` (a dynamic-indexed FF element's current-slot offset), not a const.
fn emit_wide_log_chunks_dyn(
    context: &mut CraneliftContext,
    builder: &mut FunctionBuilder,
    src_ptr: cranelift::prelude::Value,
    base_offset_val: cranelift::prelude::Value,
    nb: usize,
) {
    use crate::ir::write_log::WRITE_LOG_WIDE_ENTRY_PAYLOAD_BYTES;
    // An element up to 16 bytes is logged to the narrow pool, as every other
    // write to it is: the commit applies the narrow pool before the wide one,
    // so writes split across the two would lose their order.
    if nb <= 16 {
        let width_class = builder.ins().iconst(I32, 8);
        for i in 0..nb / 8 {
            let word = builder
                .ins()
                .load(I64, MemFlagsData::trusted(), src_ptr, (i * 8) as i32);
            let off = if i == 0 {
                base_offset_val
            } else {
                builder.ins().iadd_imm_s(base_offset_val, (i * 8) as i64)
            };
            emit_inline_write_log_push(context, builder, off, word, width_class);
        }
        return;
    }
    let mut written: usize = 0;
    while written < nb {
        let chunk = std::cmp::min(WRITE_LOG_WIDE_ENTRY_PAYLOAD_BYTES, nb - written);
        let entry_offset_val = if written == 0 {
            base_offset_val
        } else {
            builder.ins().iadd_imm_s(base_offset_val, written as i64)
        };
        let chunk_ptr = if written == 0 {
            src_ptr
        } else {
            builder.ins().iadd_imm_s(src_ptr, written as i64)
        };
        emit_inline_write_log_push_wide(context, builder, entry_offset_val, chunk_ptr, chunk);
        written += chunk;
    }
}
// ---------- Switch lowering helpers (br_table emission) ----------

fn emit_switch_via_br_table(
    chain: &EqChain,
    context: &mut CraneliftContext,
    builder: &mut FunctionBuilder,
    is_last: bool,
) -> Option<()> {
    use cranelift::codegen::ir::JumpTableData;

    // Cap table size to bound emission cost / i-cache footprint.
    const SWITCH_LOWER_LIMIT: u64 = 256;
    let max = chain.arms.iter().map(|a| a.value).max()?;
    if max >= SWITCH_LOWER_LIMIT {
        return None;
    }

    // Strip mask_xz so xz bits don't perturb the table index.
    let (sel_payload, sel_mask_xz) = chain.selector.build_binary(context, builder)?;
    let sel_clean = if let Some(mask) = sel_mask_xz {
        builder.ins().band_not(sel_payload, mask)
    } else {
        sel_payload
    };
    // `br_table` requires an I32 selector. Inputs may arrive as I64 (the
    // default scalar size) or I128 (wide selector); coerce.
    let sel_ty = builder.func.dfg.value_type(sel_clean);
    let sel_clean = if sel_ty == I32 {
        sel_clean
    } else if sel_ty.bits() > 32 {
        builder.ins().ireduce(I32, sel_clean)
    } else {
        builder.ins().uextend(I32, sel_clean)
    };

    let arm_blocks: Vec<_> = chain.arms.iter().map(|_| builder.create_block()).collect();
    let default_block = builder.create_block();
    let final_block = builder.create_block();

    let table_size = (max as usize) + 1;
    let mut entries: Vec<_> = (0..table_size)
        .map(|_| builder.func.dfg.block_call(default_block, &[]))
        .collect();
    // Reverse so a duplicate value resolves to the first arm: entries is
    // last-write-wins, and `case` is first-match.
    for (i, arm) in chain.arms.iter().enumerate().rev() {
        entries[arm.value as usize] = builder.func.dfg.block_call(arm_blocks[i], &[]);
    }
    let default_call = builder.func.dfg.block_call(default_block, &[]);
    let jt_data = JumpTableData::new(default_call, &entries);
    let jt = builder.func.create_jump_table(jt_data);
    builder.ins().br_table(sel_clean, jt);

    // load_cache is cleared at block boundaries, so an elided store
    // would leak a stale value into a sibling arm.
    let prev_store_elim = context.store_elim_enabled;
    context.store_elim_enabled = false;

    for (i, arm) in chain.arms.iter().enumerate() {
        builder.switch_to_block(arm_blocks[i]);
        context.load_cache.clear();
        let len = arm.body.len();
        for (j, s) in arm.body.iter().enumerate() {
            let last = is_last && (j + 1 == len);
            s.build_binary(context, builder, last)?;
        }
        if is_last {
            emit_return(context, builder);
        } else {
            builder.ins().jump(final_block, &[]);
        }
    }

    builder.switch_to_block(default_block);
    context.load_cache.clear();
    let len = chain.default.len();
    for (j, s) in chain.default.iter().enumerate() {
        let last = is_last && (j + 1 == len);
        s.build_binary(context, builder, last)?;
    }
    if is_last {
        emit_return(context, builder);
    } else {
        builder.ins().jump(final_block, &[]);
    }

    builder.switch_to_block(final_block);
    context.load_cache.clear();
    context.store_elim_enabled = prev_store_elim;

    Some(())
}

impl ProtoCaseStatement {
    pub fn can_build_binary(&self) -> bool {
        self.arms
            .iter()
            .all(|arm| arm.cond.can_build_binary() && arm.body.iter().all(|s| s.can_build_binary()))
            && self.default.iter().all(|s| s.can_build_binary())
    }

    pub fn build_binary(
        &self,
        context: &mut CraneliftContext,
        builder: &mut FunctionBuilder,
        is_last: bool,
    ) -> Option<()> {
        // Dense eq-const arms → a real jump table (as the nested-if path did).
        if std::env::var("VERYL_SWITCH_LOWER_DISABLE").ok().as_deref() != Some("1")
            && let Some(chain) = case_as_eq_chain(self)
            && chain.arms.len() >= 4
            && let Some(()) = emit_switch_via_br_table(&chain, context, builder, is_last)
        {
            return Some(());
        }
        // Otherwise a comparison cascade, built iteratively (only into bodies).
        let final_block = builder.create_block();
        let prev_store_elim = context.store_elim_enabled;
        // load_cache is cleared at block boundaries; an elided store would
        // leak a stale value into a sibling arm.
        context.store_elim_enabled = false;

        for arm in &self.arms {
            let body_block = builder.create_block();
            let next_block = builder.create_block();

            let (cond_payload, cond_mask_xz) = arm.cond.build_binary(context, builder)?;
            let effective_cond = if let Some(mask_xz) = cond_mask_xz {
                builder.ins().band_not(cond_payload, mask_xz)
            } else {
                cond_payload
            };
            builder
                .ins()
                .brif(effective_cond, body_block, &[], next_block, &[]);

            builder.switch_to_block(body_block);
            context.load_cache.clear();
            let len = arm.body.len();
            for (i, s) in arm.body.iter().enumerate() {
                let last = is_last && (i + 1 == len);
                s.build_binary(context, builder, last)?;
            }
            if is_last {
                emit_return(context, builder);
            } else {
                builder.ins().jump(final_block, &[]);
            }

            builder.switch_to_block(next_block);
            context.load_cache.clear();
        }

        let len = self.default.len();
        for (i, s) in self.default.iter().enumerate() {
            let last = is_last && (i + 1 == len);
            s.build_binary(context, builder, last)?;
        }
        if is_last {
            emit_return(context, builder);
        } else {
            builder.ins().jump(final_block, &[]);
        }

        builder.switch_to_block(final_block);
        context.load_cache.clear();
        context.store_elim_enabled = prev_store_elim;

        Some(())
    }
}
// PGO cold-block heuristic (env-gated, default ON).  Cranelift
// `set_cold_block` lays the marked block out-of-line and biases static
// branch prediction toward the hot path.  Marking the if-true side
// cold wins on designs whose `if (rare_guard) { ... }` patterns
// dominate (true_side is the rare path); opt out via
// `VERYL_COLD_IF_TRUE=0`.
fn cold_if_true_enabled() -> bool {
    use std::sync::OnceLock;
    static V: OnceLock<bool> = OnceLock::new();
    *V.get_or_init(|| std::env::var("VERYL_COLD_IF_TRUE").ok().as_deref() != Some("0"))
}

/// Sets the dirty bits of the dataflow cells reading FF bytes `span` without
/// comparing: a window store merges inside its helper call, so the new value
/// is never in hand to compare against.
pub(super) fn emit_ff_mark_readers(
    context: &mut CraneliftContext,
    builder: &mut FunctionBuilder,
    span: Option<(u32, u32)>,
) {
    if context.use_4state {
        return;
    }
    let Some(words) = ff_reader_words(context, span) else {
        return;
    };
    emit_set_dirty(context, builder, None, &words);
}

/// The dirty words of the cells reading FF bytes `span`.  An unknown span
/// takes every FF reader: the event still counts as marking its pushes, so
/// nothing compares them at commit.
pub(crate) fn ff_reader_words(
    context: &CraneliftContext,
    span: Option<(u32, u32)>,
) -> Option<Vec<(u32, u64)>> {
    let marks = context.df_marks.as_ref()?;
    let (lo, hi) = span.unwrap_or((0, u32::MAX));
    crate::ir::opt::dataflow::ff_push_hits(marks, lo, hi).map(|(_, _, words)| words)
}

/// The FF bytes a push of `nb` bytes at a constant `offset` writes.
fn ff_static_span(offset: i32, nb: usize) -> Option<(u32, u32)> {
    let lo = u32::try_from(offset).ok()?;
    Some((lo, lo.checked_add(u32::try_from(nb).ok()?)?))
}

fn emit_set_dirty(
    context: &mut CraneliftContext,
    builder: &mut FunctionBuilder,
    cond: Option<CraneliftValue>,
    words: &[(u32, u64)],
) {
    emit_set_dirty_storing(context, builder, cond, words, |_| {});
}

/// ORs `words` into the dirty words the write log header points at when
/// `cond` holds, and runs `store` at least then.  A null pointer (no
/// dataflow settle at run time) skips the words.
pub(crate) fn emit_set_dirty_storing(
    context: &mut CraneliftContext,
    builder: &mut FunctionBuilder,
    cond: Option<CraneliftValue>,
    words: &[(u32, u64)],
    store: impl FnOnce(&mut FunctionBuilder),
) {
    use crate::ir::write_log::WRITE_LOG_OFFSET_DF_DIRTY;
    if let Some(dirty) = context.dirty_ptr
        && words.iter().all(|&(w, _)| (w as usize) < DIRTY_SINK_WORDS)
    {
        let flags = MemFlagsData::trusted();
        let mark = builder.create_block();
        let done = builder.create_block();
        match cond {
            Some(c) => {
                builder.ins().brif(c, mark, &[], done, &[]);
            }
            None => {
                builder.ins().jump(mark, &[]);
            }
        }
        builder.switch_to_block(mark);
        store(builder);
        for &(w, m) in words {
            let woff = (w * 8) as i32;
            let v = builder.ins().load(I64, flags, dirty, woff);
            let v = builder.ins().bor_imm_u(v, m as i64);
            builder.ins().store(flags, v, dirty, woff);
        }
        builder.ins().jump(done, &[]);
        builder.switch_to_block(done);
        return;
    }
    store(builder);
    let flags = MemFlagsData::trusted();
    let dirty = builder
        .ins()
        .load(I64, flags, context.log_buf, WRITE_LOG_OFFSET_DF_DIRTY);
    let live = builder.ins().icmp_imm_u(IntCC::NotEqual, dirty, 0);
    let take = match cond {
        Some(c) => {
            let c = if builder.func.dfg.value_type(c) == I64 {
                builder.ins().icmp_imm_u(IntCC::NotEqual, c, 0)
            } else {
                c
            };
            builder.ins().band(c, live)
        }
        None => live,
    };
    let mark = builder.create_block();
    let done = builder.create_block();
    builder.ins().brif(take, mark, &[], done, &[]);
    builder.switch_to_block(mark);
    for &(w, m) in words {
        let woff = (w * 8) as i32;
        let v = builder.ins().load(I64, flags, dirty, woff);
        let v = builder.ins().bor_imm_u(v, m as i64);
        builder.ins().store(flags, v, dirty, woff);
    }
    builder.ins().jump(done, &[]);
    builder.switch_to_block(done);
}

pub(super) fn emit_return(_context: &mut CraneliftContext, builder: &mut FunctionBuilder) {
    builder.ins().return_(&[]);
}

pub(crate) const DIRTY_SINK_WORDS: usize = 1 << 16;

/// Where event code marks when no dataflow settle runs: written, never read.
pub(crate) fn dirty_sink() -> *mut u64 {
    static SINK: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *SINK.get_or_init(|| {
        Box::leak(vec![0u64; DIRTY_SINK_WORDS].into_boxed_slice()).as_mut_ptr() as usize
    }) as *mut u64
}

/// The bytes an FF log push carries: an integer, low byte first, or memory.
enum PushedBytes {
    Value(CraneliftValue),
    Ptr(CraneliftValue),
}

/// Before an FF log push of `nb` bytes at current-slot `offset`: when they
/// differ from what the slot holds, set the dirty bits of the dataflow cells
/// reading FF bytes `span` (the element, or the whole array for a runtime
/// index).
fn emit_ff_push_mark(
    context: &mut CraneliftContext,
    builder: &mut FunctionBuilder,
    offset: CraneliftValue,
    nb: usize,
    bytes: PushedBytes,
    span: Option<(u32, u32)>,
) {
    // The compare sees values, not 4-state masks; such events stay unmarked.
    if context.use_4state {
        return;
    }
    let Some(words) = ff_reader_words(context, span) else {
        return;
    };
    let off = builder.ins().iadd(offset, context.ff_delta);
    let off = builder.ins().uextend(I64, off);
    let addr = builder.ins().iadd(context.ff_values, off);
    let mut pairs = Vec::new();
    for (o, ty) in load_pieces(0, nb as u32) {
        let new = match bytes {
            PushedBytes::Value(v) => {
                let v = if o == 0 {
                    v
                } else {
                    builder.ins().ushr_imm_u(v, (o * 8) as i64)
                };
                let v = if builder.func.dfg.value_type(v) == I128 {
                    builder.ins().ireduce(I64, v)
                } else {
                    v
                };
                if ty == I64 {
                    v
                } else {
                    let m = (1i64 << ty.bits()) - 1;
                    builder.ins().band_imm_u(v, m)
                }
            }
            PushedBytes::Ptr(p) => load_word(builder, ty, p, o as i32),
        };
        let cur = load_word(builder, ty, addr, o as i32);
        pairs.push((cur, new, u64::MAX));
    }
    let changed = words_differ(builder, &pairs);
    emit_set_dirty(context, builder, Some(changed), &words);
}

/// The FF bytes every element of a runtime-indexed array covers, from its
/// current base `cur_base` with `nb`-byte elements.
fn dyn_ff_span(
    cur_base: isize,
    stride: isize,
    num_elements: usize,
    nb: usize,
) -> Option<(u32, u32)> {
    let (lo, hi) = crate::ir::strided_span(cur_base, stride, num_elements, nb)?;
    Some((u32::try_from(lo).ok()?, u32::try_from(hi).ok()?))
}

#[cfg(test)]
mod tests {
    use super::log_window_for_span;

    /// The window must contain the field and stay inside the element: a
    /// window running past `nb` would make the commit write a neighbouring
    /// FF, and one narrower than the field would drop bits.
    #[test]
    fn log_window_covers_the_field_and_stays_inside_the_element() {
        // A 2-bit field inside byte 0, then inside byte 1.
        assert_eq!(log_window_for_span(0, 0, 16), Some((0, 1)));
        assert_eq!(log_window_for_span(1, 1, 16), Some((1, 1)));
        // Straddling a byte boundary widens to the enclosing aligned window.
        assert_eq!(log_window_for_span(3, 4, 16), Some((0, 8)));
        assert_eq!(log_window_for_span(2, 3, 16), Some((2, 2)));
        assert_eq!(log_window_for_span(5, 6, 16), Some((4, 4)));
        // A span wider than 8 bytes has no single window.
        assert_eq!(log_window_for_span(0, 8, 16), None);
        // Out of range spans are refused rather than clipped.
        assert_eq!(log_window_for_span(0, 16, 16), None);
        assert_eq!(log_window_for_span(4, 3, 16), None);
    }

    /// `nb` is not always a multiple of 8 on the narrow side, and a window
    /// must never be chosen that the commit would run past.
    #[test]
    fn log_window_never_runs_past_a_short_element() {
        for nb in 1..=16usize {
            for lo in 0..nb {
                for hi in lo..nb {
                    if let Some((start, w)) = log_window_for_span(lo, hi, nb) {
                        assert!(start <= lo, "nb={nb} [{lo},{hi}] window starts late");
                        assert!(start + w > hi, "nb={nb} [{lo},{hi}] window ends early");
                        assert!(start + w <= nb, "nb={nb} [{lo},{hi}] window past element");
                        assert!(w.is_power_of_two() && w <= 8);
                        assert_eq!(start % w, 0, "nb={nb} [{lo},{hi}] window unaligned");
                    }
                }
            }
        }
    }

    mod dataflow_marks {
        use crate::backend::cranelift::runtime::{
            CellWatch, build_binary_marked, build_cell_binary, build_reporting_binary,
        };
        use crate::ir::opt::dataflow::{EventMarks, MarkTable, StoreMarks};
        use crate::ir::variable::VarOffset;
        use crate::ir::write_log::WriteLogBuffer;
        use crate::ir::{
            Config, ExpressionContext, ProtoAssignStatement, ProtoExpression, ProtoStatement,
        };
        use veryl_parser::token_range::TokenRange;

        fn cvar(off: isize, width: usize) -> ProtoExpression {
            ProtoExpression::Variable {
                var_offset: VarOffset::Comb(off),
                select: None,
                dynamic_select: None,
                width,
                var_full_width: width,
                expr_context: ExpressionContext {
                    width,
                    signed: false,
                },
            }
        }

        fn assign(dst: VarOffset, src: isize) -> ProtoStatement {
            copy(dst, src, 8)
        }

        fn copy(dst: VarOffset, src: isize, width: usize) -> ProtoStatement {
            ProtoStatement::Assign(ProtoAssignStatement {
                dst,
                dst_width: width,
                select: None,
                dynamic_select: None,
                rhs_select: None,
                expr: cvar(src, width),
                dst_ff_current_offset: dst.raw(),
                comb_direct: false,
                token: TokenRange::default(),
            })
        }

        /// A cell copying comb byte 0 to byte 8 marks its consumers exactly
        /// when byte 8 changed, or on every run when told to.
        #[test]
        fn a_cell_marks_its_consumers_only_when_its_boundary_moved() {
            let consumers = [(0u32, 0b100u64), (1, 0b1)];
            let run = |always: bool, src: u8, old: u8| -> [u64; 2] {
                let watch = CellWatch {
                    boundary: &[(8, 9)],
                    consumers: &consumers,
                    always,
                    shadow: None,
                    own: None,
                };
                let stmt = assign(VarOffset::Comb(8), 0);
                let (f, _keep) = build_cell_binary(&Config::default(), vec![stmt], &watch, &[])
                    .expect("the cell must compile");
                let mut comb = [0u8; 16];
                comb[0] = src;
                comb[8] = old;
                let ff = [0u8; 8];
                let mut log = WriteLogBuffer::with_capacity(4, 4);
                let mut dirty = [0u64; 2];
                unsafe {
                    f(
                        ff.as_ptr(),
                        comb.as_mut_ptr(),
                        &mut log as *mut _ as *mut u8,
                        dirty.as_mut_ptr() as isize,
                    )
                };
                assert_eq!(comb[8], src);
                dirty
            };
            assert_eq!(run(false, 5, 0), [0b100, 0b1], "a change must mark");
            assert_eq!(run(false, 5, 5), [0, 0], "no change marks nothing");
            assert_eq!(run(true, 5, 5), [0b100, 0b1], "`always` marks every run");
        }

        /// A cell returns the marks of its own dirty word and stores the
        /// others, whether it compares with what memory held or a shadow.
        #[test]
        fn a_cell_returns_the_marks_of_its_own_word() {
            let consumers = [(0u32, 0b100u64), (1, 0b1)];
            let readers = [consumers.to_vec()];
            let run = |shadow: bool, always: bool, src: u8, old: u8| -> (u64, [u64; 3]) {
                let watch = CellWatch {
                    boundary: &[(8, 9)],
                    consumers: &consumers,
                    always,
                    shadow: shadow.then_some((&readers[..], 16)),
                    own: Some(0),
                };
                let stmt = assign(VarOffset::Comb(8), 0);
                let (f, _keep) = build_cell_binary(&Config::default(), vec![stmt], &watch, &[])
                    .expect("the cell must compile");
                let mut comb = [0u8; 16];
                comb[0] = src;
                comb[8] = old;
                let ff = [0u8; 8];
                let mut log = WriteLogBuffer::with_capacity(4, 4);
                let mut dirty = [0b1000, 0, if shadow { old as u64 } else { 0 }];
                let (ff, comb) = (ff.as_ptr(), comb.as_mut_ptr());
                let log = &mut log as *mut _ as *mut u8;
                let bits = dirty.as_mut_ptr() as isize;
                // SAFETY: a cell with its own word returns its marks, called
                // the way the settle loop does if that is the native one.
                let own = unsafe {
                    if crate::backend::cranelift::runtime::cells_return_marks() {
                        crate::backend::cranelift::runtime::call_cell(f, ff, comb, log, bits)
                    } else {
                        let f: crate::ReportFuncPtr = std::mem::transmute(f);
                        f(ff, comb, log, bits)
                    }
                };
                (own, dirty)
            };
            for shadow in [false, true] {
                let kept = |v: u64| if shadow { v } else { 0 };
                assert_eq!(run(shadow, false, 5, 0), (0b100, [0b1000, 1, kept(5)]));
                assert_eq!(run(shadow, false, 5, 5), (0, [0b1000, 0, kept(5)]));
            }
            assert_eq!(run(false, true, 5, 5), (0b100, [0b1000, 1, 0]));
        }

        /// A reporting cell copying comb byte 0 to byte 8 returns nonzero
        /// exactly when byte 8 changed, and keeps its fourth argument as the
        /// FF delta.
        #[test]
        fn a_reporting_cell_returns_whether_its_boundary_moved() {
            let stmt = assign(VarOffset::Comb(8), 0);
            let (f, _keep) = build_reporting_binary(&Config::default(), vec![stmt], &[(8, 9)])
                .expect("the cell must compile");
            let run = |src: u8, old: u8| -> u64 {
                let mut comb = [0u8; 16];
                comb[0] = src;
                comb[8] = old;
                let ff = [0u8; 8];
                let mut log = WriteLogBuffer::with_capacity(4, 4);
                let changed = unsafe {
                    f(
                        ff.as_ptr(),
                        comb.as_mut_ptr(),
                        &mut log as *mut _ as *mut u8,
                        0,
                    )
                };
                assert_eq!(comb[8], src);
                changed
            };
            assert_ne!(run(5, 0), 0, "a change must report");
            assert_eq!(run(5, 5), 0, "no change reports nothing");
            assert!(
                build_reporting_binary(&Config::default(), vec![], &[(0, 65)]).is_none(),
                "a boundary past the compare cap is left to the caller"
            );
        }

        fn event_marks(comb: MarkTable, ff: MarkTable) -> StoreMarks {
            std::sync::Arc::new(EventMarks { comb, ff })
        }

        /// Runs `stmt` as marked event code, `dirty` wired through the write
        /// log header unless `live` is false.
        fn run_event(
            stmt: ProtoStatement,
            marks: StoreMarks,
            comb: &mut [u8],
            ff: &mut [u8],
            live: bool,
        ) -> ([u64; 2], WriteLogBuffer) {
            let (f, _keep) =
                build_binary_marked(&Config::default(), vec![stmt], false, Some(marks))
                    .expect("the event chunk must compile");
            let mut log = WriteLogBuffer::with_capacity(4, 4);
            let mut dirty = [0u64; 2];
            if live {
                log.df_dirty = dirty.as_mut_ptr();
            }
            unsafe {
                f(
                    ff.as_ptr(),
                    comb.as_mut_ptr(),
                    &mut log as *mut _ as *mut u8,
                    0,
                )
            };
            (dirty, log)
        }

        /// An event store into the middle of a watched comb span marks the
        /// span's readers when the byte changed, and only then.
        #[test]
        fn an_event_comb_store_marks_readers_when_it_changes_a_byte() {
            let marks = || event_marks(vec![(8, 16, vec![(1, 0b10)])], Vec::new());
            let stmt = || assign(VarOffset::Comb(12), 0);
            let mut ff = [0u8; 8];
            let mut comb = [0u8; 16];
            comb[0] = 7;
            let (dirty, _) = run_event(stmt(), marks(), &mut comb, &mut ff, true);
            assert_eq!((comb[12], dirty), (7, [0, 0b10]), "a change must mark");
            let (dirty, _) = run_event(stmt(), marks(), &mut comb, &mut ff, true);
            assert_eq!(dirty, [0, 0], "rewriting the same value marks nothing");
            comb[0] = 9;
            let (dirty, _) = run_event(stmt(), marks(), &mut comb, &mut ff, false);
            assert_eq!((comb[12], dirty), (9, [0, 0]), "no dirty words, no marks");
        }

        /// Of a store reaching past the watched bytes, only a change of
        /// those marks.
        #[test]
        fn an_event_comb_store_marks_only_for_the_bytes_read() {
            for nb in [1usize, 2, 4, 8, 16, 24] {
                for read in 1..=nb {
                    let marks = event_marks(vec![(32, 32 + read as u32, vec![(0, 1)])], Vec::new());
                    for changed in 0..nb {
                        let mut comb: Vec<u8> = (0..64).map(|x| x % 32 + 1).collect();
                        comb[32 + changed] ^= 0x90;
                        let stmt = copy(VarOffset::Comb(32), 0, nb * 8);
                        let (dirty, _) =
                            run_event(stmt, marks.clone(), &mut comb, &mut [0u8; 8], true);
                        assert_eq!(comb[..nb], comb[32..32 + nb]);
                        let want = [(changed < read) as u64, 0];
                        assert_eq!(dirty, want, "{nb} bytes, {read} read, {changed} changed");
                    }
                }
            }
        }

        /// A logged FF write marks the FF readers when the pushed value
        /// differs from the current slot, and still pushes either way.
        #[test]
        fn an_event_ff_push_marks_readers_when_the_value_differs() {
            let marks = || event_marks(Vec::new(), vec![(0, 1, vec![(0, 0b1000)])]);
            let stmt = || assign(VarOffset::Ff(0), 0);
            let mut ff = [3u8; 8];
            let mut comb = [0u8; 16];
            comb[0] = 4;
            let (dirty, log) = run_event(stmt(), marks(), &mut comb, &mut ff, true);
            assert_eq!(dirty, [0b1000, 0], "a differing push must mark");
            assert_eq!(log.narrow_count, 1);
            comb[0] = 3;
            let (dirty, log) = run_event(stmt(), marks(), &mut comb, &mut ff, true);
            assert_eq!(dirty, [0, 0], "pushing the current value marks nothing");
            assert_eq!(log.narrow_count, 1);
        }
    }
}
