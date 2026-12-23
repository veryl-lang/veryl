//! Cranelift codegen `impl ProtoExpression` block, sibling to the
//! IR-side impls in `crate::ir::expression`.  Kept here so the IR
//! layer holds no Cranelift imports.

use super::helpers::*;
use super::helpers::{WideOperandPair, wide_fn_addrs};
use super::runtime::{
    Context as CraneliftContext, HelperSig, alloc_wide_slot, call_helper_ret, call_helper_void,
};
use crate::ir::variable::native_bytes as calc_native_bytes;
use crate::ir::{Op, ProtoExpression, Value, index_may_exceed};
use crate::wide_ops;
use cranelift::codegen::ir::BlockArg;
use cranelift::prelude::Value as CraneliftValue;
use cranelift::prelude::types::{I32, I64, I128};
use cranelift::prelude::{FunctionBuilder, InstBuilder, IntCC, MemFlagsData};
use veryl_analyzer::value::ValueU64;

/// Replace a dynamic element read with the element type's default when the
/// runtime index was out of range.  `in_range` is `None` where the index
/// cannot leave the array, and the pair passes through untouched.
fn guard_out_of_range(
    context: &CraneliftContext,
    builder: &mut FunctionBuilder,
    in_range: Option<CraneliftValue>,
    width: usize,
    payload: CraneliftValue,
    mask_xz: Option<CraneliftValue>,
) -> (CraneliftValue, Option<CraneliftValue>) {
    let Some(cond) = in_range else {
        return (payload, mask_xz);
    };
    let zero = if builder.func.dfg.value_type(payload) == I128 {
        context.zero_128
    } else {
        context.zero
    };
    let payload = builder.ins().select(cond, payload, zero);
    let mask_xz = mask_xz.map(|m| {
        let ones = if builder.func.dfg.value_type(m) == I128 {
            iconst_128(builder, gen_mask_for_width(width))
        } else {
            builder.ins().iconst(I64, gen_mask_for_width(width) as i64)
        };
        builder.ins().select(cond, m, ones)
    });
    (payload, mask_xz)
}

fn finish_packed_read(
    context: &mut CraneliftContext,
    builder: &mut FunctionBuilder,
    planes: (CraneliftValue, Option<CraneliftValue>),
    position: (
        CraneliftValue,
        Option<CraneliftValue>,
        Option<CraneliftValue>,
    ),
    source_bits: usize,
    window: usize,
    wide_result: bool,
) -> (CraneliftValue, Option<CraneliftValue>) {
    let (mut payload, mut mask_xz) = planes;
    let (shift, in_range, padding) = position;
    if builder.func.dfg.value_type(payload) == I128 {
        payload = builder.ins().ireduce(I64, payload);
        mask_xz = mask_xz.map(|m| builder.ins().ireduce(I64, m));
    }
    let Some(padding) = padding else {
        let mask = gen_mask_for_width(window) as i64;
        payload = builder.ins().band_imm_u(payload, mask);
        mask_xz = mask_xz.map(|m| builder.ins().band_imm_u(m, mask));
        let (payload, mask_xz) =
            guard_out_of_range(context, builder, in_range, window, payload, mask_xz);
        return if wide_result {
            (
                builder.ins().uextend(I128, payload),
                mask_xz.map(|m| builder.ins().uextend(I128, m)),
            )
        } else {
            (payload, mask_xz)
        };
    };
    let full = builder.ins().iconst(I64, source_bits as i64);
    let zero = builder.ins().iconst(I64, 0);
    let inside = builder.ins().icmp(IntCC::UnsignedLessThan, shift, full);
    let available = builder.ins().isub(full, shift);
    let available = builder.ins().select(inside, available, zero);
    let limit = builder.ins().iconst(I64, window as i64);
    let short = builder
        .ins()
        .icmp(IntCC::UnsignedLessThan, available, limit);
    let count = builder.ins().select(short, available, limit);
    let ones = builder.ins().iconst(I64, -1);
    let high = builder.ins().ishl(ones, count);
    let low = builder.ins().bnot(high);
    let entire = builder
        .ins()
        .icmp_imm_s(IntCC::UnsignedGreaterThanOrEqual, count, 64);
    let low = builder.ins().select(entire, ones, low);
    let valid = builder.ins().ishl(low, padding);
    let valid = builder
        .ins()
        .band_imm_u(valid, gen_mask_for_width(window) as i64);
    payload = builder.ins().ishl(payload, padding);
    payload = builder.ins().band(payload, valid);
    mask_xz = if context.use_4state {
        let mask = mask_xz.unwrap_or(zero);
        let mask = builder.ins().ishl(mask, padding);
        let mask = builder.ins().band(mask, valid);
        let missing = builder
            .ins()
            .bxor_imm_u(valid, gen_mask_for_width(window) as i64);
        Some(builder.ins().bor(mask, missing))
    } else {
        None
    };
    (payload, mask_xz) = guard_out_of_range(context, builder, in_range, window, payload, mask_xz);
    if wide_result {
        (
            builder.ins().uextend(I128, payload),
            mask_xz.map(|m| builder.ins().uextend(I128, m)),
        )
    } else {
        (payload, mask_xz)
    }
}

/// Marshal one wide-binary operand into an `op_nb`-sized buffer.
/// `is_pointer` mirrors `returns_wide_pointer()`.  Pass-through is only safe
/// when the source allocation already spans `op_nb` and no sign extension is
/// needed; otherwise the value is copied into a fresh slot via
/// `wide_ops::wide_resize` (zero- or sign-extending).
#[allow(clippy::too_many_arguments)]
/// Dynamic element read of a wide variable whose window is WIDER than one
/// limb: `wide[idx * e +: w]`, `w > 64`, as `ceil(w / 64)` two-limb funnels
/// instead of an interpreter round trip through `BigUint`.
///
/// Assemble a dynamic field from bounded source loads and per-word defaults.
/// The result uses a register through 128 bits and storage above that width.
fn emit_wide_dynsel_read_multi(
    context: &mut CraneliftContext,
    builder: &mut FunctionBuilder,
    ptr: CraneliftValue,
    nb: usize,
    dyn_sel: &crate::ir::ProtoDynamicBitSelect,
    element_in_range: Option<CraneliftValue>,
) -> Option<(CraneliftValue, Option<CraneliftValue>)> {
    let source_bits = dyn_sel.elem_width.checked_mul(dyn_sel.num_elements)?;
    if dyn_sel.window > source_bits || nb < 8 || !nb.is_multiple_of(8) {
        return None;
    }
    let (shift, in_range, padding) = build_dynamic_select_shift_checked(dyn_sel, context, builder)?;
    let in_range = match (in_range, element_in_range) {
        (Some(a), Some(b)) => Some(builder.ins().band(a, b)),
        (a, b) => a.or(b),
    };
    let flags = MemFlagsData::trusted();
    let n_limbs = (nb / 8) as i64;
    let zero = builder.ins().iconst(I64, 0);
    let mut words = Vec::with_capacity(dyn_sel.window.div_ceil(64));
    for output_word in 0..dyn_sel.window.div_ceil(64) {
        let output_start = builder.ins().iconst(I64, (output_word * 64) as i64);
        let prefix = builder
            .ins()
            .icmp(IntCC::UnsignedGreaterThan, padding, output_start);
        let skip = builder.ins().isub(padding, output_start);
        let skip = builder.ins().select(prefix, skip, zero);
        let advance = builder.ins().isub(output_start, padding);
        let advance = builder.ins().select(prefix, zero, advance);
        let source_start = builder.ins().iadd(shift, advance);
        let word_idx = builder.ins().ushr_imm_s(source_start, 6);
        let bit_off = builder.ins().band_imm_s(source_start, 63);
        let c63 = builder.ins().iconst(I64, 63);
        let inv = builder.ins().isub(c63, bit_off);
        let limb = |builder: &mut FunctionBuilder, base, next| {
            let idx = builder.ins().iadd_imm_s(word_idx, next);
            let ok = builder
                .ins()
                .icmp_imm_s(IntCC::UnsignedLessThan, idx, n_limbs);
            let last = builder.ins().iconst(I64, n_limbs - 1);
            let clamped = builder.ins().select(ok, idx, last);
            let offset = builder.ins().ishl_imm_s(clamped, 3);
            let addr = builder.ins().iadd(base, offset);
            let raw = builder.ins().load(I64, flags, addr, 0);
            builder.ins().select(ok, raw, zero)
        };
        let funnel = |builder: &mut FunctionBuilder, base| {
            let lo = limb(builder, base, 0);
            let hi = limb(builder, base, 1);
            let lo = builder.ins().ushr(lo, bit_off);
            // Split the shift so an aligned source contributes no upper limb.
            let hi = builder.ins().ishl_imm_s(hi, 1);
            let hi = builder.ins().ishl(hi, inv);
            builder.ins().bor(lo, hi)
        };
        let payload = funnel(builder, ptr);
        let mask_xz = if context.use_4state {
            let base = builder.ins().iadd_imm_s(ptr, nb as i64);
            Some(funnel(builder, base))
        } else {
            None
        };
        let window = (dyn_sel.window - output_word * 64).min(64);
        let overlaps = builder
            .ins()
            .icmp_imm_u(IntCC::UnsignedLessThan, skip, window as i64);
        let valid = Some(match in_range {
            Some(c) => builder.ins().band(c, overlaps),
            None => overlaps,
        });
        words.push(finish_packed_read(
            context,
            builder,
            (payload, mask_xz),
            (
                source_start,
                valid,
                (dyn_sel.low_adjust != 0 || dyn_sel.window > dyn_sel.elem_width).then_some(skip),
            ),
            source_bits,
            window,
            false,
        ));
    }
    if dyn_sel.window <= 128 {
        let payload = builder.ins().iconcat(words[0].0, words[1].0);
        let mask_xz = if context.use_4state {
            Some(
                builder
                    .ins()
                    .iconcat(words[0].1.unwrap(), words[1].1.unwrap()),
            )
        } else {
            None
        };
        Some((payload, mask_xz))
    } else {
        let out_nb = calc_native_bytes(dyn_sel.window);
        let payload = alloc_wide_slot(builder, out_nb);
        let mask_xz = context.use_4state.then(|| alloc_wide_slot(builder, out_nb));
        for (i, (p, m)) in words.into_iter().enumerate() {
            builder.ins().store(flags, p, payload, (i * 8) as i32);
            if let Some(base) = mask_xz {
                builder.ins().store(flags, m.unwrap(), base, (i * 8) as i32);
            }
        }
        Some((payload, mask_xz))
    }
}

/// Kill switch for the wide-source dynamic-select JIT path
/// (`VERYL_WIDE_DYNSEL=0` falls back to the interpreter).
fn wide_dynsel_enabled() -> bool {
    use std::sync::OnceLock;
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var("VERYL_WIDE_DYNSEL").as_deref() != Ok("0"))
}

/// Compile-time shift amount of a wide shift's count operand, when it is
/// a plain 2-state constant (the case for concat/packed-lane assembly).
fn const_shift_amount(y: &ProtoExpression) -> Option<u64> {
    match y {
        ProtoExpression::Value {
            value: Value::U64(v),
            ..
        } if v.mask_xz == 0 => Some(v.payload),
        _ => None,
    }
}

pub(super) fn marshal_wide_operand(
    context: &mut CraneliftContext,
    builder: &mut FunctionBuilder,
    is_pointer: bool,
    payload: CraneliftValue,
    value_width: usize,
    op_nb: usize,
    signed: bool,
) -> CraneliftValue {
    if is_pointer {
        let src_nb = calc_native_bytes(value_width);
        let needs_resize =
            value_width > 0 && (src_nb != op_nb || (signed && value_width < op_nb * 8));
        if !needs_resize {
            return payload;
        }
        let slot = alloc_wide_zero(builder, op_nb);
        let info = wide_ops::pack_nb_width(src_nb, value_width) as u64 | ((signed as u64) << 32);
        let info_val = builder.ins().iconst(I64, info as i64);
        let nb_val = builder.ins().iconst(I32, op_nb as i64);
        call_helper_void(
            context,
            builder,
            HelperSig::BinaryOp,
            wide_fn_addrs::resize(),
            &[slot, payload, info_val, nb_val],
        );
        slot
    } else {
        let slot = alloc_wide_zero(builder, op_nb);
        builder
            .ins()
            .store(MemFlagsData::trusted(), payload, slot, 0);
        if signed && value_width > 0 && value_width < op_nb * 8 {
            // Sign-extend in place: wide_resize reads the sign bit first and
            // only reads words covered by value_width, so dst == src is fine.
            let src_nb = calc_native_bytes(value_width).max(8);
            let info = wide_ops::pack_nb_width(src_nb, value_width) as u64 | (1u64 << 32);
            let info_val = builder.ins().iconst(I64, info as i64);
            let nb_val = builder.ins().iconst(I32, op_nb as i64);
            call_helper_void(
                context,
                builder,
                HelperSig::BinaryOp,
                wide_fn_addrs::resize(),
                &[slot, slot, info_val, nb_val],
            );
        }
        slot
    }
}

/// Materialise a wide operand (payload or 4-state mask) as an `op_nb`-byte
/// pointer.  `is_ptr` must be `returns_wide_pointer`, not `is_wide_ptr(width)`:
/// a comparison/reduction/narrowing node can be wide-WIDTH yet build a scalar,
/// which must be force-stored — `ensure_wide_ptr_val`'s own `is_wide_ptr` guard
/// would otherwise leave it undereferenced as a bogus pointer.
fn wide_operand_as_ptr(
    builder: &mut FunctionBuilder,
    is_ptr: bool,
    x_width: usize,
    payload: CraneliftValue,
    op_nb: usize,
) -> CraneliftValue {
    if is_ptr {
        widen_wide_ptr(builder, payload, calc_native_bytes(x_width), op_nb)
    } else if is_wide_ptr(x_width) {
        let slot = alloc_wide_zero(builder, op_nb);
        builder
            .ins()
            .store(MemFlagsData::trusted(), payload, slot, 0);
        slot
    } else {
        ensure_wide_ptr_val(builder, payload, x_width, op_nb)
    }
}

/// Narrow a concat element to the I64 the placement shifts.  A ≤64-bit element
/// can still arrive as I128 (an unsized all-ones literal), whose high half
/// carries none of its bits.
fn concat_element_word(builder: &mut FunctionBuilder, v: CraneliftValue) -> CraneliftValue {
    let ty = builder.func.dfg.value_type(v);
    if ty == I64 {
        v
    } else if ty.bits() > 64 {
        builder.ins().ireduce(I64, v)
    } else {
        builder.ins().uextend(I64, v)
    }
}

/// The 64-bit words of a wider-than-64-bit concat element, least significant
/// first, the last confined to the element's width.
fn concat_element_words(
    builder: &mut FunctionBuilder,
    v: CraneliftValue,
    expr: &ProtoExpression,
    ew: usize,
) -> Vec<CraneliftValue> {
    let n = ew.div_ceil(64);
    let halves = (!returns_wide_pointer(expr)).then(|| builder.ins().isplit(v));
    let mut out = Vec::with_capacity(n);
    for k in 0..n {
        let word = match halves {
            None => builder
                .ins()
                .load(I64, MemFlagsData::trusted(), v, (k * 8) as i32),
            Some((lo, hi)) => [lo, hi][k],
        };
        let rest = ew - k * 64;
        out.push(if rest >= 64 {
            word
        } else {
            builder.ins().band_imm_u(word, ((1u64 << rest) - 1) as i64)
        });
    }
    out
}

/// Bring a concat element to the accumulator's type.  An element arrives at
/// its own expression's type, which is I128 whenever that expression evaluates
/// at a >64-bit operand's width — and `bor` of an I64 accumulator with an I128
/// element is CLIF x64 lowering cannot put in a register.
fn concat_element_for_acc(
    builder: &mut FunctionBuilder,
    v: CraneliftValue,
    wide: bool,
) -> CraneliftValue {
    if !wide {
        concat_element_word(builder, v)
    } else if builder.func.dfg.value_type(v) != I128 {
        builder.ins().uextend(I128, v)
    } else {
        v
    }
}

/// `{bit repeat n}` as one value: `0 - bit` fills every bit, masked to the
/// run.  `bit` is already widened to the accumulator type.
fn concat_bit_run(
    builder: &mut FunctionBuilder,
    bit: CraneliftValue,
    n: usize,
    wide: bool,
) -> CraneliftValue {
    let fill = builder.ins().ineg(bit);
    band_const(builder, fill, gen_mask_128(n), wide)
}

/// A repeated 1-bit element as one run, where the loop pays a shift and an OR
/// per bit.
fn push_concat_bit_run(
    builder: &mut FunctionBuilder,
    acc_payload: &mut CraneliftValue,
    acc_mask_xz: &mut Option<CraneliftValue>,
    elem_payload: CraneliftValue,
    elem_mask_xz: Option<CraneliftValue>,
    n: usize,
    wide: bool,
) {
    let run = concat_bit_run(builder, elem_payload, n, wide);
    let shifted = builder.ins().ishl_imm_u(*acc_payload, n as i64);
    *acc_payload = builder.ins().bor(shifted, run);
    if let Some(acc_xz) = *acc_mask_xz {
        let shifted = builder.ins().ishl_imm_u(acc_xz, n as i64);
        *acc_mask_xz = Some(match elem_mask_xz {
            Some(elem_xz) => {
                let xz_run = concat_bit_run(builder, elem_xz, n, wide);
                builder.ins().bor(shifted, xz_run)
            }
            None => shifted,
        });
    }
}

/// OR one concat element into the words it occupies, `pos` being its low bit in
/// the result.  Elements arrive masked to their own width, which is what lets
/// the shifted copies be OR-ed together.
fn place_concat_element(
    builder: &mut FunctionBuilder,
    words: &mut [Option<CraneliftValue>],
    v: CraneliftValue,
    pos: usize,
    elem_width: usize,
) {
    let (w, bit) = (pos / 64, pos % 64);
    // Callers check the elements tile `[0, width)`; dropping a stray placement
    // keeps a malformed one in bounds.
    if w >= words.len() {
        return;
    }
    let lo = if bit == 0 {
        v
    } else {
        builder.ins().ishl_imm_s(v, bit as i64)
    };
    words[w] = Some(match words[w] {
        None => lo,
        Some(acc) => builder.ins().bor(acc, lo),
    });
    if bit + elem_width > 64 && w + 1 < words.len() {
        let hi = builder.ins().ushr_imm_s(v, (64 - bit) as i64);
        words[w + 1] = Some(match words[w + 1] {
            None => hi,
            Some(acc) => builder.ins().bor(acc, hi),
        });
    }
}

impl ProtoExpression {
    pub fn can_build_binary(&self) -> bool {
        if let Some(ds) = super::selection::selected(self) {
            return ds.window > 0
                && ds.index_expr.width() <= 64
                && ds.index_expr.can_build_binary()
                && match self {
                    Self::DynamicVariable { index_expr, .. } => {
                        index_expr.width() <= 64 && index_expr.can_build_binary()
                    }
                    _ => true,
                };
        }
        match self {
            ProtoExpression::HierVariable(_)
            | ProtoExpression::StringBytes { .. }
            | ProtoExpression::String { .. } => false,
            ProtoExpression::Variable {
                dynamic_select,
                select,
                var_full_width,
                ..
            } => match dynamic_select {
                Some(dyn_sel) => {
                    let span = dyn_sel.storage_width();
                    // Narrow sources load into a register; wide (>128-bit)
                    // sources take the funnel-load path (no combined static
                    // select, span within the storage).  The window sets the
                    // result form: ≤64 a scalar, ≤128 an I128, wider a slot.
                    let ok_narrow = span <= 128;
                    let ok_wide = wide_dynsel_enabled()
                        && is_wide_ptr(*var_full_width)
                        && dyn_sel.window > 0
                        && select.is_none()
                        && span <= calc_native_bytes(*var_full_width) * 8;
                    // A window > 64 always takes the multi-limb emitter, so
                    // the kill switch must gate the `ok_narrow` route too.
                    (ok_narrow || ok_wide)
                        && (dyn_sel.window <= 64 || wide_dynsel_enabled())
                        && dyn_sel.index_expr.can_build_binary()
                }
                None => true,
            },
            ProtoExpression::Resize { x, .. } => x.can_build_binary(),
            ProtoExpression::Value { .. } => true,
            ProtoExpression::Unary { op, x, .. } => {
                x.can_build_binary()
                    && matches!(
                        op,
                        Op::Add
                            | Op::Sub
                            | Op::BitNot
                            | Op::BitAnd
                            | Op::BitNand
                            | Op::BitOr
                            | Op::BitNor
                            | Op::LogicNot
                            | Op::BitXor
                            | Op::BitXnor
                    )
            }
            ProtoExpression::Binary {
                x,
                op,
                y,
                expr_context,
                ..
            } => {
                x.can_build_binary()
                    && y.can_build_binary()
                    && matches!(
                        op,
                        Op::Add
                            | Op::Sub
                            | Op::Mul
                            | Op::Div
                            | Op::Rem
                            | Op::BitAnd
                            | Op::BitOr
                            | Op::BitXor
                            | Op::BitXnor
                            | Op::Eq
                            | Op::Ne
                            | Op::EqWildcard
                            | Op::NeWildcard
                            | Op::Greater
                            | Op::GreaterEq
                            | Op::Less
                            | Op::LessEq
                            | Op::LogicShiftL
                            | Op::LogicShiftR
                            | Op::ArithShiftL
                            | Op::ArithShiftR
                            | Op::Pow
                            | Op::LogicAnd
                            | Op::LogicOr
                    )
                    // Reject div/rem for width > 64 (not supported on all backends,
                    // and not implemented for wide values)
                    && !(matches!(op, Op::Div | Op::Rem) && expr_context.width > 64)
            }
            ProtoExpression::Concatenation { elements, .. } => {
                elements.iter().all(|(expr, _, _)| expr.can_build_binary())
            }
            ProtoExpression::Ternary {
                cond,
                true_expr,
                false_expr,
                width,
                ..
            } => {
                // The wide-ptr select copies branch buffers without sign-
                // filling a narrower signed branch; leave that rare shape
                // to the interpreter (the aot_c backend bails likewise).
                let both_signed = true_expr.expr_context().signed
                    && false_expr.expr_context().signed
                    && true_expr.width() > 0
                    && false_expr.width() > 0;
                let needs_sign_fill = is_wide_ptr(*width)
                    && both_signed
                    && (true_expr.width() < *width || false_expr.width() < *width);
                !needs_sign_fill
                    && cond.can_build_binary()
                    && true_expr.can_build_binary()
                    && false_expr.can_build_binary()
            }
            ProtoExpression::DynamicVariable {
                index_expr,
                dynamic_select,
                ..
            } => {
                let dyn_ok = match dynamic_select {
                    Some(dyn_sel) => {
                        dyn_sel.storage_width() <= 128 && dyn_sel.index_expr.can_build_binary()
                    }
                    None => true,
                };
                dyn_ok && index_expr.can_build_binary()
            }
        }
    }
    pub fn build_binary(
        &self,
        context: &mut CraneliftContext,
        builder: &mut FunctionBuilder,
    ) -> Option<(CraneliftValue, Option<CraneliftValue>)> {
        self.build_binary_inner(context, builder, false)
    }

    /// Like `build_binary`, but skips the producer-side width mask on the
    /// root width-growing op.  Only the root op is affected — operand
    /// recursion still masks.  Safe only when the consumer re-masks to
    /// dst_width (plain store); see `ProtoAssignStatement::build_binary`.
    pub fn build_binary_root(
        &self,
        context: &mut CraneliftContext,
        builder: &mut FunctionBuilder,
    ) -> Option<(CraneliftValue, Option<CraneliftValue>)> {
        self.build_binary_inner(context, builder, true)
    }

    /// `x && y` / `x || y` with a costly `y`, as branches: an operand runs
    /// only when the ones before it did not decide the result.  `None` when
    /// this shape does not apply.
    #[allow(clippy::type_complexity)]
    fn build_short_circuit(
        &self,
        context: &mut CraneliftContext,
        builder: &mut FunctionBuilder,
    ) -> Option<Option<(CraneliftValue, Option<CraneliftValue>)>> {
        let ProtoExpression::Binary {
            x,
            op,
            y,
            width,
            expr_context,
        } = self
        else {
            return None;
        };
        // A wide result is passed around as a pointer to its bytes.
        if *width > 64
            || expr_context.width > 64
            || logic_op(*op, x, y).is_none()
            || !crate::backend::native::enabled()
            || context.use_4state
            || x.width() > 64
            || y.width() > 64
            || short_circuit_cost(y) < short_circuit_min_cost()
        {
            return None;
        }
        // Loads under a branch do not dominate what follows it, so every
        // block the conditions open starts from the cache as it is here.
        // The operands are loaded first: the branches then skip only the
        // arithmetic, and the values stay reusable past the join.
        preload_leaves(self, context, builder);
        let cache = context.load_cache.clone();
        let t = builder.create_block();
        let f = builder.create_block();
        let join = builder.create_block();
        builder.append_block_param(join, I64);
        let ok = build_cond(self, t, f, &cache, context, builder);
        context.load_cache = cache;
        ok?;
        builder.switch_to_block(t);
        let one = builder.ins().iconst(I64, 1);
        builder.ins().jump(join, &[BlockArg::Value(one)]);
        builder.switch_to_block(f);
        let zero = builder.ins().iconst(I64, 0);
        builder.ins().jump(join, &[BlockArg::Value(zero)]);
        builder.switch_to_block(join);
        Some(Some((builder.block_params(join)[0], None)))
    }

    fn build_binary_inner(
        &self,
        context: &mut CraneliftContext,
        builder: &mut FunctionBuilder,
        skip_root_mask: bool,
    ) -> Option<(CraneliftValue, Option<CraneliftValue>)> {
        if super::selection::selected(self).is_some() {
            return super::selection::read(self, context, builder);
        }
        if let Some(r) = self.build_short_circuit(context, builder) {
            return r;
        }
        match self {
            ProtoExpression::HierVariable(_)
            | ProtoExpression::StringBytes { .. }
            | ProtoExpression::String { .. } => None,
            ProtoExpression::Variable {
                var_offset,
                dynamic_select,
                width,
                var_full_width,
                select,
                ..
            } => {
                if let Some(ds) = dynamic_select
                    && ds.window > 64
                {
                    if !wide_dynsel_enabled() || select.is_some() {
                        return None;
                    }
                    let base = if var_offset.is_ff() {
                        context.ff_values
                    } else {
                        context.comb_values
                    };
                    let ptr = builder.ins().iadd_imm_s(base, var_offset.raw() as i64);
                    return emit_wide_dynsel_read_multi(
                        context,
                        builder,
                        ptr,
                        calc_native_bytes(*var_full_width),
                        ds,
                        None,
                    );
                }
                // Wide path: >128-bit variable → return memory pointer
                if is_wide_ptr(*var_full_width) {
                    let nb = calc_native_bytes(*var_full_width);
                    let base_addr = if var_offset.is_ff() {
                        context.ff_values
                    } else {
                        context.comb_values
                    };
                    let ptr = builder.ins().iadd_imm_s(base_addr, var_offset.raw() as i64);

                    // Static bit-select of a wide value; the result form matches
                    // `is_wide_ptr(width)` (see `emit_wide_bit_select_read`).  A
                    // dynamic bit-select on a wide value stays on the
                    // interpreter (rare).
                    if let Some((beg, end)) = *select {
                        if dynamic_select.is_none() {
                            use super::helpers::emit_wide_bit_select_read;
                            let read = |builder: &mut FunctionBuilder, base| {
                                emit_wide_bit_select_read(
                                    builder,
                                    base,
                                    *var_full_width,
                                    beg,
                                    end,
                                    *width,
                                )
                            };
                            let payload = read(builder, ptr);
                            let mask_xz = if context.use_4state {
                                let mask_base = builder.ins().iadd_imm_s(ptr, nb as i64);
                                Some(read(builder, mask_base))
                            } else {
                                None
                            };
                            return Some((payload, mask_xz));
                        }
                        // Static + dynamic select combined: interpreter-only.
                        return None;
                    }
                    if let Some(dyn_sel) = dynamic_select {
                        // Dynamic element read from a wide variable: funnel
                        // load of two limbs at the runtime bit offset.  The
                        // window is ≤ 64 after multi-word dispatch, so
                        // the result is a narrow register — this keeps the
                        // packed-lane muxes (`bus[idx*w +: w]` on a >128-bit
                        // bus) out of the interpreter.
                        if dyn_sel.storage_width() > nb * 8 {
                            return None;
                        }
                        let (shift, in_range, padding) =
                            build_dynamic_select_shift_checked(dyn_sel, context, builder)?;
                        let n_limbs = (nb / 8) as i64;
                        let word_idx = builder.ins().ushr_imm_s(shift, 6);
                        let bit_off = builder.ins().band_imm_s(shift, 63);
                        let mask = gen_mask_for_width(dyn_sel.window) as u64;
                        let read_plane = |builder: &mut FunctionBuilder, base: CraneliftValue| {
                            let flags = MemFlagsData::trusted();
                            let byte_off = builder.ins().ishl_imm_s(word_idx, 3);
                            let lo_addr = builder.ins().iadd(base, byte_off);
                            let lo = builder.ins().load(I64, flags, lo_addr, 0);
                            // The next limb feeds the funnel only when it
                            // exists; the load address is clamped so the
                            // last-limb case stays in bounds.
                            let idx1 = builder.ins().iadd_imm_s(word_idx, 1);
                            let hi_ok =
                                builder
                                    .ins()
                                    .icmp_imm_s(IntCC::UnsignedLessThan, idx1, n_limbs);
                            let last = builder.ins().iconst(I64, n_limbs - 1);
                            let idx1c = builder.ins().select(hi_ok, idx1, last);
                            let hi_off = builder.ins().ishl_imm_s(idx1c, 3);
                            let hi_addr = builder.ins().iadd(base, hi_off);
                            let hi_raw = builder.ins().load(I64, flags, hi_addr, 0);
                            let zero = builder.ins().iconst(I64, 0);
                            let hi = builder.ins().select(hi_ok, hi_raw, zero);
                            let lo_sh = builder.ins().ushr(lo, bit_off);
                            // (hi << 1) << (63 - bit_off) == hi << (64 -
                            // bit_off), and contributes 0 at bit_off == 0
                            // (a plain 64-bit shift would wrap).
                            let hi1 = builder.ins().ishl_imm_s(hi, 1);
                            let c63 = builder.ins().iconst(I64, 63);
                            let inv = builder.ins().isub(c63, bit_off);
                            let hi_sh = builder.ins().ishl(hi1, inv);
                            let r = builder.ins().bor(lo_sh, hi_sh);
                            band_const(builder, r, mask as u128, false)
                        };
                        let payload = read_plane(builder, ptr);
                        let mask_xz = if context.use_4state {
                            let mask_base = builder.ins().iadd_imm_s(ptr, nb as i64);
                            Some(read_plane(builder, mask_base))
                        } else {
                            None
                        };
                        return Some(finish_packed_read(
                            context,
                            builder,
                            (payload, mask_xz),
                            (
                                shift,
                                in_range,
                                (dyn_sel.low_adjust != 0 || dyn_sel.window > dyn_sel.elem_width)
                                    .then_some(padding),
                            ),
                            *var_full_width,
                            dyn_sel.window,
                            false,
                        ));
                    }

                    let mask_xz = if context.use_4state {
                        Some(builder.ins().iadd_imm_s(ptr, nb as i64))
                    } else {
                        None
                    };

                    return Some((ptr, mask_xz));
                }

                // See `var_full_width` doc: `nb` must match the variable's
                // true storage size, not the select range.
                let read_width = if let Some(dyn_sel) = dynamic_select {
                    std::cmp::max(*var_full_width, dyn_sel.storage_width())
                } else {
                    match select {
                        Some((beg, _)) => {
                            std::cmp::max(*var_full_width, std::cmp::max(*width, *beg + 1))
                        }
                        None => std::cmp::max(*var_full_width, *width),
                    }
                };
                let nb = calc_native_bytes(read_width);
                let offset = var_offset.raw() as i32;
                let cache_key = *var_offset;
                let wide = read_width > 64;

                // Load CSE: reuse previously loaded values for the same address.
                // When the cached value's cranelift type differs from what a
                // fresh load of size `nb` would produce (e.g. I128 cached but
                // narrow select wants I64), coerce it so downstream wide /
                // non-wide code sees consistent types.
                let local = match var_offset {
                    crate::ir::VarOffset::Comb(o) if nb <= 8 => context.locals.get(o).copied(),
                    _ => None,
                };
                let (mut payload, mut mask_xz) = if let Some(var) = local {
                    (builder.use_var(var), None)
                } else if !context.disable_load_cache
                    && let Some(&(cached_payload, cached_mask_xz)) =
                        context.load_cache.get(&cache_key)
                {
                    let cached_ty = builder.func.dfg.value_type(cached_payload);
                    let want_wide = nb == 16;
                    let cached_wide = cached_ty == I128;

                    let (p, m) = if cached_wide && !want_wide {
                        let p = builder.ins().ireduce(I64, cached_payload);
                        let m = cached_mask_xz.map(|v| builder.ins().ireduce(I64, v));
                        (p, m)
                    } else if !cached_wide && want_wide {
                        let p = builder.ins().uextend(I128, cached_payload);
                        let m = cached_mask_xz.map(|v| builder.ins().uextend(I128, v));
                        (p, m)
                    } else {
                        (cached_payload, cached_mask_xz)
                    };

                    // No I32 mask: cached payload is the `fwd` value from
                    // ProtoAssignStatement::build_binary, which is already
                    // band_const'd to dst_width when dst_width < 64.  The
                    // fresh-load path below uses uextend from a 32-bit
                    // load, which also leaves upper 32 bits = 0.
                    (p, m)
                } else {
                    let load_mem_flag = MemFlagsData::trusted();

                    let base_addr = if var_offset.is_ff() {
                        context.ff_values
                    } else {
                        context.comb_values
                    };

                    // Use Cranelift's fused load-and-zero-extend opcodes
                    // (uload8/uload16/uload32) so a width-1 read lowers to
                    // a single x86 movzbq instead of load.i8 + uextend.i64
                    // generating two movzbq instructions (the second is a
                    // redundant register-to-register zero-extend).
                    let payload = match nb {
                        16 => builder.ins().load(I128, load_mem_flag, base_addr, offset),
                        8 => builder.ins().load(I64, load_mem_flag, base_addr, offset),
                        4 => builder.ins().uload32(load_mem_flag, base_addr, offset),
                        2 => builder.ins().uload16(I64, load_mem_flag, base_addr, offset),
                        1 => builder.ins().uload8(I64, load_mem_flag, base_addr, offset),
                        _ => unreachable!("variable load: nb={nb}"),
                    };
                    let mask_xz = if context.use_4state {
                        let mask_xz_offset = offset + nb as i32;
                        let mask_xz = match nb {
                            16 => {
                                builder
                                    .ins()
                                    .load(I128, load_mem_flag, base_addr, mask_xz_offset)
                            }
                            8 => builder
                                .ins()
                                .load(I64, load_mem_flag, base_addr, mask_xz_offset),
                            4 => builder
                                .ins()
                                .uload32(load_mem_flag, base_addr, mask_xz_offset),
                            2 => {
                                builder
                                    .ins()
                                    .uload16(I64, load_mem_flag, base_addr, mask_xz_offset)
                            }
                            1 => {
                                builder
                                    .ins()
                                    .uload8(I64, load_mem_flag, base_addr, mask_xz_offset)
                            }
                            _ => unreachable!("variable mask_xz load: nb={nb}"),
                        };
                        Some(mask_xz)
                    } else {
                        None
                    };

                    context.load_cache.insert(cache_key, (payload, mask_xz));
                    (payload, mask_xz)
                };

                if let Some(dyn_sel) = dynamic_select {
                    let (shift, in_range, padding) =
                        build_dynamic_select_shift_checked(dyn_sel, context, builder)?;
                    payload = builder.ins().ushr(payload, shift);
                    mask_xz = mask_xz.map(|m| builder.ins().ushr(m, shift));
                    return Some(finish_packed_read(
                        context,
                        builder,
                        (payload, mask_xz),
                        (
                            shift,
                            in_range,
                            (dyn_sel.low_adjust != 0 || dyn_sel.window > dyn_sel.elem_width)
                                .then_some(padding),
                        ),
                        *var_full_width,
                        dyn_sel.window,
                        false,
                    ));
                } else if let Some((beg, end)) = select {
                    let select_width = beg - end + 1;

                    if wide {
                        let mask = gen_mask_128(select_width);
                        if *end != 0 {
                            payload = builder.ins().ushr_imm_u(payload, *end as i64);
                        }
                        payload = apply_mask_128(builder, payload, mask);

                        if context.use_4state {
                            let mxz = mask_xz.unwrap();
                            let mxz = if *end != 0 {
                                builder.ins().ushr_imm_u(mxz, *end as i64)
                            } else {
                                mxz
                            };
                            mask_xz = Some(apply_mask_128(builder, mxz, mask));
                        }

                        // Match the cranelift value type to the reported
                        // expression width (see dynamic_select branch).
                        if select_width <= 64 {
                            payload = builder.ins().ireduce(I64, payload);
                            if let Some(mxz) = mask_xz {
                                mask_xz = Some(builder.ins().ireduce(I64, mxz));
                            }
                        }
                    } else {
                        let mask = ValueU64::gen_mask(select_width);
                        if *end != 0 {
                            payload = builder.ins().ushr_imm_u(payload, *end as i64);
                        }
                        payload = builder.ins().band_imm_u(payload, mask as i64);

                        if context.use_4state {
                            let mxz = mask_xz.unwrap();
                            let mxz = if *end != 0 {
                                builder.ins().ushr_imm_u(mxz, *end as i64)
                            } else {
                                mxz
                            };
                            mask_xz = Some(builder.ins().band_imm_u(mxz, mask as i64));
                        }
                    }
                }

                Some((payload, mask_xz))
            }
            ProtoExpression::Value {
                value,
                width,
                expr_context,
            } => {
                // Materialize the unsized all_bit sentinel (Value width == 0)
                // by replicating its 1-bit pattern across the context width;
                // otherwise `x == '1` would compare against integer 1
                // instead of the all-ones fill.
                let (payload_bit, mask_xz_bit, is_all_bit) = match value {
                    Value::U64(x) if x.width == 0 => (x.payload != 0, x.mask_xz != 0, true),
                    _ => (false, false, false),
                };
                if is_all_bit {
                    let target = std::cmp::max(expr_context.width, *width);
                    if is_wide_ptr(target) {
                        let nb = calc_native_bytes(target);
                        let count = nb / 8;
                        // Fill to the TARGET WIDTH, not to the whole
                        // allocation: `calc_native_bytes(196)` is 32, and a
                        // 256-bit fill made `a == '1` false because `a`'s own
                        // bits 196..255 are zero.  The <=128 path below masks
                        // with `gen_mask_for_width`, which is why only the
                        // wide one was wrong.
                        let digits = |set: bool| -> Vec<u64> {
                            if !set {
                                return vec![0u64; count];
                            }
                            let mut v = vec![u64::MAX; count];
                            let rem = target % 64;
                            if rem != 0 {
                                v[target / 64] = (1u64 << rem) - 1;
                                for w in v.iter_mut().skip(target / 64 + 1) {
                                    *w = 0;
                                }
                            } else {
                                for w in v.iter_mut().skip(target / 64) {
                                    *w = 0;
                                }
                            }
                            v
                        };
                        let payload = emit_wide_const(builder, &digits(payload_bit), nb);
                        let mask_xz = if context.use_4state {
                            Some(emit_wide_const(builder, &digits(mask_xz_bit), nb))
                        } else {
                            None
                        };
                        return Some((payload, mask_xz));
                    }
                    let filled_mask = gen_mask_for_width(target);
                    let payload_val = if payload_bit { filled_mask } else { 0 };
                    let mask_xz_val = if mask_xz_bit { filled_mask } else { 0 };
                    if target > 64 {
                        let payload = iconst_128(builder, payload_val);
                        let mask_xz = if context.use_4state {
                            Some(iconst_128(builder, mask_xz_val))
                        } else {
                            None
                        };
                        return Some((payload, mask_xz));
                    }
                    let payload = builder.ins().iconst(I64, payload_val as i64);
                    let mask_xz = if context.use_4state {
                        Some(builder.ins().iconst(I64, mask_xz_val as i64))
                    } else {
                        None
                    };
                    return Some((payload, mask_xz));
                }

                // `air::Factor::Value` sources `width` from the expression's
                // type and `value` from the comptime evaluation, which carries
                // the surrounding context's width.  Callers size operands from
                // `width` alone, so an over-wide BigUint would reach an I64
                // slot as an I128 constant.
                let narrowed;
                let value = if matches!(value, Value::BigUint(_)) && value.width() > *width {
                    let mut v = value.clone();
                    v.trunc(*width);
                    narrowed = v;
                    &narrowed
                } else {
                    value
                };

                // If expression width is >128, always return a wide pointer
                // to ensure consistency with is_wide_ptr() checks in callers.
                if is_wide_ptr(*width) {
                    let nb = calc_native_bytes(*width);
                    let (payload_digits, mask_digits): (Vec<u64>, Vec<u64>) = match value {
                        Value::U64(x) => (vec![x.payload], vec![x.mask_xz]),
                        Value::BigUint(x) => (x.payload.to_u64_digits(), x.mask_xz.to_u64_digits()),
                    };
                    let payload = emit_wide_const(builder, &payload_digits, nb);
                    let mask_xz = if context.use_4state {
                        Some(emit_wide_const(builder, &mask_digits, nb))
                    } else {
                        None
                    };
                    return Some((payload, mask_xz));
                }

                match value {
                    Value::U64(x) => {
                        let payload = x.payload as i64;
                        let payload = builder.ins().iconst(I64, payload);

                        let mask_xz = if context.use_4state {
                            let mask_xz = x.mask_xz as i64;
                            let mask_xz = builder.ins().iconst(I64, mask_xz);
                            Some(mask_xz)
                        } else {
                            None
                        };
                        Some((payload, mask_xz))
                    }
                    Value::BigUint(x) => {
                        // Use expression width (not BigUint x.width) for consistency
                        // with is_wide_ptr() checks in callers.
                        if is_wide_ptr(*width) {
                            let nb = calc_native_bytes(*width);
                            let payload_digits = x.payload.to_u64_digits();
                            let payload = emit_wide_const(builder, &payload_digits, nb);

                            let mask_xz = if context.use_4state {
                                let mask_digits = x.mask_xz.to_u64_digits();
                                Some(emit_wide_const(builder, &mask_digits, nb))
                            } else {
                                None
                            };
                            return Some((payload, mask_xz));
                        }
                        let payload = x.payload_u128();
                        let payload = iconst_128(builder, payload);

                        let mask_xz = if context.use_4state {
                            let mask_xz = x.mask_xz_u128();
                            let mask_xz = iconst_128(builder, mask_xz);
                            Some(mask_xz)
                        } else {
                            None
                        };
                        Some((payload, mask_xz))
                    }
                }
            }
            ProtoExpression::Resize {
                x,
                width,
                sign_extend,
                ..
            } => {
                let (payload, mask_xz) = x.build_binary(context, builder)?;
                let src_width = x.materialized_width();
                let is_pointer = returns_wide_pointer(x);
                if is_pointer || is_wide_ptr(*width) {
                    let src_nb = calc_native_bytes(src_width).max(8);
                    let dst_nb = calc_native_bytes(*width).max(8);
                    let resize =
                        |builder: &mut FunctionBuilder, context: &mut CraneliftContext, value| {
                            let src =
                                wide_operand_as_ptr(builder, is_pointer, src_width, value, src_nb);
                            let dst = alloc_wide_zero(builder, dst_nb);
                            let info = wide_ops::pack_nb_width(src_nb, src_width) as u64
                                | ((*sign_extend as u64) << 32);
                            let info = builder.ins().iconst(I64, info as i64);
                            let nb = builder.ins().iconst(I32, dst_nb as i64);
                            call_helper_void(
                                context,
                                builder,
                                HelperSig::BinaryOp,
                                wide_fn_addrs::resize(),
                                &[dst, src, info, nb],
                            );
                            emit_wide_apply_mask(context, builder, dst, dst_nb, *width);
                            if is_wide_ptr(*width) {
                                dst
                            } else {
                                let ty = if *width > 64 { I128 } else { I64 };
                                builder.ins().load(ty, MemFlagsData::trusted(), dst, 0)
                            }
                        };
                    let payload = resize(builder, context, payload);
                    let mask_xz = mask_xz.map(|v| resize(builder, context, v));
                    return Some((payload, mask_xz));
                }
                // Mask before extension: children may leave arithmetic carry
                // bits outside their declared width. Preserve the same bits in
                // payload and X/Z mask, including Z's set payload bit.
                let source_wide = builder.func.dfg.value_type(payload) == I128;
                let source_mask = gen_mask_for_width(src_width);
                let mut payload = band_const(builder, payload, source_mask, source_wide);
                let mut mask_xz = mask_xz.map(|v| band_const(builder, v, source_mask, source_wide));
                if *sign_extend && src_width > 0 && src_width < *width {
                    (payload, mask_xz) = expand_sign(*width, src_width, payload, mask_xz, builder);
                }
                let resize = |builder: &mut FunctionBuilder, value| {
                    let ty = if *width > 64 { I128 } else { I64 };
                    let actual = builder.func.dfg.value_type(value);
                    let value = if actual.bits() > ty.bits() {
                        builder.ins().ireduce(ty, value)
                    } else if actual.bits() < ty.bits() {
                        builder.ins().uextend(ty, value)
                    } else {
                        value
                    };
                    band_const(builder, value, gen_mask_for_width(*width), *width > 64)
                };
                let payload = resize(builder, payload);
                let mask_xz = mask_xz.map(|v| resize(builder, v));
                Some((payload, mask_xz))
            }
            ProtoExpression::Unary {
                op,
                x,
                expr_context,
                ..
            } => {
                // A reduction is one bit however wide the node's context says:
                // that width belongs to the consumer.  Down the wide path the
                // operand's `native_bytes` is under a limb, so the helpers
                // reduce over ZERO limbs and always answer 0.
                let reduction = matches!(
                    op,
                    Op::BitAnd
                        | Op::BitNand
                        | Op::BitOr
                        | Op::BitNor
                        | Op::LogicNot
                        | Op::BitXor
                        | Op::BitXnor
                );
                let width = if reduction { 1 } else { expr_context.width };

                // Wide path for >128-bit unary operations
                if is_wide_ptr(width) || is_wide_ptr(x.width()) {
                    return self.build_binary_wide_unary(context, builder);
                }

                let (mut x_payload, mut x_mask_xz) = x.build_binary(context, builder)?;

                let wide = width > 64;
                let x_wide = x.width() > 64;
                if expr_context.signed && !reduction {
                    (x_payload, x_mask_xz) =
                        expand_sign(width, x.width(), x_payload, x_mask_xz, builder);
                } else if wide && builder.func.dfg.value_type(x_payload) != I128 {
                    // Wide unary helpers build I128 constants; widen narrow
                    // payloads so `op(I64, I128)` doesn't panic at lowering.
                    x_payload = builder.ins().uextend(I128, x_payload);
                    if let Some(m) = x_mask_xz
                        && builder.func.dfg.value_type(m) != I128
                    {
                        x_mask_xz = Some(builder.ins().uextend(I128, m));
                    }
                }

                let payload = match op {
                    Op::Add => x_payload,
                    Op::Sub => {
                        let mask = gen_mask_for_width(width);
                        let x0 = bxor_const(builder, x_payload, mask, wide);
                        let neg = iadd_const(builder, x0, 1, wide);
                        // Mask off the carry into bit `width`: `-0` = `~0 + 1`
                        // sets it, breaking the "no bits ≥ width" invariant — as
                        // a shift count `x << -0` would then shift by `2^width`.
                        band_const(builder, neg, mask, wide)
                    }
                    Op::BitNot => {
                        let mask = gen_mask_for_width(width);
                        bxor_const(builder, x_payload, mask, wide)
                    }
                    Op::BitAnd => {
                        let mask = gen_mask_for_width(x.width());
                        let ret = icmp_const(builder, IntCC::Equal, x_payload, mask, x_wide);
                        builder.ins().uextend(I64, ret)
                    }
                    Op::BitNand => {
                        let mask = gen_mask_for_width(x.width());
                        let ret = icmp_const(builder, IntCC::NotEqual, x_payload, mask, x_wide);
                        builder.ins().uextend(I64, ret)
                    }
                    Op::BitOr => {
                        let ret = icmp_const(builder, IntCC::NotEqual, x_payload, 0, x_wide);
                        builder.ins().uextend(I64, ret)
                    }
                    Op::BitNor | Op::LogicNot => {
                        let ret = icmp_const(builder, IntCC::Equal, x_payload, 0, x_wide);
                        builder.ins().uextend(I64, ret)
                    }
                    Op::BitXor => {
                        if x_wide {
                            // I128 popcnt: split into two I64 halves, popcnt each, add
                            let (lo, hi) = builder.ins().isplit(x_payload);
                            let p_lo = builder.ins().popcnt(lo);
                            let p_hi = builder.ins().popcnt(hi);
                            let total = builder.ins().iadd(p_lo, p_hi);
                            builder.ins().urem_imm_u(total, 2)
                        } else {
                            let x0 = builder.ins().popcnt(x_payload);
                            builder.ins().urem_imm_u(x0, 2)
                        }
                    }
                    Op::BitXnor => {
                        // Reduction XNOR is 1 iff the popcount is EVEN (the
                        // complement of reduction XOR), not iff it is zero.
                        if x_wide {
                            let (lo, hi) = builder.ins().isplit(x_payload);
                            let p_lo = builder.ins().popcnt(lo);
                            let p_hi = builder.ins().popcnt(hi);
                            let total = builder.ins().iadd(p_lo, p_hi);
                            let parity = builder.ins().urem_imm_u(total, 2);
                            builder.ins().bxor_imm_u(parity, 1)
                        } else {
                            let x0 = builder.ins().popcnt(x_payload);
                            let parity = builder.ins().urem_imm_u(x0, 2);
                            builder.ins().bxor_imm_u(parity, 1)
                        }
                    }
                    _ => return None,
                };

                match op {
                    Op::Add => {
                        if let Some(x_mask_xz) = x_mask_xz {
                            Some((payload, Some(x_mask_xz)))
                        } else {
                            Some((payload, None))
                        }
                    }
                    Op::Sub => {
                        if let Some(x_mask_xz) = x_mask_xz {
                            let mask = iconst_for_width(builder, gen_mask_for_width(width), wide);
                            let is_xz = icmp_const(builder, IntCC::NotEqual, x_mask_xz, 0, wide);
                            let z = zero_for_width(context, builder, width);

                            let payload = builder.ins().select(is_xz, z, payload);
                            let mask_xz = builder.ins().select(is_xz, mask, z);
                            Some((payload, Some(mask_xz)))
                        } else {
                            Some((payload, None))
                        }
                    }
                    Op::BitNot => {
                        if let Some(x_mask_xz) = x_mask_xz {
                            let mask = gen_mask_for_width(width);
                            let x0 = bxor_const(builder, x_mask_xz, mask, wide);
                            let payload = builder.ins().band(payload, x0);

                            Some((payload, Some(x_mask_xz)))
                        } else {
                            Some((payload, None))
                        }
                    }
                    Op::BitAnd | Op::BitNand | Op::BitOr | Op::BitNor | Op::LogicNot => {
                        if let Some(x_mask_xz) = x_mask_xz {
                            let mask = gen_mask_for_width(x.width());

                            let (is_one, is_zero, is_x) = match op {
                                Op::BitAnd => {
                                    let x0 = builder.ins().bor(x_payload, x_mask_xz);
                                    let x1 = icmp_const(builder, IntCC::NotEqual, x0, mask, x_wide);
                                    let is_zero = x1;
                                    let is_x =
                                        icmp_const(builder, IntCC::NotEqual, x_mask_xz, 0, x_wide);
                                    (None, Some(is_zero), is_x)
                                }
                                Op::BitNand => {
                                    let x0 = builder.ins().bor(x_payload, x_mask_xz);
                                    let x1 = icmp_const(builder, IntCC::NotEqual, x0, mask, x_wide);
                                    let is_one = x1;
                                    let is_x =
                                        icmp_const(builder, IntCC::NotEqual, x_mask_xz, 0, x_wide);
                                    (Some(is_one), None, is_x)
                                }
                                Op::BitOr => {
                                    let x0 = bxor_const(builder, x_mask_xz, mask, x_wide);
                                    let x1 = builder.ins().band(x_payload, x0);
                                    let x2 = icmp_const(builder, IntCC::NotEqual, x1, 0, x_wide);
                                    let is_one = x2;
                                    let is_x =
                                        icmp_const(builder, IntCC::NotEqual, x_mask_xz, 0, x_wide);
                                    (Some(is_one), None, is_x)
                                }
                                Op::BitNor | Op::LogicNot => {
                                    let x0 = bxor_const(builder, x_mask_xz, mask, x_wide);
                                    let x1 = builder.ins().band(x_payload, x0);
                                    let x2 = icmp_const(builder, IntCC::NotEqual, x1, 0, x_wide);
                                    let is_zero = x2;
                                    let is_x =
                                        icmp_const(builder, IntCC::NotEqual, x_mask_xz, 0, x_wide);
                                    (None, Some(is_zero), is_x)
                                }
                                _ => unreachable!(),
                            };

                            if let Some(is_one) = is_one {
                                let one = builder.ins().iconst(I64, 1);
                                let payload = builder.ins().select(is_one, one, context.zero);

                                let x1 = builder.ins().bnot(is_one);
                                let x2 = builder.ins().band(x1, is_x);
                                let mask_xz = builder.ins().select(x2, one, context.zero);

                                Some((payload, Some(mask_xz)))
                            } else if let Some(is_zero) = is_zero {
                                let one = builder.ins().iconst(I64, 1);
                                let x0 = builder.ins().bor(is_zero, is_x);
                                let payload = builder.ins().select(x0, context.zero, one);

                                let x1 = builder.ins().bnot(is_zero);
                                let x2 = builder.ins().band(x1, is_x);
                                let mask_xz = builder.ins().select(x2, one, context.zero);

                                Some((payload, Some(mask_xz)))
                            } else {
                                unreachable!();
                            }
                        } else {
                            Some((payload, None))
                        }
                    }
                    Op::BitXor | Op::BitXnor => {
                        if let Some(x_mask_xz) = x_mask_xz {
                            let mask = builder.ins().iconst(I64, 1);
                            let is_xz = icmp_const(builder, IntCC::NotEqual, x_mask_xz, 0, x_wide);

                            let payload = builder.ins().select(is_xz, context.zero, payload);
                            let mask_xz = builder.ins().select(is_xz, mask, context.zero);
                            Some((payload, Some(mask_xz)))
                        } else {
                            Some((payload, None))
                        }
                    }
                    _ => unreachable!(),
                }
            }
            ProtoExpression::Binary {
                x,
                op,
                y,
                expr_context,
                ..
            } => {
                // Wide path for >128-bit binary operations
                let needs_wide_ptr = is_wide_ptr(expr_context.width)
                    || is_wide_ptr(x.width())
                    || is_wide_ptr(y.width());
                if needs_wide_ptr {
                    return self.build_binary_wide_binary(context, builder);
                }

                let (mut x_payload, mut x_mask_xz) = x.build_binary(context, builder)?;
                let (mut y_payload, mut y_mask_xz) = y.build_binary(context, builder)?;

                let signed =
                    expr_context.binary_operand_signed(*op, x.expr_context(), y.expr_context());
                let wide = expr_context.width > 64;
                let mut x_wide = x.width() > 64;
                let mut y_wide = y.width() > 64;

                // A narrowing `as` cast hands a >64-bit operand to a ≤64-bit
                // value op (its truncating BitAnd): reduce such operands to
                // the node domain.  Comparison/logical ops are excluded —
                // they evaluate at operand width.
                let value_domain_op = matches!(
                    op,
                    Op::Add
                        | Op::Sub
                        | Op::Mul
                        | Op::Div
                        | Op::Rem
                        | Op::BitAnd
                        | Op::BitOr
                        | Op::BitXor
                        | Op::BitXnor
                        | Op::LogicShiftL
                        | Op::LogicShiftR
                        | Op::ArithShiftL
                        | Op::ArithShiftR
                        | Op::Pow
                );
                let shift_op = matches!(
                    op,
                    Op::LogicShiftL | Op::LogicShiftR | Op::ArithShiftL | Op::ArithShiftR
                );
                if !wide && value_domain_op {
                    let width_mask = gen_mask_for_width(expr_context.width);
                    if x_wide && builder.func.dfg.value_type(x_payload) == I128 {
                        x_payload = builder.ins().ireduce(I64, x_payload);
                        x_payload = band_const(builder, x_payload, width_mask, false);
                        if let Some(xm) = x_mask_xz {
                            let xm = builder.ins().ireduce(I64, xm);
                            x_mask_xz = Some(band_const(builder, xm, width_mask, false));
                        }
                        x_wide = false;
                    }
                    if y_wide && builder.func.dfg.value_type(y_payload) == I128 {
                        if shift_op {
                            // A shift count isn't width-bounded like an operand,
                            // so don't mask it to the width (256 & 0xFF == 0 was
                            // the bug). High bits past 64 mean it's certainly
                            // >= width: pin to width and let the per-op `>= width`
                            // clamp select the full-shift result.
                            let hi = builder.ins().ushr_imm_u(y_payload, 64);
                            let hi = builder.ins().ireduce(I64, hi);
                            let hi_nonzero = builder.ins().icmp_imm_s(IntCC::NotEqual, hi, 0);
                            let lo = builder.ins().ireduce(I64, y_payload);
                            let w = builder.ins().iconst(I64, expr_context.width as i64);
                            y_payload = builder.ins().select(hi_nonzero, w, lo);
                        } else {
                            y_payload = builder.ins().ireduce(I64, y_payload);
                            y_payload = band_const(builder, y_payload, width_mask, false);
                        }
                        if let Some(ym) = y_mask_xz {
                            let ym = builder.ins().ireduce(I64, ym);
                            y_mask_xz = Some(band_const(builder, ym, width_mask, false));
                        }
                        y_wide = false;
                    }
                }

                // Ensure operand types match: widen I64 to I128 if the other is I128.
                // Dispatch on the actual cranelift value type since an
                // unsized all_bit literal may already be I128 even though
                // its logical width is 0.
                let needs_wide = wide || x_wide || y_wide;
                if needs_wide && builder.func.dfg.value_type(x_payload) != I128 {
                    x_payload = builder.ins().uextend(I128, x_payload);
                    if let Some(xm) = x_mask_xz {
                        x_mask_xz = Some(builder.ins().uextend(I128, xm));
                    }
                }
                if needs_wide && builder.func.dfg.value_type(y_payload) != I128 {
                    y_payload = builder.ins().uextend(I128, y_payload);
                    if let Some(ym) = y_mask_xz {
                        y_mask_xz = Some(builder.ins().uextend(I128, ym));
                    }
                }

                if signed {
                    let width = if matches!(
                        op,
                        Op::Div
                            | Op::Rem
                            | Op::Greater
                            | Op::GreaterEq
                            | Op::Less
                            | Op::LessEq
                            | Op::Eq
                            | Op::Ne
                            | Op::EqWildcard
                            | Op::NeWildcard
                    ) {
                        if needs_wide { 128 } else { 64 }
                    } else {
                        expr_context.width
                    };
                    (x_payload, x_mask_xz) =
                        expand_sign(width, x.width(), x_payload, x_mask_xz, builder);
                    // The shift count `y` is an unsigned magnitude, so it must
                    // not be sign-extended: a narrow count with its MSB set
                    // would become a huge value, and the shift masks the count
                    // modulo the operand width, yielding the wrong amount.
                    if !matches!(
                        op,
                        Op::LogicShiftL | Op::LogicShiftR | Op::ArithShiftL | Op::ArithShiftR
                    ) {
                        (y_payload, y_mask_xz) =
                            expand_sign(width, y.width(), y_payload, y_mask_xz, builder);
                    }
                }

                let mut payload = match op {
                    Op::Add => builder.ins().iadd(x_payload, y_payload),
                    Op::Sub => builder.ins().isub(x_payload, y_payload),
                    Op::Mul => builder.ins().imul(x_payload, y_payload),
                    Op::Div => {
                        // I128 div/rem rejected in can_build_binary.
                        // cranelift sdiv traps SIGFPE on both y==0 and
                        // signed i64::MIN / -1. y==0 keeps the existing
                        // "return 0" behaviour; the overflow case is
                        // routed to the dividend to match the analyzer
                        // interpreter's checked_div fallback.
                        let block_zero = builder.create_block();
                        let block_ovf = builder.create_block();
                        let block_ok = builder.create_block();
                        let block_end = builder.create_block();
                        builder.append_block_param(block_end, I64);

                        let zero_div = builder.ins().icmp_imm_s(IntCC::Equal, y_payload, 0);
                        if signed {
                            let block_check = builder.create_block();
                            builder
                                .ins()
                                .brif(zero_div, block_zero, &[], block_check, &[]);

                            builder.switch_to_block(block_check);
                            let neg_one = builder.ins().icmp_imm_s(IntCC::Equal, y_payload, -1);
                            let int_min =
                                builder.ins().icmp_imm_s(IntCC::Equal, x_payload, i64::MIN);
                            let ovf = builder.ins().band(neg_one, int_min);
                            builder.ins().brif(ovf, block_ovf, &[], block_ok, &[]);
                        } else {
                            builder.ins().brif(zero_div, block_zero, &[], block_ok, &[]);
                        }

                        builder.switch_to_block(block_zero);
                        let zero = builder.ins().iconst(I64, 0);
                        builder.ins().jump(block_end, &[BlockArg::Value(zero)]);

                        builder.switch_to_block(block_ovf);
                        builder.ins().jump(block_end, &[BlockArg::Value(x_payload)]);

                        builder.switch_to_block(block_ok);
                        let ret = if signed {
                            builder.ins().sdiv(x_payload, y_payload)
                        } else {
                            builder.ins().udiv(x_payload, y_payload)
                        };
                        builder.ins().jump(block_end, &[BlockArg::Value(ret)]);
                        builder.switch_to_block(block_end);
                        builder.block_params(block_end)[0]
                    }
                    Op::Rem => {
                        // I128 div/rem rejected in can_build_binary.
                        // Both y==0 and signed i64::MIN % -1 trap
                        // cranelift srem; both are routed to 0 to
                        // preserve the original y==0 behaviour and
                        // match the analyzer interpreter's checked_rem
                        // fallback for the overflow case.
                        let block_zero = builder.create_block();
                        let block_ok = builder.create_block();
                        let block_end = builder.create_block();
                        builder.append_block_param(block_end, I64);

                        let bad = if signed {
                            let zero_div = builder.ins().icmp_imm_s(IntCC::Equal, y_payload, 0);
                            let neg_one = builder.ins().icmp_imm_s(IntCC::Equal, y_payload, -1);
                            let int_min =
                                builder.ins().icmp_imm_s(IntCC::Equal, x_payload, i64::MIN);
                            let ovf = builder.ins().band(neg_one, int_min);
                            builder.ins().bor(zero_div, ovf)
                        } else {
                            builder.ins().icmp_imm_s(IntCC::Equal, y_payload, 0)
                        };
                        builder.ins().brif(bad, block_zero, &[], block_ok, &[]);

                        builder.switch_to_block(block_zero);
                        let zero = builder.ins().iconst(I64, 0);
                        builder.ins().jump(block_end, &[BlockArg::Value(zero)]);

                        builder.switch_to_block(block_ok);
                        let ret = if signed {
                            builder.ins().srem(x_payload, y_payload)
                        } else {
                            builder.ins().urem(x_payload, y_payload)
                        };
                        builder.ins().jump(block_end, &[BlockArg::Value(ret)]);
                        builder.switch_to_block(block_end);
                        builder.block_params(block_end)[0]
                    }
                    Op::BitAnd => builder.ins().band(x_payload, y_payload),
                    Op::BitOr => builder.ins().bor(x_payload, y_payload),
                    Op::BitXor => builder.ins().bxor(x_payload, y_payload),
                    Op::BitXnor => builder.ins().bxor_not(x_payload, y_payload),
                    Op::Eq => {
                        // (x == 1) for 1-bit clean x is just x;
                        // (x == 0) for 1-bit clean x is x ^ 1.
                        // Skip when 4-state mask handling kicks in (the
                        // post-loop is_xz path needs the icmp result).
                        if !needs_wide
                            && x_mask_xz.is_none()
                            && y_mask_xz.is_none()
                            && x.is_clean_to_width(1)
                            && let ProtoExpression::Value {
                                value: Value::U64(v),
                                ..
                            } = y.as_ref()
                            && v.mask_xz == 0
                            && (v.payload == 0 || v.payload == 1)
                        {
                            if v.payload == 1 {
                                x_payload
                            } else {
                                builder.ins().bxor_imm_u(x_payload, 1)
                            }
                        } else {
                            let ret = builder.ins().icmp(IntCC::Equal, x_payload, y_payload);
                            builder.ins().uextend(I64, ret)
                        }
                    }
                    Op::Ne => {
                        if !needs_wide
                            && x_mask_xz.is_none()
                            && y_mask_xz.is_none()
                            && x.is_clean_to_width(1)
                            && let ProtoExpression::Value {
                                value: Value::U64(v),
                                ..
                            } = y.as_ref()
                            && v.mask_xz == 0
                            && (v.payload == 0 || v.payload == 1)
                        {
                            if v.payload == 0 {
                                x_payload
                            } else {
                                builder.ins().bxor_imm_u(x_payload, 1)
                            }
                        } else {
                            let ret = builder.ins().icmp(IntCC::NotEqual, x_payload, y_payload);
                            builder.ins().uextend(I64, ret)
                        }
                    }
                    Op::EqWildcard => {
                        let ret = builder.ins().icmp(IntCC::Equal, x_payload, y_payload);
                        builder.ins().uextend(I64, ret)
                    }
                    Op::NeWildcard => {
                        let ret = builder.ins().icmp(IntCC::NotEqual, x_payload, y_payload);
                        builder.ins().uextend(I64, ret)
                    }
                    Op::Greater => {
                        let cc = if signed {
                            IntCC::SignedGreaterThan
                        } else {
                            IntCC::UnsignedGreaterThan
                        };
                        let ret = builder.ins().icmp(cc, x_payload, y_payload);
                        builder.ins().uextend(I64, ret)
                    }
                    Op::GreaterEq => {
                        let cc = if signed {
                            IntCC::SignedGreaterThanOrEqual
                        } else {
                            IntCC::UnsignedGreaterThanOrEqual
                        };
                        let ret = builder.ins().icmp(cc, x_payload, y_payload);
                        builder.ins().uextend(I64, ret)
                    }
                    Op::Less => {
                        let cc = if signed {
                            IntCC::SignedLessThan
                        } else {
                            IntCC::UnsignedLessThan
                        };
                        let ret = builder.ins().icmp(cc, x_payload, y_payload);
                        builder.ins().uextend(I64, ret)
                    }
                    Op::LessEq => {
                        let cc = if signed {
                            IntCC::SignedLessThanOrEqual
                        } else {
                            IntCC::UnsignedLessThanOrEqual
                        };
                        let ret = builder.ins().icmp(cc, x_payload, y_payload);
                        builder.ins().uextend(I64, ret)
                    }
                    Op::LogicShiftL | Op::ArithShiftL => {
                        // For 65..128-bit operands the native I128 shift uses a
                        // mod-128 count, so a runtime count >= width (e.g. 128)
                        // would wrongly return the operand unshifted instead of
                        // 0. Clamp: when count >= width, force 0.
                        let raw = builder.ins().ishl(x_payload, y_payload);
                        // Narrow shifts wrap the count mod 64 in native code,
                        // so the clamp applies at every width.
                        if expr_context.width >= 1 && expr_context.width <= 128 {
                            let oob = icmp_const(
                                builder,
                                IntCC::UnsignedGreaterThanOrEqual,
                                y_payload,
                                expr_context.width as u128,
                                needs_wide,
                            );
                            let zero = iconst_for_width(builder, 0, needs_wide);
                            builder.ins().select(oob, zero, raw)
                        } else {
                            raw
                        }
                    }
                    Op::LogicShiftR => {
                        let raw = builder.ins().ushr(x_payload, y_payload);
                        if expr_context.width >= 1 && expr_context.width <= 128 {
                            let oob = icmp_const(
                                builder,
                                IntCC::UnsignedGreaterThanOrEqual,
                                y_payload,
                                expr_context.width as u128,
                                needs_wide,
                            );
                            let zero = iconst_for_width(builder, 0, needs_wide);
                            builder.ins().select(oob, zero, raw)
                        } else {
                            raw
                        }
                    }
                    Op::ArithShiftR => {
                        if signed {
                            let native_bits = if needs_wide { 128 } else { 64 };
                            // Operands wider than the native container were
                            // already reduced to `native_bits` bits (the
                            // narrow-result path above), so clamp the
                            // sign-extension width; `native_bits - x.width()`
                            // would otherwise underflow and yield 0.
                            let eff_width = x.width().min(native_bits);
                            let shl_amount = (native_bits - eff_width) as i64;
                            let shifted_up = builder.ins().ishl_imm_u(x_payload, shl_amount);
                            let sign_extended = builder.ins().sshr_imm_u(shifted_up, shl_amount);
                            let raw = builder.ins().sshr(sign_extended, y_payload);
                            if (1..=128).contains(&eff_width) {
                                // count >= width: arithmetic right shift fills
                                // with the sign bit. sshr by (width-1) yields
                                // all-sign-bits; native mod-128 would instead
                                // return the operand unshifted.
                                let oob = icmp_const(
                                    builder,
                                    IntCC::UnsignedGreaterThanOrEqual,
                                    y_payload,
                                    eff_width as u128,
                                    needs_wide,
                                );
                                let fill = builder
                                    .ins()
                                    .sshr_imm_u(sign_extended, (eff_width - 1) as i64);
                                builder.ins().select(oob, fill, raw)
                            } else {
                                raw
                            }
                        } else {
                            let raw = builder.ins().ushr(x_payload, y_payload);
                            if expr_context.width >= 1 && expr_context.width <= 128 {
                                let oob = icmp_const(
                                    builder,
                                    IntCC::UnsignedGreaterThanOrEqual,
                                    y_payload,
                                    expr_context.width as u128,
                                    needs_wide,
                                );
                                let zero = iconst_for_width(builder, 0, needs_wide);
                                builder.ins().select(oob, zero, raw)
                            } else {
                                raw
                            }
                        }
                    }
                    Op::Pow => {
                        let ty = if needs_wide { I128 } else { I64 };
                        // Binary exponentiation: result=1, while exp>0 { if odd: result*=base; base*=base; exp>>=1 }
                        let loop_header = builder.create_block();
                        builder.append_block_param(loop_header, ty); // result
                        builder.append_block_param(loop_header, ty); // base
                        builder.append_block_param(loop_header, ty); // exp

                        let loop_body = builder.create_block();

                        let exit_block = builder.create_block();
                        builder.append_block_param(exit_block, ty); // final result

                        let one_val = iconst_for_width(builder, 1, needs_wide);
                        builder.ins().jump(
                            loop_header,
                            &[
                                BlockArg::Value(one_val),
                                BlockArg::Value(x_payload),
                                BlockArg::Value(y_payload),
                            ],
                        );

                        builder.switch_to_block(loop_header);
                        let result = builder.block_params(loop_header)[0];
                        let base = builder.block_params(loop_header)[1];
                        let exp = builder.block_params(loop_header)[2];
                        let exp_zero = icmp_const(builder, IntCC::Equal, exp, 0, needs_wide);
                        builder.ins().brif(
                            exp_zero,
                            exit_block,
                            &[BlockArg::Value(result)],
                            loop_body,
                            &[],
                        );

                        builder.switch_to_block(loop_body);
                        let odd = band_const(builder, exp, 1, needs_wide);
                        let is_odd = icmp_const(builder, IntCC::NotEqual, odd, 0, needs_wide);
                        let result_mul = builder.ins().imul(result, base);
                        let new_result = builder.ins().select(is_odd, result_mul, result);
                        let new_base = builder.ins().imul(base, base);
                        let new_exp = builder.ins().ushr_imm_u(exp, 1);
                        builder.ins().jump(
                            loop_header,
                            &[
                                BlockArg::Value(new_result),
                                BlockArg::Value(new_base),
                                BlockArg::Value(new_exp),
                            ],
                        );

                        builder.switch_to_block(exit_block);
                        let pow_result = builder.block_params(exit_block)[0];

                        // IEEE 1800 11.4.3.1 (power operator rules): a negative signed exponent yields
                        // 0 / 1 / ±1 by the base value — the loop above would
                        // treat it as a huge unsigned count and compute a
                        // modular-inverse-like garbage value.
                        let y_w = y.width();
                        if y.expr_context().signed && y_w > 0 && y_w <= 64 {
                            let mask = gen_mask_for_width(expr_context.width);
                            let one = iconst_for_width(builder, 1, needs_wide);
                            let zero = iconst_for_width(builder, 0, needs_wide);
                            let mask_val = iconst_for_width(builder, mask, needs_wide);
                            let y_sign = builder.ins().ushr_imm_u(y_payload, (y_w - 1) as i64);
                            let y_neg = icmp_const(builder, IntCC::NotEqual, y_sign, 0, needs_wide);
                            let base_masked = band_const(builder, x_payload, mask, needs_wide);
                            let base_is_one =
                                icmp_const(builder, IntCC::Equal, base_masked, 1, needs_wide);
                            let base_is_m1 = if signed {
                                icmp_const(builder, IntCC::Equal, base_masked, mask, needs_wide)
                            } else {
                                icmp_const(builder, IntCC::Equal, base_masked, 1, needs_wide)
                            };
                            let odd = band_const(builder, y_payload, 1, needs_wide);
                            let is_odd = icmp_const(builder, IntCC::NotEqual, odd, 0, needs_wide);
                            let m1_val = builder.ins().select(is_odd, mask_val, one);
                            let table = builder.ins().select(base_is_m1, m1_val, zero);
                            let table = builder.ins().select(base_is_one, one, table);
                            builder.ins().select(y_neg, table, pow_result)
                        } else {
                            pow_result
                        }
                    }
                    Op::LogicAnd | Op::LogicOr => {
                        // Fast path when both operands are already 0/1
                        // (1-bit clean) and not 4-state: emit a direct
                        // band/bor on I64 instead of icmp+icmp+band+uextend.
                        // The result is itself 1-bit clean so chains compose.
                        if !needs_wide
                            && x_mask_xz.is_none()
                            && y_mask_xz.is_none()
                            && x.is_clean_to_width(1)
                            && y.is_clean_to_width(1)
                        {
                            if matches!(op, Op::LogicAnd) {
                                builder.ins().band(x_payload, y_payload)
                            } else {
                                builder.ins().bor(x_payload, y_payload)
                            }
                        } else {
                            let x_nonzero = if let Some(ref xm) = x_mask_xz {
                                let known = builder.ins().band_not(x_payload, *xm);
                                icmp_const(builder, IntCC::NotEqual, known, 0, needs_wide)
                            } else {
                                icmp_const(builder, IntCC::NotEqual, x_payload, 0, needs_wide)
                            };
                            let y_nonzero = if let Some(ref ym) = y_mask_xz {
                                let known = builder.ins().band_not(y_payload, *ym);
                                icmp_const(builder, IntCC::NotEqual, known, 0, needs_wide)
                            } else {
                                icmp_const(builder, IntCC::NotEqual, y_payload, 0, needs_wide)
                            };
                            let is_one = if matches!(op, Op::LogicAnd) {
                                builder.ins().band(x_nonzero, y_nonzero)
                            } else {
                                builder.ins().bor(x_nonzero, y_nonzero)
                            };
                            builder.ins().uextend(I64, is_one)
                        }
                    }
                    _ => return None,
                };

                // Width-growing op results can leave dirty bits at/above the
                // width; harmless once stored but corrupt an in-register
                // consumer (icmp, expand_sign's MSB probe). The interpreter
                // masks these (Pow included: pow_mod_width computes modulo
                // 2^width), so match it. `skip_root_mask` elides this when
                // the consumer is a plain store, which re-masks to dst_width
                // anyway.
                if !skip_root_mask
                    && matches!(
                        op,
                        Op::Add
                            | Op::Sub
                            | Op::Mul
                            | Op::LogicShiftL
                            | Op::ArithShiftL
                            | Op::ArithShiftR
                            | Op::BitXnor
                            | Op::Pow
                    )
                {
                    payload = band_const(
                        builder,
                        payload,
                        gen_mask_for_width(expr_context.width),
                        needs_wide,
                    );
                }

                match op {
                    Op::Add
                    | Op::Sub
                    | Op::Mul
                    | Op::Div
                    | Op::Rem
                    | Op::Greater
                    | Op::GreaterEq
                    | Op::Less
                    | Op::LessEq
                    | Op::Pow => {
                        let mut is_xz = match (x_mask_xz, y_mask_xz) {
                            (Some(x_mask_xz), Some(y_mask_xz)) => {
                                let x_is_xz =
                                    icmp_const(builder, IntCC::NotEqual, x_mask_xz, 0, needs_wide);
                                let y_is_xz =
                                    icmp_const(builder, IntCC::NotEqual, y_mask_xz, 0, needs_wide);
                                let is_xz = builder.ins().bor(x_is_xz, y_is_xz);
                                Some(is_xz)
                            }
                            (Some(x_mask_xz), None) => {
                                let is_xz =
                                    icmp_const(builder, IntCC::NotEqual, x_mask_xz, 0, needs_wide);
                                Some(is_xz)
                            }
                            (None, Some(y_mask_xz)) => {
                                let is_xz =
                                    icmp_const(builder, IntCC::NotEqual, y_mask_xz, 0, needs_wide);
                                Some(is_xz)
                            }
                            (None, None) => None,
                        };

                        if matches!(op, Op::Div | Op::Rem) && context.use_4state {
                            let zero_div =
                                icmp_const(builder, IntCC::Equal, y_payload, 0, needs_wide);
                            if let Some(x) = is_xz {
                                is_xz = Some(builder.ins().bor(x, zero_div));
                            } else {
                                is_xz = Some(zero_div);
                            }
                        }

                        if let Some(is_xz) = is_xz {
                            // Comparison ops produce 1-bit results (I64)
                            let is_cmp =
                                matches!(op, Op::Greater | Op::GreaterEq | Op::Less | Op::LessEq);
                            let mask = if is_cmp {
                                builder.ins().iconst(I64, 1)
                            } else {
                                iconst_for_width(
                                    builder,
                                    gen_mask_for_width(expr_context.width),
                                    needs_wide,
                                )
                            };

                            let z = if is_cmp {
                                context.zero
                            } else {
                                zero_for_width(context, builder, expr_context.width)
                            };
                            let payload = builder.ins().select(is_xz, z, payload);
                            let mask_xz = builder.ins().select(is_xz, mask, z);
                            Some((payload, Some(mask_xz)))
                        } else {
                            Some((payload, None))
                        }
                    }
                    Op::BitAnd => {
                        let mask_xz = match (x_mask_xz, y_mask_xz) {
                            (Some(x_mask_xz), Some(y_mask_xz)) => {
                                // (x_mask_xz & y_mask_xz) | (x_mask_xz & !y_mask_xz & y_payload) | (y_mask_xz & !x_mask_xz & x_payload)
                                let x0 = builder.ins().band(x_mask_xz, y_mask_xz);
                                let x1 = builder.ins().bnot(y_mask_xz);
                                let x2 = builder.ins().band(x_mask_xz, x1);
                                let x3 = builder.ins().band(x2, y_payload);
                                let x4 = builder.ins().bnot(x_mask_xz);
                                let x5 = builder.ins().band(y_mask_xz, x4);
                                let x6 = builder.ins().band(x5, x_payload);
                                let x7 = builder.ins().bor(x0, x3);
                                let x8 = builder.ins().bor(x7, x6);
                                Some(x8)
                            }
                            (Some(x_mask_xz), None) => {
                                // (x_mask_xz & y_payload)
                                let x0 = builder.ins().band(x_mask_xz, y_payload);
                                Some(x0)
                            }
                            (None, Some(y_mask_xz)) => {
                                // (y_mask_xz & x_payload)
                                let x0 = builder.ins().band(y_mask_xz, x_payload);
                                Some(x0)
                            }
                            (None, None) => None,
                        };
                        if let Some(mask_xz) = mask_xz {
                            let x0 = builder.ins().bnot(mask_xz);
                            let payload = builder.ins().band(payload, x0);
                            Some((payload, Some(mask_xz)))
                        } else {
                            Some((payload, None))
                        }
                    }
                    Op::BitOr => {
                        let mask_xz = match (x_mask_xz, y_mask_xz) {
                            (Some(x_mask_xz), Some(y_mask_xz)) => {
                                // (x_mask_xz & y_mask_xz) | (x_mask_xz & !y_mask_xz & !y_payload) | (y_mask_xz & !x_mask_xz & !x_payload)
                                let x0 = builder.ins().band(x_mask_xz, y_mask_xz);
                                let x1 = builder.ins().bnot(y_mask_xz);
                                let x2 = builder.ins().bnot(y_payload);
                                let x3 = builder.ins().band(x_mask_xz, x1);
                                let x4 = builder.ins().band(x3, x2);
                                let x5 = builder.ins().bnot(x_mask_xz);
                                let x6 = builder.ins().bnot(x_payload);
                                let x7 = builder.ins().band(y_mask_xz, x5);
                                let x8 = builder.ins().band(x7, x6);
                                let x9 = builder.ins().bor(x0, x4);
                                let x10 = builder.ins().bor(x9, x8);
                                Some(x10)
                            }
                            (Some(x_mask_xz), None) => {
                                // (x_mask_xz & !y_payload)
                                let x0 = builder.ins().bnot(y_payload);
                                let x1 = builder.ins().band(x_mask_xz, x0);
                                Some(x1)
                            }
                            (None, Some(y_mask_xz)) => {
                                // (y_mask_xz & !x_payload)
                                let x0 = builder.ins().bnot(x_payload);
                                let x1 = builder.ins().band(y_mask_xz, x0);
                                Some(x1)
                            }
                            (None, None) => None,
                        };
                        if let Some(mask_xz) = mask_xz {
                            let x0 = builder.ins().bnot(mask_xz);
                            let payload = builder.ins().band(payload, x0);
                            Some((payload, Some(mask_xz)))
                        } else {
                            Some((payload, None))
                        }
                    }
                    Op::BitXor | Op::BitXnor => {
                        let mask_xz = match (x_mask_xz, y_mask_xz) {
                            (Some(x_mask_xz), Some(y_mask_xz)) => {
                                // x_mask_xz | y_mask_xz
                                let x0 = builder.ins().bor(x_mask_xz, y_mask_xz);
                                Some(x0)
                            }
                            (Some(x_mask_xz), None) => Some(x_mask_xz),
                            (None, Some(y_mask_xz)) => Some(y_mask_xz),
                            (None, None) => None,
                        };
                        if let Some(mask_xz) = mask_xz {
                            let x0 = builder.ins().bnot(mask_xz);
                            let payload = builder.ins().band(payload, x0);
                            Some((payload, Some(mask_xz)))
                        } else {
                            Some((payload, None))
                        }
                    }
                    Op::Eq | Op::Ne => {
                        let unknown = match (x_mask_xz, y_mask_xz) {
                            (Some(x), Some(y)) => Some(builder.ins().bor(x, y)),
                            (Some(x), None) | (None, Some(x)) => Some(x),
                            (None, None) => None,
                        };
                        // Only positions known in BOTH operands can establish
                        // inequality. Clearing each operand's unknown bits
                        // separately mistakes X compared with 1 for a mismatch.
                        let is_onezero_x = unknown.map(|mask| {
                            let diff = builder.ins().bxor(x_payload, y_payload);
                            let known = builder.ins().bnot(mask);
                            let diff = builder.ins().band(diff, known);
                            let mismatch =
                                icmp_const(builder, IntCC::NotEqual, diff, 0, needs_wide);
                            let unknown = icmp_const(builder, IntCC::NotEqual, mask, 0, needs_wide);
                            (mismatch, unknown)
                        });
                        if let Some((is_onezero, is_x)) = is_onezero_x {
                            let one = builder.ins().iconst(I64, 1);

                            let payload = match op {
                                Op::Eq => {
                                    let is_zero = is_onezero;
                                    let x0 = builder.ins().bor(is_zero, is_x);
                                    builder.ins().select(x0, context.zero, one)
                                }
                                Op::Ne => {
                                    let is_one = is_onezero;
                                    builder.ins().select(is_one, one, context.zero)
                                }
                                _ => unreachable!(),
                            };

                            let x1 = builder.ins().bnot(is_onezero);
                            let x2 = builder.ins().band(x1, is_x);
                            let mask_xz = builder.ins().select(x2, one, context.zero);
                            Some((payload, Some(mask_xz)))
                        } else {
                            Some((payload, None))
                        }
                    }
                    Op::EqWildcard | Op::NeWildcard => {
                        let result = match (x_mask_xz, y_mask_xz) {
                            (Some(x_mask_xz), Some(y_mask_xz)) => {
                                let compare_mask = builder.ins().bnot(y_mask_xz);
                                let xor_val = builder.ins().bxor(x_payload, y_payload);
                                let val_diff = builder.ins().band(xor_val, compare_mask);
                                let not_x_mask = builder.ins().bnot(x_mask_xz);
                                let definite_diff = builder.ins().band(val_diff, not_x_mask);
                                let is_mismatch = icmp_const(
                                    builder,
                                    IntCC::NotEqual,
                                    definite_diff,
                                    0,
                                    needs_wide,
                                );
                                let x_in_compare = builder.ins().band(x_mask_xz, compare_mask);
                                let is_x = icmp_const(
                                    builder,
                                    IntCC::NotEqual,
                                    x_in_compare,
                                    0,
                                    needs_wide,
                                );
                                Some((is_mismatch, is_x))
                            }
                            (Some(x_mask_xz), None) => {
                                let xor_val = builder.ins().bxor(x_payload, y_payload);
                                let not_x_mask = builder.ins().bnot(x_mask_xz);
                                let definite_diff = builder.ins().band(xor_val, not_x_mask);
                                let is_mismatch = icmp_const(
                                    builder,
                                    IntCC::NotEqual,
                                    definite_diff,
                                    0,
                                    needs_wide,
                                );
                                let is_x =
                                    icmp_const(builder, IntCC::NotEqual, x_mask_xz, 0, needs_wide);
                                Some((is_mismatch, is_x))
                            }
                            (None, Some(y_mask_xz)) => {
                                let compare_mask = builder.ins().bnot(y_mask_xz);
                                let xor_val = builder.ins().bxor(x_payload, y_payload);
                                let val_diff = builder.ins().band(xor_val, compare_mask);
                                let is_mismatch =
                                    icmp_const(builder, IntCC::NotEqual, val_diff, 0, needs_wide);
                                let one = builder.ins().iconst(I64, 1);
                                let payload = match op {
                                    Op::EqWildcard => {
                                        builder.ins().select(is_mismatch, context.zero, one)
                                    }
                                    Op::NeWildcard => {
                                        builder.ins().select(is_mismatch, one, context.zero)
                                    }
                                    _ => unreachable!(),
                                };
                                return Some((payload, Some(context.zero)));
                            }
                            (None, None) => {
                                // No x/z bits on either operand: the wildcard
                                // don't-care set is empty, so `==?`/`!=?` reduce
                                // to plain `==`/`!=` even for a non-literal RHS.
                                // `payload` is the icmp result from the op match.
                                return Some((payload, None));
                            }
                        };

                        let (is_mismatch, is_x) = result.unwrap();
                        let one = builder.ins().iconst(I64, 1);
                        let payload = match op {
                            Op::EqWildcard => {
                                let x0 = builder.ins().bor(is_mismatch, is_x);
                                builder.ins().select(x0, context.zero, one)
                            }
                            Op::NeWildcard => builder.ins().select(is_mismatch, one, context.zero),
                            _ => unreachable!(),
                        };
                        let not_mismatch = builder.ins().bnot(is_mismatch);
                        let uncertain = builder.ins().band(not_mismatch, is_x);
                        let mask_xz = builder.ins().select(uncertain, one, context.zero);
                        Some((payload, Some(mask_xz)))
                    }
                    Op::LogicShiftL | Op::LogicShiftR | Op::ArithShiftL | Op::ArithShiftR => {
                        if let Some(y_mask_xz) = y_mask_xz {
                            let y_is_xz =
                                icmp_const(builder, IntCC::NotEqual, y_mask_xz, 0, needs_wide);
                            let full_mask = iconst_for_width(
                                builder,
                                gen_mask_for_width(expr_context.width),
                                needs_wide,
                            );

                            let z = zero_for_width(context, builder, expr_context.width);
                            let shifted_mask_xz = if let Some(x_mask_xz) = x_mask_xz {
                                let shifted = shift_mask_xz(
                                    op,
                                    signed,
                                    x.width(),
                                    x_mask_xz,
                                    y_payload,
                                    builder,
                                    needs_wide,
                                );
                                builder.ins().select(y_is_xz, full_mask, shifted)
                            } else {
                                builder.ins().select(y_is_xz, full_mask, z)
                            };

                            let final_payload = builder.ins().select(y_is_xz, z, payload);
                            Some((final_payload, Some(shifted_mask_xz)))
                        } else if let Some(x_mask_xz) = x_mask_xz {
                            let shifted = shift_mask_xz(
                                op,
                                signed,
                                x.width(),
                                x_mask_xz,
                                y_payload,
                                builder,
                                needs_wide,
                            );
                            Some((payload, Some(shifted)))
                        } else {
                            Some((payload, None))
                        }
                    }
                    Op::LogicAnd | Op::LogicOr => {
                        let is_xz = match (x_mask_xz, y_mask_xz) {
                            (Some(x_mask_xz), Some(y_mask_xz)) => {
                                let x_is_xz =
                                    icmp_const(builder, IntCC::NotEqual, x_mask_xz, 0, needs_wide);
                                let y_is_xz =
                                    icmp_const(builder, IntCC::NotEqual, y_mask_xz, 0, needs_wide);
                                Some(builder.ins().bor(x_is_xz, y_is_xz))
                            }
                            (Some(x_mask_xz), None) => Some(icmp_const(
                                builder,
                                IntCC::NotEqual,
                                x_mask_xz,
                                0,
                                needs_wide,
                            )),
                            (None, Some(y_mask_xz)) => Some(icmp_const(
                                builder,
                                IntCC::NotEqual,
                                y_mask_xz,
                                0,
                                needs_wide,
                            )),
                            (None, None) => None,
                        };
                        if let Some(is_xz) = is_xz {
                            // payload is always I64 for LogicAnd/LogicOr (result is 1-bit)
                            let is_one = builder.ins().icmp_imm_s(IntCC::NotEqual, payload, 0);
                            let not_one = builder.ins().bnot(is_one);
                            let mut has_x = builder.ins().band(not_one, is_xz);
                            if *op == Op::LogicAnd {
                                let x_bits = match x_mask_xz {
                                    Some(mask) => builder.ins().bor(x_payload, mask),
                                    None => x_payload,
                                };
                                let y_bits = match y_mask_xz {
                                    Some(mask) => builder.ins().bor(y_payload, mask),
                                    None => y_payload,
                                };
                                let x_zero =
                                    icmp_const(builder, IntCC::Equal, x_bits, 0, needs_wide);
                                let y_zero =
                                    icmp_const(builder, IntCC::Equal, y_bits, 0, needs_wide);
                                let is_zero = builder.ins().bor(x_zero, y_zero);
                                let not_zero = builder.ins().bnot(is_zero);
                                has_x = builder.ins().band(has_x, not_zero);
                            }
                            let one = builder.ins().iconst(I64, 1);
                            let mask_xz = builder.ins().select(has_x, one, context.zero);
                            Some((payload, Some(mask_xz)))
                        } else {
                            Some((payload, None))
                        }
                    }
                    _ => unreachable!(),
                }
            }
            ProtoExpression::Concatenation {
                elements, width, ..
            } => {
                // Wide path for >128-bit concatenation
                if is_wide_ptr(*width) {
                    return self.build_binary_wide_concat(context, builder);
                }

                // An I128 shift lowers to a variable-amount sequence even when
                // the amount is the constant element width; placing the
                // elements into the two halves costs a shift and an OR each.
                if *width > 64
                    && let Some(built) = self.build_binary_i128_concat_into(context, builder)
                {
                    return Some(built);
                }

                let wide = *width > 64;
                let z = zero_for_width(context, builder, *width);
                let mut acc_payload = z;
                let mut acc_mask_xz: Option<CraneliftValue> =
                    if context.use_4state { Some(z) } else { None };

                // Optimize: when the first element is a 1-bit repeat, use
                // ineg + ishl + bor (3 insn) instead of N * (ishl + bor) (2N insn).
                // Pattern: {sign_bit repeat N, field1, field2, ...}
                // → build lower fields, then fill upper bits via negation.
                let first_is_bit_repeat = elements
                    .first()
                    .is_some_and(|(_, repeat, ew)| *ew == 1 && *repeat > 1);

                if first_is_bit_repeat && elements.len() >= 2 {
                    let (sign_expr, sign_repeat, _) = &elements[0];
                    let (sign_payload, sign_mask_xz) = sign_expr.build_binary(context, builder)?;
                    let sign_payload = concat_element_for_acc(builder, sign_payload, wide);
                    let sign_mask_xz =
                        sign_mask_xz.map(|v| concat_element_for_acc(builder, v, wide));

                    // Build the lower part from remaining elements
                    let mut lower_width = 0usize;
                    for (expr, repeat, elem_width) in &elements[1..] {
                        let (elem_payload, elem_mask_xz) = expr.build_binary(context, builder)?;
                        let elem_payload = concat_element_for_acc(builder, elem_payload, wide);
                        let elem_mask_xz =
                            elem_mask_xz.map(|v| concat_element_for_acc(builder, v, wide));
                        let ew = *elem_width;
                        if ew == 1 && *repeat > 1 {
                            let n = *repeat;
                            push_concat_bit_run(
                                builder,
                                &mut acc_payload,
                                &mut acc_mask_xz,
                                elem_payload,
                                elem_mask_xz,
                                n,
                                wide,
                            );
                            lower_width += n;
                            continue;
                        }
                        for _ in 0..*repeat {
                            acc_payload = builder.ins().ishl_imm_u(acc_payload, ew as i64);
                            acc_payload = builder.ins().bor(acc_payload, elem_payload);

                            if let Some(acc_xz) = acc_mask_xz {
                                let shifted = builder.ins().ishl_imm_u(acc_xz, ew as i64);
                                acc_mask_xz = if let Some(elem_xz) = elem_mask_xz {
                                    Some(builder.ins().bor(shifted, elem_xz))
                                } else {
                                    Some(shifted)
                                };
                            }
                            lower_width += ew;
                        }
                    }

                    // Fill upper bits: ineg(sign) gives 0→0, 1→0xFFFF...FFFF
                    let fill = builder.ins().ineg(sign_payload);
                    let fill = builder.ins().ishl_imm_u(fill, lower_width as i64);
                    acc_payload = builder.ins().bor(acc_payload, fill);

                    if let Some(acc_xz) = acc_mask_xz
                        && let Some(sign_xz) = sign_mask_xz
                    {
                        let xz_fill = builder.ins().ineg(sign_xz);
                        let xz_fill = builder.ins().ishl_imm_u(xz_fill, lower_width as i64);
                        acc_mask_xz = Some(builder.ins().bor(acc_xz, xz_fill));
                    }

                    let _ = sign_repeat;
                } else {
                    for (expr, repeat, elem_width) in elements {
                        let (elem_payload, elem_mask_xz) = expr.build_binary(context, builder)?;
                        let elem_payload = concat_element_for_acc(builder, elem_payload, wide);
                        let elem_mask_xz =
                            elem_mask_xz.map(|v| concat_element_for_acc(builder, v, wide));
                        let ew = *elem_width;

                        if ew == 1 && *repeat > 1 {
                            push_concat_bit_run(
                                builder,
                                &mut acc_payload,
                                &mut acc_mask_xz,
                                elem_payload,
                                elem_mask_xz,
                                *repeat,
                                wide,
                            );
                            continue;
                        }

                        for _ in 0..*repeat {
                            acc_payload = builder.ins().ishl_imm_u(acc_payload, ew as i64);
                            acc_payload = builder.ins().bor(acc_payload, elem_payload);

                            if let Some(acc_xz) = acc_mask_xz {
                                let shifted = builder.ins().ishl_imm_u(acc_xz, ew as i64);
                                acc_mask_xz = if let Some(elem_xz) = elem_mask_xz {
                                    Some(builder.ins().bor(shifted, elem_xz))
                                } else {
                                    Some(shifted)
                                };
                            }
                        }
                    }
                }

                // Mask to width
                let mask = gen_mask_for_width(*width);
                acc_payload = band_const(builder, acc_payload, mask, wide);
                if let Some(acc_xz) = acc_mask_xz {
                    acc_mask_xz = Some(band_const(builder, acc_xz, mask, wide));
                }

                Some((acc_payload, acc_mask_xz))
            }
            ProtoExpression::Ternary {
                cond,
                true_expr,
                false_expr,
                width,
                ..
            } => {
                // Wide path for >128-bit ternary
                if is_wide_ptr(*width)
                    || is_wide_ptr(true_expr.width())
                    || is_wide_ptr(false_expr.width())
                {
                    return self.build_binary_wide_ternary(context, builder);
                }

                let (cond_payload, cond_mask_xz) = cond.build_binary(context, builder)?;
                let (mut true_payload, mut true_mask_xz) =
                    true_expr.build_binary(context, builder)?;
                let (mut false_payload, mut false_mask_xz) =
                    false_expr.build_binary(context, builder)?;

                let cond_wide = cond.width() > 64;
                let result_wide = *width > 64;
                let t_wide = true_expr.width() > 64;
                let f_wide = false_expr.width() > 64;
                // Both-signed branches sign-extend to the result width
                // (LRM 11.4.11) instead of riding on zero-extended loads.
                // Width 0 marks the unsized all_bit sentinel; leave it alone.
                let both_signed = true_expr.expr_context().signed
                    && false_expr.expr_context().signed
                    && true_expr.width() > 0
                    && false_expr.width() > 0;

                // Widen branches to match; skip when the value is already
                // I128 (unsized all_bit literal).
                if result_wide || t_wide || f_wide {
                    if !t_wide && builder.func.dfg.value_type(true_payload) != I128 {
                        if both_signed && *width > true_expr.width() {
                            (true_payload, true_mask_xz) = expand_sign(
                                *width,
                                true_expr.width(),
                                true_payload,
                                true_mask_xz,
                                builder,
                            );
                        } else {
                            true_payload = builder.ins().uextend(I128, true_payload);
                            if let Some(v) = true_mask_xz
                                && builder.func.dfg.value_type(v) != I128
                            {
                                true_mask_xz = Some(builder.ins().uextend(I128, v));
                            }
                        }
                    } else if t_wide && both_signed && *width > true_expr.width() {
                        // Already-I128 branch narrower than the result
                        // (e.g. i96 vs i128): the load zero-extended it.
                        (true_payload, true_mask_xz) = expand_sign(
                            *width,
                            true_expr.width(),
                            true_payload,
                            true_mask_xz,
                            builder,
                        );
                    }
                    if !f_wide && builder.func.dfg.value_type(false_payload) != I128 {
                        if both_signed && *width > false_expr.width() {
                            (false_payload, false_mask_xz) = expand_sign(
                                *width,
                                false_expr.width(),
                                false_payload,
                                false_mask_xz,
                                builder,
                            );
                        } else {
                            false_payload = builder.ins().uextend(I128, false_payload);
                            if let Some(v) = false_mask_xz
                                && builder.func.dfg.value_type(v) != I128
                            {
                                false_mask_xz = Some(builder.ins().uextend(I128, v));
                            }
                        }
                    } else if f_wide && both_signed && *width > false_expr.width() {
                        (false_payload, false_mask_xz) = expand_sign(
                            *width,
                            false_expr.width(),
                            false_payload,
                            false_mask_xz,
                            builder,
                        );
                    }
                } else if both_signed {
                    if *width > true_expr.width() {
                        (true_payload, true_mask_xz) = expand_sign(
                            *width,
                            true_expr.width(),
                            true_payload,
                            true_mask_xz,
                            builder,
                        );
                    }
                    if *width > false_expr.width() {
                        (false_payload, false_mask_xz) = expand_sign(
                            *width,
                            false_expr.width(),
                            false_payload,
                            false_mask_xz,
                            builder,
                        );
                    }
                }

                let effective_cond = if let Some(mask_xz) = cond_mask_xz {
                    builder.ins().band_not(cond_payload, mask_xz)
                } else {
                    cond_payload
                };
                let cond_nz = icmp_const(builder, IntCC::NotEqual, effective_cond, 0, cond_wide);
                let payload = builder.ins().select(cond_nz, true_payload, false_payload);

                let z = zero_for_width(context, builder, *width);
                let mask_xz = match (true_mask_xz, false_mask_xz) {
                    (Some(t_xz), Some(f_xz)) => Some(builder.ins().select(cond_nz, t_xz, f_xz)),
                    (Some(t_xz), None) => Some(builder.ins().select(cond_nz, t_xz, z)),
                    (None, Some(f_xz)) => Some(builder.ins().select(cond_nz, z, f_xz)),
                    (None, None) => None,
                };

                Some((payload, mask_xz))
            }
            ProtoExpression::DynamicVariable {
                base_offset,
                stride,
                element_native_bytes,
                index_expr,
                num_elements,
                select,
                dynamic_select,
                width,
                ..
            } => {
                let nb = *element_native_bytes;
                let (idx_payload, idx_mask_xz) = index_expr.build_binary(context, builder)?;

                // An index that can leave the array reads the element type's
                // default (IEEE 1800-2023 7.4.6), not the clamped neighbour.
                // The address stays clamped so the load itself is in bounds;
                // only the value the caller sees is replaced.
                let in_range = index_may_exceed(index_expr.width(), *num_elements).then(|| {
                    let n = builder.ins().iconst(I64, *num_elements as i64);
                    builder.ins().icmp(IntCC::UnsignedLessThan, idx_payload, n)
                });
                let in_range = if let Some(unknown) = wide_any_xz(
                    context,
                    builder,
                    idx_mask_xz,
                    None,
                    returns_wide_pointer(index_expr),
                    false,
                    index_expr.width(),
                    0,
                ) {
                    let known = builder.ins().icmp_imm_s(IntCC::Equal, unknown, 0);
                    Some(match in_range {
                        Some(bounds) => builder.ins().band(bounds, known),
                        None => known,
                    })
                } else {
                    in_range
                };

                // Clamp index to [0, num_elements - 1]
                let max_idx = builder
                    .ins()
                    .iconst(I64, (*num_elements as i64).saturating_sub(1));
                let in_bounds = builder
                    .ins()
                    .icmp(IntCC::UnsignedLessThan, idx_payload, max_idx);
                let clamped = builder.ins().select(in_bounds, idx_payload, max_idx);

                // Compute byte offset: clamped * stride
                let stride_val = builder.ins().iconst(I64, *stride as i64);
                let byte_offset = builder.ins().imul(clamped, stride_val);

                // Compute address: base_addr + base_offset + byte_offset
                let base_addr = if base_offset.is_ff() {
                    context.ff_values
                } else {
                    context.comb_values
                };
                let static_offset = builder.ins().iconst(I64, base_offset.raw() as i64);
                let addr = builder.ins().iadd(base_addr, static_offset);
                let addr = builder.ins().iadd(addr, byte_offset);

                // Wide element (>16 native bytes): the slot holds a wide value
                // at `addr` that can't be loaded into an I64/I128.  No select →
                // return the pointer (4-state mask half at `addr + nb`); a
                // static select's form matches `is_wide_ptr(width)` (see
                // `emit_wide_bit_select_read`).  A dynamic bit-select stays on
                // the interpreter (rare).
                if nb > 16 {
                    if select.is_none() && dynamic_select.is_none() {
                        // A wide read hands back storage, so the default is a
                        // slot holding it rather than a register constant.
                        let addr = match in_range {
                            Some(c) => {
                                let d = alloc_wide_out_of_range(builder, nb, context.use_4state);
                                builder.ins().select(c, addr, d)
                            }
                            None => addr,
                        };
                        let mask_xz = if context.use_4state {
                            Some(builder.ins().iadd_imm_s(addr, nb as i64))
                        } else {
                            None
                        };
                        return Some((addr, mask_xz));
                    }
                    if dynamic_select.is_none()
                        && let Some((beg, end)) = *select
                    {
                        use super::helpers::emit_wide_bit_select_read;
                        let read = |builder: &mut FunctionBuilder, base| {
                            emit_wide_bit_select_read(builder, base, nb * 8, beg, end, *width)
                        };
                        let guarded_wide = in_range.filter(|_| is_wide_ptr(*width)).map(|c| {
                            let valid = builder.create_block();
                            let invalid = builder.create_block();
                            let merge = builder.create_block();
                            builder.append_block_param(merge, I64);
                            if context.use_4state {
                                builder.append_block_param(merge, I64);
                            }
                            builder.ins().brif(c, valid, &[], invalid, &[]);
                            builder.switch_to_block(valid);
                            (invalid, merge)
                        });
                        let payload = read(builder, addr);
                        let mask_xz = if context.use_4state {
                            let mask_base = builder.ins().iadd_imm_s(addr, nb as i64);
                            Some(read(builder, mask_base))
                        } else {
                            None
                        };
                        if let Some((invalid, merge)) = guarded_wide {
                            let mut args = vec![BlockArg::Value(payload)];
                            args.extend(mask_xz.map(BlockArg::Value));
                            builder.ins().jump(merge, &args);

                            builder.switch_to_block(invalid);
                            // Default storage scales with the slice, and is
                            // initialized only when the index is invalid.
                            let result_nb = calc_native_bytes(*width);
                            let default =
                                alloc_wide_out_of_range(builder, result_nb, context.use_4state);
                            let mut args = vec![BlockArg::Value(default)];
                            if context.use_4state {
                                let mask = builder.ins().iadd_imm_s(default, result_nb as i64);
                                emit_wide_apply_mask(context, builder, mask, result_nb, *width);
                                args.push(BlockArg::Value(mask));
                            }
                            builder.ins().jump(merge, &args);
                            builder.switch_to_block(merge);
                            let params = builder.block_params(merge);
                            return Some((params[0], context.use_4state.then(|| params[1])));
                        }
                        return Some(guard_out_of_range(
                            context, builder, in_range, *width, payload, mask_xz,
                        ));
                    }
                    return None;
                }

                let load_mem_flag = MemFlagsData::trusted();

                let load_native_to_i64 =
                    |builder: &mut FunctionBuilder, addr: cranelift::prelude::Value, off: i32| {
                        match nb {
                            16 => builder.ins().load(I128, load_mem_flag, addr, off),
                            8 => builder.ins().load(I64, load_mem_flag, addr, off),
                            4 => builder.ins().uload32(load_mem_flag, addr, off),
                            2 => builder.ins().uload16(I64, load_mem_flag, addr, off),
                            1 => builder.ins().uload8(I64, load_mem_flag, addr, off),
                            _ => unreachable!("DynamicVariable load: nb={nb}"),
                        }
                    };
                if let Some(ds) = dynamic_select
                    && ds.window > 64
                {
                    if !wide_dynsel_enabled() {
                        return None;
                    }
                    return emit_wide_dynsel_read_multi(context, builder, addr, nb, ds, in_range);
                }
                let mut payload = load_native_to_i64(builder, addr, 0);
                let mut mask_xz = if context.use_4state {
                    Some(load_native_to_i64(builder, addr, nb as i32))
                } else {
                    None
                };

                // The payload is I128 iff the element loaded as 16 bytes, so the
                // extraction must branch on the payload width, not the result
                // width.  A narrow result is reduced back to I64 — gated on
                // `*width`, the value the caller reads via `.width()` to pick the
                // operand type — so the produced type matches the caller even if
                // `window`/`select_width` diverge from the reported width.
                let payload_wide = nb == 16;
                let mut in_range = in_range;
                if let Some(dyn_sel) = dynamic_select {
                    let (shift, sel_in_range, padding) =
                        build_dynamic_select_shift_checked(dyn_sel, context, builder)?;
                    // Either index leaving its range makes the whole read the
                    // element default, so the two tests combine into one.
                    in_range = match (in_range, sel_in_range) {
                        (Some(a), Some(b)) => Some(builder.ins().band(a, b)),
                        (a, b) => a.or(b),
                    };
                    payload = builder.ins().ushr(payload, shift);
                    mask_xz = mask_xz.map(|m| builder.ins().ushr(m, shift));
                    return Some(finish_packed_read(
                        context,
                        builder,
                        (payload, mask_xz),
                        (
                            shift,
                            in_range,
                            (dyn_sel.low_adjust != 0 || dyn_sel.window > dyn_sel.elem_width)
                                .then_some(padding),
                        ),
                        dyn_sel.storage_width(),
                        dyn_sel.window,
                        payload_wide && *width > 64,
                    ));
                } else if let Some((beg, end)) = select {
                    let select_width = beg - end + 1;
                    if payload_wide {
                        let mask = gen_mask_128(select_width);
                        if *end != 0 {
                            payload = builder.ins().ushr_imm_u(payload, *end as i64);
                        }
                        payload = apply_mask_128(builder, payload, mask);
                        if context.use_4state {
                            let x = if *end != 0 {
                                builder.ins().ushr_imm_u(mask_xz.unwrap(), *end as i64)
                            } else {
                                mask_xz.unwrap()
                            };
                            mask_xz = Some(apply_mask_128(builder, x, mask));
                        }
                        if *width <= 64 {
                            payload = builder.ins().ireduce(I64, payload);
                            if let Some(mxz) = mask_xz {
                                mask_xz = Some(builder.ins().ireduce(I64, mxz));
                            }
                        }
                    } else {
                        let mask = ValueU64::gen_mask(select_width);
                        payload = builder.ins().ushr_imm_u(payload, *end as i64);
                        payload = builder.ins().band_imm_u(payload, mask as i64);
                        if context.use_4state {
                            let x = builder.ins().ushr_imm_u(mask_xz.unwrap(), *end as i64);
                            let x = builder.ins().band_imm_u(x, mask as i64);
                            mask_xz = Some(x);
                        }
                    }
                }

                Some(guard_out_of_range(
                    context, builder, in_range, *width, payload, mask_xz,
                ))
            }
        }
    }

    // ── Wide (>128-bit) build_binary implementations ───────────────

    fn build_binary_wide_unary(
        &self,
        context: &mut CraneliftContext,
        builder: &mut FunctionBuilder,
    ) -> Option<(CraneliftValue, Option<CraneliftValue>)> {
        let ProtoExpression::Unary {
            op,
            x,
            expr_context,
            ..
        } = self
        else {
            unreachable!()
        };

        let width = expr_context.width;
        let x_width = x.materialized_width();
        let (x_payload, x_mask_xz) = x.build_binary(context, builder)?;
        let is_x_ptr = returns_wide_pointer(x);

        // Reduction ops always produce 1-bit I64 results
        let is_reduction = matches!(
            op,
            Op::BitAnd
                | Op::BitNand
                | Op::BitOr
                | Op::BitNor
                | Op::LogicNot
                | Op::BitXor
                | Op::BitXnor
        );

        if is_reduction {
            // Input is wide, output is I64 (1-bit)
            let x_nb = calc_native_bytes(x_width);
            let x_ptr = wide_operand_as_ptr(builder, is_x_ptr, x_width, x_payload, x_nb);
            let packed = wide_ops::pack_nb_width(x_nb, x_width);
            let nb_val = builder.ins().iconst(I32, x_nb as i64);
            let packed_val = builder.ins().iconst(I32, packed as i64);

            let payload = match op {
                Op::BitAnd => call_helper_ret(
                    context,
                    builder,
                    HelperSig::Reduce,
                    wide_fn_addrs::is_all_ones(),
                    &[x_ptr, packed_val],
                ),
                Op::BitNand => {
                    let r = call_helper_ret(
                        context,
                        builder,
                        HelperSig::Reduce,
                        wide_fn_addrs::is_all_ones(),
                        &[x_ptr, packed_val],
                    );
                    builder.ins().bxor_imm_u(r, 1)
                }
                Op::BitOr | Op::LogicNot => {
                    let r = call_helper_ret(
                        context,
                        builder,
                        HelperSig::Reduce,
                        wide_fn_addrs::is_nonzero(),
                        &[x_ptr, nb_val],
                    );
                    if matches!(op, Op::LogicNot | Op::BitNor) {
                        builder.ins().bxor_imm_u(r, 1)
                    } else {
                        r
                    }
                }
                Op::BitNor => {
                    let r = call_helper_ret(
                        context,
                        builder,
                        HelperSig::Reduce,
                        wide_fn_addrs::is_nonzero(),
                        &[x_ptr, nb_val],
                    );
                    builder.ins().bxor_imm_u(r, 1)
                }
                Op::BitXor => call_helper_ret(
                    context,
                    builder,
                    HelperSig::Reduce,
                    wide_fn_addrs::popcnt_parity(),
                    &[x_ptr, nb_val],
                ),
                Op::BitXnor => {
                    let r = call_helper_ret(
                        context,
                        builder,
                        HelperSig::Reduce,
                        wide_fn_addrs::popcnt_parity(),
                        &[x_ptr, nb_val],
                    );
                    builder.ins().bxor_imm_u(r, 1)
                }
                _ => unreachable!(),
            };

            // 4-state: if x has any X/Z bits, result is X
            if let Some(x_mask_xz) = x_mask_xz {
                let x_mask_ptr = wide_operand_as_ptr(builder, is_x_ptr, x_width, x_mask_xz, x_nb);
                let is_xz = emit_wide_is_nonzero(context, builder, x_mask_ptr, x_nb);
                let one = builder.ins().iconst(I64, 1);
                let payload = builder.ins().select(is_xz, context.zero, payload);
                let mask_xz = builder.ins().select(is_xz, one, context.zero);
                return Some((payload, Some(mask_xz)));
            }
            return Some((payload, None));
        }

        // Non-reduction unary ops with wide result
        let nb = calc_native_bytes(width);
        // A cast materializes at its own width. Extend it to the unary
        // expression's propagated type before applying the operator.
        let x_ptr = marshal_wide_operand(
            context,
            builder,
            is_x_ptr,
            x_payload,
            x_width,
            nb,
            expr_context.signed,
        );

        let payload = match op {
            Op::Add => {
                // Extension fills the native words, including padding above
                // the expression width. Mask a fresh copy before consumers
                // such as concatenations can observe those bits.
                let dst = emit_wide_unary_op(context, builder, wide_fn_addrs::copy(), x_ptr, nb);
                emit_wide_apply_mask(context, builder, dst, nb, width);
                dst
            }
            Op::Sub => {
                // Negate: ~x + 1
                let dst = emit_wide_unary_op(context, builder, wide_fn_addrs::negate(), x_ptr, nb);
                emit_wide_apply_mask(context, builder, dst, nb, width);
                dst
            }
            Op::BitNot => {
                let dst = emit_wide_unary_op(context, builder, wide_fn_addrs::bnot(), x_ptr, nb);
                emit_wide_apply_mask(context, builder, dst, nb, width);
                dst
            }
            _ => return None,
        };

        // 4-state handling for non-reduction ops
        if let Some(x_mask_xz) = x_mask_xz {
            let x_mask_ptr = marshal_wide_operand(
                context,
                builder,
                is_x_ptr,
                x_mask_xz,
                x_width,
                nb,
                expr_context.signed,
            );

            let mask_xz = match op {
                Op::Add | Op::BitNot => {
                    let dst =
                        emit_wide_unary_op(context, builder, wide_fn_addrs::copy(), x_mask_ptr, nb);
                    emit_wide_apply_mask(context, builder, dst, nb, width);
                    dst
                }
                Op::Sub => {
                    // If any X/Z, set result mask to all-ones for the width
                    let is_xz = emit_wide_is_nonzero(context, builder, x_mask_ptr, nb);
                    let full_mask = emit_wide_fill_ones(context, builder, nb, width);
                    let zero = alloc_wide_zero(builder, nb);
                    emit_wide_select(builder, is_xz, full_mask, zero, nb)
                }
                _ => return None,
            };
            let payload = if matches!(op, Op::Sub | Op::BitNot) {
                emit_wide_binary_op(
                    context,
                    builder,
                    wide_fn_addrs::band_not(),
                    payload,
                    mask_xz,
                    nb,
                )
            } else {
                payload
            };
            Some((payload, Some(mask_xz)))
        } else {
            Some((payload, None))
        }
    }

    fn build_binary_wide_binary(
        &self,
        context: &mut CraneliftContext,
        builder: &mut FunctionBuilder,
    ) -> Option<(CraneliftValue, Option<CraneliftValue>)> {
        let ProtoExpression::Binary {
            x,
            op,
            y,
            expr_context,
            ..
        } = self
        else {
            unreachable!()
        };

        let width = expr_context.width;
        let signed = expr_context.binary_operand_signed(*op, x.expr_context(), y.expr_context());
        // `materialized_width`, not `width()`: the unsized all-bit sentinel
        // (`'1`) reports width 0 and is filled from its context, and a 0 here
        // tells the marshaller there is nothing to resize -- which left the
        // high words of a >128-bit operand zeroed, so `x == '1` was false.
        let x_width = x.materialized_width();
        let y_width = y.materialized_width();

        let (x_payload, x_mask_xz) = x.build_binary(context, builder)?;
        let (y_payload, y_mask_xz) = y.build_binary(context, builder)?;

        // Determine the native byte size for the operation
        let op_nb = calc_native_bytes(width.max(x_width).max(y_width));

        // Marshal each operand into an op_nb buffer.  Pick pointer-vs-register
        // by `returns_wide_pointer()`, NOT `is_wide_ptr(width())`: a node whose
        // `width` field exceeds its evaluation width builds a scalar register,
        // and treating that scalar as a pointer dereferences garbage (the v4
        // OoO-core wide_shl SIGSEGV).  Marshaling also resizes a narrower wide
        // operand up to op_nb — the op helpers read op_nb bytes and would else
        // over-read the adjacent variable's storage — and sign-extends in a
        // signed context (a shift count never does).
        let y_is_count = matches!(
            op,
            Op::LogicShiftL | Op::LogicShiftR | Op::ArithShiftL | Op::ArithShiftR
        );
        let x_ptr = marshal_wide_operand(
            context,
            builder,
            returns_wide_pointer(x),
            x_payload,
            x_width,
            op_nb,
            signed,
        );
        let shift_width = width.max(x_width);
        let zero_fills = (matches!(op, Op::LogicShiftR)
            || matches!(op, Op::ArithShiftR) && !signed)
            && shift_width < op_nb * 8;
        let x_ptr = if zero_fills {
            // Sign extension fills the native buffer, but logical right
            // shifts must zero-fill from the expression's logical width.
            // Copy before masking because x_ptr can alias variable storage.
            let dst = emit_wide_unary_op(context, builder, wide_fn_addrs::copy(), x_ptr, op_nb);
            emit_wide_apply_mask(context, builder, dst, op_nb, shift_width);
            dst
        } else {
            x_ptr
        };
        let y_ptr = marshal_wide_operand(
            context,
            builder,
            returns_wide_pointer(y),
            y_payload,
            y_width,
            op_nb,
            signed && !y_is_count,
        );

        // Result is comparison (1-bit I64)?
        // EqWildcard/NeWildcard are only treated as plain Eq/Ne here in
        // 2-state mode, where `a ==? b ≡ a == b` (no x/z to match).  In
        // 4-state mode wildcard matching needs mask-aware semantics, so they
        // stay out of `is_cmp` and fall through to the `_ => None` bail.
        let is_cmp = matches!(
            op,
            Op::Eq
                | Op::Ne
                | Op::Greater
                | Op::GreaterEq
                | Op::Less
                | Op::LessEq
                | Op::LogicAnd
                | Op::LogicOr
        ) || (!context.use_4state && matches!(op, Op::EqWildcard | Op::NeWildcard));

        if is_cmp {
            let nb_val = builder.ins().iconst(I32, op_nb as i64);
            let mut payload = match op {
                Op::Eq | Op::EqWildcard => call_helper_ret(
                    context,
                    builder,
                    HelperSig::Compare,
                    wide_fn_addrs::eq(),
                    &[x_ptr, y_ptr, nb_val],
                ),
                Op::Ne | Op::NeWildcard => call_helper_ret(
                    context,
                    builder,
                    HelperSig::Compare,
                    wide_fn_addrs::ne(),
                    &[x_ptr, y_ptr, nb_val],
                ),
                Op::Greater | Op::GreaterEq | Op::Less | Op::LessEq => {
                    let cmp_result = if signed {
                        // Sign-extend each operand from its OWN value width: the
                        // result width here is 1 (useless for sign location) and
                        // a single common width mislocates a narrower operand's
                        // sign.
                        let a_packed = wide_ops::pack_nb_width(op_nb, x_width);
                        let b_packed = wide_ops::pack_nb_width(op_nb, y_width);
                        let a_pv = builder.ins().iconst(I32, a_packed as i64);
                        let b_pv = builder.ins().iconst(I32, b_packed as i64);
                        call_helper_ret(
                            context,
                            builder,
                            HelperSig::Compare2,
                            wide_fn_addrs::scmp_asym(),
                            &[x_ptr, y_ptr, a_pv, b_pv],
                        )
                    } else {
                        call_helper_ret(
                            context,
                            builder,
                            HelperSig::Compare,
                            wide_fn_addrs::ucmp(),
                            &[x_ptr, y_ptr, nb_val],
                        )
                    };
                    // cmp_result is -1/0/1, convert to boolean
                    match op {
                        Op::Greater => {
                            let r =
                                builder
                                    .ins()
                                    .icmp_imm_s(IntCC::SignedGreaterThan, cmp_result, 0);
                            builder.ins().uextend(I64, r)
                        }
                        Op::GreaterEq => {
                            let r = builder.ins().icmp_imm_s(
                                IntCC::SignedGreaterThanOrEqual,
                                cmp_result,
                                0,
                            );
                            builder.ins().uextend(I64, r)
                        }
                        Op::Less => {
                            let r = builder
                                .ins()
                                .icmp_imm_s(IntCC::SignedLessThan, cmp_result, 0);
                            builder.ins().uextend(I64, r)
                        }
                        Op::LessEq => {
                            let r = builder.ins().icmp_imm_s(
                                IntCC::SignedLessThanOrEqual,
                                cmp_result,
                                0,
                            );
                            builder.ins().uextend(I64, r)
                        }
                        _ => unreachable!(),
                    }
                }
                Op::LogicAnd | Op::LogicOr => {
                    let [x_known, y_known] = [
                        (x_ptr, x_mask_xz, x, x_width),
                        (y_ptr, y_mask_xz, y, y_width),
                    ]
                    .map(|(ptr, mask, operand, operand_width)| {
                        if let Some(mask) = mask {
                            let mask_ptr = marshal_wide_operand(
                                context,
                                builder,
                                returns_wide_pointer(operand),
                                mask,
                                operand_width,
                                op_nb,
                                signed,
                            );
                            emit_wide_binary_op(
                                context,
                                builder,
                                wide_fn_addrs::band_not(),
                                ptr,
                                mask_ptr,
                                op_nb,
                            )
                        } else {
                            ptr
                        }
                    });
                    let nb_val2 = builder.ins().iconst(I32, op_nb as i64);
                    let x_nz = call_helper_ret(
                        context,
                        builder,
                        HelperSig::Reduce,
                        wide_fn_addrs::is_nonzero(),
                        &[x_known, nb_val],
                    );
                    let y_nz = call_helper_ret(
                        context,
                        builder,
                        HelperSig::Reduce,
                        wide_fn_addrs::is_nonzero(),
                        &[y_known, nb_val2],
                    );
                    if matches!(op, Op::LogicAnd) {
                        builder.ins().band(x_nz, y_nz)
                    } else {
                        builder.ins().bor(x_nz, y_nz)
                    }
                }
                _ => unreachable!(),
            };

            // Logical results can be known despite X/Z in either operand.
            let mask_xz = wide_any_xz(
                context,
                builder,
                x_mask_xz,
                y_mask_xz,
                returns_wide_pointer(x),
                returns_wide_pointer(y),
                x_width,
                y_width,
            );
            if let Some(mut is_xz) = mask_xz {
                if matches!(op, Op::Eq | Op::Ne) {
                    let mut diff = emit_wide_binary_op(
                        context,
                        builder,
                        wide_fn_addrs::bxor(),
                        x_ptr,
                        y_ptr,
                        op_nb,
                    );
                    for (mask, operand, operand_width) in
                        [(x_mask_xz, x, x_width), (y_mask_xz, y, y_width)]
                    {
                        if let Some(mask) = mask {
                            let mask = marshal_wide_operand(
                                context,
                                builder,
                                returns_wide_pointer(operand),
                                mask,
                                operand_width,
                                op_nb,
                                signed,
                            );
                            diff = emit_wide_binary_op(
                                context,
                                builder,
                                wide_fn_addrs::band_not(),
                                diff,
                                mask,
                                op_nb,
                            );
                        }
                    }
                    let mismatch = emit_wide_is_nonzero(context, builder, diff, op_nb);
                    let equal = builder.ins().bnot(mismatch);
                    is_xz = builder.ins().band(is_xz, equal);
                    // A known unequal bit dominates unknown bits elsewhere.
                    let known = builder.ins().iconst(I64, i64::from(*op == Op::Ne));
                    payload = builder.ins().select(mismatch, known, payload);
                }
                if matches!(op, Op::LogicAnd | Op::LogicOr) {
                    let not_one = builder.ins().icmp_imm_s(IntCC::Equal, payload, 0);
                    is_xz = builder.ins().band(is_xz, not_one);
                }
                if *op == Op::LogicAnd {
                    let mut x_nonzero = emit_wide_is_nonzero(context, builder, x_ptr, op_nb);
                    let mut y_nonzero = emit_wide_is_nonzero(context, builder, y_ptr, op_nb);
                    if let Some(mask) = wide_any_xz(
                        context,
                        builder,
                        x_mask_xz,
                        None,
                        returns_wide_pointer(x),
                        false,
                        x_width,
                        0,
                    ) {
                        x_nonzero = builder.ins().bor(x_nonzero, mask);
                    }
                    if let Some(mask) = wide_any_xz(
                        context,
                        builder,
                        y_mask_xz,
                        None,
                        returns_wide_pointer(y),
                        false,
                        y_width,
                        0,
                    ) {
                        y_nonzero = builder.ins().bor(y_nonzero, mask);
                    }
                    let neither_known_zero = builder.ins().band(x_nonzero, y_nonzero);
                    is_xz = builder.ins().band(is_xz, neither_known_zero);
                }
                let one = builder.ins().iconst(I64, 1);
                let payload = builder.ins().select(is_xz, context.zero, payload);
                let mask_xz = builder.ins().select(is_xz, one, context.zero);
                return Some((payload, Some(mask_xz)));
            }
            return Some((payload, None));
        }

        // Non-comparison binary op with wide result
        let result_nb = calc_native_bytes(width);
        let nb_val = builder.ins().iconst(I32, op_nb as i64);

        let payload = match op {
            Op::Add => {
                emit_wide_binary_op(context, builder, wide_fn_addrs::add(), x_ptr, y_ptr, op_nb)
            }
            Op::Sub => {
                emit_wide_binary_op(context, builder, wide_fn_addrs::sub(), x_ptr, y_ptr, op_nb)
            }
            Op::Mul => {
                emit_wide_binary_op(context, builder, wide_fn_addrs::mul(), x_ptr, y_ptr, op_nb)
            }
            Op::BitAnd if op_nb <= WIDE_INLINE_NB => {
                emit_wide_bitwise_inline(builder, Op::BitAnd, x_ptr, y_ptr, op_nb)
            }
            Op::BitAnd => {
                emit_wide_binary_op(context, builder, wide_fn_addrs::band(), x_ptr, y_ptr, op_nb)
            }
            Op::BitOr if op_nb <= WIDE_INLINE_NB => {
                emit_wide_bitwise_inline(builder, Op::BitOr, x_ptr, y_ptr, op_nb)
            }
            Op::BitOr => {
                emit_wide_binary_op(context, builder, wide_fn_addrs::bor(), x_ptr, y_ptr, op_nb)
            }
            Op::BitXor if op_nb <= WIDE_INLINE_NB => {
                emit_wide_bitwise_inline(builder, Op::BitXor, x_ptr, y_ptr, op_nb)
            }
            Op::BitXor => {
                emit_wide_binary_op(context, builder, wide_fn_addrs::bxor(), x_ptr, y_ptr, op_nb)
            }
            Op::BitXnor if op_nb <= WIDE_INLINE_NB => {
                emit_wide_bitwise_inline(builder, Op::BitXnor, x_ptr, y_ptr, op_nb)
            }
            Op::BitXnor => emit_wide_binary_op(
                context,
                builder,
                wide_fn_addrs::bxor_not(),
                x_ptr,
                y_ptr,
                op_nb,
            ),
            Op::LogicShiftL | Op::ArithShiftL
                if op_nb <= WIDE_INLINE_NB && const_shift_amount(y).is_some() =>
            {
                // Constant shift amount (concat/packed-lane assembly):
                // unrolled limb shift, no helper call.
                let c = const_shift_amount(y).unwrap();
                emit_wide_shift_const_inline(builder, x_ptr, c, op_nb, false)
            }
            Op::LogicShiftL | Op::ArithShiftL => {
                // Shift amount: extract from y_ptr as u64
                let amount = builder.ins().load(I64, MemFlagsData::trusted(), y_ptr, 0);
                let dst = alloc_wide_slot(builder, op_nb);
                call_helper_void(
                    context,
                    builder,
                    HelperSig::BinaryOp,
                    wide_fn_addrs::shl(),
                    &[dst, x_ptr, amount, nb_val],
                );
                dst
            }
            Op::LogicShiftR if op_nb <= WIDE_INLINE_NB && const_shift_amount(y).is_some() => {
                let c = const_shift_amount(y).unwrap();
                emit_wide_shift_const_inline(builder, x_ptr, c, op_nb, true)
            }
            Op::LogicShiftR => {
                let amount = builder.ins().load(I64, MemFlagsData::trusted(), y_ptr, 0);
                let dst = alloc_wide_slot(builder, op_nb);
                call_helper_void(
                    context,
                    builder,
                    HelperSig::BinaryOp,
                    wide_fn_addrs::lshr(),
                    &[dst, x_ptr, amount, nb_val],
                );
                dst
            }
            Op::ArithShiftR
                if op_nb <= WIDE_INLINE_NB
                    && !expr_context.signed
                    && const_shift_amount(y).is_some() =>
            {
                // `>>>` in an unsigned context is a logical shift.
                let c = const_shift_amount(y).unwrap();
                emit_wide_shift_const_inline(builder, x_ptr, c, op_nb, true)
            }
            Op::ArithShiftR => {
                let amount = builder.ins().load(I64, MemFlagsData::trusted(), y_ptr, 0);
                let dst = alloc_wide_slot(builder, op_nb);
                // `>>>` in an unsigned context is a logical shift (mirrors the
                // narrow path and the interpreter). Signed, marshal_wide_operand
                // already sign-extended x to the full op_nb buffer, so the fill
                // comes from the buffer's top bit (x's own width would leave the
                // extension bits unshifted).
                if expr_context.signed {
                    let packed = wide_ops::pack_nb_width(op_nb, op_nb * 8);
                    let packed_val = builder.ins().iconst(I32, packed as i64);
                    call_helper_void(
                        context,
                        builder,
                        HelperSig::BinaryOp,
                        wide_fn_addrs::ashr(),
                        &[dst, x_ptr, amount, packed_val],
                    );
                } else {
                    call_helper_void(
                        context,
                        builder,
                        HelperSig::BinaryOp,
                        wide_fn_addrs::lshr(),
                        &[dst, x_ptr, amount, nb_val],
                    );
                }
                dst
            }
            Op::Pow => {
                // Wide Pow falls back to the interpreter.
                return None;
            }
            _ => return None,
        };

        // Apply width mask
        if result_nb == op_nb {
            emit_wide_apply_mask(context, builder, payload, op_nb, width);
        }

        let shift_op = matches!(
            op,
            Op::LogicShiftL | Op::LogicShiftR | Op::ArithShiftL | Op::ArithShiftR
        );
        let (payload, mask_xz) = if shift_op && context.use_4state {
            let x_mask = x_mask_xz.map(|m| {
                let src = marshal_wide_operand(
                    context,
                    builder,
                    returns_wide_pointer(x),
                    m,
                    x_width,
                    op_nb,
                    signed,
                );
                let src = if zero_fills {
                    let dst =
                        emit_wide_unary_op(context, builder, wide_fn_addrs::copy(), src, op_nb);
                    emit_wide_apply_mask(context, builder, dst, op_nb, shift_width);
                    dst
                } else {
                    src
                };
                let amount = builder.ins().load(I64, MemFlagsData::trusted(), y_ptr, 0);
                let dst = alloc_wide_slot(builder, op_nb);
                let (helper, last) = match op {
                    Op::LogicShiftL | Op::ArithShiftL => (wide_fn_addrs::shl(), nb_val),
                    Op::ArithShiftR if expr_context.signed => {
                        let packed = wide_ops::pack_nb_width(op_nb, op_nb * 8);
                        (
                            wide_fn_addrs::ashr(),
                            builder.ins().iconst(I32, packed as i64),
                        )
                    }
                    _ => (wide_fn_addrs::lshr(), nb_val),
                };
                call_helper_void(
                    context,
                    builder,
                    HelperSig::BinaryOp,
                    helper,
                    &[dst, src, amount, last],
                );
                if result_nb == op_nb {
                    emit_wide_apply_mask(context, builder, dst, op_nb, width);
                }
                dst
            });
            let y_is_xz = wide_any_xz(
                context,
                builder,
                None,
                y_mask_xz,
                false,
                returns_wide_pointer(y),
                0,
                y_width,
            );
            match y_is_xz {
                Some(y_is_xz) => {
                    let full_mask = emit_wide_fill_ones(context, builder, op_nb, width);
                    let zero = alloc_wide_zero(builder, op_nb);
                    let shifted = x_mask.unwrap_or(zero);
                    let mask = emit_wide_select(builder, y_is_xz, full_mask, shifted, op_nb);
                    let payload = emit_wide_select(builder, y_is_xz, zero, payload, op_nb);
                    (payload, Some(mask))
                }
                None => (payload, x_mask),
            }
        } else {
            // 4-state handling for arithmetic/bitwise ops
            let mask_xz = self.build_wide_4state_binary_mask(
                context,
                builder,
                op,
                &WideOperandPair {
                    x_mask_xz,
                    y_mask_xz,
                    x_ptr,
                    y_ptr,
                    x_width,
                    y_width,
                    x_is_ptr: returns_wide_pointer(x),
                    y_is_ptr: returns_wide_pointer(y),
                    width,
                    op_nb,
                    signed,
                },
            );
            (payload, mask_xz)
        };
        let payload = if matches!(
            op,
            Op::Add | Op::Sub | Op::Mul | Op::BitAnd | Op::BitOr | Op::BitXor | Op::BitXnor
        ) && let Some(mask) = mask_xz
        {
            // Unknown results are X (payload=0), never input Z (payload=1).
            emit_wide_binary_op(
                context,
                builder,
                wide_fn_addrs::band_not(),
                payload,
                mask,
                op_nb,
            )
        } else {
            payload
        };

        // A ≤128-bit node computed in the wide-ptr domain (a narrowing
        // `as` cast keeps its operand in the source domain): the caller
        // consumes a scalar, so hand back the masked low bits instead of
        // the result-slot pointer.
        if !is_wide_ptr(width) {
            let wide = width > 64;
            let load_scalar = |builder: &mut FunctionBuilder, ptr: CraneliftValue| {
                if wide {
                    let lo = builder.ins().load(I64, MemFlagsData::trusted(), ptr, 0);
                    let hi = builder.ins().load(I64, MemFlagsData::trusted(), ptr, 8);
                    builder.ins().iconcat(lo, hi)
                } else {
                    builder.ins().load(I64, MemFlagsData::trusted(), ptr, 0)
                }
            };
            let width_mask = gen_mask_for_width(width);
            let p = load_scalar(builder, payload);
            let p = band_const(builder, p, width_mask, wide);
            let m = mask_xz.map(|mp| {
                let m = load_scalar(builder, mp);
                band_const(builder, m, width_mask, wide)
            });
            return Some((p, m));
        }

        Some((payload, mask_xz))
    }

    /// Build 4-state mask_xz for wide binary ops.
    fn build_wide_4state_binary_mask(
        &self,
        context: &mut CraneliftContext,
        builder: &mut FunctionBuilder,
        op: &Op,
        operands: &WideOperandPair,
    ) -> Option<CraneliftValue> {
        let WideOperandPair {
            x_mask_xz,
            y_mask_xz,
            x_ptr,
            y_ptr,
            x_width,
            y_width,
            x_is_ptr,
            y_is_ptr,
            width,
            op_nb,
            signed,
        } = *operands;
        if !context.use_4state {
            return None;
        }
        match op {
            Op::BitAnd | Op::BitOr | Op::BitXor | Op::BitXnor => {
                // X/Z sign bits extend exactly like payload sign bits. Use
                // the same widths and propagated signedness for both.
                let x_mask_ptr = x_mask_xz.map(|m| {
                    marshal_wide_operand(context, builder, x_is_ptr, m, x_width, op_nb, signed)
                });
                let y_mask_ptr = y_mask_xz.map(|m| {
                    marshal_wide_operand(context, builder, y_is_ptr, m, y_width, op_nb, signed)
                });
                // For bitwise ops with 4-state, compute mask using helper calls
                let (x_m, y_m) = match (x_mask_ptr, y_mask_ptr) {
                    (Some(x), Some(y)) => (x, y),
                    (Some(x), None) => (x, alloc_wide_zero(builder, op_nb)),
                    (None, Some(y)) => (alloc_wide_zero(builder, op_nb), y),
                    (None, None) => return None,
                };

                let result_mask = match op {
                    Op::BitAnd => {
                        // mask = (x_m & y_m) | (x_m & ~y_m & y_p) | (y_m & ~x_m & x_p)
                        let t1 = emit_wide_binary_op(
                            context,
                            builder,
                            wide_fn_addrs::band(),
                            x_m,
                            y_m,
                            op_nb,
                        );
                        let t2 = emit_wide_binary_op(
                            context,
                            builder,
                            wide_fn_addrs::band_not(),
                            x_m,
                            y_m,
                            op_nb,
                        );
                        let t3 = emit_wide_binary_op(
                            context,
                            builder,
                            wide_fn_addrs::band(),
                            t2,
                            y_ptr,
                            op_nb,
                        );
                        let t4 = emit_wide_binary_op(
                            context,
                            builder,
                            wide_fn_addrs::band_not(),
                            y_m,
                            x_m,
                            op_nb,
                        );
                        let t5 = emit_wide_binary_op(
                            context,
                            builder,
                            wide_fn_addrs::band(),
                            t4,
                            x_ptr,
                            op_nb,
                        );
                        let t6 = emit_wide_binary_op(
                            context,
                            builder,
                            wide_fn_addrs::bor(),
                            t1,
                            t3,
                            op_nb,
                        );
                        emit_wide_binary_op(context, builder, wide_fn_addrs::bor(), t6, t5, op_nb)
                    }
                    Op::BitOr => {
                        // mask = (x_m & y_m) | (x_m & ~y_m & ~y_p) | (y_m & ~x_m & ~x_p)
                        let t1 = emit_wide_binary_op(
                            context,
                            builder,
                            wide_fn_addrs::band(),
                            x_m,
                            y_m,
                            op_nb,
                        );
                        let ny_m =
                            emit_wide_unary_op(context, builder, wide_fn_addrs::bnot(), y_m, op_nb);
                        let ny_p = emit_wide_unary_op(
                            context,
                            builder,
                            wide_fn_addrs::bnot(),
                            y_ptr,
                            op_nb,
                        );
                        let t2 = emit_wide_binary_op(
                            context,
                            builder,
                            wide_fn_addrs::band(),
                            x_m,
                            ny_m,
                            op_nb,
                        );
                        let t3 = emit_wide_binary_op(
                            context,
                            builder,
                            wide_fn_addrs::band(),
                            t2,
                            ny_p,
                            op_nb,
                        );
                        let nx_m =
                            emit_wide_unary_op(context, builder, wide_fn_addrs::bnot(), x_m, op_nb);
                        let nx_p = emit_wide_unary_op(
                            context,
                            builder,
                            wide_fn_addrs::bnot(),
                            x_ptr,
                            op_nb,
                        );
                        let t4 = emit_wide_binary_op(
                            context,
                            builder,
                            wide_fn_addrs::band(),
                            y_m,
                            nx_m,
                            op_nb,
                        );
                        let t5 = emit_wide_binary_op(
                            context,
                            builder,
                            wide_fn_addrs::band(),
                            t4,
                            nx_p,
                            op_nb,
                        );
                        let t6 = emit_wide_binary_op(
                            context,
                            builder,
                            wide_fn_addrs::bor(),
                            t1,
                            t3,
                            op_nb,
                        );
                        emit_wide_binary_op(context, builder, wide_fn_addrs::bor(), t6, t5, op_nb)
                    }
                    Op::BitXor | Op::BitXnor => {
                        // mask = x_m | y_m
                        emit_wide_binary_op(context, builder, wide_fn_addrs::bor(), x_m, y_m, op_nb)
                    }
                    _ => unreachable!(),
                };
                emit_wide_apply_mask(context, builder, result_mask, op_nb, width);
                Some(result_mask)
            }
            Op::Add | Op::Sub | Op::Mul => {
                // If any operand has X/Z, result mask = all-ones for width
                let is_xz = wide_any_xz(
                    context, builder, x_mask_xz, y_mask_xz, x_is_ptr, y_is_ptr, x_width, y_width,
                )?;
                let full_mask = emit_wide_fill_ones(context, builder, op_nb, width);
                let zero = alloc_wide_zero(builder, op_nb);
                Some(emit_wide_select(builder, is_xz, full_mask, zero, op_nb))
            }
            _ => None,
        }
    }

    /// Assemble a 65..=128-bit concatenation into its two I64 halves.
    ///
    /// The accumulate form shifts an I128 per element, and that lowers to a
    /// variable-amount sequence — two shifts, a complement shift and two `cmov`
    /// fixups — even for a constant amount, so a bit-assembled vector pays some
    /// fifteen instructions per element.  Positions are compile-time constants,
    /// so place each element into the half it lands in instead.
    ///
    /// Declines on an element wider than 64 bits: that one is an I128 itself.
    fn build_binary_i128_concat_into(
        &self,
        context: &mut CraneliftContext,
        builder: &mut FunctionBuilder,
    ) -> Option<(CraneliftValue, Option<CraneliftValue>)> {
        let ProtoExpression::Concatenation {
            elements, width, ..
        } = self
        else {
            unreachable!()
        };

        let mut total = 0usize;
        for (expr, repeat, elem_width) in elements {
            if *elem_width > 64 || expr.width() > 64 || returns_wide_pointer(expr) {
                return None;
            }
            total += elem_width * repeat;
        }
        if total != *width {
            return None;
        }

        let mut halves: Vec<Option<CraneliftValue>> = vec![None; 2];
        let mut halves_xz: Vec<Option<CraneliftValue>> = vec![None; 2];
        let mut pos = *width;
        for (expr, repeat, elem_width) in elements {
            let repeat = *repeat;
            let ew = *elem_width;
            if repeat == 0 || ew == 0 {
                continue;
            }
            let elem_is_zero = matches!(
                expr.as_ref(),
                ProtoExpression::Value { value, .. }
                    if !value.is_xz() && value.payload().iter_u64_digits().next().is_none()
            );
            if elem_is_zero {
                pos -= ew * repeat;
                continue;
            }
            let (elem_payload, elem_mask_xz) = expr.build_binary(context, builder)?;
            let elem_payload = concat_element_word(builder, elem_payload);
            let elem_mask_xz = elem_mask_xz.map(|m| concat_element_word(builder, m));
            for _ in 0..repeat {
                pos -= ew;
                place_concat_element(builder, &mut halves, elem_payload, pos, ew);
                if let Some(m) = elem_mask_xz {
                    place_concat_element(builder, &mut halves_xz, m, pos, ew);
                }
            }
        }

        let zero = builder.ins().iconst(I64, 0);
        let lo = halves[0].unwrap_or(zero);
        let hi = halves[1].unwrap_or(zero);
        let payload = builder.ins().iconcat(lo, hi);
        let mask_xz = context.use_4state.then(|| {
            let lo = halves_xz[0].unwrap_or(zero);
            let hi = halves_xz[1].unwrap_or(zero);
            builder.ins().iconcat(lo, hi)
        });
        Some((payload, mask_xz))
    }

    /// Assemble a wide concatenation straight into its destination words.
    ///
    /// [`Self::build_binary_wide_concat`] accumulates instead — a full-width
    /// shift plus a full-width OR per element, each into a fresh stack slot —
    /// so it costs elements × words, and a bit-assembled vector grows
    /// quadratically in the width with a frame to match.  Positions are
    /// compile-time constants, so place each element in the word (or word pair)
    /// it lands in and store each word once.
    ///
    /// Wide elements arrive as pointers and keep the accumulate form: placing
    /// their words individually was measured and bought nothing.
    fn build_binary_wide_concat_into(
        &self,
        context: &mut CraneliftContext,
        builder: &mut FunctionBuilder,
    ) -> Option<(CraneliftValue, Option<CraneliftValue>)> {
        let ProtoExpression::Concatenation {
            elements, width, ..
        } = self
        else {
            unreachable!()
        };

        let nb = calc_native_bytes(*width);
        let nw = nb / 8;
        // The placement assumes the elements exactly tile `[0, width)`, each in
        // a single 64-bit register.  The native backend also places a wider
        // element word by word, which keeps the cost linear in the words
        // where the accumulate form pays a full-width shift and OR per element.
        let split_wide = crate::backend::native::enabled()
            && std::env::var("VERYL_NATIVE_CONCAT_SPLIT").as_deref() != Ok("0");
        let mut total = 0usize;
        for (expr, repeat, elem_width) in elements {
            let narrow = *elem_width <= 64 && expr.width() <= 64 && !returns_wide_pointer(expr);
            if !narrow && !(split_wide && expr.width() == *elem_width) {
                return None;
            }
            total += elem_width * repeat;
        }
        if nw == 0 || total != *width {
            return None;
        }

        let mut words: Vec<Option<CraneliftValue>> = vec![None; nw];
        let mut words_xz: Vec<Option<CraneliftValue>> = vec![None; nw];
        let mut pos = *width;
        for (expr, repeat, elem_width) in elements {
            let repeat = *repeat;
            if repeat == 0 {
                continue;
            }
            let ew = *elem_width;
            if ew == 0 {
                continue;
            }
            // A zero element contributes no bits, so a long zero pad is free
            // here; the accumulate form has to shift past it.
            let elem_is_zero = matches!(
                expr.as_ref(),
                ProtoExpression::Value { value, .. }
                    if !value.is_xz() && value.payload().iter_u64_digits().next().is_none()
            );
            if elem_is_zero {
                pos -= ew * repeat;
                continue;
            }
            let (elem_payload, elem_mask_xz) = expr.build_binary(context, builder)?;
            if ew > 64 {
                let parts = concat_element_words(builder, elem_payload, expr, ew);
                let parts_xz = elem_mask_xz.map(|m| concat_element_words(builder, m, expr, ew));
                for _ in 0..repeat {
                    pos -= ew;
                    for (k, &v) in parts.iter().enumerate() {
                        let w = (ew - k * 64).min(64);
                        place_concat_element(builder, &mut words, v, pos + k * 64, w);
                        if let Some(px) = &parts_xz {
                            place_concat_element(builder, &mut words_xz, px[k], pos + k * 64, w);
                        }
                    }
                }
                continue;
            }
            let elem_payload = concat_element_word(builder, elem_payload);
            let elem_mask_xz = elem_mask_xz.map(|m| concat_element_word(builder, m));
            // A repeated bit is placed as `0 - bit` runs of up to a word each,
            // not one shift-and-OR per bit.
            if ew == 1 && repeat > 1 {
                let fill = builder.ins().ineg(elem_payload);
                let fill_xz = elem_mask_xz.map(|m| builder.ins().ineg(m));
                let mut remaining = repeat;
                while remaining > 0 {
                    let piece = remaining.min(64);
                    pos -= piece;
                    let run = |builder: &mut FunctionBuilder, v: CraneliftValue| {
                        if piece == 64 {
                            v
                        } else {
                            builder.ins().band_imm_s(v, ((1u64 << piece) - 1) as i64)
                        }
                    };
                    let v = run(builder, fill);
                    place_concat_element(builder, &mut words, v, pos, piece);
                    if let Some(fx) = fill_xz {
                        let m = run(builder, fx);
                        place_concat_element(builder, &mut words_xz, m, pos, piece);
                    }
                    remaining -= piece;
                }
                continue;
            }
            for _ in 0..repeat {
                pos -= ew;
                place_concat_element(builder, &mut words, elem_payload, pos, ew);
                if let Some(m) = elem_mask_xz {
                    place_concat_element(builder, &mut words_xz, m, pos, ew);
                }
            }
        }

        let zero = builder.ins().iconst(I64, 0);
        let acc = alloc_wide_slot(builder, nb);
        for (i, w) in words.iter().enumerate() {
            let v = w.unwrap_or(zero);
            builder
                .ins()
                .store(MemFlagsData::trusted(), v, acc, (i * 8) as i32);
        }
        let acc_xz = context.use_4state.then(|| {
            let p = alloc_wide_slot(builder, nb);
            for (i, w) in words_xz.iter().enumerate() {
                let v = w.unwrap_or(zero);
                builder
                    .ins()
                    .store(MemFlagsData::trusted(), v, p, (i * 8) as i32);
            }
            p
        });

        emit_wide_apply_mask(context, builder, acc, nb, *width);
        if let Some(xz) = acc_xz {
            emit_wide_apply_mask(context, builder, xz, nb, *width);
        }
        Some((acc, acc_xz))
    }

    fn build_binary_wide_concat(
        &self,
        context: &mut CraneliftContext,
        builder: &mut FunctionBuilder,
    ) -> Option<(CraneliftValue, Option<CraneliftValue>)> {
        if let Some(built) = self.build_binary_wide_concat_into(context, builder) {
            return Some(built);
        }

        let ProtoExpression::Concatenation {
            elements, width, ..
        } = self
        else {
            unreachable!()
        };

        let nb = calc_native_bytes(*width);
        let mut acc = alloc_wide_zero(builder, nb);
        let mut acc_xz: Option<CraneliftValue> = if context.use_4state {
            Some(alloc_wide_zero(builder, nb))
        } else {
            None
        };

        let nb_val = builder.ins().iconst(I32, nb as i64);

        for (expr, repeat, elem_width) in elements {
            let repeat = *repeat;
            if repeat == 0 {
                continue;
            }
            let ew = *elem_width;

            // A constant-zero run only shifts the accumulator, so collapse it to
            // one shift: the per-step path below allocates a fresh wide slot each
            // iteration, and a long zero pad would grow the frame past the stack.
            let elem_is_zero = matches!(
                expr.as_ref(),
                ProtoExpression::Value { value, .. }
                    if !value.is_xz() && value.payload().iter_u64_digits().next().is_none()
            );
            if repeat > 1 && elem_is_zero {
                if nb <= WIDE_INLINE_NB {
                    acc =
                        emit_wide_shift_const_inline(builder, acc, (ew * repeat) as u64, nb, false);
                    if let Some(acc_xz_val) = acc_xz {
                        acc_xz = Some(emit_wide_shift_const_inline(
                            builder,
                            acc_xz_val,
                            (ew * repeat) as u64,
                            nb,
                            false,
                        ));
                    }
                    continue;
                }
                let amount = builder.ins().iconst(I64, (ew * repeat) as i64);
                let new_acc = alloc_wide_slot(builder, nb);
                call_helper_void(
                    context,
                    builder,
                    HelperSig::BinaryOp,
                    wide_fn_addrs::shl(),
                    &[new_acc, acc, amount, nb_val],
                );
                acc = new_acc;
                if let Some(acc_xz_val) = acc_xz {
                    let new_xz = alloc_wide_slot(builder, nb);
                    call_helper_void(
                        context,
                        builder,
                        HelperSig::BinaryOp,
                        wide_fn_addrs::shl(),
                        &[new_xz, acc_xz_val, amount, nb_val],
                    );
                    acc_xz = Some(new_xz);
                }
                continue;
            }

            let (elem_payload, elem_mask_xz) = expr.build_binary(context, builder)?;

            // Each element is zero-extended to `nb` before the nb-wide
            // `wide_shl`/`wide_bor` below (a short element's slot spans only its
            // own width).  `returns_wide_pointer` over `is_wide_ptr(width())` is
            // defense-in-depth here: concat operand widths are self-determined,
            // so the two agree today.
            let elem_is_ptr = returns_wide_pointer(expr);
            let elem_ptr =
                wide_operand_as_ptr(builder, elem_is_ptr, expr.width(), elem_payload, nb);
            let elem_xz_ptr = elem_mask_xz
                .map(|m| wide_operand_as_ptr(builder, elem_is_ptr, expr.width(), m, nb));

            for _ in 0..repeat {
                if nb <= WIDE_INLINE_NB {
                    // acc = (acc << ew) | elem, fully unrolled (the shift
                    // amount is the compile-time element width) — the
                    // helper-call form of this accumulation was the top
                    // wide hot spot (measured 12M shl + 11.6M bor per
                    // pe_core cmp run, ~97% at nb=32).
                    let sh = emit_wide_shift_const_inline(builder, acc, ew as u64, nb, false);
                    acc = emit_wide_bitwise_inline(builder, Op::BitOr, sh, elem_ptr, nb);
                    if let Some(acc_xz_val) = acc_xz {
                        let shx =
                            emit_wide_shift_const_inline(builder, acc_xz_val, ew as u64, nb, false);
                        acc_xz = if let Some(elem_xz) = elem_xz_ptr {
                            Some(emit_wide_bitwise_inline(
                                builder,
                                Op::BitOr,
                                shx,
                                elem_xz,
                                nb,
                            ))
                        } else {
                            Some(shx)
                        };
                    }
                    continue;
                }
                // acc <<= ew
                let amount = builder.ins().iconst(I64, ew as i64);
                let new_acc = alloc_wide_slot(builder, nb);
                call_helper_void(
                    context,
                    builder,
                    HelperSig::BinaryOp,
                    wide_fn_addrs::shl(),
                    &[new_acc, acc, amount, nb_val],
                );
                // acc |= elem
                let result = emit_wide_binary_op(
                    context,
                    builder,
                    wide_fn_addrs::bor(),
                    new_acc,
                    elem_ptr,
                    nb,
                );
                acc = result;

                if let Some(acc_xz_val) = acc_xz {
                    let new_xz = alloc_wide_slot(builder, nb);
                    call_helper_void(
                        context,
                        builder,
                        HelperSig::BinaryOp,
                        wide_fn_addrs::shl(),
                        &[new_xz, acc_xz_val, amount, nb_val],
                    );
                    acc_xz = if let Some(elem_xz) = elem_xz_ptr {
                        Some(emit_wide_binary_op(
                            context,
                            builder,
                            wide_fn_addrs::bor(),
                            new_xz,
                            elem_xz,
                            nb,
                        ))
                    } else {
                        Some(new_xz)
                    };
                }
            }
        }

        // Apply width mask
        emit_wide_apply_mask(context, builder, acc, nb, *width);
        if let Some(xz) = acc_xz {
            emit_wide_apply_mask(context, builder, xz, nb, *width);
        }

        Some((acc, acc_xz))
    }

    fn build_binary_wide_ternary(
        &self,
        context: &mut CraneliftContext,
        builder: &mut FunctionBuilder,
    ) -> Option<(CraneliftValue, Option<CraneliftValue>)> {
        let ProtoExpression::Ternary {
            cond,
            true_expr,
            false_expr,
            width,
            ..
        } = self
        else {
            unreachable!()
        };

        let nb = calc_native_bytes(*width);
        let (cond_payload, cond_mask_xz) = cond.build_binary(context, builder)?;
        let (true_payload, true_mask_xz) = true_expr.build_binary(context, builder)?;
        let (false_payload, false_mask_xz) = false_expr.build_binary(context, builder)?;

        // Condition is always narrow
        let cond_wide = cond.width() > 64;
        let effective_cond = if let Some(mask_xz) = cond_mask_xz {
            builder.ins().band_not(cond_payload, mask_xz)
        } else {
            cond_payload
        };
        let cond_nz = icmp_const(builder, IntCC::NotEqual, effective_cond, 0, cond_wide);

        // Materialize a branch as a wide pointer for `emit_wide_select`, deciding
        // pointer-vs-scalar by the ACTUAL value (`returns_wide_pointer`), not
        // `is_wide_ptr(width())`: a Binary whose `width` FIELD exceeds its
        // evaluation width (a narrowing `as`/slice keeps an operand in wide
        // storage) builds a SCALAR despite `width() > 128`. Trusting the field
        // would deref that scalar as a pointer → SIGSEGV. Force-store a scalar
        // into a fresh zeroed slot.
        let to_wide_ptr =
            |builder: &mut FunctionBuilder, expr: &ProtoExpression, val: CraneliftValue| {
                if returns_wide_pointer(expr) {
                    // Widen a short branch to `nb` before `emit_wide_select`
                    // strides it (mixed-width case arms: a 136-bit branch → a
                    // 256-bit dst). Size by `materialized_width`, not `width()`,
                    // which is 0 for a sentinel branch (see `materialized_width`).
                    widen_wide_ptr(
                        builder,
                        val,
                        calc_native_bytes(expr.materialized_width()),
                        nb,
                    )
                } else {
                    let slot = alloc_wide_zero(builder, nb);
                    builder.ins().store(MemFlagsData::trusted(), val, slot, 0);
                    slot
                }
            };

        let true_ptr = to_wide_ptr(builder, true_expr, true_payload);
        let false_ptr = to_wide_ptr(builder, false_expr, false_payload);

        let payload = emit_wide_select(builder, cond_nz, true_ptr, false_ptr, nb);

        // 4-state
        let mask_xz = if context.use_4state {
            let t_xz = true_mask_xz
                .map(|m| to_wide_ptr(builder, true_expr, m))
                .unwrap_or_else(|| alloc_wide_zero(builder, nb));
            let f_xz = false_mask_xz
                .map(|m| to_wide_ptr(builder, false_expr, m))
                .unwrap_or_else(|| alloc_wide_zero(builder, nb));
            Some(emit_wide_select(builder, cond_nz, t_xz, f_xz, nb))
        } else {
            None
        };

        Some((payload, mask_xz))
    }
}

#[cfg(test)]
mod tests {
    use super::super::runtime::{LAST_FRAME_SLOTS, build_binary_marked};
    use crate::ir::variable::VarOffset;
    use crate::ir::{
        Config, ExpressionContext, Op, ProtoAssignStatement, ProtoExpression, ProtoStatement, Value,
    };
    use veryl_analyzer::value::ValueU64;
    use veryl_parser::token_range::TokenRange;

    fn ctx(width: usize) -> ExpressionContext {
        ExpressionContext {
            width,
            signed: false,
        }
    }

    fn lit(v: u64, w: usize) -> ProtoExpression {
        ProtoExpression::Value {
            value: Value::U64(ValueU64 {
                payload: v,
                mask_xz: 0,
                width: w as u32,
                signed: false,
            }),
            width: w,
            expr_context: ctx(w),
        }
    }

    fn cvar(off: isize, w: usize) -> ProtoExpression {
        ProtoExpression::Variable {
            var_offset: VarOffset::Comb(off),
            select: None,
            dynamic_select: None,
            width: w,
            var_full_width: w,
            expr_context: ctx(w),
        }
    }

    #[test]
    fn dynamic_wide_array_slices_bound_scratch_to_the_result() {
        use crate::ir::variable::native_bytes;

        for use_4state in [false, true] {
            for width in [1, 64, 65, 128, 129, 189, 256] {
                let mut reference_frame = None;
                for source_width in [320, 4096, 65536] {
                    let nb = native_bytes(source_width);
                    let result_nb = native_bytes(width);
                    let stride = nb * if use_4state { 2 } else { 1 };
                    let base = 64;
                    let dst = base + stride * 4;
                    let stmt = ProtoStatement::Assign(ProtoAssignStatement {
                        dst: VarOffset::Comb(dst as isize),
                        dst_width: width,
                        select: None,
                        dynamic_select: None,
                        rhs_select: None,
                        expr: ProtoExpression::DynamicVariable {
                            base_offset: VarOffset::Comb(base as isize),
                            stride: stride as isize,
                            element_native_bytes: nb,
                            index_expr: Box::new(cvar(0, 3)),
                            num_elements: 4,
                            select: Some((width + 21, 22)),
                            dynamic_select: None,
                            width,
                            expr_context: ctx(width),
                        },
                        dst_ff_current_offset: 0,
                        comb_direct: false,
                        token: TokenRange::default(),
                    });
                    let config = Config {
                        use_4state,
                        dump_cranelift: true,
                        ..Default::default()
                    };
                    let (func, _mapping) =
                        build_binary_marked(&config, vec![stmt], true, None).unwrap();
                    let frame = LAST_FRAME_SLOTS.with(|c| c.get());
                    if width <= 128 {
                        assert_eq!(frame, (0, 0));
                    } else {
                        assert!(frame.1 <= (result_nb * 4) as u64);
                    }
                    assert_eq!(*reference_frame.get_or_insert(frame), frame);

                    let mut comb = vec![0u64; (dst + result_nb * 2 + 64) / 8];
                    let bytes = unsafe {
                        std::slice::from_raw_parts_mut(
                            comb.as_mut_ptr().cast::<u8>(),
                            comb.len() * 8,
                        )
                    };
                    for (i, byte) in bytes[base..dst].iter_mut().enumerate() {
                        *byte = (i as u8).wrapping_mul(37).wrapping_add(0x5a);
                    }
                    let mut ff = [0u64; 16];
                    let mut log = [0u64; 64];
                    for (index, unknown) in [(0, 0), (4, 0), (3, 0), (7, 0), (1, 4), (0, 0)] {
                        bytes[0] = index;
                        bytes[1] = if use_4state { unknown } else { 0 };
                        bytes[dst..dst + result_nb * 2].fill(0xaa);
                        unsafe {
                            func(
                                ff.as_mut_ptr().cast(),
                                bytes.as_mut_ptr(),
                                log.as_mut_ptr().cast(),
                                0,
                            );
                        }
                        let valid = index < 4 && (!use_4state || unknown == 0);
                        for plane in 0..if use_4state { 2 } else { 1 } {
                            for bit in 0..result_nb * 8 {
                                let expected = bit < width
                                    && if valid {
                                        let source = base + index as usize * stride + plane * nb;
                                        bytes[source + (bit + 22) / 8] >> ((bit + 22) % 8) & 1 != 0
                                    } else {
                                        plane == 1
                                    };
                                let actual =
                                    bytes[dst + plane * result_nb + bit / 8] >> (bit % 8) & 1 != 0;
                                assert_eq!(
                                    actual, expected,
                                    "source={source_width} width={width} four_state={use_4state} index={index} unknown={unknown} plane={plane} bit={bit}"
                                );
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn a_concat_narrows_an_element_that_a_wide_context_built_as_i128() {
        // A comparison carrying a >64-bit context evaluates in I128 and the
        // one-bit mask over it stays I128, because the operand's logical width
        // decides the type.  The concatenation's accumulator is I64, and
        // OR-ing the two panicked x64 lowering.
        let eq = ProtoExpression::Binary {
            x: Box::new(cvar(0, 2)),
            op: Op::Eq,
            y: Box::new(lit(1, 2)),
            width: 110,
            expr_context: ctx(110),
        };
        let masked = ProtoExpression::Binary {
            x: Box::new(eq),
            op: Op::BitAnd,
            y: Box::new(lit(1, 1)),
            width: 1,
            expr_context: ctx(1),
        };
        let b = cvar(8, 1);
        let concat = ProtoExpression::Concatenation {
            elements: vec![
                (Box::new(b.clone()), 1, 1),
                (Box::new(masked), 1, 1),
                (Box::new(b), 1, 1),
            ],
            width: 3,
            expr_context: ctx(3),
        };
        let stmt = ProtoStatement::Assign(ProtoAssignStatement {
            dst: VarOffset::Comb(16),
            dst_width: 3,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: concat,
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: TokenRange::default(),
        });

        assert!(
            build_binary_marked(&Config::default(), vec![stmt], true, None).is_some(),
            "the concat must compile"
        );
    }

    /// Wide scratch must be bounded by the widest statement, not by the
    /// chunk's statement count.
    #[test]
    fn wide_scratch_slots_do_not_scale_with_statement_count() {
        fn slots_for(n: usize) -> usize {
            let stmts: Vec<ProtoStatement> = (0..n)
                .map(|i| {
                    ProtoStatement::Assign(ProtoAssignStatement {
                        dst: VarOffset::Comb(64 + (i * 32) as isize),
                        dst_width: 256,
                        select: None,
                        dynamic_select: None,
                        rhs_select: None,
                        expr: ProtoExpression::Binary {
                            x: Box::new(cvar(0, 256)),
                            op: Op::BitXor,
                            y: Box::new(cvar(32, 256)),
                            width: 256,
                            expr_context: ctx(256),
                        },
                        dst_ff_current_offset: 0,
                        comb_direct: false,
                        token: TokenRange::default(),
                    })
                })
                .collect();
            assert!(
                build_binary_marked(&Config::default(), stmts, true, None).is_some(),
                "the wide chunk must compile"
            );
            LAST_FRAME_SLOTS.with(|c| c.get().0)
        }

        let few = slots_for(4);
        let many = slots_for(256);
        assert!(few > 0, "a wide xor is expected to need scratch at all");
        assert_eq!(
            few, many,
            "wide scratch slots must be reused across statements"
        );
    }

    /// A static-window wide RMW must merge into the destination instead of
    /// materialising the whole new value in scratch first.
    #[test]
    fn wide_static_window_store_allocates_no_whole_value_scratch() {
        fn frame_for(
            dst_width: usize,
            sel: (usize, usize),
            rhs: Option<(usize, usize)>,
        ) -> (usize, u64) {
            let stmt = ProtoStatement::Assign(ProtoAssignStatement {
                dst: VarOffset::Comb(0),
                dst_width,
                select: Some(sel),
                dynamic_select: None,
                rhs_select: rhs,
                expr: cvar((dst_width / 8) as isize, dst_width),
                dst_ff_current_offset: 0,
                comb_direct: false,
                token: TokenRange::default(),
            });
            assert!(
                build_binary_marked(&Config::default(), vec![stmt], true, None).is_some(),
                "the wide bit-select store must compile"
            );
            LAST_FRAME_SLOTS.with(|c| c.get())
        }

        // A plain window, and the reported shape: one 736-bit stage of a
        // 73600-bit shift register moved one stage up.
        let plain = frame_for(1024, (70, 0), None);
        let windowed_source = frame_for(73600, (1471, 736), Some((735, 0)));
        assert_eq!(
            [plain, windowed_source],
            [(0, 0), (0, 0)],
            "a static window, and a windowed source, must need no wide scratch"
        );
    }
    /// Reference bytes for the static-window merge.  The chunk is invoked
    /// directly: from Veryl source, write-fusion rewrites this into a
    /// whole-value assign before the backend sees it.
    #[test]
    fn wide_static_window_store_lands_the_reference_bytes() {
        // (dst byte offset, dst_width, (beg, end), rhs_select, src byte offset, src width)
        #[allow(clippy::type_complexity)]
        let cases: &[(
            &str,
            (
                usize,
                usize,
                (usize, usize),
                Option<(usize, usize)>,
                usize,
                usize,
            ),
        )] = &[
            // Window crossing three words at an unaligned offset.
            ("unaligned", (0, 600, (306, 107), None, 128, 600)),
            // Word-aligned window, whole words taken from the source.
            ("aligned", (0, 600, (319, 192), None, 128, 600)),
            // The destination width lands mid-word and the window reaches it.
            ("clamp-in-window", (0, 500, (499, 400), None, 128, 500)),
            // The destination width lands mid-word and the window does NOT
            // reach it: the merge must still clear the bits above it.
            ("clamp-untouched", (0, 500, (199, 100), None, 128, 500)),
            // A source window narrower than the destination window: the rest
            // of the window is zeroed, not left holding the old value.
            (
                "short-source",
                (0, 600, (399, 200), Some((149, 0)), 128, 600),
            ),
            // Source window at an odd offset, moving down.
            (
                "window-down",
                (0, 600, (199, 60), Some((379, 240)), 128, 600),
            ),
            // Source and destination are the SAME variable — a stage move.
            ("self-alias", (0, 600, (399, 200), Some((199, 0)), 0, 600)),
            // A source NARROWER than the destination: the window past the
            // source's own bits reads zero, without widening it first.
            ("narrow-source", (0, 600, (399, 200), None, 128, 160)),
            // ...and with a window taken out of that narrow source.
            (
                "narrow-source-window",
                (0, 600, (399, 200), Some((159, 40)), 128, 160),
            ),
        ];

        for &(name, (dst_off, dst_width, (beg, end), rhs, src_off, src_width)) in cases {
            let stmt = ProtoStatement::Assign(ProtoAssignStatement {
                dst: VarOffset::Comb(dst_off as isize),
                dst_width,
                select: Some((beg, end)),
                dynamic_select: None,
                rhs_select: rhs,
                expr: cvar(src_off as isize, src_width),
                dst_ff_current_offset: 0,
                comb_direct: false,
                token: TokenRange::default(),
            });
            let (func, _mmap) = build_binary_marked(&Config::default(), vec![stmt], true, None)
                .unwrap_or_else(|| panic!("{name}: the wide bit-select store must compile"));

            // Dense, word-distinct patterns so a misplaced word shows up.
            let mut comb = vec![0u64; 128];
            for (i, w) in comb.iter_mut().enumerate() {
                *w = 0x0123_4567_89ab_cdefu64.wrapping_mul(i as u64 + 1) ^ ((i as u64) << 40);
            }
            let before = comb.clone();
            let mut ff = vec![0u64; 16];
            let mut log = vec![0u64; 64];
            unsafe {
                func(
                    ff.as_mut_ptr() as *const u8,
                    comb.as_mut_ptr() as *const u8,
                    log.as_mut_ptr() as *mut u8,
                    0,
                );
            }

            // Reference, read from the pre-call bytes so aliasing is covered.
            let bit = |buf: &[u64], byte_off: usize, i: usize| -> bool {
                let b = byte_off * 8 + i;
                buf[b / 64] >> (b % 64) & 1 == 1
            };
            let nb = crate::ir::variable::native_bytes(dst_width);
            // A source narrower than the destination window supplies zeros past
            // its own BUFFER (whole words, as widening into a zeroed slot did),
            // not past its declared width.
            let src_nb_bits = crate::ir::variable::native_bytes(src_width) * 8;
            let (src_bit, src_bits) = match rhs {
                Some((rbeg, rend)) => (rend, rbeg - rend + 1),
                None => (0, beg - end + 1),
            };
            let mut want = before.clone();
            for i in 0..nb * 8 {
                let v = if i >= dst_width {
                    false
                } else if i >= end && i <= beg {
                    let o = i - end;
                    o < src_bits && src_bit + o < src_nb_bits && bit(&before, src_off, src_bit + o)
                } else {
                    bit(&before, dst_off, i)
                };
                let b = dst_off * 8 + i;
                let m = 1u64 << (b % 64);
                if v {
                    want[b / 64] |= m;
                } else {
                    want[b / 64] &= !m;
                }
            }
            assert_eq!(comb, want, "{name}: merged bytes differ from the reference");
        }
    }
}

fn short_circuit_min_cost() -> usize {
    static V: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *V.get_or_init(|| {
        std::env::var("VERYL_NATIVE_SC_COST")
            .ok()
            .and_then(|s| s.parse().ok())
            .unwrap_or(12)
    })
}

/// Rough count of the operations a branch could skip.  A variable read
/// that `preload_leaves` hoists costs only its extraction; any other read
/// weighs double.
fn short_circuit_cost(e: &ProtoExpression) -> usize {
    match e {
        ProtoExpression::Value { .. } => 0,
        ProtoExpression::Variable {
            dynamic_select: None,
            width,
            var_full_width,
            select,
            ..
        } if preload_width(*width, *var_full_width, select) <= 64 => 1,
        ProtoExpression::Variable { .. } => 2,
        ProtoExpression::Unary { x, .. } | ProtoExpression::Resize { x, .. } => {
            1 + short_circuit_cost(x)
        }
        ProtoExpression::Binary { x, y, .. } => 1 + short_circuit_cost(x) + short_circuit_cost(y),
        ProtoExpression::Ternary {
            cond,
            true_expr,
            false_expr,
            ..
        } => {
            1 + short_circuit_cost(cond)
                + short_circuit_cost(true_expr)
                + short_circuit_cost(false_expr)
        }
        _ => 8,
    }
}

/// The width a static read of a variable loads, as in `build_binary`.
fn preload_width(width: usize, var_full_width: usize, select: &Option<(usize, usize)>) -> usize {
    match select {
        Some((beg, _)) => var_full_width.max(width.max(*beg + 1)),
        None => var_full_width.max(width),
    }
}

/// Loads every narrow, statically addressed variable `e` reads into the
/// load cache.
fn preload_leaves(
    e: &ProtoExpression,
    context: &mut CraneliftContext,
    builder: &mut FunctionBuilder,
) {
    match e {
        ProtoExpression::Variable {
            var_offset,
            dynamic_select: None,
            width,
            var_full_width,
            select,
            ..
        } => {
            let read_width = preload_width(*width, *var_full_width, select);
            let local = matches!(var_offset, crate::ir::VarOffset::Comb(o) if context.locals.contains_key(o));
            if read_width <= 64
                && !local
                && !context.disable_load_cache
                && !context.load_cache.contains_key(var_offset)
            {
                let _ = e.build_binary(context, builder);
            }
        }
        ProtoExpression::Unary { x, .. } | ProtoExpression::Resize { x, .. } => {
            preload_leaves(x, context, builder)
        }
        ProtoExpression::Binary { x, y, .. } => {
            preload_leaves(x, context, builder);
            preload_leaves(y, context, builder);
        }
        ProtoExpression::Ternary {
            cond,
            true_expr,
            false_expr,
            ..
        } => {
            preload_leaves(cond, context, builder);
            preload_leaves(true_expr, context, builder);
            preload_leaves(false_expr, context, builder);
        }
        _ => {}
    }
}

/// Branches to `t` when `e` is nonzero, to `f` otherwise, evaluating the
/// operands of `&&`, `||` and `!` only as far as they decide it.
fn build_cond(
    e: &ProtoExpression,
    t: cranelift::prelude::Block,
    f: cranelift::prelude::Block,
    cache: &crate::HashMap<crate::ir::VarOffset, (CraneliftValue, Option<CraneliftValue>)>,
    context: &mut CraneliftContext,
    builder: &mut FunctionBuilder,
) -> Option<()> {
    match e {
        ProtoExpression::Binary { x, op, y, .. }
            if x.width() <= 64 && y.width() <= 64 && logic_op(*op, x, y).is_some() =>
        {
            let mid = builder.create_block();
            if logic_op(*op, x, y) == Some(true) {
                build_cond(x, mid, f, cache, context, builder)?;
            } else {
                build_cond(x, t, mid, cache, context, builder)?;
            }
            builder.switch_to_block(mid);
            context.load_cache = cache.clone();
            build_cond(y, t, f, cache, context, builder)
        }
        ProtoExpression::Unary {
            op: Op::LogicNot,
            x,
            ..
        } if x.width() <= 64 => build_cond(x, f, t, cache, context, builder),
        _ => {
            let (v, m) = e.build_binary(context, builder)?;
            if m.is_some() || builder.func.dfg.value_type(v) == I128 {
                return None;
            }
            builder.ins().brif(v, t, &[], f, &[]);
            Some(())
        }
    }
}

/// `Some(true)` for an and, `Some(false)` for an or, read as conditions:
/// the logical ones, and the bitwise ones on single bits.
fn logic_op(op: Op, x: &ProtoExpression, y: &ProtoExpression) -> Option<bool> {
    let bits = x.width() == 1 && y.width() == 1;
    match op {
        Op::LogicAnd => Some(true),
        Op::LogicOr => Some(false),
        Op::BitAnd if bits => Some(true),
        Op::BitOr if bits => Some(false),
        _ => None,
    }
}
