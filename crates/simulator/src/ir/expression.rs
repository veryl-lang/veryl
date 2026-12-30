use crate::HashMap;
use crate::ir::big_array::BigArrayFold;
use crate::ir::context::{Context, Conv};
use crate::ir::string_type_utils;
use crate::ir::variable::{
    VarOffset, clip_select_to_width, is_wide_ptr, native_bytes as calc_native_bytes,
    read_native_value, value_size,
};
use crate::ir::{Op, ProtoStatement, Value};
use crate::simulator_error::SimulatorError;
use num_bigint::BigUint;
use num_traits::One;
use veryl_analyzer::ir as air;
use veryl_analyzer::value::{MaskCache, ValueU64};
use veryl_parser::resource_table::StrId;
use veryl_parser::token_range::TokenRange;

/// Value an out-of-range dynamic index reads.
///
/// IEEE 1800-2023 7.4.6 gives it the element type's default, which is `x`
/// in 4-state storage and zero in 2-state.  The address is still clamped
/// so the load stays inside the allocation; only the value the caller sees
/// comes from here.
pub fn out_of_range_read(width: usize, signed: bool, use_4state: bool) -> Value {
    if use_4state {
        Value::new_x(width, signed)
    } else {
        Value::new(0, width, signed)
    }
}

/// Build a variable read with its constant select clipped to the variable it
/// names.  `invalid_select` is an error, but an index built from a `for`
/// variable gets past it: the bounds check does not unroll the loop, and the
/// simulator does.  The bits past the variable read x (IEEE 1800-2023 11.5.1),
/// and answering that here, where a user-written select becomes a read, is
/// what stops the three backends answering it differently.
///
/// `beg >= end` throughout: a reversed range is `wrong index order`.
/// `val`, a variable's whole value (or the bytes of a string's text), with
/// its select applied: a runtime window, a constant one, or none.
#[inline(always)]
fn apply_select(
    val: Value,
    select: &Option<(usize, usize)>,
    dynamic_select: &Option<DynamicBitSelect>,
    signed: bool,
    use_4state: bool,
    mask_cache: &mut MaskCache,
) -> Value {
    let mut val = if let Some(dyn_sel) = dynamic_select {
        let Some(idx) = dyn_sel.index_expr.eval(mask_cache).to_usize() else {
            return out_of_range_read(dyn_sel.window, signed, use_4state);
        };
        dyn_sel.read_value(val, idx, use_4state)
    } else if let Some((beg, end)) = select {
        val.select(*beg, *end)
    } else {
        val
    };
    // `Value::select` drops the sign.
    val.set_signed(signed);
    val
}

pub fn storage_bounded_read(
    select: Option<(usize, usize)>,
    var_width: usize,
    width: usize,
    expr_context: ExpressionContext,
    use_4state: bool,
    build: impl FnOnce(Option<(usize, usize)>, usize, ExpressionContext) -> ProtoExpression,
) -> ProtoExpression {
    let Some((beg, end)) = select else {
        return build(None, width, expr_context);
    };
    let span = beg - end + 1;
    if beg < var_width {
        return build(select, span, expr_context);
    }
    let Some((clipped_beg, clipped_end)) = clip_select_to_width(beg, end, var_width) else {
        return ProtoExpression::Value {
            value: out_of_range_read(span, expr_context.signed, use_4state),
            width: span,
            expr_context,
        };
    };
    // Only the top overhangs, so the fill is the high element.
    let kept = clipped_beg - clipped_end + 1;
    let inner_context = ExpressionContext {
        width: kept,
        signed: false,
    };
    let inner = build(Some((clipped_beg, clipped_end)), kept, inner_context);
    let lost = span - kept;
    let fill = ProtoExpression::Value {
        value: out_of_range_read(lost, false, use_4state),
        width: lost,
        expr_context: ExpressionContext {
            width: lost,
            signed: false,
        },
    };
    ProtoExpression::Concatenation {
        elements: vec![(Box::new(fill), 1, lost), (Box::new(inner), 1, kept)],
        width: span,
        expr_context,
    }
}

/// Whether a runtime index can leave an array of `num_elements`.
///
/// A 10-bit index into 1024 entries never can, so the guards below and in
/// the two compiling backends are emitted only where they can fire.  Width
/// zero is the unsized all-bit sentinel, whose value is filled from its
/// context rather than its own width, so it is never ruled out here.
pub fn index_may_exceed(index_width: usize, num_elements: usize) -> bool {
    index_width == 0
        || index_width >= usize::BITS as usize
        || (1usize << index_width) > num_elements
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ExpressionContext {
    pub width: usize,
    pub signed: bool,
}

impl ExpressionContext {
    /// Signedness used to evaluate a binary operation. Comparison results
    /// remain unsigned, but their operands may need signed interpretation.
    pub(crate) fn binary_operand_signed(&self, op: Op, x: &Self, y: &Self) -> bool {
        match op {
            Op::Div
            | Op::Rem
            | Op::Greater
            | Op::GreaterEq
            | Op::Less
            | Op::LessEq
            | Op::Eq
            | Op::Ne
            | Op::EqWildcard
            | Op::NeWildcard => x.signed && y.signed,
            _ => self.signed,
        }
    }
}

impl From<&air::ExpressionContext> for ExpressionContext {
    fn from(value: &air::ExpressionContext) -> Self {
        Self {
            width: value.width,
            signed: value.signed,
        }
    }
}

#[derive(Clone, Debug)]
pub enum Expression {
    Variable {
        value: *const u8,
        native_bytes: usize,
        use_4state: bool,
        select: Option<(usize, usize)>,
        dynamic_select: Option<DynamicBitSelect>,
        width: usize,
        signed: bool,
    },
    Value {
        value: Value,
    },
    Unary {
        op: Op,
        x: Box<Expression>,
        expr_context: ExpressionContext,
    },
    Binary {
        x: Box<Expression>,
        op: Op,
        y: Box<Expression>,
        operand_context: ExpressionContext,
        /// Zero in place of an undefined result, for a two-state run.
        two_state: bool,
    },
    Resize {
        x: Box<Expression>,
        width: usize,
        sign_extend: bool,
        signed: bool,
    },
    Concatenation {
        elements: Vec<(Box<Expression>, usize, usize)>, // (expr, repeat, elem_width)
        /// Result signedness, so a `$signed({..})` sign-extends at a wider store.
        signed: bool,
    },
    Ternary {
        cond: Box<Expression>,
        true_expr: Box<Expression>,
        false_expr: Box<Expression>,
        /// Result width; branch values evaluate at their own width and the
        /// selected one extends to this.
        width: usize,
        /// True when both branches are signed (the extension sign-extends).
        signed: bool,
    },
    DynamicVariable {
        base_ptr: *const u8,
        native_bytes: usize,
        use_4state: bool,
        stride: isize,
        index_expr: Box<Expression>,
        num_elements: usize,
        select: Option<(usize, usize)>,
        dynamic_select: Option<DynamicBitSelect>,
        width: usize,
        signed: bool,
    },
    /// The bytes of the text of a `string_pool` handle, `bytes` bits wide,
    /// with a select applied as to an [`Expression::Variable`].
    StringBytes {
        x: Box<Expression>,
        bytes: usize,
        use_4state: bool,
        select: Option<(usize, usize)>,
        dynamic_select: Option<DynamicBitSelect>,
        signed: bool,
    },
    /// The handle of the text an operation on strings makes.
    String(StringOp<Expression>),
}

// SAFETY: Same as Statement — see statement.rs.
unsafe impl Send for Expression {}

/// An operation on strings, whose value is the `string_pool` handle of the
/// text it makes. Only the interpreter evaluates it: the compiled backends
/// decline any statement that contains it.
#[derive(Clone, Debug, Hash)]
pub enum StringOp<E> {
    /// The concatenated texts of the handles, each repeated its count of
    /// times.
    Concat(Vec<(Box<E>, usize)>),
    /// A call of a function that returns a string.
    FunctionCall { func: StringFunc, args: Vec<E> },
}

/// A function that returns a string.
#[derive(Clone, Debug, Hash)]
pub enum StringFunc {
    /// `$sformatf`: formats the arguments by `format_str`, as `$display`
    /// does.
    Sformatf { format_str: String },
}

impl StringFunc {
    /// The text the function returns for the evaluated arguments `args`.
    fn call(&self, args: &[Value]) -> String {
        match self {
            StringFunc::Sformatf { format_str } => {
                crate::ir::statement::format_display_string(format_str, args)
            }
        }
    }
}

impl<E> StringOp<E> {
    /// The operands.
    pub fn children(&self) -> impl Iterator<Item = &E> {
        let (concat, call) = match self {
            StringOp::Concat(elements) => (Some(elements.iter().map(|(x, _)| x.as_ref())), None),
            StringOp::FunctionCall { args, .. } => (None, Some(args.iter())),
        };
        concat
            .into_iter()
            .flatten()
            .chain(call.into_iter().flatten())
    }

    pub fn children_mut(&mut self) -> impl Iterator<Item = &mut E> {
        let (concat, call) = match self {
            StringOp::Concat(elements) => {
                (Some(elements.iter_mut().map(|(x, _)| x.as_mut())), None)
            }
            StringOp::FunctionCall { args, .. } => (None, Some(args.iter_mut())),
        };
        concat
            .into_iter()
            .flatten()
            .chain(call.into_iter().flatten())
    }

    /// The same operation on the operands `f` makes.
    pub fn map<F>(&self, mut f: impl FnMut(&E) -> F) -> StringOp<F> {
        match self {
            StringOp::Concat(elements) => StringOp::Concat(
                elements
                    .iter()
                    .map(|(x, repeat)| (Box::new(f(x)), *repeat))
                    .collect(),
            ),
            StringOp::FunctionCall { func, args } => StringOp::FunctionCall {
                func: func.clone(),
                args: args.iter().map(f).collect(),
            },
        }
    }
}

impl StringOp<Expression> {
    fn eval(&self, mask_cache: &mut MaskCache) -> Value {
        let handle = match self {
            StringOp::Concat(elements) => {
                let mut bytes = Vec::new();
                for (x, repeat) in elements {
                    let text = crate::string_pool::bytes(x.eval(mask_cache).payload_u64());
                    for _ in 0..*repeat {
                        bytes.extend_from_slice(&text);
                    }
                }
                crate::string_pool::intern_bytes(&bytes)
            }
            StringOp::FunctionCall { func, args } => {
                let values: Vec<_> = args.iter().map(|x| x.eval(mask_cache)).collect();
                crate::string_pool::intern(&func.call(&values))
            }
        };
        Value::new(handle, crate::string_pool::HANDLE_WIDTH, false)
    }
}

impl Expression {
    pub fn eval(&self, mask_cache: &mut MaskCache) -> Value {
        match self {
            Expression::Variable {
                value,
                native_bytes,
                use_4state,
                select,
                dynamic_select,
                width,
                signed,
            } => {
                // With a bit-select, `width` is the select output width (1
                // for x[63]); we must read the full variable so that
                // `val.select` can reach past `width` and so that mask_xz
                // bytes don't overlap the payload region in 4-state mode.
                let has_sel = select.is_some() || dynamic_select.is_some();
                let read_width = if has_sel {
                    (*native_bytes * 8) as u32
                } else {
                    *width as u32
                };
                let val = unsafe {
                    read_native_value(*value, *native_bytes, *use_4state, read_width, *signed)
                };
                apply_select(
                    val,
                    select,
                    dynamic_select,
                    *signed,
                    *use_4state,
                    mask_cache,
                )
            }
            Expression::Value { value } => value.clone(),
            Expression::StringBytes {
                x,
                bytes,
                use_4state,
                select,
                dynamic_select,
                signed,
            } => {
                let handle = x.eval(mask_cache).payload_u64();
                let val = crate::string_pool::to_value(handle, *bytes);
                apply_select(
                    val,
                    select,
                    dynamic_select,
                    *signed,
                    *use_4state,
                    mask_cache,
                )
            }
            Expression::String(op) => op.eval(mask_cache),
            Expression::Unary {
                op,
                x,
                expr_context,
            } => {
                let x = x.eval(mask_cache);
                op.eval_value_unary(&x, expr_context.width, expr_context.signed, mask_cache)
            }
            Expression::Binary {
                x,
                op,
                y,
                operand_context,
                two_state,
            } => {
                let x = x.eval(mask_cache);
                let y = y.eval(mask_cache);
                let mut value = op.eval_value_binary(
                    &x,
                    &y,
                    operand_context.width,
                    operand_context.signed,
                    mask_cache,
                );
                if *two_state {
                    value.clear_xz();
                }
                value
            }
            Expression::Resize {
                x,
                width,
                sign_extend,
                signed,
            } => {
                let mut value = x.eval(mask_cache);
                value.set_signed(*sign_extend);
                let mut value = value.expand(*width, *sign_extend).into_owned();
                value.trunc(*width);
                value.set_signed(*signed);
                value
            }
            Expression::Concatenation { elements, signed } => {
                let mut ret = Value::new(0, 0, false);
                for (expr, repeat, _elem_width) in elements {
                    let val = expr.eval(mask_cache);
                    for _ in 0..*repeat {
                        ret = ret.concat(&val);
                    }
                }
                ret.set_signed(*signed);
                ret
            }
            Expression::Ternary {
                cond,
                true_expr,
                false_expr,
                width,
                signed,
            } => {
                let cond_val = cond.eval(mask_cache);
                let ret = match cond_val.truth() {
                    Some(true) => true_expr.eval(mask_cache),
                    Some(false) => false_expr.eval(mask_cache),
                    None => {
                        let t = true_expr.eval(mask_cache);
                        let f = false_expr.eval(mask_cache);
                        return cond_val.conditional(&t, &f, *width, *signed);
                    }
                };
                // Extend the selected branch to the result width (LRM 11.4.11).
                if ret.width() < *width {
                    ret.expand(*width, *signed).into_owned()
                } else {
                    ret
                }
            }
            Expression::DynamicVariable {
                base_ptr,
                native_bytes,
                use_4state,
                stride,
                index_expr,
                num_elements,
                select,
                dynamic_select,
                width,
                signed,
            } => {
                let idx_val = index_expr.eval(mask_cache);
                let Some(idx) = idx_val
                    .to_usize_saturating()
                    .filter(|idx| *idx < *num_elements)
                else {
                    return out_of_range_read(*width, *signed, *use_4state);
                };
                #[cfg(debug_assertions)]
                debug_assert!(
                    stride.checked_mul(idx as isize).is_some(),
                    "DynamicVariable: stride*idx overflow"
                );
                let ptr = unsafe { (*base_ptr).offset(*stride * idx as isize) };
                // Read the full variable when a bit-select is present (see
                // Expression::Variable above for the rationale).
                let has_sel = select.is_some() || dynamic_select.is_some();
                let read_width = if has_sel {
                    (*native_bytes * 8) as u32
                } else {
                    *width as u32
                };
                let value = unsafe {
                    read_native_value(ptr, *native_bytes, *use_4state, read_width, *signed)
                };
                apply_select(
                    value,
                    select,
                    dynamic_select,
                    *signed,
                    *use_4state,
                    mask_cache,
                )
            }
        }
    }

    pub fn expand(&mut self, width: usize) {
        if let Expression::Value { value } = self {
            *value = value.expand(width, value.signed()).into_owned();
        }
    }

    #[allow(clippy::only_used_in_recursion)]
    pub fn gather_variable(&self, inputs: &mut Vec<*const u8>, outputs: &mut Vec<*const u8>) {
        match self {
            Expression::Variable {
                value,
                dynamic_select,
                ..
            } => {
                inputs.push(*value);
                if let Some(dyn_sel) = dynamic_select {
                    dyn_sel.index_expr.gather_variable(inputs, outputs);
                }
            }
            Expression::Value { .. } => (),
            Expression::Unary { x, .. } | Expression::Resize { x, .. } => {
                x.gather_variable(inputs, outputs);
            }
            Expression::StringBytes {
                x, dynamic_select, ..
            } => {
                x.gather_variable(inputs, outputs);
                if let Some(dyn_sel) = dynamic_select {
                    dyn_sel.index_expr.gather_variable(inputs, outputs);
                }
            }
            Expression::String(op) => {
                for x in op.children() {
                    x.gather_variable(inputs, outputs);
                }
            }
            Expression::Binary { x, y, .. } => {
                x.gather_variable(inputs, outputs);
                y.gather_variable(inputs, outputs);
            }
            Expression::Concatenation { elements, .. } => {
                for (expr, _, _) in elements {
                    expr.gather_variable(inputs, outputs);
                }
            }
            Expression::Ternary {
                cond,
                true_expr,
                false_expr,
                ..
            } => {
                cond.gather_variable(inputs, outputs);
                true_expr.gather_variable(inputs, outputs);
                false_expr.gather_variable(inputs, outputs);
            }
            Expression::DynamicVariable {
                base_ptr,
                stride,
                index_expr,
                num_elements,
                dynamic_select,
                ..
            } => {
                index_expr.gather_variable(inputs, outputs);
                if let Some(dyn_sel) = dynamic_select {
                    dyn_sel.index_expr.gather_variable(inputs, outputs);
                }
                for i in 0..*num_elements {
                    let ptr = unsafe { (*base_ptr).offset(*stride * i as isize) };
                    inputs.push(ptr);
                }
            }
        }
    }
}

impl ProtoExpression {
    pub fn gather_variable_offsets(&self, inputs: &mut Vec<VarOffset>) {
        match self {
            ProtoExpression::HierVariable(_) => {
                unreachable!("hierarchical reference must be resolved by resolve_hier_refs first")
            }
            ProtoExpression::Variable {
                var_offset,
                dynamic_select,
                ..
            } => {
                inputs.push(*var_offset);
                if let Some(dyn_sel) = dynamic_select {
                    dyn_sel.index_expr.gather_variable_offsets(inputs);
                }
            }
            ProtoExpression::Value { .. } => (),
            ProtoExpression::Unary { x, .. } | ProtoExpression::Resize { x, .. } => {
                x.gather_variable_offsets(inputs)
            }
            ProtoExpression::StringBytes {
                x, dynamic_select, ..
            } => {
                x.gather_variable_offsets(inputs);
                if let Some(d) = dynamic_select {
                    d.index_expr.gather_variable_offsets(inputs);
                }
            }
            ProtoExpression::String { op, .. } => {
                for x in op.children() {
                    x.gather_variable_offsets(inputs);
                }
            }
            ProtoExpression::Binary { x, y, .. } => {
                x.gather_variable_offsets(inputs);
                y.gather_variable_offsets(inputs);
            }
            ProtoExpression::Concatenation { elements, .. } => {
                for (expr, _, _) in elements {
                    expr.gather_variable_offsets(inputs);
                }
            }
            ProtoExpression::Ternary {
                cond,
                true_expr,
                false_expr,
                ..
            } => {
                cond.gather_variable_offsets(inputs);
                true_expr.gather_variable_offsets(inputs);
                false_expr.gather_variable_offsets(inputs);
            }
            ProtoExpression::DynamicVariable {
                base_offset,
                stride,
                index_expr,
                num_elements,
                dynamic_select,
                ..
            } => {
                index_expr.gather_variable_offsets(inputs);
                if let Some(dyn_sel) = dynamic_select {
                    dyn_sel.index_expr.gather_variable_offsets(inputs);
                }
                // Emit only the base offset to represent the entire array as a
                // single dependency unit.  Per-element expansion caused O(N²)
                // blowup in analyze_dependency for large arrays.
                inputs.push(*base_offset);
                // Also emit the last element offset so that static accesses to
                // any element of the same array create a dependency edge.
                if *num_elements > 1 {
                    let last_offset = VarOffset::new(
                        base_offset.is_ff(),
                        base_offset.raw() + *stride * (*num_elements as isize - 1),
                    );
                    inputs.push(last_offset);
                }
            }
        }
    }

    /// Like `gather_variable_offsets_expanded` but each read carries its
    /// static bit range when known (`Some((msb, lsb))` from a constant bit
    /// select — see [`RangedRead`]), `None` for full-width or
    /// runtime-determined reads, plus the
    /// read's native byte span (the FULL underlying variable / array
    /// element, not the post-select width).  The span travels with the read
    /// because meta-less storage (inlined-function and version-split
    /// temps) cannot be sized by a variable-meta lookup later — an 8-byte
    /// fallback there silently under-covers a wide temp.  Dynamic array
    /// reads expand to every element (full coverage), range-unknown.
    pub fn gather_reads_expanded_ranged(&self, out: &mut Vec<RangedRead>) {
        match self {
            ProtoExpression::HierVariable(_) => {
                unreachable!("hierarchical reference must be resolved by resolve_hier_refs first")
            }
            ProtoExpression::Variable {
                var_offset,
                select,
                dynamic_select,
                var_full_width,
                ..
            } => {
                let nb = crate::ir::variable::native_bytes(*var_full_width);
                if let Some(dyn_sel) = dynamic_select {
                    out.push((*var_offset, None, nb));
                    dyn_sel.index_expr.gather_reads_expanded_ranged(out);
                } else {
                    out.push((*var_offset, *select, nb));
                }
            }
            ProtoExpression::Value { .. } => (),
            ProtoExpression::Unary { x, .. } | ProtoExpression::Resize { x, .. } => {
                x.gather_reads_expanded_ranged(out)
            }
            ProtoExpression::StringBytes {
                x, dynamic_select, ..
            } => {
                x.gather_reads_expanded_ranged(out);
                if let Some(d) = dynamic_select {
                    d.index_expr.gather_reads_expanded_ranged(out);
                }
            }
            ProtoExpression::String { op, .. } => {
                for x in op.children() {
                    x.gather_reads_expanded_ranged(out);
                }
            }
            ProtoExpression::Binary { x, y, .. } => {
                x.gather_reads_expanded_ranged(out);
                y.gather_reads_expanded_ranged(out);
            }
            ProtoExpression::Concatenation { elements, .. } => {
                for (expr, _, _) in elements {
                    expr.gather_reads_expanded_ranged(out);
                }
            }
            ProtoExpression::Ternary {
                cond,
                true_expr,
                false_expr,
                ..
            } => {
                cond.gather_reads_expanded_ranged(out);
                true_expr.gather_reads_expanded_ranged(out);
                false_expr.gather_reads_expanded_ranged(out);
            }
            ProtoExpression::DynamicVariable {
                base_offset,
                stride,
                element_native_bytes,
                index_expr,
                num_elements,
                dynamic_select,
                ..
            } => {
                index_expr.gather_reads_expanded_ranged(out);
                if let Some(dyn_sel) = dynamic_select {
                    dyn_sel.index_expr.gather_reads_expanded_ranged(out);
                }
                // Past the cap, per-element precision buys nothing while
                // the expansion costs GBs of resident entries on an SoC (a
                // multi-M-element DRAM read).  The whole-span union only
                // widens (stride padding gaps), so coverage stays safe.
                let span = (*stride as usize).saturating_mul(*num_elements);
                if *stride > 0 && span > READ_EXPAND_CAP_BYTES {
                    out.push((*base_offset, None, span));
                } else {
                    for i in 0..*num_elements {
                        let off = VarOffset::new(
                            base_offset.is_ff(),
                            base_offset.raw() + *stride * (i as isize),
                        );
                        out.push((off, None, *element_native_bytes));
                    }
                }
            }
        }
    }

    /// Bits `[hi:lo]` of a bit-parallel expression, or `None`.  Below a cast,
    /// every level must be exactly its parent's width: only a cast changes the
    /// width, and a sign-extending one is not bit-parallel above its operand.
    pub(crate) fn bit_parallel_window(&self, hi: usize, lo: usize) -> Option<ProtoExpression> {
        let width = self.width();
        if width == 0 || lo > hi || hi >= width {
            return None;
        }
        let out_width = hi - lo + 1;
        let ctx = |signed: bool| ExpressionContext {
            width: out_width,
            signed,
        };
        match self {
            ProtoExpression::Value {
                value,
                expr_context,
                ..
            } if value.width() == width => Some(ProtoExpression::Value {
                value: value.select(hi, lo),
                width: out_width,
                expr_context: ctx(expr_context.signed),
            }),
            ProtoExpression::Variable {
                var_offset,
                select,
                dynamic_select: None,
                width: w,
                var_full_width,
                expr_context,
            } => {
                // Where bit 0 of the value sits in the variable.
                let base = match select {
                    None if *w == *var_full_width => 0,
                    Some((shi, slo)) if shi >= slo && *w == shi - slo + 1 => *slo,
                    _ => return None,
                };
                Some(ProtoExpression::Variable {
                    var_offset: *var_offset,
                    select: Some((base + hi, base + lo)),
                    dynamic_select: None,
                    width: out_width,
                    var_full_width: *var_full_width,
                    expr_context: ctx(expr_context.signed),
                })
            }
            ProtoExpression::Unary {
                op: op @ Op::BitNot,
                x,
                expr_context,
                ..
            } if x.width() == width => Some(ProtoExpression::Unary {
                op: *op,
                x: Box::new(x.bit_parallel_window(hi, lo)?),
                width: out_width,
                expr_context: ctx(expr_context.signed),
            }),
            ProtoExpression::Binary {
                x,
                op: op @ (Op::BitAnd | Op::BitOr | Op::BitXor | Op::BitXnor),
                y,
                expr_context,
                ..
            } if x.width() == width && y.width() == width => Some(ProtoExpression::Binary {
                x: Box::new(x.bit_parallel_window(hi, lo)?),
                op: *op,
                y: Box::new(y.bit_parallel_window(hi, lo)?),
                width: out_width,
                expr_context: ctx(expr_context.signed),
            }),
            // A cast keeps each bit of its operand where it was: a window
            // inside the operand is a window of it, one above it is the zero
            // extension.  A sign extension copies the top bit of the operand
            // into every bit above it, so it is not bit-parallel.
            ProtoExpression::Resize { x, sign_extend, .. } => {
                let xw = x.width();
                if *sign_extend && width > xw {
                    return None;
                }
                if hi < xw {
                    x.bit_parallel_window(hi, lo)
                } else if lo >= xw {
                    Some(ProtoExpression::Value {
                        value: Value::new(0, out_width, false),
                        width: out_width,
                        expr_context: ctx(false),
                    })
                } else {
                    let ext = hi - xw + 1;
                    Some(ProtoExpression::Concatenation {
                        elements: vec![
                            (
                                Box::new(ProtoExpression::Value {
                                    value: Value::new(0, ext, false),
                                    width: ext,
                                    expr_context: ExpressionContext {
                                        width: ext,
                                        signed: false,
                                    },
                                }),
                                1,
                                ext,
                            ),
                            (Box::new(x.bit_parallel_window(xw - 1, lo)?), 1, xw - lo),
                        ],
                        width: out_width,
                        expr_context: ctx(false),
                    })
                }
            }
            // Each element overlapping the window gives its own window; one
            // element alone needs no concatenation around it.
            ProtoExpression::Concatenation {
                elements,
                expr_context,
                ..
            } => {
                let total: usize = elements.iter().map(|(_, r, w)| r * w).sum();
                if total != width {
                    return None;
                }
                let mut parts: Vec<(Box<ProtoExpression>, usize, usize)> = Vec::new();
                // Elements are most-significant first.
                let mut top = width;
                for (expr, repeat, w) in elements {
                    for _ in 0..*repeat {
                        let bottom = top - w;
                        if expr.width() != *w {
                            return None;
                        }
                        if bottom < top && bottom <= hi && lo < top {
                            let (ehi, elo) = (hi.min(top - 1), lo.max(bottom));
                            let part = expr.bit_parallel_window(ehi - bottom, elo - bottom)?;
                            parts.push((Box::new(part), 1, ehi - elo + 1));
                        }
                        top = bottom;
                    }
                }
                if parts.len() == 1 {
                    Some(*parts.pop().unwrap().0)
                } else {
                    Some(ProtoExpression::Concatenation {
                        elements: parts,
                        width: out_width,
                        expr_context: ctx(expr_context.signed),
                    })
                }
            }
            // A select is scalar, so it picks the same arm for every bit: each
            // window keeps the whole condition and narrows only the arms.  The
            // condition is then evaluated once per window -- `max_parts` at the
            // caller is what bounds that, and it is what a bundle mux costs to
            // stop carrying every bit into every other.
            ProtoExpression::Ternary {
                cond,
                true_expr,
                false_expr,
                expr_context,
                ..
            } if true_expr.width() == width && false_expr.width() == width => {
                Some(ProtoExpression::Ternary {
                    cond: cond.clone(),
                    true_expr: Box::new(true_expr.bit_parallel_window(hi, lo)?),
                    false_expr: Box::new(false_expr.bit_parallel_window(hi, lo)?),
                    width: out_width,
                    expr_context: ctx(expr_context.signed),
                })
            }
            _ => None,
        }
    }

    /// Reads of bits `[hi:lo]`, when bit-parallel.  `false` -- with `out`
    /// untouched -- means fall back to the whole-expression gather.
    pub(crate) fn gather_reads_in_window(
        &self,
        hi: usize,
        lo: usize,
        out: &mut Vec<(VarOffset, Option<(usize, usize)>)>,
    ) -> bool {
        let mark = out.len();
        if self.gather_reads_in_window_inner(hi, lo, out) {
            true
        } else {
            out.truncate(mark);
            false
        }
    }

    fn gather_reads_in_window_inner(
        &self,
        hi: usize,
        lo: usize,
        out: &mut Vec<(VarOffset, Option<(usize, usize)>)>,
    ) -> bool {
        let width = self.width();
        if width == 0 || lo > hi || hi >= width {
            return false;
        }
        match self {
            ProtoExpression::Variable {
                var_offset,
                select,
                dynamic_select: None,
                width: w,
                var_full_width,
                ..
            } => {
                let base = match select {
                    None if *w == *var_full_width => 0,
                    Some((shi, slo)) if shi >= slo && *w == shi - slo + 1 => *slo,
                    _ => return false,
                };
                out.push((*var_offset, Some((base + hi, base + lo))));
                true
            }
            ProtoExpression::Value { .. } => true,
            ProtoExpression::Unary {
                op: Op::BitNot, x, ..
            } if x.width() == width => x.gather_reads_in_window_inner(hi, lo, out),
            ProtoExpression::Binary {
                x,
                op: Op::BitAnd | Op::BitOr | Op::BitXor | Op::BitXnor,
                y,
                ..
            } if x.width() == width && y.width() == width => {
                x.gather_reads_in_window_inner(hi, lo, out)
                    && y.gather_reads_in_window_inner(hi, lo, out)
            }
            // The zero extension of a cast reads nothing, and a sign extension
            // reads the top bit of the operand.
            ProtoExpression::Resize { x, sign_extend, .. } => {
                let xw = x.width();
                if lo >= xw && !*sign_extend {
                    true
                } else if xw == 0 {
                    false
                } else {
                    x.gather_reads_in_window_inner(hi.min(xw - 1), lo.min(xw - 1), out)
                }
            }
            ProtoExpression::Ternary {
                cond,
                true_expr,
                false_expr,
                ..
            } if true_expr.width() == width && false_expr.width() == width => {
                cond.gather_reads_with_ranges(out);
                true_expr.gather_reads_in_window_inner(hi, lo, out)
                    && false_expr.gather_reads_in_window_inner(hi, lo, out)
            }
            ProtoExpression::Concatenation { elements, .. } => {
                let total: usize = elements.iter().map(|(_, r, w)| r * w).sum();
                if total != width {
                    return false;
                }
                // Elements are most-significant first.
                let mut top = width;
                for (expr, repeat, w) in elements {
                    for _ in 0..*repeat {
                        let bottom = top - w;
                        if expr.width() != *w {
                            return false;
                        }
                        if bottom < top
                            && bottom <= hi
                            && lo < top
                            && !expr.gather_reads_in_window_inner(
                                hi.min(top - 1) - bottom,
                                lo.max(bottom) - bottom,
                                out,
                            )
                        {
                            return false;
                        }
                        top = bottom;
                    }
                }
                true
            }
            _ => false,
        }
    }

    /// Like `gather_variable_offsets` but each read carries its static bit
    /// range when known (`Some((msb, lsb))` from a constant bit select),
    /// `None` for full-width or runtime-determined reads.
    pub fn gather_reads_with_ranges(&self, out: &mut Vec<(VarOffset, Option<(usize, usize)>)>) {
        match self {
            ProtoExpression::HierVariable(_) => {
                unreachable!("hierarchical reference must be resolved by resolve_hier_refs first")
            }
            ProtoExpression::Variable {
                var_offset,
                select,
                dynamic_select,
                ..
            } => {
                if let Some(dyn_sel) = dynamic_select {
                    out.push((*var_offset, None));
                    dyn_sel.index_expr.gather_reads_with_ranges(out);
                } else {
                    out.push((*var_offset, *select));
                }
            }
            ProtoExpression::Value { .. } => (),
            // A truncation reads only the bits it keeps.
            ProtoExpression::Resize { x, width, .. }
                if *width > 0
                    && *width < x.width()
                    && x.gather_reads_in_window(width - 1, 0, out) => {}
            ProtoExpression::Unary { x, .. } | ProtoExpression::Resize { x, .. } => {
                x.gather_reads_with_ranges(out)
            }
            ProtoExpression::StringBytes {
                x, dynamic_select, ..
            } => {
                x.gather_reads_with_ranges(out);
                if let Some(d) = dynamic_select {
                    d.index_expr.gather_reads_with_ranges(out);
                }
            }
            ProtoExpression::String { op, .. } => {
                for x in op.children() {
                    x.gather_reads_with_ranges(out);
                }
            }
            ProtoExpression::Binary { x, y, .. } => {
                x.gather_reads_with_ranges(out);
                y.gather_reads_with_ranges(out);
            }
            ProtoExpression::Concatenation { elements, .. } => {
                for (expr, _, _) in elements {
                    expr.gather_reads_with_ranges(out);
                }
            }
            ProtoExpression::Ternary {
                cond,
                true_expr,
                false_expr,
                ..
            } => {
                cond.gather_reads_with_ranges(out);
                true_expr.gather_reads_with_ranges(out);
                false_expr.gather_reads_with_ranges(out);
            }
            ProtoExpression::DynamicVariable {
                base_offset,
                stride,
                index_expr,
                num_elements,
                dynamic_select,
                ..
            } => {
                index_expr.gather_reads_with_ranges(out);
                if let Some(dyn_sel) = dynamic_select {
                    dyn_sel.index_expr.gather_reads_with_ranges(out);
                }
                // Base + last encoding, as in `gather_variable_offsets`.
                out.push((*base_offset, None));
                if *num_elements > 1 {
                    let last_offset = VarOffset::new(
                        base_offset.is_ff(),
                        base_offset.raw() + *stride * (*num_elements as isize - 1),
                    );
                    out.push((last_offset, None));
                }
            }
        }
    }

    /// Same as `gather_variable_offsets` but fully expands DynamicVariable
    /// reads to every element offset. Used by dead-store elimination
    /// (`dup_assign_dce`) so a runtime-indexed read keeps every element it
    /// could touch alive. Not used by `analyze_dependency` (which keeps the
    /// O(N²)-avoiding base+last encoding).
    ///
    /// `fold` names the arrays too large to expand element by element; both
    /// their dynamic accesses and static element reads come out as the array
    /// base instead, so the caller's offset map still sees them alias.  See
    /// [`BigArrayFold`].
    pub fn gather_variable_offsets_expanded(
        &self,
        fold: &BigArrayFold,
        inputs: &mut Vec<VarOffset>,
    ) {
        match self {
            ProtoExpression::HierVariable(_) => {
                unreachable!("hierarchical reference must be resolved by resolve_hier_refs first")
            }
            ProtoExpression::Variable {
                var_offset,
                dynamic_select,
                ..
            } => {
                inputs.push(fold.canon(*var_offset));
                if let Some(dyn_sel) = dynamic_select {
                    dyn_sel
                        .index_expr
                        .gather_variable_offsets_expanded(fold, inputs);
                }
            }
            ProtoExpression::Value { .. } => (),
            ProtoExpression::Unary { x, .. } | ProtoExpression::Resize { x, .. } => {
                x.gather_variable_offsets_expanded(fold, inputs)
            }
            ProtoExpression::StringBytes {
                x, dynamic_select, ..
            } => {
                x.gather_variable_offsets_expanded(fold, inputs);
                if let Some(d) = dynamic_select {
                    d.index_expr.gather_variable_offsets_expanded(fold, inputs);
                }
            }
            ProtoExpression::String { op, .. } => {
                for x in op.children() {
                    x.gather_variable_offsets_expanded(fold, inputs);
                }
            }
            ProtoExpression::Binary { x, y, .. } => {
                x.gather_variable_offsets_expanded(fold, inputs);
                y.gather_variable_offsets_expanded(fold, inputs);
            }
            ProtoExpression::Concatenation { elements, .. } => {
                for (expr, _, _) in elements {
                    expr.gather_variable_offsets_expanded(fold, inputs);
                }
            }
            ProtoExpression::Ternary {
                cond,
                true_expr,
                false_expr,
                ..
            } => {
                cond.gather_variable_offsets_expanded(fold, inputs);
                true_expr.gather_variable_offsets_expanded(fold, inputs);
                false_expr.gather_variable_offsets_expanded(fold, inputs);
            }
            ProtoExpression::DynamicVariable {
                base_offset,
                stride,
                index_expr,
                num_elements,
                dynamic_select,
                ..
            } => {
                index_expr.gather_variable_offsets_expanded(fold, inputs);
                if let Some(dyn_sel) = dynamic_select {
                    dyn_sel
                        .index_expr
                        .gather_variable_offsets_expanded(fold, inputs);
                }
                // A folded array names its base once; every static element
                // access canonicalises to that same offset above, so the
                // aliasing the expansion existed to expose survives.
                if fold.covers(*base_offset) {
                    inputs.push(*base_offset);
                    return;
                }
                for i in 0..*num_elements {
                    let off = VarOffset::new(
                        base_offset.is_ff(),
                        base_offset.raw() + *stride * (i as isize),
                    );
                    inputs.push(off);
                }
            }
        }
    }

    /// True when this expression reads `off`, a dynamic array access whose
    /// span reaches it included.
    ///
    /// Same answer as scanning `gather_variable_offsets_expanded`, but it asks
    /// each dynamic read whether its span contains `off` rather than listing
    /// every element the read can reach, so the work is proportional to the
    /// expression instead of to the array.
    pub fn reads_offset(&self, off: VarOffset) -> bool {
        let mut ranges: Vec<(bool, isize, isize, usize)> = Vec::new();
        self.gather_dynamic_read_ranges(&mut ranges);
        if dynamic_ranges_contain(&ranges, off) {
            return true;
        }
        // Everything else — plain reads, index sub-expressions, and the
        // base/last summary of an array the ranges above already cover.
        let mut offs: Vec<VarOffset> = Vec::new();
        self.gather_variable_offsets(&mut offs);
        offs.contains(&off)
    }

    /// Record every dynamically-indexed array this expression reaches, so
    /// [`BigArrayFold`] can decide which are large enough to fold.
    pub fn collect_big_arrays(&self, fold: &mut BigArrayFold) {
        match self {
            ProtoExpression::HierVariable(_) | ProtoExpression::Value { .. } => (),
            ProtoExpression::Variable { dynamic_select, .. } => {
                if let Some(dyn_sel) = dynamic_select {
                    dyn_sel.index_expr.collect_big_arrays(fold);
                }
            }
            ProtoExpression::Unary { x, .. } | ProtoExpression::Resize { x, .. } => {
                x.collect_big_arrays(fold)
            }
            ProtoExpression::StringBytes {
                x, dynamic_select, ..
            } => {
                x.collect_big_arrays(fold);
                if let Some(d) = dynamic_select {
                    d.index_expr.collect_big_arrays(fold);
                }
            }
            ProtoExpression::String { op, .. } => {
                for x in op.children() {
                    x.collect_big_arrays(fold);
                }
            }
            ProtoExpression::Binary { x, y, .. } => {
                x.collect_big_arrays(fold);
                y.collect_big_arrays(fold);
            }
            ProtoExpression::Concatenation { elements, .. } => {
                for (expr, _, _) in elements {
                    expr.collect_big_arrays(fold);
                }
            }
            ProtoExpression::Ternary {
                cond,
                true_expr,
                false_expr,
                ..
            } => {
                cond.collect_big_arrays(fold);
                true_expr.collect_big_arrays(fold);
                false_expr.collect_big_arrays(fold);
            }
            ProtoExpression::DynamicVariable {
                base_offset,
                stride,
                index_expr,
                num_elements,
                dynamic_select,
                ..
            } => {
                index_expr.collect_big_arrays(fold);
                if let Some(dyn_sel) = dynamic_select {
                    dyn_sel.index_expr.collect_big_arrays(fold);
                }
                fold.record(*base_offset, *stride, *num_elements);
            }
        }
    }

    /// Read-side `DynamicVariable` accesses recorded as
    /// `(is_ff, base_raw, stride, num_elements)` ranges instead of expanding to
    /// every element.  Lets DCE commit a pending write covered by a dynamic
    /// read in O(pending) per range, avoiding the O(num_elements) blow-up of
    /// `gather_variable_offsets_expanded` for large arrays.  Only the index
    /// sub-expressions (themselves reads) recurse; the array access is the
    /// range.
    pub fn gather_dynamic_read_ranges(&self, ranges: &mut Vec<(bool, isize, isize, usize)>) {
        match self {
            ProtoExpression::HierVariable(_) => {
                unreachable!("hierarchical reference must be resolved by resolve_hier_refs first")
            }
            ProtoExpression::Variable { dynamic_select, .. } => {
                if let Some(dyn_sel) = dynamic_select {
                    dyn_sel.index_expr.gather_dynamic_read_ranges(ranges);
                }
            }
            ProtoExpression::Value { .. } => (),
            ProtoExpression::Unary { x, .. } | ProtoExpression::Resize { x, .. } => {
                x.gather_dynamic_read_ranges(ranges)
            }
            ProtoExpression::StringBytes {
                x, dynamic_select, ..
            } => {
                x.gather_dynamic_read_ranges(ranges);
                if let Some(d) = dynamic_select {
                    d.index_expr.gather_dynamic_read_ranges(ranges);
                }
            }
            ProtoExpression::String { op, .. } => {
                for x in op.children() {
                    x.gather_dynamic_read_ranges(ranges);
                }
            }
            ProtoExpression::Binary { x, y, .. } => {
                x.gather_dynamic_read_ranges(ranges);
                y.gather_dynamic_read_ranges(ranges);
            }
            ProtoExpression::Concatenation { elements, .. } => {
                for (expr, _, _) in elements {
                    expr.gather_dynamic_read_ranges(ranges);
                }
            }
            ProtoExpression::Ternary {
                cond,
                true_expr,
                false_expr,
                ..
            } => {
                cond.gather_dynamic_read_ranges(ranges);
                true_expr.gather_dynamic_read_ranges(ranges);
                false_expr.gather_dynamic_read_ranges(ranges);
            }
            ProtoExpression::DynamicVariable {
                base_offset,
                stride,
                index_expr,
                num_elements,
                dynamic_select,
                ..
            } => {
                index_expr.gather_dynamic_read_ranges(ranges);
                if let Some(dyn_sel) = dynamic_select {
                    dyn_sel.index_expr.gather_dynamic_read_ranges(ranges);
                }
                ranges.push((
                    base_offset.is_ff(),
                    base_offset.raw(),
                    *stride,
                    *num_elements,
                ));
            }
        }
    }
}

/// Whether `off` is an element of one of `ranges`, as recorded by
/// `gather_dynamic_read_ranges`.
pub fn dynamic_ranges_contain(ranges: &[(bool, isize, isize, usize)], off: VarOffset) -> bool {
    let raw = off.raw();
    ranges.iter().any(|&(is_ff, base, stride, num_elements)| {
        is_ff == off.is_ff()
            && stride > 0
            && raw >= base
            && raw < base.saturating_add(stride.saturating_mul(num_elements as isize))
            && (raw - base) % stride == 0
    })
}

/// Dynamic bit selection for packed arrays / part-selects.
/// Writes start at `(index - low_adjust) * elem_width`, clipping a negative
/// start along with the corresponding low RHS bits. Reads use the same offset
/// to place defaults below the available source bits.
/// `elem_width` is the per-index stride; `window` is the total selected bits
/// (= elem_width for a plain element select, part-select-count * elem_width for `+:`/`-:`/step).
#[derive(Clone, Debug, Hash)]
pub struct ProtoDynamicBitSelect {
    /// Element offset for descending writes and signed-index normalization.
    pub low_adjust: usize,
    /// Encoded rows have a power-of-two stride covering `row_elements + low_adjust`.
    pub row_elements: Option<usize>,
    pub index_expr: Box<ProtoExpression>,
    pub elem_width: usize,
    pub window: usize,
    pub num_elements: usize,
    pub limit: Option<u32>,
}

/// Runtime dynamic bit selection (after apply_values_ptr).
#[derive(Clone, Debug)]
pub struct DynamicBitSelect {
    pub low_adjust: usize,
    pub row_elements: Option<usize>,
    pub index_expr: Box<Expression>,
    pub elem_width: usize,
    pub window: usize,
    pub num_elements: usize,
    pub limit: Option<u32>,
}

impl DynamicBitSelect {
    pub fn read_value(&self, source: Value, index: usize, use_4state: bool) -> Value {
        let elements = self.row_elements.map_or(self.num_elements, |row| {
            self.num_elements / ((row + self.low_adjust).next_power_of_two()) * row
        });
        let Some(width) = self.elem_width.checked_mul(elements) else {
            return out_of_range_read(self.window, false, use_4state);
        };
        let Some((beg, end, skip)) = self.write_bounds(index, width) else {
            return out_of_range_read(self.window, false, use_4state);
        };
        let selected = source.select(beg, end);
        if skip == 0 && beg - end + 1 == self.window {
            return selected;
        }
        let mut result = out_of_range_read(self.window, false, use_4state);
        result.assign(selected, skip + beg - end, skip);
        result
    }

    pub fn write_bounds(&self, index: usize, width: usize) -> Option<(usize, usize, usize)> {
        let width = self.limit.map_or(width, |limit| width.min(limit as usize));
        if self.row_elements.is_some() && index >= self.num_elements {
            return None;
        }
        let (row, index, elements) = if let Some(elements) = self.row_elements {
            let stride = elements
                .checked_add(self.low_adjust)?
                .checked_next_power_of_two()?;
            (index / stride, index % stride, elements)
        } else {
            (0, index, self.num_elements)
        };
        let skip = self
            .low_adjust
            .saturating_sub(index)
            .checked_mul(self.elem_width)?;
        let low = index.saturating_sub(self.low_adjust);
        if low >= elements || skip >= self.window {
            return None;
        }
        let row_start = row.checked_mul(elements)?.checked_mul(self.elem_width)?;
        let end = row_start.checked_add(low.checked_mul(self.elem_width)?)?;
        let limit = row_start
            .checked_add(elements.checked_mul(self.elem_width)?)?
            .min(width);
        let beg = end
            .checked_add(self.window - skip - 1)?
            .min(limit.checked_sub(1)?);
        (end <= beg).then_some((beg, end, skip))
    }
}

/// One read gathered by `gather_reads_expanded_ranged`:
/// `(offset, static bit range when known, native byte span of the read)`.
pub type RangedRead = (VarOffset, Option<(usize, usize)>, usize);

/// Read-expansion cap for `gather_reads_expanded_ranged`.
const READ_EXPAND_CAP_BYTES: usize = (1 << 20) * 8;

#[derive(Clone, Debug, Hash)]
pub enum ProtoExpression {
    /// Resize the bit pattern without interpreting X/Z as arithmetic operands.
    /// `sign_extend` controls extension from x; expr_context describes the result.
    Resize {
        x: Box<ProtoExpression>,
        width: usize,
        sign_extend: bool,
        expr_context: ExpressionContext,
    },
    Variable {
        var_offset: VarOffset,
        select: Option<(usize, usize)>,
        dynamic_select: Option<Box<ProtoDynamicBitSelect>>,
        width: usize,
        /// Full bit width of the underlying variable, independent of
        /// `select`. Bit-select reads must size `native_bytes` by this
        /// width so the mask_xz section (at `ptr + nb` in 4-state storage)
        /// doesn't overlap the payload region when the select fits in
        /// fewer bytes than the variable.
        var_full_width: usize,
        expr_context: ExpressionContext,
    },
    Value {
        value: Value,
        width: usize,
        expr_context: ExpressionContext,
    },
    Unary {
        op: Op,
        x: Box<ProtoExpression>,
        width: usize,
        expr_context: ExpressionContext,
    },
    Binary {
        x: Box<ProtoExpression>,
        op: Op,
        y: Box<ProtoExpression>,
        width: usize,
        // Result context exposed to parent expressions. Operand signedness
        // is derived separately when evaluating the operation.
        expr_context: ExpressionContext,
    },
    Concatenation {
        elements: Vec<(Box<ProtoExpression>, usize, usize)>, // (expr, repeat, elem_width)
        width: usize,
        expr_context: ExpressionContext,
    },
    Ternary {
        cond: Box<ProtoExpression>,
        true_expr: Box<ProtoExpression>,
        false_expr: Box<ProtoExpression>,
        width: usize,
        expr_context: ExpressionContext,
    },
    DynamicVariable {
        base_offset: VarOffset,
        stride: isize,
        /// Array element's native byte width (`VariableMeta::native_bytes`).
        /// `width` is the post-select width; using it would under-size `nb`
        /// and mis-position the 4-state mask_xz half-read.
        element_native_bytes: usize,
        index_expr: Box<ProtoExpression>,
        num_elements: usize,
        select: Option<(usize, usize)>,
        dynamic_select: Option<Box<ProtoDynamicBitSelect>>,
        width: usize,
        expr_context: ExpressionContext,
    },
    /// The bytes of the text of a `string_pool` handle, for an operation on
    /// the bits of a `string`. Only the interpreter evaluates it: the compiled
    /// backends decline any statement that contains it.
    ///
    /// `bytes` is the width of the text's bytes; `select`/`dynamic_select`
    /// select from them as from a `bit<bytes>` variable, and `width` is the
    /// selected width.
    StringBytes {
        x: Box<ProtoExpression>,
        bytes: usize,
        select: Option<(usize, usize)>,
        dynamic_select: Option<Box<ProtoDynamicBitSelect>>,
        width: usize,
        expr_context: ExpressionContext,
    },
    /// An operation on strings: the handle of the text it makes. Only the
    /// interpreter evaluates it, as [`ProtoExpression::StringBytes`].
    String {
        op: StringOp<ProtoExpression>,
        expr_context: ExpressionContext,
    },
    /// Hierarchical testbench reference into a child module instance.
    /// Resolved to a plain `Variable` by `resolve_hier_refs` once the
    /// module's whole `ModuleVariableMeta` tree is assembled; no later
    /// stage (opt, backend, runtime) ever sees this variant.
    /// Boxed so the analyzer-IR select/index payload does not inflate
    /// `ProtoExpression` itself (deep RTL expressions recurse on it).
    HierVariable(Box<ProtoHierVariable>),
}

#[derive(Clone, Debug)]
pub struct ProtoHierVariable {
    pub inst_path: Vec<StrId>,
    pub var_path: air::VarPath,
    pub index: air::VarIndex,
    pub select: air::VarSelect,
    pub width: usize,
    pub expr_context: ExpressionContext,
    pub token: TokenRange,
}

// `resolve_hier_refs` rewrites every `HierVariable` into a plain `Variable`
// before conv runs, so this variant never reaches the structural fingerprint —
// but `ProtoExpression`'s derived `Hash` still requires the bound. `token` is
// excluded (per-test source position, like `ProtoAssignStatement`). `index` and
// `select` are `air::Expression` trees that don't implement `Hash`; they are
// folded via `Debug` so the impl stays sound if the resolve invariant ever
// breaks. The exhaustive destructure makes a new field a compile error.
impl std::hash::Hash for ProtoHierVariable {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        let ProtoHierVariable {
            inst_path,
            var_path,
            index,
            select,
            width,
            expr_context,
            token: _,
        } = self;
        inst_path.hash(state);
        var_path.hash(state);
        format!("{index:?}{select:?}").hash(state);
        width.hash(state);
        expr_context.hash(state);
    }
}

impl ProtoExpression {
    /// Whether both trees compute the same value from the same storage.  A
    /// hierarchical reference is resolved before any caller can ask, so it
    /// never compares equal.
    pub fn same_structure(&self, other: &ProtoExpression) -> bool {
        fn same_dyn(
            a: &Option<Box<ProtoDynamicBitSelect>>,
            b: &Option<Box<ProtoDynamicBitSelect>>,
        ) -> bool {
            match (a, b) {
                (None, None) => true,
                (Some(a), Some(b)) => a.same_structure(b),
                _ => false,
            }
        }
        match (self, other) {
            (
                ProtoExpression::Resize {
                    x,
                    width,
                    sign_extend,
                    expr_context,
                },
                ProtoExpression::Resize {
                    x: x2,
                    width: width2,
                    sign_extend: sign_extend2,
                    expr_context: expr_context2,
                },
            ) => {
                width == width2
                    && sign_extend == sign_extend2
                    && expr_context == expr_context2
                    && x.same_structure(x2)
            }
            (
                ProtoExpression::Variable {
                    var_offset,
                    select,
                    dynamic_select,
                    width,
                    var_full_width,
                    expr_context,
                },
                ProtoExpression::Variable {
                    var_offset: var_offset2,
                    select: select2,
                    dynamic_select: dynamic_select2,
                    width: width2,
                    var_full_width: var_full_width2,
                    expr_context: expr_context2,
                },
            ) => {
                var_offset == var_offset2
                    && select == select2
                    && width == width2
                    && var_full_width == var_full_width2
                    && expr_context == expr_context2
                    && same_dyn(dynamic_select, dynamic_select2)
            }
            (
                ProtoExpression::Value {
                    value,
                    width,
                    expr_context,
                },
                ProtoExpression::Value {
                    value: value2,
                    width: width2,
                    expr_context: expr_context2,
                },
            ) => value == value2 && width == width2 && expr_context == expr_context2,
            (
                ProtoExpression::Unary {
                    op,
                    x,
                    width,
                    expr_context,
                },
                ProtoExpression::Unary {
                    op: op2,
                    x: x2,
                    width: width2,
                    expr_context: expr_context2,
                },
            ) => {
                op == op2
                    && width == width2
                    && expr_context == expr_context2
                    && x.same_structure(x2)
            }
            (
                ProtoExpression::Binary {
                    x,
                    op,
                    y,
                    width,
                    expr_context,
                },
                ProtoExpression::Binary {
                    x: x2,
                    op: op2,
                    y: y2,
                    width: width2,
                    expr_context: expr_context2,
                },
            ) => {
                op == op2
                    && width == width2
                    && expr_context == expr_context2
                    && x.same_structure(x2)
                    && y.same_structure(y2)
            }
            (
                ProtoExpression::Concatenation {
                    elements,
                    width,
                    expr_context,
                },
                ProtoExpression::Concatenation {
                    elements: elements2,
                    width: width2,
                    expr_context: expr_context2,
                },
            ) => {
                width == width2
                    && expr_context == expr_context2
                    && elements.len() == elements2.len()
                    && elements
                        .iter()
                        .zip(elements2)
                        .all(|((e, r, w), (e2, r2, w2))| r == r2 && w == w2 && e.same_structure(e2))
            }
            (
                ProtoExpression::Ternary {
                    cond,
                    true_expr,
                    false_expr,
                    width,
                    expr_context,
                },
                ProtoExpression::Ternary {
                    cond: cond2,
                    true_expr: true_expr2,
                    false_expr: false_expr2,
                    width: width2,
                    expr_context: expr_context2,
                },
            ) => {
                width == width2
                    && expr_context == expr_context2
                    && cond.same_structure(cond2)
                    && true_expr.same_structure(true_expr2)
                    && false_expr.same_structure(false_expr2)
            }
            (
                ProtoExpression::DynamicVariable {
                    base_offset,
                    stride,
                    element_native_bytes,
                    index_expr,
                    num_elements,
                    select,
                    dynamic_select,
                    width,
                    expr_context,
                },
                ProtoExpression::DynamicVariable {
                    base_offset: base_offset2,
                    stride: stride2,
                    element_native_bytes: element_native_bytes2,
                    index_expr: index_expr2,
                    num_elements: num_elements2,
                    select: select2,
                    dynamic_select: dynamic_select2,
                    width: width2,
                    expr_context: expr_context2,
                },
            ) => {
                base_offset == base_offset2
                    && stride == stride2
                    && element_native_bytes == element_native_bytes2
                    && num_elements == num_elements2
                    && select == select2
                    && width == width2
                    && expr_context == expr_context2
                    && index_expr.same_structure(index_expr2)
                    && same_dyn(dynamic_select, dynamic_select2)
            }
            _ => false,
        }
    }

    /// Adjust all embedded byte offsets by the given deltas.
    /// FF offsets are shifted by `ff_delta`, comb offsets by `comb_delta`.
    pub fn adjust_offsets(&mut self, ff_delta: isize, comb_delta: isize) {
        match self {
            // No offsets embedded yet; resolution assigns them later.
            ProtoExpression::HierVariable(_) => {}
            ProtoExpression::Variable {
                var_offset,
                dynamic_select,
                ..
            } => {
                *var_offset = var_offset.adjust(ff_delta, comb_delta);
                if let Some(dyn_sel) = dynamic_select {
                    dyn_sel.index_expr.adjust_offsets(ff_delta, comb_delta);
                }
            }
            ProtoExpression::DynamicVariable {
                base_offset,
                index_expr,
                dynamic_select,
                ..
            } => {
                *base_offset = base_offset.adjust(ff_delta, comb_delta);
                index_expr.adjust_offsets(ff_delta, comb_delta);
                if let Some(dyn_sel) = dynamic_select {
                    dyn_sel.index_expr.adjust_offsets(ff_delta, comb_delta);
                }
            }
            ProtoExpression::Unary { x, .. } | ProtoExpression::Resize { x, .. } => {
                x.adjust_offsets(ff_delta, comb_delta);
            }
            ProtoExpression::StringBytes {
                x, dynamic_select, ..
            } => {
                x.adjust_offsets(ff_delta, comb_delta);
                if let Some(d) = dynamic_select {
                    d.index_expr.adjust_offsets(ff_delta, comb_delta);
                }
            }
            ProtoExpression::String { op, .. } => {
                for x in op.children_mut() {
                    x.adjust_offsets(ff_delta, comb_delta);
                }
            }
            ProtoExpression::Binary { x, y, .. } => {
                x.adjust_offsets(ff_delta, comb_delta);
                y.adjust_offsets(ff_delta, comb_delta);
            }
            ProtoExpression::Ternary {
                cond,
                true_expr,
                false_expr,
                ..
            } => {
                cond.adjust_offsets(ff_delta, comb_delta);
                true_expr.adjust_offsets(ff_delta, comb_delta);
                false_expr.adjust_offsets(ff_delta, comb_delta);
            }
            ProtoExpression::Concatenation { elements, .. } => {
                for (expr, _, _) in elements {
                    expr.adjust_offsets(ff_delta, comb_delta);
                }
            }
            ProtoExpression::Value { .. } => {}
        }
    }

    /// Replace every referenced byte offset present in `map`.  Companion to
    /// `ProtoStatement::remap_offsets`.
    pub fn remap_offsets(&mut self, map: &HashMap<VarOffset, VarOffset>) {
        self.remap_offsets_with(&|off| map.get(&off).copied().unwrap_or(off));
    }

    /// `remap_offsets` generalised over an arbitrary offset translation.
    pub fn remap_offsets_with(&mut self, f: &dyn Fn(VarOffset) -> VarOffset) {
        match self {
            // No offsets embedded yet; resolution assigns them later.
            ProtoExpression::HierVariable(_) => {}
            ProtoExpression::Variable {
                var_offset,
                dynamic_select,
                ..
            } => {
                *var_offset = f(*var_offset);
                if let Some(dyn_sel) = dynamic_select {
                    dyn_sel.index_expr.remap_offsets_with(f);
                }
            }
            ProtoExpression::DynamicVariable {
                base_offset,
                index_expr,
                dynamic_select,
                ..
            } => {
                *base_offset = f(*base_offset);
                index_expr.remap_offsets_with(f);
                if let Some(dyn_sel) = dynamic_select {
                    dyn_sel.index_expr.remap_offsets_with(f);
                }
            }
            ProtoExpression::Unary { x, .. } | ProtoExpression::Resize { x, .. } => {
                x.remap_offsets_with(f)
            }
            ProtoExpression::StringBytes {
                x, dynamic_select, ..
            } => {
                x.remap_offsets_with(f);
                if let Some(d) = dynamic_select {
                    d.index_expr.remap_offsets_with(f);
                }
            }
            ProtoExpression::String { op, .. } => {
                for x in op.children_mut() {
                    x.remap_offsets_with(f);
                }
            }
            ProtoExpression::Binary { x, y, .. } => {
                x.remap_offsets_with(f);
                y.remap_offsets_with(f);
            }
            ProtoExpression::Ternary {
                cond,
                true_expr,
                false_expr,
                ..
            } => {
                cond.remap_offsets_with(f);
                true_expr.remap_offsets_with(f);
                false_expr.remap_offsets_with(f);
            }
            ProtoExpression::Concatenation { elements, .. } => {
                for (expr, _, _) in elements {
                    expr.remap_offsets_with(f);
                }
            }
            ProtoExpression::Value { .. } => {}
        }
    }

    pub fn width(&self) -> usize {
        match self {
            ProtoExpression::HierVariable(x) => x.width,
            ProtoExpression::Variable { width, .. } => *width,
            ProtoExpression::Value { width, .. } => *width,
            ProtoExpression::Unary { width, .. } | ProtoExpression::StringBytes { width, .. } => {
                *width
            }
            ProtoExpression::String { .. } => crate::string_pool::HANDLE_WIDTH,
            ProtoExpression::Binary { width, .. } => *width,
            ProtoExpression::Concatenation { width, .. }
            | ProtoExpression::Resize { width, .. } => *width,
            ProtoExpression::Ternary { width, .. } => *width,
            ProtoExpression::DynamicVariable { width, .. } => *width,
        }
    }

    /// The width at which `build_binary` materializes this node — same as
    /// [`width`](Self::width) except for the unsized all-bit sentinel
    /// (`'0`/`'1`/`'x`/`'z`, a `Value::U64` with width 0), which fills
    /// `max(expr_context.width, width)`. Consumers that stride the materialized
    /// buffer (`builds_wide_pointer`, the wide-ternary `to_wide_ptr`) must key on
    /// this; the sentinel's raw `width` is 0 and would truncate its high words.
    pub fn materialized_width(&self) -> usize {
        match self {
            ProtoExpression::Value {
                value: Value::U64(ValueU64 { width: 0, .. }),
                width,
                expr_context,
            } => (*width).max(expr_context.width),
            _ => self.width(),
        }
    }

    /// Returns a guaranteed upper bound on the number of significant bits
    /// in the Cranelift value produced by build_binary().
    /// Used to skip redundant truncation masks at store time.
    ///
    /// Note: For Variable/DynamicVariable, `width` is the expression result width
    /// (equals select width when select is present), and build_binary guarantees
    /// at most this many significant bits via band_imm.
    pub fn effective_bits(&self) -> usize {
        match self {
            ProtoExpression::HierVariable(x) => x.width,
            ProtoExpression::StringBytes { width, .. } => *width,
            ProtoExpression::String { .. } => crate::string_pool::HANDLE_WIDTH,
            ProtoExpression::Variable { width, .. } => *width,
            ProtoExpression::Value {
                value: Value::U64(v),
                ..
            } => {
                if v.payload == 0 && v.mask_xz == 0 {
                    0
                } else {
                    (v.payload | v.mask_xz)
                        .checked_ilog2()
                        .map_or(0, |b| b as usize + 1)
                }
            }
            ProtoExpression::Value { width, .. } => *width,
            ProtoExpression::Unary { op, x, width, .. } => match op {
                Op::BitAnd
                | Op::BitNand
                | Op::BitOr
                | Op::BitNor
                | Op::LogicNot
                | Op::BitXor
                | Op::BitXnor => 1,
                Op::Add => x.effective_bits(),
                _ => *width,
            },
            ProtoExpression::Binary {
                op, x, y, width, ..
            } => match op {
                Op::Eq
                | Op::Ne
                | Op::EqWildcard
                | Op::NeWildcard
                | Op::Greater
                | Op::GreaterEq
                | Op::Less
                | Op::LessEq
                | Op::LogicAnd
                | Op::LogicOr => 1,
                Op::BitAnd => x.effective_bits().min(y.effective_bits()),
                Op::BitOr | Op::BitXor => x.effective_bits().max(y.effective_bits()),
                _ => *width,
            },
            ProtoExpression::Concatenation { width, .. }
            | ProtoExpression::Resize { width, .. } => *width,
            ProtoExpression::Ternary {
                true_expr,
                false_expr,
                ..
            } => true_expr.effective_bits().max(false_expr.effective_bits()),
            ProtoExpression::DynamicVariable { width, .. } => *width,
        }
    }

    pub fn expr_context(&self) -> &ExpressionContext {
        match self {
            ProtoExpression::HierVariable(x) => &x.expr_context,
            ProtoExpression::Variable { expr_context, .. } => expr_context,
            ProtoExpression::Value { expr_context, .. } => expr_context,
            ProtoExpression::Unary { expr_context, .. }
            | ProtoExpression::Resize { expr_context, .. }
            | ProtoExpression::StringBytes { expr_context, .. }
            | ProtoExpression::String { expr_context, .. } => expr_context,
            ProtoExpression::Binary { expr_context, .. } => expr_context,
            ProtoExpression::Concatenation { expr_context, .. } => expr_context,
            ProtoExpression::Ternary { expr_context, .. } => expr_context,
            ProtoExpression::DynamicVariable { expr_context, .. } => expr_context,
        }
    }

    /// KEYSTONE predicate: true when `build_binary` materializes this
    /// expression as a *pointer* into wide (>128-bit, flat LE-u64-chunk)
    /// storage rather than a scalar register / C value.
    ///
    /// The width threshold is `> 128` (`is_wide_ptr`).  The crucial
    /// non-obvious cases are comparisons and reductions: they yield a 1-bit
    /// register result EVEN when their operands are wide (>128), so they are
    /// NOT wide-pointer producers regardless of width.  Deciding pointer-vs-
    /// register from the raw `width()` instead of this predicate would treat
    /// a 0/1 boolean as a pointer and dereference it → SIGSEGV.
    ///
    /// This mirrors the per-arm dispatch in the Cranelift backend
    /// (`backend/cranelift/expression.rs`): Variable 151/164-183, Value
    /// 384/428/460, Unary 496+1824-1955, Binary 691+2025-2241, Concat
    /// 1473, Ternary 1615, DynamicVariable 1716.  The AOT-C emitter consults
    /// it at the Binary/Unary wide branches and the leaf load/value sites.
    pub fn builds_wide_pointer(&self) -> bool {
        if let Self::Variable {
            dynamic_select: Some(ds),
            ..
        }
        | Self::DynamicVariable {
            dynamic_select: Some(ds),
            ..
        } = self
            && ds.adjusted()
        {
            return is_wide_ptr(ds.window);
        }
        match self {
            ProtoExpression::HierVariable(_)
            | ProtoExpression::StringBytes { .. }
            | ProtoExpression::String { .. } => false,
            // A static bit-select with a ≤128-bit result extracts into a
            // register, so only a >128-bit result is a pointer.  A dynamic
            // select reads its window out of the wide source the same way, so
            // its result form is keyed on the WINDOW: ≤128 bits is a register
            // (a funnel load in both backends), wider is a slot.
            ProtoExpression::Variable {
                var_full_width,
                select,
                dynamic_select,
                width,
                ..
            } => {
                if !is_wide_ptr(*var_full_width) {
                    return false;
                }
                match (select, dynamic_select) {
                    (None, Some(ds)) => is_wide_ptr(ds.window),
                    (Some(_), None) => is_wide_ptr(*width),
                    // No emitter covers the combination; the value is unused.
                    _ => true,
                }
            }
            // The all-bit sentinel materializes wider than its 0 `width` field
            // (see `materialized_width`); key on that.
            ProtoExpression::Value { .. } => is_wide_ptr(self.materialized_width()),
            ProtoExpression::Concatenation { width, .. }
            | ProtoExpression::Resize { width, .. } => is_wide_ptr(*width),
            ProtoExpression::Ternary {
                width,
                true_expr,
                false_expr,
                ..
            } => {
                is_wide_ptr(*width)
                    || is_wide_ptr(true_expr.width())
                    || is_wide_ptr(false_expr.width())
            }
            // Keys on the element's native byte size (>16 = the byte-domain
            // form of `is_wide_ptr`), not the post-select `width`.  Like
            // Variable: a ≤128-bit select result is a register, only >128 a
            // pointer.
            ProtoExpression::DynamicVariable {
                element_native_bytes,
                select,
                dynamic_select,
                width,
                ..
            } => {
                *element_native_bytes > 16
                    && !(select.is_some() && dynamic_select.is_none() && !is_wide_ptr(*width))
            }
            // Reductions (IS_REDUCTION) collapse to a 1-bit register.
            // NOTE: use `expr_context.width` (the EVALUATION width that
            // `build_binary` keys its wide-vs-narrow dispatch on — Cranelift
            // expression.rs:493/691), NOT the `width` field.  For some nodes
            // the analyzer leaves `width` > `expr_context.width`; build_binary
            // then produces a NARROW register while the `width` field claims
            // wide, so a consumer that trusts `width` would deref a scalar as a
            // pointer (a register-vs-pointer SIGSEGV).
            ProtoExpression::Unary {
                op,
                x,
                expr_context,
                ..
            } => {
                !matches!(
                    op,
                    Op::BitAnd
                        | Op::BitNand
                        | Op::BitOr
                        | Op::BitNor
                        | Op::LogicNot
                        | Op::BitXor
                        | Op::BitXnor
                ) && (is_wide_ptr(expr_context.width) || is_wide_ptr(x.width()))
            }
            // Comparisons / logic (IS_CMP_OR_LOGIC) collapse to a 1-bit
            // register.  EqWildcard/NeWildcard are excluded unconditionally:
            // in 2-state they are comparisons (register), in 4-state they
            // bail to the interpreter — either way never a wide pointer.
            ProtoExpression::Binary {
                op,
                x,
                y,
                expr_context,
                ..
            } => {
                // `expr_context.width` to match build_binary's needs_wide_ptr
                // (Cranelift expression.rs:691), not the `width` field — see
                // the Unary note above.
                !matches!(
                    op,
                    Op::Eq
                        | Op::Ne
                        | Op::EqWildcard
                        | Op::NeWildcard
                        | Op::Greater
                        | Op::GreaterEq
                        | Op::Less
                        | Op::LessEq
                        | Op::LogicAnd
                        | Op::LogicOr
                ) && (is_wide_ptr(expr_context.width)
                    || is_wide_ptr(x.width())
                    || is_wide_ptr(y.width()))
            }
        }
    }

    /// Sound predicate for "build_binary's payload has at most
    /// `target_width` significant bits".  Stricter than `effective_bits()`,
    /// which is unsound for Add/Sub/Mul/Shl due to carry-out / overflow.
    ///
    /// The writer-side `band_const(payload, gen_mask_for_width(dst_width))`
    /// in ProtoAssignStatement::build_binary's narrow-store arm can be
    /// elided when this returns true.
    ///
    /// Conservative: returns false unless the bound is provable from the
    /// expression structure (Variable read with appropriate width, masked
    /// shift/select, comparison/reduction yielding 0/1, BitAnd/BitOr/...
    /// over already-clean operands, masked Concatenation, ternary of
    /// clean branches).  Add/Sub/Mul/Shl/negation/ArithShiftR fall to the
    /// false branch.
    pub fn is_clean_to_width(&self, target_width: usize) -> bool {
        let operand_clean = |operand: &Self, width: usize, signed: bool| {
            // Extension past the destination is clean only if the sign bit
            // (including its X/Z mask) is known zero before the operation.
            let limit = if signed && width > target_width {
                target_width.min(operand.materialized_width().saturating_sub(1))
            } else {
                target_width
            };
            operand.is_clean_to_width(limit)
        };
        match self {
            ProtoExpression::HierVariable(_)
            | ProtoExpression::StringBytes { .. }
            | ProtoExpression::String { .. } => false,
            ProtoExpression::Variable {
                width,
                select,
                dynamic_select,
                ..
            } => {
                let result_width = if let Some(d) = dynamic_select {
                    d.window
                } else if let Some((beg, end)) = select {
                    beg - end + 1
                } else {
                    *width
                };
                result_width <= target_width
            }
            ProtoExpression::Value { value, width, .. } => {
                if let Value::U64(v) = value {
                    if target_width >= 64 {
                        true
                    } else {
                        (v.payload | v.mask_xz) >> target_width == 0
                    }
                } else {
                    *width <= target_width
                }
            }
            ProtoExpression::Concatenation { width, .. }
            | ProtoExpression::Resize { width, .. } => *width <= target_width,
            ProtoExpression::DynamicVariable {
                width,
                select,
                dynamic_select,
                ..
            } => {
                let result_width = if let Some(d) = dynamic_select {
                    d.window
                } else if let Some((beg, end)) = select {
                    beg - end + 1
                } else {
                    *width
                };
                result_width <= target_width
            }
            ProtoExpression::Unary {
                op,
                x,
                width,
                expr_context,
            } => match op {
                Op::BitAnd
                | Op::BitNand
                | Op::BitOr
                | Op::BitNor
                | Op::LogicNot
                | Op::BitXor
                | Op::BitXnor => target_width >= 1,
                Op::BitNot => *width <= target_width,
                Op::Add => operand_clean(x, expr_context.width, expr_context.signed),
                _ => false,
            },
            ProtoExpression::Binary {
                op,
                x,
                y,
                expr_context,
                ..
            } => match op {
                Op::Eq
                | Op::Ne
                | Op::EqWildcard
                | Op::NeWildcard
                | Op::Greater
                | Op::GreaterEq
                | Op::Less
                | Op::LessEq
                | Op::LogicAnd
                | Op::LogicOr => target_width >= 1,
                Op::BitAnd => {
                    operand_clean(x, expr_context.width, expr_context.signed)
                        || operand_clean(y, expr_context.width, expr_context.signed)
                }
                Op::BitOr | Op::BitXor => {
                    operand_clean(x, expr_context.width, expr_context.signed)
                        && operand_clean(y, expr_context.width, expr_context.signed)
                }
                // ~(x^y) sets every bit above the width even for clean
                // operands, so binary XNOR is never clean.
                Op::LogicShiftR => operand_clean(x, expr_context.width, expr_context.signed),
                _ => false,
            },
            ProtoExpression::Ternary {
                true_expr,
                false_expr,
                width,
                ..
            } => {
                let signed = true_expr.expr_context().signed
                    && false_expr.expr_context().signed
                    && true_expr.width() > 0
                    && false_expr.width() > 0;
                operand_clean(true_expr, *width, signed)
                    && operand_clean(false_expr, *width, signed)
            }
        }
    }

    /// The leaf a store sees, as `(width, signed)`.  Operators already extend
    /// to the context width, so only leaf reads/literals reach a store at
    /// their natural width.
    fn store_leaf(&self) -> Option<(usize, bool)> {
        match self {
            ProtoExpression::Variable {
                width,
                expr_context,
                ..
            }
            | ProtoExpression::DynamicVariable {
                width,
                expr_context,
                ..
            } => Some((*width, expr_context.signed)),
            ProtoExpression::Value { value, width, .. } => Some((*width, value.signed())),
            // Casts and concatenations reach the store at their materialized
            // width; `$signed` can also mark a concatenation signed.
            ProtoExpression::Resize {
                width,
                expr_context,
                ..
            }
            | ProtoExpression::Concatenation {
                width,
                expr_context,
                ..
            } => Some((*width, expr_context.signed)),
            _ => None,
        }
    }

    /// SystemVerilog evaluates an assignment RHS at the destination width, so
    /// a bare narrower signed RHS sign-extends at the store.  All backends
    /// must key their store paths on this identically.
    pub fn store_sign_extend_from(&self, dst_width: usize) -> Option<usize> {
        let (width, signed) = self.store_leaf()?;
        (signed && width > 0 && width < dst_width).then_some(width)
    }

    /// Whether the store's sign extension applies at any wider destination.
    /// Such an expression is bound to the width it was stored at: moved to a
    /// wider one it would be re-signed.
    pub fn is_signed_store_leaf(&self) -> bool {
        matches!(self.store_leaf(), Some((width, true)) if width > 0)
    }

    /// # Safety
    /// `ff_values_ptr` and `comb_values_ptr` must point to valid buffers.
    // `ff_len` / `comb_len` are used by the debug_assert! bounds checks
    // below; release builds compile those out, which tricks clippy into
    // thinking the parameters are only passed through to recursive calls.
    #[allow(clippy::only_used_in_recursion)]
    pub unsafe fn apply_values_ptr(
        &self,
        ff_values_ptr: *mut u8,
        ff_len: usize,
        comb_values_ptr: *mut u8,
        comb_len: usize,
        use_4state: bool,
    ) -> Expression {
        unsafe {
            match self {
                ProtoExpression::StringBytes {
                    x,
                    bytes,
                    select,
                    dynamic_select,
                    expr_context,
                    ..
                } => Expression::StringBytes {
                    x: Box::new(x.apply_values_ptr(
                        ff_values_ptr,
                        ff_len,
                        comb_values_ptr,
                        comb_len,
                        use_4state,
                    )),
                    bytes: *bytes,
                    use_4state,
                    select: *select,
                    dynamic_select: dynamic_select.as_ref().map(|x| {
                        x.apply_values_ptr(
                            ff_values_ptr,
                            ff_len,
                            comb_values_ptr,
                            comb_len,
                            use_4state,
                        )
                    }),
                    signed: expr_context.signed,
                },
                ProtoExpression::String { op, .. } => Expression::String(op.map(|x| {
                    x.apply_values_ptr(ff_values_ptr, ff_len, comb_values_ptr, comb_len, use_4state)
                })),
                ProtoExpression::HierVariable(_) => {
                    unreachable!(
                        "hierarchical reference must be resolved by resolve_hier_refs first"
                    )
                }
                ProtoExpression::Variable {
                    var_offset,
                    select,
                    dynamic_select,
                    width,
                    var_full_width,
                    expr_context,
                } => {
                    // Size `nb` from the variable's full width so a bit-
                    // select doesn't under-size the read (see the doc
                    // comment on `var_full_width` above).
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
                    let _vs = if use_4state { nb * 2 } else { nb };
                    let value = if var_offset.is_ff() {
                        #[cfg(debug_assertions)]
                        debug_assert!(
                            (var_offset.raw() as usize) + _vs <= ff_len,
                            "apply_values_ptr: ff offset {} + vs {} > ff_len {} \
                             (width={}, read_width={}, select={:?})",
                            var_offset.raw(),
                            _vs,
                            ff_len,
                            width,
                            read_width,
                            select,
                        );
                        (ff_values_ptr as *const u8).add(var_offset.raw() as usize)
                    } else {
                        #[cfg(debug_assertions)]
                        debug_assert!(
                            (var_offset.raw() as usize) + _vs <= comb_len,
                            "apply_values_ptr: comb offset {} + vs {} > comb_len {} \
                             (width={}, read_width={}, select={:?})",
                            var_offset.raw(),
                            _vs,
                            comb_len,
                            width,
                            read_width,
                            select,
                        );
                        (comb_values_ptr as *const u8).add(var_offset.raw() as usize)
                    };
                    let dynamic_select = dynamic_select.as_ref().map(|dyn_sel| {
                        dyn_sel.apply_values_ptr(
                            ff_values_ptr,
                            ff_len,
                            comb_values_ptr,
                            comb_len,
                            use_4state,
                        )
                    });
                    Expression::Variable {
                        value,
                        native_bytes: nb,
                        use_4state,
                        select: *select,
                        dynamic_select,
                        width: *width,
                        signed: expr_context.signed,
                    }
                }
                ProtoExpression::Value { value, .. } => {
                    let mut value = value.clone();
                    if !use_4state {
                        value.clear_xz();
                    }
                    Expression::Value { value }
                }
                ProtoExpression::Unary {
                    op,
                    x,
                    expr_context,
                    ..
                } => {
                    let x = x.apply_values_ptr(
                        ff_values_ptr,
                        ff_len,
                        comb_values_ptr,
                        comb_len,
                        use_4state,
                    );
                    Expression::Unary {
                        op: *op,
                        x: Box::new(x),
                        expr_context: *expr_context,
                    }
                }
                ProtoExpression::Binary {
                    x,
                    op,
                    y,
                    expr_context,
                    ..
                } => {
                    let operand_context = ExpressionContext {
                        signed: expr_context.binary_operand_signed(
                            *op,
                            x.expr_context(),
                            y.expr_context(),
                        ),
                        ..*expr_context
                    };
                    let x = x.apply_values_ptr(
                        ff_values_ptr,
                        ff_len,
                        comb_values_ptr,
                        comb_len,
                        use_4state,
                    );
                    let y = y.apply_values_ptr(
                        ff_values_ptr,
                        ff_len,
                        comb_values_ptr,
                        comb_len,
                        use_4state,
                    );
                    Expression::Binary {
                        x: Box::new(x),
                        op: *op,
                        y: Box::new(y),
                        operand_context,
                        two_state: !use_4state && matches!(op, Op::Div | Op::Rem | Op::Pow),
                    }
                }
                ProtoExpression::Resize {
                    x,
                    width,
                    sign_extend,
                    expr_context,
                } => Expression::Resize {
                    x: Box::new(x.apply_values_ptr(
                        ff_values_ptr,
                        ff_len,
                        comb_values_ptr,
                        comb_len,
                        use_4state,
                    )),
                    width: *width,
                    sign_extend: *sign_extend,
                    signed: expr_context.signed,
                },
                ProtoExpression::Concatenation {
                    elements,
                    expr_context,
                    ..
                } => {
                    let elements = elements
                        .iter()
                        .map(|(expr, repeat, elem_width)| {
                            let expr = expr.apply_values_ptr(
                                ff_values_ptr,
                                ff_len,
                                comb_values_ptr,
                                comb_len,
                                use_4state,
                            );
                            (Box::new(expr), *repeat, *elem_width)
                        })
                        .collect();
                    Expression::Concatenation {
                        elements,
                        signed: expr_context.signed,
                    }
                }
                ProtoExpression::Ternary {
                    cond,
                    true_expr,
                    false_expr,
                    width,
                    ..
                } => {
                    let both_signed =
                        true_expr.expr_context().signed && false_expr.expr_context().signed;
                    let cond = cond.apply_values_ptr(
                        ff_values_ptr,
                        ff_len,
                        comb_values_ptr,
                        comb_len,
                        use_4state,
                    );
                    let true_expr = true_expr.apply_values_ptr(
                        ff_values_ptr,
                        ff_len,
                        comb_values_ptr,
                        comb_len,
                        use_4state,
                    );
                    let false_expr = false_expr.apply_values_ptr(
                        ff_values_ptr,
                        ff_len,
                        comb_values_ptr,
                        comb_len,
                        use_4state,
                    );
                    Expression::Ternary {
                        cond: Box::new(cond),
                        true_expr: Box::new(true_expr),
                        false_expr: Box::new(false_expr),
                        width: *width,
                        signed: both_signed,
                    }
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
                    expr_context,
                } => {
                    let nb = *element_native_bytes;
                    let _vs = if use_4state { nb * 2 } else { nb };
                    let base_ptr = if base_offset.is_ff() {
                        #[cfg(debug_assertions)]
                        debug_assert!(
                            (base_offset.raw() as usize) + _vs * *num_elements <= ff_len,
                            "apply_values_ptr: DynVar ff base_offset {} + vs {} * num {} > ff_len {}",
                            base_offset.raw(),
                            _vs,
                            num_elements,
                            ff_len,
                        );
                        (ff_values_ptr as *const u8).offset(base_offset.raw())
                    } else {
                        #[cfg(debug_assertions)]
                        debug_assert!(
                            (base_offset.raw() as usize) + _vs * *num_elements <= comb_len,
                            "apply_values_ptr: DynVar comb base_offset {} + vs {} * num {} > comb_len {}",
                            base_offset.raw(),
                            _vs,
                            num_elements,
                            comb_len,
                        );
                        (comb_values_ptr as *const u8).offset(base_offset.raw())
                    };
                    let index_expr = index_expr.apply_values_ptr(
                        ff_values_ptr,
                        ff_len,
                        comb_values_ptr,
                        comb_len,
                        use_4state,
                    );
                    let dynamic_select = dynamic_select.as_ref().map(|dyn_sel| {
                        dyn_sel.apply_values_ptr(
                            ff_values_ptr,
                            ff_len,
                            comb_values_ptr,
                            comb_len,
                            use_4state,
                        )
                    });
                    Expression::DynamicVariable {
                        base_ptr,
                        native_bytes: nb,
                        use_4state,
                        stride: *stride,
                        index_expr: Box::new(index_expr),
                        num_elements: *num_elements,
                        select: *select,
                        dynamic_select,
                        width: *width,
                        signed: expr_context.signed,
                    }
                }
            }
        }
    }
}

/// Resize independently of the result's propagated signedness. In particular,
/// an unsigned outer expression must not suppress extension inside a cast.
pub(crate) fn resize_to_width(
    expr: ProtoExpression,
    width: usize,
    expr_context: ExpressionContext,
) -> ProtoExpression {
    let sign_extend = expr.expr_context().signed;
    if let ProtoExpression::Value { mut value, .. } = expr {
        value.set_signed(sign_extend);
        let mut value = value.expand(width, sign_extend).into_owned();
        value.trunc(width);
        value.set_signed(expr_context.signed);
        return ProtoExpression::Value {
            value,
            width,
            expr_context,
        };
    }
    ProtoExpression::Resize {
        x: Box::new(expr),
        width,
        sign_extend,
        expr_context,
    }
}

/// `x ==? k` (or `!=?`) against a constant with x/z digits, as a plain
/// equality over the digits `k` does specify: `(x & care) == (k & care)`.
///
/// The 2-state backends compare payloads only, so a wildcard digit would
/// otherwise be compared as whatever payload bit encodes it, and a `case`
/// label such as `2'bz1` would match `3` instead of both `1` and `3`.  Only
/// for 2-state: the 4-state `==?` keeps an x of the target in the result,
/// which `==` over the masked operands would turn into a known value.
fn lower_wildcard_const_compare(
    x: ProtoExpression,
    op: Op,
    k: &Value,
    k_width: usize,
    width: usize,
    expr_context: ExpressionContext,
) -> ProtoExpression {
    // The operands carry the signedness of their comparison; the result's own
    // context is the 1-bit outcome.
    let signed = x.expr_context().signed;
    let cmp_width = x.width().max(k_width).max(k.width()).max(1);
    let k = k.expand(cmp_width, signed);
    let full = (BigUint::one() << cmp_width) - BigUint::one();
    let mut care = &full ^ (k.mask_xz().as_ref() & &full);
    let known = k.payload().as_ref() & &care;
    let x_width = x.width();
    let x = if signed {
        extend_to_width(x, cmp_width)
    } else {
        // Zero-extension folded into the mask: bits above the operand are
        // not guaranteed clean, and here they would be compared.
        if x_width > 0 && x_width < cmp_width {
            care &= (BigUint::one() << x_width) - BigUint::one();
        }
        x
    };
    let ctx = ExpressionContext {
        width: cmp_width,
        signed: false,
    };
    let value_node = |payload: BigUint| ProtoExpression::Value {
        value: Value::new_biguint(payload, cmp_width, false),
        width: cmp_width,
        expr_context: ctx,
    };
    let masked = ProtoExpression::Binary {
        x: Box::new(x),
        op: Op::BitAnd,
        y: Box::new(value_node(care)),
        width: cmp_width,
        expr_context: ctx,
    };
    ProtoExpression::Binary {
        x: Box::new(masked),
        op: if op == Op::EqWildcard { Op::Eq } else { Op::Ne },
        y: Box::new(value_node(known)),
        width,
        expr_context: ExpressionContext {
            signed: false,
            ..expr_context
        },
    }
}

/// Materialize an element's full width before placing it in a concatenation.
fn extend_to_width(expr: ProtoExpression, width: usize) -> ProtoExpression {
    // Unsized literals also need truncation to a struct member's width.
    if !matches!(expr, ProtoExpression::Value { .. }) && expr.width() >= width {
        return expr;
    }
    let expr_context = ExpressionContext {
        width,
        ..*expr.expr_context()
    };
    resize_to_width(expr, width, expr_context)
}

/// Whether the use-site bounds check covers every value a coordinate can take.
/// It compares against the element count, so a signed coordinate's negatives,
/// which arrive as the top half of its unsigned range, are covered only once
/// the array ends below that half. A width the host cannot shift by answers no.
fn use_site_check_suffices(coordinate: &ProtoExpression, dim_size: usize) -> bool {
    if !coordinate.expr_context().signed {
        return true;
    }
    coordinate
        .width()
        .checked_sub(1)
        .and_then(|bits| u32::try_from(bits).ok())
        .and_then(|bits| 1usize.checked_shl(bits))
        .is_some_and(|negatives_start| dim_size <= negatives_start)
}

/// Whether a coordinate can hold a value its dimension does not address: a
/// signed one always can, through its negatives.
fn can_leave_dimension(coordinate: &ProtoExpression, dim_size: usize) -> bool {
    if coordinate.expr_context().signed {
        return true;
    }
    u32::try_from(coordinate.width())
        .ok()
        .and_then(|bits| 1usize.checked_shl(bits))
        .is_none_or(|span| span > dim_size)
}

/// Build a ProtoExpression computing the linear index from a multi-dimensional VarIndex.
/// Equivalent to calc_index_expr but produces ProtoExpression directly with correct widths.
pub fn build_linear_index_expr(
    context: &mut Context,
    array: &veryl_analyzer::ir::ShapeRef,
    index: &air::VarIndex,
) -> Result<ProtoExpression, SimulatorError> {
    let index_width = index
        .indices
        .iter()
        .map(|x| x.comptime().expr_context.width)
        .max()
        .unwrap_or(32)
        .max(64);
    let index_expr_context = ExpressionContext {
        width: index_width,
        signed: false,
    };

    if array.is_empty() || (array.dims() == 1 && array[0] == Some(1) && index.indices.is_empty()) {
        return Ok(ProtoExpression::Value {
            value: Value::new(0, index_width, false),
            width: index_width,
            expr_context: index_expr_context,
        });
    }

    // A partial index (`s[i]` against `logic<8> [2, 3]`) leaves a sub-array,
    // which has no single element to offset to.
    if index.is_range() || index.indices.len() != array.dims() {
        let token = index
            .indices
            .first()
            .map(|x| x.token_range())
            .unwrap_or_default();
        return Err(SimulatorError::unsupported_description(&token));
    }

    let mut ret: Option<ProtoExpression> = None;
    let mut base: usize = 1;
    let mut valid: Option<ProtoExpression> = None;

    for (i, dim_size) in array.iter().enumerate().rev() {
        let Some(dim_size) = *dim_size else {
            return Err(SimulatorError::unsupported_description(
                &index.indices[i].token_range(),
            ));
        };
        let mut idx_proto: ProtoExpression = Conv::conv(context, &index.indices[i])?;
        if !context.config.use_4state
            && let ProtoExpression::Value { value, .. } = &mut idx_proto
        {
            value.clear_xz();
        }
        // Dynamic reads and writes already bounds-check a flat index, which for
        // one dimension is the coordinate itself. Flattening dimensions, or
        // narrowing a wide coordinate, needs a check of its own first.
        if array.dims() == 1
            && (1..=64).contains(&idx_proto.width())
            && use_site_check_suffices(&idx_proto, dim_size)
        {
            return Ok(idx_proto);
        }
        // Widening first keeps an invalid inner coordinate from aliasing the
        // next row, and a negative one from becoming a small positive offset.
        // One that stays inside needs neither, and the arithmetic below widens
        // it anyway.
        let idx_proto = if can_leave_dimension(&idx_proto, dim_size) {
            let idx_proto = resize_to_width(idx_proto, index_width, index_expr_context);
            let check = ProtoExpression::Binary {
                x: Box::new(idx_proto.clone()),
                op: Op::Less,
                y: Box::new(ProtoExpression::Value {
                    value: Value::new(dim_size as u64, index_width, false),
                    width: index_width,
                    expr_context: index_expr_context,
                }),
                width: 1,
                expr_context: index_expr_context,
            };
            valid = Some(match valid {
                Some(previous) => ProtoExpression::Binary {
                    x: Box::new(previous),
                    op: Op::LogicAnd,
                    y: Box::new(check),
                    width: 1,
                    expr_context: ExpressionContext {
                        width: 1,
                        signed: false,
                    },
                },
                None => check,
            });
            idx_proto
        } else {
            idx_proto
        };

        let mul_expr = if base == 1 {
            idx_proto
        } else {
            let base_val = ProtoExpression::Value {
                value: Value::new(base as u64, index_width, false),
                width: index_width,
                expr_context: index_expr_context,
            };
            ProtoExpression::Binary {
                x: Box::new(idx_proto),
                op: Op::Mul,
                y: Box::new(base_val),
                width: index_width,
                expr_context: index_expr_context,
            }
        };

        ret = Some(if let Some(prev) = ret {
            ProtoExpression::Binary {
                x: Box::new(prev),
                op: Op::Add,
                y: Box::new(mul_expr),
                width: index_width,
                expr_context: index_expr_context,
            }
        } else {
            mul_expr
        });

        base *= dim_size;
    }

    let ret = ret.expect("non-empty array must produce index expression");
    let native = ExpressionContext {
        width: 64,
        signed: false,
    };
    let ret = if ret.width() == 64 && !ret.expr_context().signed {
        ret
    } else {
        resize_to_width(ret, 64, native)
    };
    let Some(valid) = valid else {
        return Ok(ret);
    };
    // Invalid coordinates produce the one-past-end sentinel understood by both
    // dynamic reads and writes. Narrow only after checking all dimensions.
    Ok(ProtoExpression::Ternary {
        cond: Box::new(valid),
        true_expr: Box::new(ret),
        false_expr: Box::new(ProtoExpression::Value {
            value: Value::new(base as u64, 64, false),
            width: 64,
            expr_context: native,
        }),
        width: 64,
        expr_context: native,
    })
}

fn unsupported_select(select: &air::VarSelect) -> SimulatorError {
    let token = select
        .0
        .first()
        .map(|e| e.comptime().token)
        .unwrap_or_default();
    SimulatorError::unsupported_description(&token)
}

/// Build a `ProtoDynamicBitSelect` from a `VarSelect` containing variable
/// expressions. Consumes the first `select_dims` dims of `width_shape`;
/// unconsumed dims times `kind_width` form the returned element. A select
/// of `width_shape.dims() + 1` drills into the kind atom itself (packed
/// scalar), in which case the extra consumed dim is `kind_width` and the
/// element is a single bit.
pub fn build_dynamic_bit_select(
    context: &mut Context,
    width_shape: &veryl_analyzer::ir::ShapeRef,
    select: &air::VarSelect,
    kind_width: usize,
    index_is_absolute_bits: bool,
) -> Result<ProtoDynamicBitSelect, SimulatorError> {
    // The analyzer already folds the element stride and any struct field offset
    // into the select index as an absolute *bit* position. For a non-trivial
    // kind (kind_width > 1) the structured (width_shape, kind_width) path below
    // would re-apply the stride, double-scaling the index/window/clamp. Collapse
    // to a flat single-bit view so the folded index passes through unscaled;
    // plain logic (kind_width == 1) is already flat.
    //
    // That holds only where the stride really was folded in. A packed array of
    // an ENUM (`e3_t<8>`: shape [8],
    // kind_width 3) keeps its element stride in the SHAPE, and the index
    // arrives as an element number. Flattening that left the index unscaled
    // AND the window one bit wide, so a runtime-indexed write landed a single
    // bit at the index instead of the element -- silently, with the right
    // total width. `index_is_absolute_bits` is the caller's answer, because
    // only it knows the kind.
    let flat_storage: [Option<usize>; 1];
    let (width_shape, kind_width) = if kind_width > 1
        && index_is_absolute_bits
        && let Some(total) = width_shape.total()
    {
        flat_storage = [Some(total * kind_width)];
        (veryl_analyzer::ir::ShapeRef::new(&flat_storage), 1usize)
    } else {
        (width_shape, kind_width)
    };

    let select_dims = select.dimension();

    // Gracefully fail if the shape can't accommodate the select (too many
    // dims, or any consumed dim has unknown size).
    let drills_into_kind = select_dims == width_shape.dims() + 1;
    let consumed_dims: Vec<usize> = (0..select_dims)
        .map(|i| {
            if i < width_shape.dims() {
                width_shape.get(i).copied().flatten()
            } else if drills_into_kind {
                Some(kind_width)
            } else {
                None
            }
        })
        .collect::<Option<_>>()
        .ok_or_else(|| unsupported_select(select))?;

    // Consumed = first select_dims dims (outermost), remaining = the rest (innermost).
    // elem_width = product of remaining dims * kind_width, except when the
    // final select index drilled into the kind itself — then a single bit is
    // selected.
    let elem_width = if drills_into_kind {
        1
    } else {
        let mut w = kind_width;
        for i in select_dims..width_shape.dims() {
            if let Some(Some(d)) = width_shape.get(i) {
                w *= d;
            }
        }
        w
    };

    let num_elements: usize = consumed_dims.iter().product();
    let limit = match select.2 {
        Some(limit) if kind_width == 1 && select_dims == 1 => {
            Some(u32::try_from(limit).map_err(|_| unsupported_select(select))?)
        }
        Some(_) => return Err(unsupported_select(select)),
        None => None,
    };

    if select_dims > 1 && select.1.is_none() {
        let dimensions: Vec<_> = consumed_dims.iter().copied().map(Some).collect();
        let shape = veryl_analyzer::ir::ShapeRef::new(&dimensions);
        let indices = air::VarIndex::new(select.0.clone());
        let index_expr = build_linear_index_expr(context, shape, &indices)?;
        return Ok(ProtoDynamicBitSelect {
            low_adjust: 0,
            row_elements: None,
            index_expr: Box::new(index_expr),
            elem_width,
            window: elem_width,
            num_elements,
            limit,
        });
    }

    // Wide enough that no bit of an index past a word is lost before the
    // position is checked.
    let index_width = select.0.iter().map(|x| x.comptime().expr_context.width);
    let index_width = index_width.filter(|&w| w > 64).max().unwrap_or(32);
    let index_expr_context = ExpressionContext {
        width: index_width,
        signed: false,
    };

    let index_value = |x: usize| {
        let value = Value::new(x as u64, index_width.min(64), false);
        value.expand(index_width, false).into_owned()
    };

    let mut ret: Option<ProtoExpression> = None;
    let mut base: usize = 1;

    for (i, &dim_size) in consumed_dims.iter().enumerate().rev() {
        let mut idx_proto: ProtoExpression = Conv::conv(context, &select.0[i])?;
        if !context.config.use_4state
            && let ProtoExpression::Value { value, .. } = &mut idx_proto
        {
            value.clear_xz();
        }

        let mul_expr = if base == 1 {
            idx_proto
        } else {
            let base_val = ProtoExpression::Value {
                value: index_value(base),
                width: index_width,
                expr_context: index_expr_context,
            };
            ProtoExpression::Binary {
                x: Box::new(idx_proto),
                op: Op::Mul,
                y: Box::new(base_val),
                width: index_width,
                expr_context: index_expr_context,
            }
        };

        ret = Some(if let Some(prev) = ret {
            ProtoExpression::Binary {
                x: Box::new(prev),
                op: Op::Add,
                y: Box::new(mul_expr),
                width: index_width,
                expr_context: index_expr_context,
            }
        } else {
            mul_expr
        });

        base *= dim_size;
    }

    let index_expr = ret.unwrap_or(ProtoExpression::Value {
        value: index_value(0),
        width: index_width,
        expr_context: index_expr_context,
    });

    // Fold a `+:`/`-:`/step part-select into the (elem_width, window) model:
    // `-:`/step adjust the start/stride via index_expr so every backend keeps the
    // plain `low = index*elem_width` formula.
    let const_op = |x: usize| ProtoExpression::Value {
        value: index_value(x),
        width: index_width,
        expr_context: index_expr_context,
    };
    let (index_expr, window) = match &select.1 {
        Some((op, w_expr)) if !matches!(op, air::VarSelectOp::Colon) => {
            let w = {
                let scope = context.scope();
                w_expr
                    .eval_value(&mut scope.analyzer_context)
                    .and_then(|v| v.to_usize())
                    .unwrap_or(1)
                    .max(1)
            };
            let index_expr = match op {
                air::VarSelectOp::MinusColon => ProtoExpression::Binary {
                    x: Box::new(index_expr),
                    op: Op::Sub,
                    y: Box::new(const_op(w - 1)),
                    width: index_width,
                    expr_context: index_expr_context,
                },
                air::VarSelectOp::Step => ProtoExpression::Binary {
                    x: Box::new(index_expr),
                    op: Op::Mul,
                    y: Box::new(const_op(w)),
                    width: index_width,
                    expr_context: index_expr_context,
                },
                _ => index_expr,
            };
            (index_expr, w * elem_width)
        }
        Some((air::VarSelectOp::Colon, lo_expr)) => {
            // `x[..][hi:lo]`: the hi bound arrived as the LAST plain index,
            // already folded into index_expr. Both bounds must be constant
            // (LRM), so rewrite like `[hi -: w]`: shift the flat position down
            // by (hi - lo) and widen the window to (hi - lo + 1) elements.
            let (hi, lo) = {
                let scope = context.scope();
                let hi = select
                    .0
                    .last()
                    .and_then(|e| e.eval_value(&mut scope.analyzer_context))
                    .and_then(|v| v.to_usize());
                let lo = lo_expr
                    .eval_value(&mut scope.analyzer_context)
                    .and_then(|v| v.to_usize());
                (hi, lo)
            };
            match (hi, lo) {
                (Some(hi), Some(lo)) if hi >= lo => {
                    let w = hi - lo + 1;
                    let index_expr = if w > 1 {
                        ProtoExpression::Binary {
                            x: Box::new(index_expr),
                            op: Op::Sub,
                            y: Box::new(const_op(w - 1)),
                            width: index_width,
                            expr_context: index_expr_context,
                        }
                    } else {
                        index_expr
                    };
                    (index_expr, w * elem_width)
                }
                _ => {
                    // Non-constant or descending bounds: not representable
                    // in the (elem_width, window) model.
                    return Err(unsupported_select(select));
                }
            }
        }
        _ => (index_expr, elem_width),
    };

    // A window that provably ends at or below the limit needs no clipping,
    // which keeps the select on the plain compiled path.
    let limit = limit.filter(|&limit| {
        crate::ir::opt::dataflow::value_range(&index_expr)
            .and_then(|(_, hi)| {
                hi.checked_mul(elem_width as u128)?
                    .checked_add(window as u128)
            })
            .is_none_or(|end| end > u128::from(limit))
    });

    Ok(ProtoDynamicBitSelect {
        low_adjust: 0,
        row_elements: None,
        index_expr: Box::new(index_expr),
        elem_width,
        window,
        num_elements,
        limit,
    })
}

pub fn build_dynamic_write_select(
    context: &mut Context,
    width_shape: &veryl_analyzer::ir::ShapeRef,
    select: &air::VarSelect,
    kind_width: usize,
    index_is_absolute_bits: bool,
) -> Result<ProtoDynamicBitSelect, SimulatorError> {
    let result = build_dynamic_bit_select(
        context,
        width_shape,
        select,
        kind_width,
        index_is_absolute_bits,
    )?;
    Ok(normalize_dynamic_select(result, select))
}

// Unsigned endpoint pairs cannot preserve X/Z or an interval below zero.
pub(crate) fn packed_select_needs_dynamic(
    select: &air::VarSelect,
    width_shape: &veryl_analyzer::ir::ShapeRef,
    context: &mut veryl_analyzer::Context,
) -> bool {
    if select.is_empty() {
        return false;
    }
    if !select.is_const() {
        return true;
    }
    let mut coordinates = Vec::new();
    for (axis, expr) in select.0.iter().enumerate() {
        let Some(value) = expr.eval_value(context) else {
            return true;
        };
        if value.is_xz()
            || (value.signed()
                && value.width() > 0
                && value.payload().bit((value.width() - 1) as u64))
        {
            return true;
        }
        if select.dimension() > 1
            && select.1.is_none()
            && width_shape
                .get(axis)
                .copied()
                .flatten()
                .zip(value.to_usize())
                .is_none_or(|(extent, index)| index >= extent)
        {
            return true;
        }
        coordinates.push(value);
    }
    if let Some((air::VarSelectOp::MinusColon, window)) = &select.1 {
        let width = window.eval_value(context).and_then(|v| v.to_usize());
        let high = coordinates.last().and_then(|v| v.to_usize());
        return high
            .zip(width)
            .is_none_or(|(high, width)| high.checked_sub(width.saturating_sub(1)).is_none());
    }
    false
}

/// A constant packed select window `(beg, end)`, or a runtime one.
pub(crate) type PackedSelect = (Option<(usize, usize)>, Option<ProtoDynamicBitSelect>);

/// A packed select of a value of `r#type`: a constant window `(beg, end)`,
/// or a runtime one when its position (or a constant one past the shape)
/// needs evaluating at run time; neither when there is no select.
pub(crate) fn conv_packed_select(
    context: &mut Context,
    select: &air::VarSelect,
    r#type: &air::Type,
) -> Result<PackedSelect, SimulatorError> {
    if select.is_empty() {
        return Ok((None, None));
    }
    let need_dynamic = packed_select_needs_dynamic(
        select,
        r#type.width(),
        &mut context.scope().analyzer_context,
    );
    if !need_dynamic {
        let select_val = select.eval_value(&mut context.scope().analyzer_context, r#type, false);
        return Ok((select_val, None));
    }
    let kind_width = r#type.kind.width().unwrap_or(1);
    let index_is_absolute_bits = !r#type.kind.is_enum();
    let dynamic_select = build_dynamic_read_select(
        context,
        r#type.width(),
        select,
        kind_width,
        index_is_absolute_bits,
    )?;
    Ok((None, Some(dynamic_select)))
}

pub fn build_dynamic_read_select(
    context: &mut Context,
    width_shape: &veryl_analyzer::ir::ShapeRef,
    select: &air::VarSelect,
    kind_width: usize,
    index_is_absolute_bits: bool,
) -> Result<ProtoDynamicBitSelect, SimulatorError> {
    let result = build_dynamic_bit_select(
        context,
        width_shape,
        select,
        kind_width,
        index_is_absolute_bits,
    )?;
    Ok(normalize_dynamic_select(result, select))
}

fn normalize_dynamic_select(
    mut result: ProtoDynamicBitSelect,
    select: &air::VarSelect,
) -> ProtoDynamicBitSelect {
    if matches!(&select.1, Some((air::VarSelectOp::MinusColon, _))) {
        match *result.index_expr {
            ProtoExpression::Binary { x, op: Op::Sub, .. } => {
                result.index_expr = x;
                result.low_adjust = result.window / result.elem_width - 1;
            }
            other => result.index_expr = Box::new(other),
        }
    }
    let step = matches!(&select.1, Some((air::VarSelectOp::Step, _)));
    let coordinate = match &*result.index_expr {
        ProtoExpression::Binary { x, op: Op::Mul, .. } if step => x.as_ref(),
        other => other,
    };
    let validity = if coordinate.width() >= 32 {
        let count = result.window / result.elem_width;
        let lower = if step || result.low_adjust != 0 {
            0
        } else {
            1 - count as i128
        };
        let upper = if step {
            result.num_elements.div_ceil(count)
        } else {
            result.num_elements.saturating_add(result.low_adjust)
        };
        Some(packed_write_coordinate_valid(
            coordinate.clone(),
            lower,
            upper,
        ))
    } else {
        None
    };
    let native = ExpressionContext {
        width: 64,
        signed: false,
    };
    let signed = if matches!(&select.1, Some((air::VarSelectOp::Step, _))) {
        match *result.index_expr {
            ProtoExpression::Binary {
                x, op: Op::Mul, y, ..
            } if x.expr_context().signed || x.width() > 64 => {
                let signed = x.expr_context().signed;
                result.index_expr = Box::new(ProtoExpression::Binary {
                    x: Box::new(resize_to_width(*x, 64, native)),
                    op: Op::Mul,
                    y: Box::new(resize_to_width(*y, 64, native)),
                    width: 64,
                    expr_context: native,
                });
                signed
            }
            other => {
                result.index_expr = Box::new(other);
                false
            }
        }
    } else {
        let signed = result.index_expr.expr_context().signed;
        if signed || result.index_expr.width() > 64 {
            result.index_expr = Box::new(resize_to_width(*result.index_expr, 64, native));
        }
        signed
    };
    if signed {
        // Bias a small negative start into the nonnegative index domain while
        // retaining its distance below zero in the clipping adjustment.
        let bias = result.window / result.elem_width;
        result.index_expr = Box::new(ProtoExpression::Binary {
            x: result.index_expr,
            op: Op::Add,
            y: Box::new(ProtoExpression::Value {
                value: Value::new(bias as u64, 64, false),
                width: 64,
                expr_context: native,
            }),
            width: 64,
            expr_context: native,
        });
        result.low_adjust += bias;
    }
    if let Some(valid) = validity {
        // Test the original coordinate before native-width arithmetic can wrap.
        let outside = result.num_elements.saturating_add(result.low_adjust);
        result.index_expr = Box::new(ProtoExpression::Ternary {
            cond: Box::new(valid),
            true_expr: result.index_expr,
            false_expr: Box::new(ProtoExpression::Value {
                value: Value::new(outside as u64, 64, false),
                width: 64,
                expr_context: native,
            }),
            width: 64,
            expr_context: native,
        });
    }
    result
}

fn packed_write_coordinate_valid(
    coordinate: ProtoExpression,
    lower: i128,
    upper: usize,
) -> ProtoExpression {
    let signed = coordinate.expr_context().signed;
    let width = coordinate.width().max(64);
    let context = ExpressionContext { width, signed };
    let coordinate = resize_to_width(coordinate, width, context);
    let constant = |n: i128| ProtoExpression::Value {
        value: Value::new(n as u64, 64, signed)
            .expand(width, true)
            .into_owned(),
        width,
        expr_context: context,
    };
    let below_end = ProtoExpression::Binary {
        x: Box::new(coordinate.clone()),
        op: Op::Less,
        y: Box::new(constant(upper as i128)),
        width: 1,
        expr_context: context,
    };
    if !signed {
        return below_end;
    }
    let above_start = ProtoExpression::Binary {
        x: Box::new(coordinate),
        op: Op::GreaterEq,
        y: Box::new(constant(lower)),
        width: 1,
        expr_context: context,
    };
    ProtoExpression::Binary {
        x: Box::new(above_start),
        op: Op::LogicAnd,
        y: Box::new(below_end),
        width: 1,
        expr_context: ExpressionContext {
            width: 1,
            signed: false,
        },
    }
}

/// Converts `expr`, returning the statements its conversion pushes (inlined
/// calls, argument snapshots) instead of leaving them in `pending_statements`.
///
/// Scratch-only statements can run unconditionally unless hoisting them
/// would move a read ahead of a write in an earlier deferred arm.
fn conv_deferred(
    context: &mut Context,
    expr: &air::Expression,
    target: Option<&air::Type>,
    can_hoist: bool,
) -> Result<(ProtoExpression, Vec<ProtoStatement>), SimulatorError> {
    let outer = std::mem::take(&mut context.pending_statements);
    let fresh_from = context.comb_total_bytes as isize;
    let result = match target {
        Some(target) => ProtoExpression::conv_for(context, expr, target),
        None => Conv::conv(context, expr),
    };
    let deferred = std::mem::replace(&mut context.pending_statements, outer);
    let result = result?;
    if can_hoist && is_scratch_only(&deferred, &result, fresh_from) {
        context.pending_statements.extend(deferred);
        return Ok((result, Vec::new()));
    }
    Ok((result, deferred))
}

/// True when `stmts` only assign comb storage allocated at or past
/// `fresh_from`, and every bit of such storage they or `result` read was
/// written earlier on every path.  Their effect then lies wholly in storage nothing else
/// reads, and no value survives from a previous run.  Loops and dynamic
/// writes are refused: they could leave storage unwritten on some path or run
/// work the guard exists to exclude.
fn is_scratch_only(stmts: &[ProtoStatement], result: &ProtoExpression, fresh_from: isize) -> bool {
    let mut written = crate::HashMap::default();
    walk_scratch(stmts, fresh_from, &mut written) && reads_written(result, fresh_from, &written)
}

/// Written bit ranges per fresh variable, half-open, sorted and disjoint.
type Coverage = crate::HashMap<VarOffset, Vec<(usize, usize)>>;

fn walk_scratch(stmts: &[ProtoStatement], fresh_from: isize, written: &mut Coverage) -> bool {
    for s in stmts {
        match s {
            ProtoStatement::Assign(x) => {
                if x.dynamic_select.is_some()
                    || !is_fresh(&x.dst, fresh_from)
                    || !reads_written(&x.expr, fresh_from, written)
                {
                    return false;
                }
                let (lo, hi) = match x.select {
                    Some((beg, end)) => (end, (beg + 1).min(x.dst_width)),
                    None => (0, x.dst_width),
                };
                if lo < hi {
                    let ranges = written.entry(x.dst).or_default();
                    ranges.push((lo, hi));
                    normalize_ranges(ranges);
                }
            }
            ProtoStatement::SequentialBlock(body) => {
                if !walk_scratch(body, fresh_from, written) {
                    return false;
                }
            }
            ProtoStatement::If(x) => {
                let Some(cond) = &x.cond else {
                    return false;
                };
                if !reads_written(cond, fresh_from, written)
                    || !walk_branches(
                        [x.true_side.as_slice(), x.false_side.as_slice()],
                        fresh_from,
                        written,
                    )
                {
                    return false;
                }
            }
            ProtoStatement::Case(x) => {
                if !x
                    .arms
                    .iter()
                    .all(|arm| reads_written(&arm.cond, fresh_from, written))
                    || !walk_branches(
                        x.arms
                            .iter()
                            .map(|arm| arm.body.as_slice())
                            .chain([x.default.as_slice()]),
                        fresh_from,
                        written,
                    )
                {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}

/// Walks each branch from the coverage before it; afterwards only what every
/// branch wrote counts as written.
fn walk_branches<'a>(
    branches: impl IntoIterator<Item = &'a [ProtoStatement]>,
    fresh_from: isize,
    written: &mut Coverage,
) -> bool {
    let mut joined: Option<Coverage> = None;
    for branch in branches {
        let mut w = written.clone();
        if !walk_scratch(branch, fresh_from, &mut w) {
            return false;
        }
        joined = Some(match joined {
            None => w,
            Some(mut j) => {
                j.retain(|off, f| {
                    let Some(t) = w.get(off) else {
                        return false;
                    };
                    let mut both: Vec<(usize, usize)> = f
                        .iter()
                        .flat_map(|&(a, b)| {
                            t.iter()
                                .map(move |&(c, d)| (a.max(c), b.min(d)))
                                .filter(|(lo, hi)| lo < hi)
                        })
                        .collect();
                    normalize_ranges(&mut both);
                    *f = both;
                    !f.is_empty()
                });
                j
            }
        });
    }
    if let Some(j) = joined {
        *written = j;
    }
    true
}

fn is_fresh(off: &VarOffset, fresh_from: isize) -> bool {
    matches!(off, VarOffset::Comb(x) if *x >= fresh_from)
}

fn normalize_ranges(ranges: &mut Vec<(usize, usize)>) {
    ranges.sort_unstable();
    let mut out: Vec<(usize, usize)> = Vec::with_capacity(ranges.len());
    for &(lo, hi) in ranges.iter() {
        match out.last_mut() {
            Some(last) if lo <= last.1 => last.1 = last.1.max(hi),
            _ => out.push((lo, hi)),
        }
    }
    *ranges = out;
}

/// True when every bit of fresh storage `expr` reads is in `written`.
/// Unresolved hierarchical references and runtime-indexed reads of fresh
/// storage are refused.
fn reads_written(expr: &ProtoExpression, fresh_from: isize, written: &Coverage) -> bool {
    let rec = |x: &ProtoExpression| reads_written(x, fresh_from, written);
    let dyn_ok =
        |d: &Option<Box<ProtoDynamicBitSelect>>| d.as_ref().is_none_or(|d| rec(&d.index_expr));
    match expr {
        ProtoExpression::HierVariable(_) => false,
        ProtoExpression::Value { .. } => true,
        ProtoExpression::Variable {
            var_offset,
            select,
            dynamic_select,
            var_full_width,
            ..
        } => {
            if !dyn_ok(dynamic_select) {
                return false;
            }
            if !is_fresh(var_offset, fresh_from) {
                return true;
            }
            let (lo, hi) = match select {
                Some((beg, end)) if dynamic_select.is_none() => {
                    (*end, (*beg + 1).min(*var_full_width))
                }
                _ => (0, *var_full_width),
            };
            lo >= hi
                || written
                    .get(var_offset)
                    .is_some_and(|r| r.iter().any(|&(a, b)| a <= lo && hi <= b))
        }
        ProtoExpression::Unary { x, .. } | ProtoExpression::Resize { x, .. } => rec(x),
        ProtoExpression::StringBytes {
            x, dynamic_select, ..
        } => rec(x) && dyn_ok(dynamic_select),
        ProtoExpression::String { op, .. } => op.children().all(rec),
        ProtoExpression::Binary { x, y, .. } => rec(x) && rec(y),
        ProtoExpression::Concatenation { elements, .. } => elements.iter().all(|(x, _, _)| rec(x)),
        ProtoExpression::Ternary {
            cond,
            true_expr,
            false_expr,
            ..
        } => rec(cond) && rec(true_expr) && rec(false_expr),
        ProtoExpression::DynamicVariable {
            index_expr,
            dynamic_select,
            ..
        } => {
            if !rec(index_expr) || !dyn_ok(dynamic_select) {
                return false;
            }
            let mut ranges = Vec::new();
            expr.gather_dynamic_read_ranges(&mut ranges);
            !ranges
                .iter()
                .any(|&(is_ff, base, _, _)| !is_ff && base >= fresh_from)
        }
    }
}

/// The analyzer can give a float conditional an integral result type.
/// Look through nested choices when no destination supplies the type.
fn is_non_integral(expr: &air::Expression) -> bool {
    if let air::Expression::Ternary(_, t, f, _) = expr {
        return is_non_integral(t) || is_non_integral(f);
    }
    let ty = &expr.comptime().r#type;
    ty.is_string() || ty.kind.is_float()
}

/// The bitwise merge for an ambiguous selector (IEEE 1800 §11.4.11)
/// would corrupt string handles and floating-point representations.
/// Preserve Veryl's false arm for these types, as in constant evaluation:
/// `0 !=? cond` ignores unknown bits and tests for a known one.
fn ternary_selector(
    context: &mut Context,
    expr: &air::Expression,
    non_integral: bool,
) -> Result<ProtoExpression, SimulatorError> {
    let cond: ProtoExpression = Conv::conv(context, expr)?;
    if !context.config.use_4state || !non_integral {
        return Ok(cond);
    }
    let width = cond.width();
    Ok(ProtoExpression::Binary {
        x: Box::new(ProtoExpression::Value {
            value: Value::new(0, width, false),
            width,
            expr_context: ExpressionContext {
                width,
                signed: false,
            },
        }),
        op: Op::NeWildcard,
        y: Box::new(cond),
        width: 1,
        expr_context: ExpressionContext {
            width: 1,
            signed: false,
        },
    })
}

/// Sample the selector once before running deferred calls, since those
/// calls can write the selector itself.
fn guard_deferred(
    context: &mut Context,
    guard: ProtoExpression,
    true_side: Vec<ProtoStatement>,
    false_side: Vec<ProtoStatement>,
) -> ProtoExpression {
    if true_side.is_empty() && false_side.is_empty() {
        return guard;
    }
    let guard = if matches!(guard, ProtoExpression::Value { .. }) {
        guard
    } else {
        snapshot_expression(context, guard)
    };
    let mut push = |cond, true_side, false_side| {
        context
            .pending_statements
            .push(ProtoStatement::If(super::statement::ProtoIfStatement {
                cond: Some(cond),
                true_side,
                false_side,
            }));
    };
    if context.config.use_4state && !true_side.is_empty() {
        // Skip the first arm only on a definite zero, the second only on
        // a known one. An ambiguous selector runs both in source order.
        let negated = ProtoExpression::Unary {
            op: Op::LogicNot,
            x: Box::new(guard.clone()),
            width: 1,
            expr_context: ExpressionContext {
                width: 1,
                signed: false,
            },
        };
        push(negated, vec![], true_side);
        if !false_side.is_empty() {
            push(guard.clone(), vec![], false_side);
        }
    } else {
        push(guard.clone(), true_side, false_side);
    }
    guard
}

/// Inlines a call into `context.pending_statements` and returns the offset of
/// every element of its return variable (one entry unless the return type is
/// an array).
pub(crate) fn inline_function_call(
    context: &mut Context,
    call: &air::FunctionCall,
) -> Result<Vec<VarOffset>, SimulatorError> {
    let mut stmts: Vec<ProtoStatement> = Conv::conv(context, call)?;

    // Locate the function body and its return variable.
    let func = context
        .scope()
        .analyzer_context
        .functions
        .get(&call.id)
        .unwrap()
        .clone();
    let body = if let Some(ref idx) = call.index {
        func.get_function(idx).unwrap()
    } else {
        func.get_function(&[]).unwrap()
    };
    let ret_id = body.ret.unwrap();

    let mut ret_offsets: Vec<VarOffset> = {
        let scope = context.scope();
        let meta = scope.variable_meta.get(&ret_id).unwrap();
        meta.elements.iter().map(|e| e.current).collect()
    };

    // Give this call site its own copy of the function body's comb scratch.
    // Without it, two inlines in independent comb blocks share the same
    // offsets and the compiled backends collapse them, returning one call's
    // result for both.
    //
    // Relocate only function-affiliated WRITTEN variables: a read-only var
    // keeps its value in its initial-value slot (e.g. an unrolled loop's
    // per-iteration index constants), which fresh zero-init storage would
    // drop. Whole variables move together so array stride survives dynamic
    // indexing.
    let mut written = Vec::new();
    for s in &stmts {
        s.collect_written_offsets(&mut written);
    }

    let mut relocate_vids: Vec<air::VarId> = Vec::new();
    {
        let mut seen = crate::HashSet::default();
        for off in &written {
            if off.is_ff() {
                continue;
            }
            if let Some(vid) = context.scope().func_offset_varid(off.raw())
                && seen.insert(vid)
            {
                relocate_vids.push(vid);
            }
        }
    }

    if !relocate_vids.is_empty() {
        let use_4state = context.config.use_4state;
        let mut map: HashMap<VarOffset, VarOffset> = HashMap::default();
        for vid in relocate_vids {
            let elems: Vec<(VarOffset, usize)> = {
                let scope = context.scope();
                let meta = scope.variable_meta.get(&vid).unwrap();
                meta.elements
                    .iter()
                    .map(|e| (e.current, value_size(e.native_bytes, use_4state)))
                    .collect()
            };
            for (old, vs) in elems {
                let new_off = context.comb_total_bytes as isize;
                context.comb_total_bytes += vs;
                // The copy has no `VariableMeta`; record it so the owner
                // table can inherit the original's owner (see
                // `Context::comb_reloc`).
                if let VarOffset::Comb(old_off) = old {
                    context.comb_reloc.push((old_off, new_off, vs));
                }
                map.insert(old, VarOffset::Comb(new_off));
            }
        }
        for s in &mut stmts {
            s.remap_offsets(&map);
        }
        for off in &mut ret_offsets {
            if let Some(&n) = map.get(off) {
                *off = n;
            }
        }
    }

    context.pending_statements.extend(stmts);
    Ok(ret_offsets)
}

/// Sample before any of an array assignment's destination elements change.
/// Function calls in selectors also pass through here, so each is evaluated once.
pub(crate) fn snapshot_expression(context: &mut Context, expr: ProtoExpression) -> ProtoExpression {
    let (read, assign) = snapshot_assignment(context, expr);
    context.pending_statements.push(assign);
    read
}

/// Return the assignment separately so it can also run inside a guarded arm.
fn snapshot_assignment(
    context: &mut Context,
    expr: ProtoExpression,
) -> (ProtoExpression, ProtoStatement) {
    let width = expr.width();
    let expr_context = *expr.expr_context();
    let bytes = value_size(calc_native_bytes(width), context.config.use_4state);
    let offset = super::variable::align_up_64(context.comb_total_bytes as isize);
    context.comb_total_bytes = offset as usize + bytes;
    let var_offset = VarOffset::Comb(offset);
    let assign = ProtoStatement::Assign(super::statement::ProtoAssignStatement {
        dst: var_offset,
        dst_width: width,
        select: None,
        dynamic_select: None,
        rhs_select: None,
        expr,
        dst_ff_current_offset: 0,
        comb_direct: false,
        token: TokenRange::default(),
    });
    let read = ProtoExpression::Variable {
        var_offset,
        select: None,
        dynamic_select: None,
        width,
        var_full_width: width,
        expr_context,
    };
    (read, assign)
}

/// Evaluate address expressions once before lowering an aggregate access.
pub(crate) fn snapshot_selectors(
    context: &mut Context,
    indices: &mut [air::Expression],
) -> Result<(), SimulatorError> {
    for index in indices {
        if index.comptime().is_const {
            continue;
        }
        let expr: ProtoExpression = Conv::conv(context, &*index)?;
        let captured = snapshot_expression(context, expr);
        let ProtoExpression::Variable {
            var_offset, width, ..
        } = captured
        else {
            unreachable!()
        };
        let mut comptime = index.comptime().clone();
        comptime.is_const = false;
        comptime.value = air::ValueVariant::Unknown;
        let scope = context.scope();
        while scope
            .variable_meta
            .contains_key(&scope.analyzer_context.var_id)
            || scope
                .analyzer_context
                .variables
                .contains_key(&scope.analyzer_context.var_id)
        {
            scope.analyzer_context.var_id.inc();
        }
        let id = scope.analyzer_context.var_id;
        scope.analyzer_context.var_id.inc();
        let native_bytes = calc_native_bytes(width);
        // Hierarchical references lower their AIR indices after elaboration,
        // so their sampled selector metadata must remain in this scope.
        scope.variable_meta.insert(
            id,
            super::variable::VariableMeta {
                shape: std::sync::Arc::new(super::variable::VariableShape {
                    path: air::VarPath::new(veryl_parser::resource_table::insert_str(&format!(
                        "slice.index.{id}"
                    ))),
                    r#type: comptime.r#type.clone(),
                    width,
                    native_bytes,
                    initial_values: vec![],
                    uniform_buffer: true,
                    string_width: None,
                    nodump: false,
                }),
                elements: vec![super::variable::VariableElement {
                    native_bytes,
                    current: var_offset,
                    next_offset: 0,
                }],
            },
        );
        *index = air::Expression::Term(Box::new(air::Factor::Variable(
            id,
            air::VarIndex::default(),
            air::VarSelect::default(),
            comptime,
        )));
    }
    Ok(())
}

pub(crate) fn packed_range_row_type(
    context: &mut Context,
    id: air::VarId,
    select: &air::VarSelect,
) -> Option<air::Type> {
    if select.dimension() < 2 || select.1.is_none() {
        return None;
    }
    let scope = context.scope();
    let meta = scope.variable_meta.get(&id)?;
    if meta.r#type.kind.width()? != 1
        || !meta.r#type.array.is_empty()
        || meta.r#type.is_struct_union()
        || select.dimension() > meta.r#type.width().dims()
    {
        return None;
    }
    // Static in-row ranges retain direct addressing instead of a row snapshot.
    if select.is_const_with_range()
        && select
            .0
            .iter()
            .zip(meta.r#type.width().iter())
            .all(|(coordinate, extent)| {
                coordinate
                    .comptime()
                    .get_value()
                    .ok()
                    .and_then(Value::to_usize_saturating)
                    .zip(*extent)
                    .is_some_and(|(index, extent)| index < extent)
            })
        && let Some(extent) = meta
            .r#type
            .width()
            .get(select.dimension() - 1)
            .copied()
            .flatten()
        && select
            .1
            .as_ref()
            .and_then(|(op, bound)| {
                let begin = select
                    .0
                    .last()?
                    .comptime()
                    .get_value()
                    .ok()?
                    .to_usize_saturating()?;
                let bound = bound.comptime().get_value().ok()?.to_usize_saturating()?;
                op.checked_eval_value(begin, bound, false)
            })
            .is_some_and(|(high, low)| high >= low && high < extent)
    {
        return None;
    }
    let dimensions = meta
        .r#type
        .width()
        .iter()
        .skip(select.dimension() - 1)
        .copied()
        .collect();
    let mut row_type = meta.r#type.clone();
    row_type.set_concrete_width(air::Shape::new(dimensions));
    row_type.signed = false;
    Some(row_type)
}

impl ProtoDynamicBitSelect {
    /// # Safety
    /// As [`ProtoExpression::apply_values_ptr`].
    pub(crate) unsafe fn apply_values_ptr(
        &self,
        ff_values_ptr: *mut u8,
        ff_len: usize,
        comb_values_ptr: *mut u8,
        comb_len: usize,
        use_4state: bool,
    ) -> DynamicBitSelect {
        DynamicBitSelect {
            low_adjust: self.low_adjust,
            row_elements: self.row_elements,
            index_expr: Box::new(unsafe {
                self.index_expr.apply_values_ptr(
                    ff_values_ptr,
                    ff_len,
                    comb_values_ptr,
                    comb_len,
                    use_4state,
                )
            }),
            elem_width: self.elem_width,
            window: self.window,
            num_elements: self.num_elements,
            limit: self.limit,
        }
    }

    fn same_structure(&self, other: &ProtoDynamicBitSelect) -> bool {
        let ProtoDynamicBitSelect {
            low_adjust,
            row_elements,
            index_expr,
            elem_width,
            window,
            num_elements,
            limit,
        } = self;
        *low_adjust == other.low_adjust
            && *row_elements == other.row_elements
            && *elem_width == other.elem_width
            && *window == other.window
            && *num_elements == other.num_elements
            && *limit == other.limit
            && index_expr.same_structure(&other.index_expr)
    }

    pub(crate) fn storage_width(&self) -> usize {
        let elements = self.row_elements.map_or(self.num_elements, |row| {
            self.num_elements / ((row + self.low_adjust).next_power_of_two()) * row
        });
        elements * self.elem_width
    }

    pub(crate) fn adjusted(&self) -> bool {
        self.low_adjust != 0 || self.row_elements.is_some() || self.limit.is_some()
    }
}

pub(crate) fn build_packed_range_select(
    context: &mut Context,
    select: &air::VarSelect,
    width_shape: &veryl_analyzer::ir::ShapeRef,
    row_type: &air::Type,
) -> Result<ProtoDynamicBitSelect, SimulatorError> {
    let mut select = select.clone();
    snapshot_selectors(context, &mut select.0)?;
    let last = select.0.pop().unwrap();
    let token = last.token_range();
    let invalid = || SimulatorError::unsupported_description(&token);
    let dimensions: Vec<_> = width_shape.iter().take(select.0.len()).copied().collect();
    let shape = veryl_analyzer::ir::ShapeRef::new(&dimensions);
    let rows = shape
        .total()
        .filter(|rows| *rows != 0)
        .ok_or_else(invalid)?;
    let row = build_linear_index_expr(context, shape, &air::VarIndex::new(select.0))?;
    let local = air::VarSelect(vec![last], select.1, None);
    let mut result = build_dynamic_read_select(context, row_type.width(), &local, 1, true)?;
    let elements = result.num_elements;
    let stride = elements
        .checked_add(result.low_adjust)
        .and_then(usize::checked_next_power_of_two)
        .ok_or_else(invalid)?;
    let total = rows.checked_mul(stride).ok_or_else(invalid)?;
    let ec = ExpressionContext {
        width: 64,
        signed: false,
    };
    let constant = |n: usize| ProtoExpression::Value {
        value: Value::new(n as u64, 64, false),
        width: 64,
        expr_context: ec,
    };
    let binary = |x: ProtoExpression, op, y: ProtoExpression, width| ProtoExpression::Binary {
        x: Box::new(x),
        op,
        y: Box::new(y),
        width,
        expr_context: ec,
    };
    let local = resize_to_width(*result.index_expr, 64, ec);
    let row = resize_to_width(row, 64, ec);
    let valid = binary(
        binary(row.clone(), Op::Less, constant(rows), 1),
        Op::LogicAnd,
        binary(local.clone(), Op::Less, constant(stride), 1),
        1,
    );
    let index = binary(
        binary(row, Op::Mul, constant(stride), 64),
        Op::Add,
        local,
        64,
    );
    result.index_expr = Box::new(ProtoExpression::Ternary {
        cond: Box::new(valid),
        true_expr: Box::new(index),
        false_expr: Box::new(constant(total)),
        width: 64,
        expr_context: ec,
    });
    result.num_elements = total;
    result.row_elements = Some(elements);
    Ok(result)
}

/// Lower a slice at the boundary where concrete destination elements are laid
/// out. Selectors are sampled once, before reading any of the elements.
pub(crate) fn array_slice_elements(
    context: &mut Context,
    expression: &air::Expression,
    target: Option<&air::Type>,
) -> Result<Option<Vec<ProtoExpression>>, SimulatorError> {
    let air::Expression::Term(factor) = expression else {
        return Ok(None);
    };
    if !factor.array_index().is_some_and(air::VarIndex::is_range) {
        return Ok(None);
    }
    let shape = match factor.as_ref() {
        air::Factor::Variable(id, _, _, _) => context
            .scope()
            .variable_meta
            .get(id)
            .unwrap()
            .r#type
            .array
            .clone(),
        air::Factor::HierVariable(reference) => reference.array.clone(),
        _ => unreachable!("only variable references have array indices"),
    };
    let mut reference = factor.as_ref().clone();
    let count = reference
        .comptime()
        .r#type
        .total_array()
        .ok_or_else(|| SimulatorError::unsupported_description(&reference.token_range()))?;
    snapshot_selectors(context, &mut reference.array_index_mut().unwrap().indices)?;
    let mut elements = Vec::with_capacity(count);
    for i in 0..count {
        let element = reference
            .array_element(&mut context.scope().analyzer_context, &shape, i)
            .ok_or_else(|| SimulatorError::unsupported_description(&reference.token_range()))?;
        let element = match target {
            Some(target) => ProtoExpression::conv_for(context, &element, target)?,
            None => Conv::conv(context, &element)?,
        };
        elements.push(element);
    }
    Ok(Some(elements))
}

/// `$clog2(x)` and `$onehot(x)` of an argument known only at run time, as a
/// balanced sum of per-bit terms over a single read of the argument, so a wide
/// argument neither repeats its side effects nor builds a deep expression.
/// `$clog2` counts the powers of two below `x`, so an x/z bit makes the sum
/// all x; `$onehot` counts only the bits that are 1 (IEEE 1800-2023 20.9).
fn lower_runtime_system_function(
    context: &mut Context,
    call: &air::SystemFunctionCall,
    input: &air::Expression,
) -> Result<ProtoExpression, SimulatorError> {
    let unsupported = || SimulatorError::unsupported_description(&call.comptime.token);
    let arg_width = input
        .comptime()
        .r#type
        .total_width()
        .filter(|&w| w > 0)
        .ok_or_else(unsupported)?;
    let unsigned = |width| ExpressionContext {
        width,
        signed: false,
    };
    let arg: ProtoExpression = Conv::conv(context, input)?;
    let (var_offset, var_full_width) = match arg {
        ProtoExpression::Variable {
            var_offset,
            select: None,
            dynamic_select: None,
            width,
            var_full_width,
            ..
        } if width == arg_width => (var_offset, var_full_width),
        arg => {
            let arg = resize_to_width(arg, arg_width, unsigned(arg_width));
            match snapshot_expression(context, arg) {
                ProtoExpression::Variable { var_offset, .. } => (var_offset, arg_width),
                _ => unreachable!(),
            }
        }
    };
    let bit = |i: usize| ProtoExpression::Variable {
        var_offset,
        select: Some((i, i)),
        dynamic_select: None,
        width: 1,
        var_full_width,
        expr_context: unsigned(1),
    };
    let whole = || ProtoExpression::Variable {
        var_offset,
        select: None,
        dynamic_select: None,
        width: arg_width,
        var_full_width,
        expr_context: unsigned(arg_width),
    };
    let value = |payload: BigUint, width: usize| ProtoExpression::Value {
        value: Value::new_biguint(payload, width, false),
        width,
        expr_context: unsigned(width),
    };
    let binary = |x, op, y, expr_context: ExpressionContext| ProtoExpression::Binary {
        x: Box::new(x),
        op,
        y: Box::new(y),
        width: expr_context.width,
        expr_context,
    };
    let count = ExpressionContext {
        width: 32,
        signed: true,
    };
    let terms: Vec<ProtoExpression> = match &call.kind {
        air::SystemFunctionKind::Clog2(_) => (0..arg_width)
            .map(|k| {
                let above = value(BigUint::one() << k, arg_width);
                binary(whole(), Op::Greater, above, unsigned(1))
            })
            .collect(),
        air::SystemFunctionKind::Onehot(_) if context.config.use_4state => (0..arg_width)
            .map(|i| binary(value(BigUint::ZERO, 1), Op::NeWildcard, bit(i), unsigned(1)))
            .collect(),
        air::SystemFunctionKind::Onehot(_) => (0..arg_width).map(bit).collect(),
        _ => return Err(unsupported()),
    };
    let mut sums: Vec<ProtoExpression> = terms
        .into_iter()
        .map(|term| resize_to_width(term, 32, count))
        .collect();
    while sums.len() > 1 {
        let mut next = Vec::with_capacity(sums.len().div_ceil(2));
        let mut it = sums.into_iter();
        while let Some(x) = it.next() {
            next.push(match it.next() {
                Some(y) => binary(x, Op::Add, y, count),
                None => x,
            });
        }
        sums = next;
    }
    let sum = sums.pop().unwrap();
    let expr_context: ExpressionContext = (&call.comptime.expr_context).into();
    Ok(match call.kind {
        air::SystemFunctionKind::Clog2(_) => ProtoExpression::Resize {
            x: Box::new(sum),
            width: 32,
            sign_extend: true,
            expr_context,
        },
        _ => {
            let one = ProtoExpression::Value {
                value: Value::new(1, 32, true),
                width: 32,
                expr_context: count,
            };
            let onehot = binary(sum, Op::Eq, one, unsigned(1));
            ProtoExpression::Resize {
                x: Box::new(onehot),
                width: 1,
                sign_extend: false,
                expr_context,
            }
        }
    })
}

/// `$isunknown(x)` of an argument known only at run time. A 2-state
/// simulation has no x/z bits. In 4-state, the reduction XOR of the argument
/// is x exactly when some bit is x/z, and an x bit is the only value that
/// wildcard-matches both 0 and 1.
fn lower_runtime_isunknown(
    context: &mut Context,
    call: &air::SystemFunctionCall,
    input: &air::Expression,
) -> Result<ProtoExpression, SimulatorError> {
    let expr_context: ExpressionContext = (&call.comptime.expr_context).into();
    if !context.config.use_4state {
        return Ok(ProtoExpression::Value {
            value: Value::new(0, 1, false),
            width: 1,
            expr_context,
        });
    }
    let bit = ExpressionContext {
        width: 1,
        signed: false,
    };
    let arg: ProtoExpression = Conv::conv(context, input)?;
    let parity = ProtoExpression::Unary {
        op: Op::BitXor,
        x: Box::new(arg),
        width: 1,
        expr_context: bit,
    };
    let parity = snapshot_expression(context, parity);
    let matches = |value: u64| ProtoExpression::Binary {
        x: Box::new(ProtoExpression::Value {
            value: Value::new(value, 1, false),
            width: 1,
            expr_context: bit,
        }),
        op: Op::EqWildcard,
        y: Box::new(parity.clone()),
        width: 1,
        expr_context: bit,
    };
    let unknown = ProtoExpression::Binary {
        x: Box::new(matches(0)),
        op: Op::BitAnd,
        y: Box::new(matches(1)),
        width: 1,
        expr_context: bit,
    };
    Ok(ProtoExpression::Resize {
        x: Box::new(unknown),
        width: 1,
        sign_extend: false,
        expr_context,
    })
}

impl ProtoExpression {
    /// `expr` converted for a destination or an operand peer of type
    /// `target`: a string going into a string is its handle; anything else
    /// (a string going into bits included) converts as usual, which reads a
    /// runtime `string` as the bytes of its text.
    pub(crate) fn conv_for(
        context: &mut Context,
        expr: &air::Expression,
        target: &air::Type,
    ) -> Result<ProtoExpression, SimulatorError> {
        // A float conditional may have an integral type in the analyzer IR.
        // Use the destination when choosing how to handle an unknown selector.
        if let air::Expression::Ternary(cond, x, y, comptime) = expr
            && (target.is_string() || target.kind.is_float())
        {
            let cond = ternary_selector(context, cond, true)?;
            let (x, true_stmts) = conv_deferred(context, x, Some(target), true)?;
            let (y, false_stmts) = conv_deferred(context, y, Some(target), true)?;
            let cond = guard_deferred(context, cond, true_stmts, false_stmts);
            let expr_context = if target.is_string() && string_type_utils::is_expr(expr) {
                ExpressionContext {
                    width: crate::string_pool::HANDLE_WIDTH,
                    signed: false,
                }
            } else {
                (&comptime.expr_context).into()
            };
            return Ok(ProtoExpression::Ternary {
                cond: Box::new(cond),
                true_expr: Box::new(x),
                false_expr: Box::new(y),
                width: expr_context.width,
                expr_context,
            });
        }
        if !(target.is_string() && string_type_utils::is_expr(expr)) {
            return Conv::conv(context, expr);
        }
        match expr {
            air::Expression::Concatenation(items, _) => {
                string_type_utils::conv_concat(context, items)
            }
            _ => {
                let expr = string_type_utils::to_handle_expr(context, expr)?;
                Conv::conv(context, &expr)
            }
        }
    }
}

impl Conv<&air::Expression> for ProtoExpression {
    fn conv(context: &mut Context, src: &air::Expression) -> Result<Self, SimulatorError> {
        match src {
            air::Expression::Term(x) => match x.as_ref() {
                air::Factor::HierVariable(x) => {
                    // Read as a string, the reference reads the handle
                    // (`ProtoExpression::conv_for`). Read as bits it would
                    // need the length of a text the child sets, which is not
                    // known here.
                    if x.comptime.r#type.is_string() {
                        return Err(SimulatorError::unsupported_string_operation(
                            "a hierarchical reference",
                            &x.comptime.token,
                        ));
                    }
                    let width = x.comptime.r#type.total_width().ok_or_else(|| {
                        SimulatorError::unsupported_description(&x.comptime.token)
                    })?;
                    Ok(ProtoExpression::HierVariable(Box::new(ProtoHierVariable {
                        inst_path: x.inst_path.clone(),
                        var_path: x.var_path.clone(),
                        index: x.index.clone(),
                        select: x.select.clone(),
                        width,
                        expr_context: (&x.comptime.expr_context).into(),
                        token: x.comptime.token,
                    })))
                }
                air::Factor::Variable(id, index, select, comptime) => {
                    // A runtime `string` read as bits (`ProtoExpression::conv_for`
                    // reads its handle where it goes into a string).
                    if comptime.r#type.is_string() && string_type_utils::is_var(context, id) {
                        return string_type_utils::conv_bits(context, id, index, select, comptime);
                    }
                    if let Some(row_type) = packed_range_row_type(context, *id, select) {
                        let meta = context.scope().variable_meta.get(id).unwrap().clone();
                        let dynamic_select = build_packed_range_select(
                            context,
                            select,
                            meta.r#type.width(),
                            &row_type,
                        )?;
                        return Ok(ProtoExpression::Variable {
                            var_offset: meta.elements[0].current,
                            select: None,
                            width: dynamic_select.window,
                            dynamic_select: Some(Box::new(dynamic_select)),
                            var_full_width: meta.width,
                            expr_context: (&comptime.expr_context).into(),
                        });
                    }
                    if index.is_range() {
                        return Err(SimulatorError::unsupported_description(&comptime.token));
                    }
                    // A constant the analyzer could not fold has no value to
                    // start from: its value lives in SystemVerilog (`$sv::`,
                    // or a `$define::` not given a numeric value).
                    if let Some(var) = context.scope().analyzer_context.variables.get(id)
                        && matches!(var.kind, air::VarKind::Param | air::VarKind::Const)
                        && var.value.is_empty()
                        && !comptime.r#type.is_string()
                    {
                        return Err(SimulatorError::unsupported_description(&var.token));
                    }
                    let mut width = comptime.r#type.total_width().unwrap();
                    let mut expr_context: ExpressionContext = (&comptime.expr_context).into();

                    // A `string` type answers a nominal 1 bit; the text is as
                    // wide as the storage `collect_string_widths` sized.
                    if comptime.r#type.is_string()
                        && let Some(meta) = context.scope().variable_meta.get(id)
                    {
                        width = meta.width;
                        expr_context.width = expr_context.width.max(width);
                    }

                    // A `param` is never written, so reading one whole is
                    // reading its value.  Lowering it to storage instead hides
                    // that from the identity folding in the `Binary` and
                    // `Ternary` arms below: a parameter-gated expression of
                    // the shape `full_q || (Pass && wvalid_i)`
                    // then keeps a read of the gated-off operand, and a
                    // consumer that rings the cell reports a combinational
                    // loop the design does not have.
                    //
                    // `VarKind::Const` does NOT belong here even though it
                    // reads as the stronger word: `build_for_statement` gives
                    // it to the iterator of a RUNTIME for-loop, whose value
                    // changes every iteration.
                    //
                    // Scalar `U64` values only: that is what those foldings
                    // match, and inlining a wide constant at every read site
                    // would grow the code for nothing.  The storage stays
                    // allocated -- hierarchical references and waveform dumps
                    // still resolve the parameter by name.
                    // A parameter whose value differs between the
                    // specializations a template runs for stays a read, the
                    // one place the instances differ.
                    if select.is_empty() && index.dimension() == 0 {
                        let lifted = context.hier_lifted.clone();
                        let scope = context.scope();
                        if let Some(var) = scope.analyzer_context.variables.get(id)
                            && var.kind == air::VarKind::Param
                            && !lifted
                                .as_ref()
                                .is_some_and(|l| var.path.0.last().is_some_and(|p| l.contains(p)))
                            && let [value @ Value::U64(v)] = var.value.as_slice()
                            && v.width as usize == width
                        {
                            return Ok(ProtoExpression::Value {
                                value: value.clone(),
                                width,
                                expr_context,
                            });
                        }
                    }

                    let const_index = if index.is_const() {
                        index.eval_value(&mut context.scope().analyzer_context)
                    } else {
                        None
                    };
                    // Use the variable's original type (from meta) rather
                    // than comptime.r#type, which may have had its width
                    // dimensions drained by gather_context/eval_comptime.
                    let var_type = context
                        .scope()
                        .variable_meta
                        .get(id)
                        .ok_or_else(|| SimulatorError::unsupported_description(&comptime.token))?
                        .r#type
                        .clone();
                    let limit = select.2;
                    let (select_val, dynamic_select) =
                        conv_packed_select(context, select, &var_type)?;
                    let use_4state = context.config.use_4state;

                    if let Some(idx_vals) = const_index {
                        let scope = context.scope();
                        let meta = scope.variable_meta.get(id).unwrap();
                        // A constant index past the end can sit in an arm that
                        // is never taken, e.g. `if i + 1 <: N ? a[i + 1] : 0`
                        // in an unrolled loop; it reads like a dynamic one.
                        let out_of_range = meta
                            .r#type
                            .array
                            .iter()
                            .zip(&idx_vals)
                            .any(|(dim, i)| dim.is_some_and(|dim| *i >= dim));
                        if out_of_range {
                            return Ok(ProtoExpression::Value {
                                value: out_of_range_read(width, expr_context.signed, use_4state),
                                width,
                                expr_context,
                            });
                        }
                        let index = meta.r#type.array.calc_index(&idx_vals).ok_or_else(|| {
                            SimulatorError::unsupported_description(&comptime.token)
                        })?;
                        let element = &meta.elements[index];
                        let var_full_width = meta.width;

                        Ok(storage_bounded_read(
                            select_val,
                            limit.map_or(var_full_width, |limit| limit.min(var_full_width)),
                            width,
                            expr_context,
                            use_4state,
                            |select, width, expr_context| ProtoExpression::Variable {
                                var_offset: element.current,
                                select,
                                dynamic_select: dynamic_select.map(Box::new),
                                width,
                                var_full_width,
                                expr_context,
                            },
                        ))
                    } else {
                        // Dynamic index: build linear index ProtoExpression directly
                        let (
                            array_shape,
                            num_elements,
                            base_offset,
                            stride,
                            is_ff,
                            element_nb,
                            element_width,
                        ) = {
                            let scope = context.scope();
                            let meta = scope.variable_meta.get(id).unwrap();
                            let dyn_info = meta.dynamic_index_info().ok_or_else(|| {
                                SimulatorError::unsupported_description(&comptime.token)
                            })?;
                            (
                                meta.r#type.array.clone(),
                                meta.elements.len(),
                                dyn_info.0,
                                dyn_info.2,
                                dyn_info.3,
                                meta.native_bytes,
                                meta.width,
                            )
                        };

                        let index_proto = build_linear_index_expr(context, &array_shape, index)?;

                        Ok(storage_bounded_read(
                            select_val,
                            limit.map_or(element_width, |limit| limit.min(element_width)),
                            width,
                            expr_context,
                            use_4state,
                            |select, width, expr_context| ProtoExpression::DynamicVariable {
                                base_offset: VarOffset::new(is_ff, base_offset),
                                stride,
                                element_native_bytes: element_nb,
                                index_expr: Box::new(index_proto),
                                num_elements,
                                select,
                                dynamic_select: dynamic_select.map(Box::new),
                                width,
                                expr_context,
                            },
                        ))
                    }
                }
                air::Factor::Value(comptime) => {
                    let value = comptime
                        .get_value()
                        .map_err(|_| {
                            if comptime.r#type.kind == air::TypeKind::SystemVerilog {
                                SimulatorError::unsupported_description(&comptime.token)
                            } else {
                                SimulatorError::unresolved_expression(&comptime.token)
                            }
                        })?
                        .clone();
                    let width = comptime
                        .r#type
                        .total_width()
                        .ok_or_else(|| SimulatorError::unresolved_expression(&comptime.token))?;
                    // A folded operator keeps its operand's type, but its value
                    // has the context width (`1 << 70` stored to 128 bits).
                    let width = width.max(value.width());
                    let expr_context: ExpressionContext = (&comptime.expr_context).into();

                    Ok(ProtoExpression::Value {
                        value,
                        width,
                        expr_context,
                    })
                }
                air::Factor::FunctionCall(call) => {
                    let ret_offsets = inline_function_call(context, call)?;
                    let expr_context: ExpressionContext = (&call.comptime.expr_context).into();
                    // A `string` return value is a handle: read as a string
                    // (`ProtoExpression::conv_for`) it is the handle itself,
                    // read as bits the bytes of its text.
                    if call.comptime.r#type.is_string() {
                        let func = context
                            .scope()
                            .analyzer_context
                            .functions
                            .get(&call.id)
                            .unwrap();
                        let body = if let Some(ref idx) = call.index {
                            func.get_function(idx).unwrap()
                        } else {
                            func.get_function(&[]).unwrap()
                        };
                        let ret = body.ret.unwrap();
                        let string_width = context
                            .scope()
                            .variable_meta
                            .get(&ret)
                            .and_then(|x| x.string_width);
                        let width = crate::string_pool::HANDLE_WIDTH;
                        let read = ProtoExpression::Variable {
                            var_offset: ret_offsets[0],
                            select: None,
                            dynamic_select: None,
                            width,
                            var_full_width: width,
                            expr_context: ExpressionContext {
                                width,
                                signed: false,
                            },
                        };
                        return string_type_utils::cast(
                            read,
                            string_width,
                            false,
                            "a bit operation",
                            &call.comptime.token,
                            expr_context,
                        );
                    }
                    let width = call.comptime.r#type.total_width().unwrap();
                    Ok(ProtoExpression::Variable {
                        var_offset: ret_offsets[0],
                        select: None,
                        dynamic_select: None,
                        width,
                        var_full_width: width,
                        expr_context,
                    })
                }
                air::Factor::SystemFunctionCall(call) => match &call.kind {
                    air::SystemFunctionKind::Signed(input)
                    | air::SystemFunctionKind::Unsigned(input) => {
                        let mut inner: ProtoExpression = Conv::conv(context, &input.0)?;
                        // Stamp the cast's signedness onto the inner
                        // expression's expr_context so downstream
                        // consumers see the post-cast flag.
                        let signed = matches!(call.kind, air::SystemFunctionKind::Signed(_));
                        let ctx = match &mut inner {
                            ProtoExpression::HierVariable(x) => &mut x.expr_context,
                            ProtoExpression::Variable { expr_context, .. }
                            | ProtoExpression::Value { expr_context, .. }
                            | ProtoExpression::Unary { expr_context, .. }
                            | ProtoExpression::StringBytes { expr_context, .. }
                            | ProtoExpression::String { expr_context, .. }
                            | ProtoExpression::Resize { expr_context, .. }
                            | ProtoExpression::Binary { expr_context, .. }
                            | ProtoExpression::Concatenation { expr_context, .. }
                            | ProtoExpression::Ternary { expr_context, .. }
                            | ProtoExpression::DynamicVariable { expr_context, .. } => expr_context,
                        };
                        ctx.signed = signed;
                        // Constant folding extends by the value's own flag.
                        if let ProtoExpression::Value { value, .. } = &mut inner {
                            value.set_signed(signed);
                        }
                        Ok(inner)
                    }
                    // `$bits`/`$size`/`$clog2`/`$onehot` are elaboration-time
                    // values. The analyzer folds one that sits in a `const`
                    // initialiser, because it evaluates the whole RHS -- but
                    // one in an ordinary expression, or in a function body
                    // where the argument only becomes constant at the call
                    // site, arrives here as a call, on a line `veryl check`,
                    // `veryl build` and Verilator all accept. Evaluate it,
                    // and report an unsupported description rather than
                    // panicking when it will not evaluate.
                    //
                    // A function body is shared by every caller, so an
                    // argument constant at only some call sites is a runtime
                    // value here; evaluating it would read a stale binding.
                    air::SystemFunctionKind::Sformatf(inputs) => {
                        let (format_str, args) = crate::ir::statement::extract_format_args(
                            context,
                            inputs,
                            &call.comptime.token,
                        )?;
                        let width = crate::string_pool::HANDLE_WIDTH;
                        let handle = ProtoExpression::String {
                            op: StringOp::FunctionCall {
                                func: StringFunc::Sformatf { format_str },
                                args,
                            },
                            expr_context: ExpressionContext {
                                width,
                                signed: false,
                            },
                        };
                        // Read as a string (`ProtoExpression::conv_for`) the
                        // call is its handle; read as bits it is the bytes of
                        // a text whose length is known only at run time.
                        if call.comptime.r#type.is_string() {
                            string_type_utils::cast(
                                handle,
                                None,
                                false,
                                "a bit operation",
                                &call.comptime.token,
                                (&call.comptime.expr_context).into(),
                            )
                        } else {
                            Ok(handle)
                        }
                    }
                    air::SystemFunctionKind::IsUnknown(input)
                        if !context.config.use_4state || !input.0.comptime().is_const =>
                    {
                        lower_runtime_isunknown(context, call, &input.0)
                    }
                    air::SystemFunctionKind::Clog2(input)
                    | air::SystemFunctionKind::Onehot(input)
                        if !input.0.comptime().is_const =>
                    {
                        lower_runtime_system_function(context, call, &input.0)
                    }
                    _ => {
                        let scope = context.scope();
                        let value = call.eval_value(&mut scope.analyzer_context);
                        let Some(value) = value else {
                            return Err(SimulatorError::unsupported_description(
                                &call.comptime.token,
                            ));
                        };
                        // Keep the value's own width and the analyzer's
                        // propagated context, just as for a numeric literal.
                        // Parent comparisons and conditionals use this
                        // signedness when extending their operands.
                        let width = value.width();
                        let expr_context: ExpressionContext = (&call.comptime.expr_context).into();
                        Ok(ProtoExpression::Value {
                            value,
                            width,
                            expr_context,
                        })
                    }
                },
                air::Factor::ResetValue(kind, polarity, comptime) => {
                    let active_high = match polarity {
                        air::ResetPolarity::High => true,
                        air::ResetPolarity::Low => false,
                        air::ResetPolarity::Default => context.config.abstract_reset_active_high,
                    };
                    let is_active = matches!(kind, air::ResetValueKind::Active);
                    let value = Value::new((active_high == is_active) as u64, 1, false);
                    let expr_context: ExpressionContext = (&comptime.expr_context).into();

                    Ok(ProtoExpression::Value {
                        value,
                        width: 1,
                        expr_context,
                    })
                }
                air::Factor::Anonymous(comptime) | air::Factor::Unknown(comptime) => {
                    Err(SimulatorError::unsupported_description(&comptime.token))
                }
            },
            air::Expression::Unary(op, x, comptime) => {
                let x_kind = x.comptime().r#type.kind.clone();
                let x: ProtoExpression = Conv::conv(context, x.as_ref())?;
                let width = comptime.expr_context.width;
                let expr_context: ExpressionContext = (&comptime.expr_context).into();

                // Float constant folding
                if x_kind.is_float()
                    && let ProtoExpression::Value { value: xv, .. } = &x
                    && let Some(result) = op.eval_float_unary(xv, &x_kind)
                {
                    return Ok(ProtoExpression::Value {
                        value: result,
                        width,
                        expr_context,
                    });
                }

                // Integer constant folding
                if let ProtoExpression::Value {
                    value: xv @ Value::U64(_),
                    ..
                } = &x
                {
                    let mut mc = MaskCache::default();
                    let result = op.eval_value_unary(xv, width, expr_context.signed, &mut mc);
                    if matches!(&result, Value::U64(_)) {
                        return Ok(ProtoExpression::Value {
                            value: result,
                            width,
                            expr_context,
                        });
                    }
                }

                Ok(ProtoExpression::Unary {
                    op: *op,
                    x: Box::new(x),
                    width,
                    expr_context,
                })
            }
            air::Expression::Binary(x, op, y, comptime) => {
                if matches!(op, Op::As) {
                    let src_kind = &x.comptime().r#type.kind;
                    let dst_kind = &comptime.r#type.kind;
                    let src_float = src_kind.is_float();
                    let dst_float = dst_kind.is_float();

                    if src_float != dst_float {
                        let proto = Conv::conv(context, x.as_ref())?;
                        let dst_width = comptime.expr_context.width;
                        if let ProtoExpression::Value { value: val, .. } = &proto {
                            let converted =
                                air::convert_cast(val.clone(), src_kind, dst_kind, dst_width);
                            let expr_context: ExpressionContext = (&comptime.expr_context).into();
                            return Ok(ProtoExpression::Value {
                                value: converted,
                                width: dst_width,
                                expr_context,
                            });
                        }
                        // Non-constant float<->int: fall through (pass unchanged for now)
                        return Ok(proto);
                    }

                    let cast_width = comptime
                        .r#type
                        .total_width()
                        .ok_or_else(|| SimulatorError::unresolved_expression(&comptime.token))?;
                    let proto: ProtoExpression = Conv::conv(context, x.as_ref())?;
                    let outer: ExpressionContext = (&comptime.expr_context).into();
                    return Ok(resize_to_width(proto, cast_width, outer));
                }

                let x_kind = x.comptime().r#type.kind.clone();
                let y_kind = y.comptime().r#type.kind.clone();
                // What a wildcard match compares with, if it is a constant with
                // x or z bits.
                let pattern = (matches!(op, Op::EqWildcard | Op::NeWildcard)
                    && y.comptime().is_const)
                    .then(|| y.eval_value(&mut context.scope().analyzer_context))
                    .flatten()
                    .filter(Value::is_xz);
                // Strings compared for equality compare their handles, each
                // operand converted for its peer; any other operation reads a
                // runtime `string` as bits.
                let (x, y) = if matches!(op, Op::Eq | Op::Ne | Op::EqWildcard | Op::NeWildcard) {
                    let x_type = x.comptime().r#type.clone();
                    let y_type = y.comptime().r#type.clone();
                    (
                        ProtoExpression::conv_for(context, x, &y_type)?,
                        ProtoExpression::conv_for(context, y, &x_type)?,
                    )
                } else {
                    let x: ProtoExpression = Conv::conv(context, x.as_ref())?;
                    match op {
                        // `&&` skips its right operand only when the left one
                        // is definitely zero: an X/Z left operand still
                        // evaluates it (IEEE 1800-2023 11.4.7).
                        Op::LogicAnd => {
                            let (y, y_stmts) = conv_deferred(context, y.as_ref(), None, true)?;
                            (guard_deferred(context, x, y_stmts, vec![]), y)
                        }
                        // `||` skips it only when the left one is definitely
                        // nonzero, which is what `if` tests.
                        Op::LogicOr => {
                            let (y, y_stmts) = conv_deferred(context, y.as_ref(), None, true)?;
                            (guard_deferred(context, x, vec![], y_stmts), y)
                        }
                        _ => (x, Conv::conv(context, y.as_ref())?),
                    }
                };
                let width = comptime.expr_context.width;
                let expr_context: ExpressionContext = (&comptime.expr_context).into();
                let operand_signed =
                    expr_context.binary_operand_signed(*op, x.expr_context(), y.expr_context());

                // Float constant folding
                if (x_kind.is_float() || y_kind.is_float())
                    && let (
                        ProtoExpression::Value { value: xv, .. },
                        ProtoExpression::Value { value: yv, .. },
                    ) = (&x, &y)
                {
                    let float_kind = if x_kind.is_float() { &x_kind } else { &y_kind };
                    let float_width = if matches!(float_kind, air::TypeKind::F32) {
                        32
                    } else {
                        64
                    };
                    let xv = if !x_kind.is_float() {
                        air::convert_cast(xv.clone(), &x_kind, float_kind, float_width)
                    } else {
                        xv.clone()
                    };
                    let yv = if !y_kind.is_float() {
                        air::convert_cast(yv.clone(), &y_kind, float_kind, float_width)
                    } else {
                        yv.clone()
                    };
                    if let Some(result) = op.eval_float_binary(&xv, &yv, float_kind) {
                        return Ok(ProtoExpression::Value {
                            value: result,
                            width,
                            expr_context,
                        });
                    }
                }

                // Integer constant folding
                if let (
                    ProtoExpression::Value {
                        value: xv @ Value::U64(_),
                        ..
                    },
                    ProtoExpression::Value {
                        value: yv @ Value::U64(_),
                        ..
                    },
                ) = (&x, &y)
                {
                    let mut mc = MaskCache::default();
                    let result = op.eval_value_binary(xv, yv, width, operand_signed, &mut mc);
                    if matches!(&result, Value::U64(_)) {
                        return Ok(ProtoExpression::Value {
                            value: result,
                            width,
                            expr_context,
                        });
                    }
                }

                if matches!(op, Op::EqWildcard | Op::NeWildcard)
                    && !context.config.use_4state
                    && let Some(pattern) = &pattern
                {
                    return Ok(lower_wildcard_const_compare(
                        x,
                        *op,
                        pattern,
                        y.width(),
                        width,
                        expr_context,
                    ));
                }

                // Algebraic identity folding: 0 && X = 0, 1 || X = 1, etc.
                // This eliminates dependency edges on X that would
                // otherwise feed into comb-loop analysis, e.g. a gated-off
                // expression `1'b0 && live_signal && ...` still carries a
                // dep on `live_signal` without this simplification.
                // Applies only to pure-logic ops over U64 values; preserves
                // widths and signedness.
                fn is_zero_u64(e: &ProtoExpression) -> bool {
                    matches!(
                        e,
                        ProtoExpression::Value { value: Value::U64(v), .. }
                            if v.payload == 0 && v.mask_xz == 0
                    )
                }
                fn is_nonzero_u64(e: &ProtoExpression) -> bool {
                    if let ProtoExpression::Value {
                        value: Value::U64(v),
                        ..
                    } = e
                    {
                        v.mask_xz == 0 && v.payload != 0
                    } else {
                        false
                    }
                }
                // Value::new keeps the representation canonical (BigUint
                // for w > 64) — a wide ValueU64 breaks the same-repr
                // matches in the interpreter's op arms (unreachable!()).
                let zero_result = |w: usize, ec: ExpressionContext| -> ProtoExpression {
                    ProtoExpression::Value {
                        value: Value::new(0, w, ec.signed),
                        width: w,
                        expr_context: ec,
                    }
                };
                let one_result = |w: usize, ec: ExpressionContext| -> ProtoExpression {
                    ProtoExpression::Value {
                        value: Value::new(1, w, ec.signed),
                        width: w,
                        expr_context: ec,
                    }
                };
                match op {
                    Op::LogicAnd if is_zero_u64(&x) || is_zero_u64(&y) => {
                        return Ok(zero_result(width, expr_context));
                    }
                    Op::LogicOr if is_nonzero_u64(&x) || is_nonzero_u64(&y) => {
                        return Ok(one_result(width, expr_context));
                    }
                    Op::BitAnd if is_zero_u64(&x) || is_zero_u64(&y) => {
                        return Ok(zero_result(width, expr_context));
                    }
                    _ => {}
                }

                Ok(ProtoExpression::Binary {
                    x: Box::new(x),
                    op: *op,
                    y: Box::new(y),
                    width,
                    expr_context,
                })
            }
            air::Expression::Concatenation(items, comptime) => {
                let mut elements = Vec::new();
                for (expr, rep) in items {
                    let mut converted: ProtoExpression = Conv::conv(context, expr)?;
                    // A concatenation element is self-determined: it
                    // contributes its own width, so a widening cast must be
                    // materialised rather than lowered to its operand.
                    if let Some(elem_width) = expr.comptime().r#type.total_width() {
                        converted = extend_to_width(converted, elem_width);
                    }
                    let elem_width = converted.width();

                    let repeat = if let Some(rep) = rep {
                        let val = rep
                            .eval_value(&mut context.scope().analyzer_context)
                            .unwrap();
                        val.to_usize().unwrap()
                    } else {
                        1
                    };

                    elements.push((Box::new(converted), repeat, elem_width));
                }
                // Concatenation's comptime.expr_context.width is not set by apply_context,
                // so we must use comptime.r#type.total_width() instead.
                let width = comptime.r#type.total_width().unwrap();
                let expr_context = ExpressionContext {
                    width,
                    signed: comptime.r#type.signed,
                };

                Ok(ProtoExpression::Concatenation {
                    elements,
                    width,
                    expr_context,
                })
            }
            air::Expression::Ternary(cond, true_expr, false_expr, comptime) => {
                let non_integral = context.config.use_4state
                    && (is_non_integral(true_expr) || is_non_integral(false_expr));
                let may_merge = context.config.use_4state && !non_integral;
                let cond = ternary_selector(context, cond, non_integral)?;
                let (mut true_expr, mut true_stmts) =
                    conv_deferred(context, true_expr, None, true)?;
                // On X/Z even a pure call can read a value the first arm just wrote.
                let can_hoist = !may_merge || true_stmts.is_empty();
                let (false_expr, false_stmts) =
                    conv_deferred(context, false_expr, None, can_hoist)?;
                if may_merge
                    && !false_stmts.is_empty()
                    && !matches!(true_expr, ProtoExpression::Value { .. })
                {
                    // With an ambiguous selector both arms run. Capture any
                    // live reads after the true arm's calls, before the false
                    // arm can change what they read.
                    let (read, assign) = snapshot_assignment(context, true_expr);
                    true_stmts.push(assign);
                    true_expr = read;
                }
                let cond = guard_deferred(context, cond, true_stmts, false_stmts);
                let width = comptime.expr_context.width;
                let expr_context: ExpressionContext = (&comptime.expr_context).into();

                // A constant condition picks one arm at elaboration, and the
                // arm it cannot pick must not be left in the tree:
                // `gather_variable` walks both arms of a `Ternary`, so the
                // dead arm still contributes a read, and where a consumer
                // rings the cell that phantom read closes a combinational
                // loop the design does not have. A synchronous FIFO whose
                // pass-through arm is gated by a parameter is written exactly
                // this way, and such cells ring each other.  This is the
                // Ternary counterpart of the
                // `0 && X` identity folding in the Binary arm above.
                //
                // An arm that already carries the ternary's width and context
                // replaces the node outright; `apply_context` pushes both onto
                // each arm, so that is the normal case. Otherwise the node
                // stays and only the dead arm is swapped for a zero of its own
                // width and signedness -- the live arm, the width and the
                // node's extension (by BOTH arms' signedness, LRM 11.4.11)
                // are then all unchanged, so either form is bit-exact.
                if let ProtoExpression::Value {
                    value: Value::U64(v),
                    ..
                } = &cond
                    && v.mask_xz == 0
                {
                    let took_true = v.payload != 0;
                    let (taken, dead) = if took_true {
                        (true_expr, false_expr)
                    } else {
                        (false_expr, true_expr)
                    };
                    if taken.width() == width && *taken.expr_context() == expr_context {
                        return Ok(taken);
                    }
                    let dead = if dead.width() > 0 {
                        ProtoExpression::Value {
                            value: Value::new(0, dead.width(), dead.expr_context().signed),
                            width: dead.width(),
                            expr_context: *dead.expr_context(),
                        }
                    } else {
                        dead
                    };
                    let (true_expr, false_expr) = if took_true {
                        (taken, dead)
                    } else {
                        (dead, taken)
                    };
                    return Ok(ProtoExpression::Ternary {
                        cond: Box::new(cond),
                        true_expr: Box::new(true_expr),
                        false_expr: Box::new(false_expr),
                        width,
                        expr_context,
                    });
                }

                Ok(ProtoExpression::Ternary {
                    cond: Box::new(cond),
                    true_expr: Box::new(true_expr),
                    false_expr: Box::new(false_expr),
                    width,
                    expr_context,
                })
            }
            air::Expression::StructConstructor(r#type, members, _comptime) => {
                let struct_members = match &r#type.kind {
                    air::TypeKind::Struct(s) => &s.members,
                    _ => panic!("StructConstructor with non-Struct type"),
                };

                let mut elements = Vec::new();
                for ((_name, expr), member_type) in members.iter().zip(struct_members.iter()) {
                    let converted: ProtoExpression = Conv::conv(context, expr)?;
                    let elem_width = member_type.width().unwrap();
                    // A member occupies its declared width even when its value is
                    // a run-time expression with a wider self-determined width.
                    let converted = if converted.width() > elem_width {
                        let ctx = ExpressionContext {
                            width: elem_width,
                            ..*converted.expr_context()
                        };
                        resize_to_width(converted, elem_width, ctx)
                    } else {
                        extend_to_width(converted, elem_width)
                    };
                    debug_assert_eq!(converted.width(), elem_width);
                    elements.push((Box::new(converted), 1, elem_width));
                }

                let width = r#type.total_width().unwrap();
                let expr_context = ExpressionContext {
                    width,
                    signed: false,
                };

                Ok(ProtoExpression::Concatenation {
                    elements,
                    width,
                    expr_context,
                })
            }
            air::Expression::ArrayLiteral(_, comptime) => {
                Err(SimulatorError::unsupported_description(&comptime.token))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const VAR_WIDTH: usize = 80;

    fn build(
        select: Option<(usize, usize)>,
        width: usize,
        expr_context: ExpressionContext,
    ) -> ProtoExpression {
        ProtoExpression::Variable {
            var_offset: VarOffset::Comb(0),
            select,
            dynamic_select: None,
            width,
            var_full_width: VAR_WIDTH,
            expr_context,
        }
    }

    /// Pinned here rather than through Veryl source: every source that
    /// reaches the out-of-range arms has to stay illegal to be interesting,
    /// so a tighter bounds check would silently retire the coverage.
    #[test]
    fn storage_bounded_read_clips_to_the_variable() {
        let context = ExpressionContext {
            width: 24,
            signed: false,
        };
        let read = |select, use_4state| {
            storage_bounded_read(Some(select), VAR_WIDTH, 24, context, use_4state, build)
        };

        let kept = read((71, 48), true);
        assert!(
            matches!(
                kept,
                ProtoExpression::Variable {
                    select: Some((71, 48)),
                    width: 24,
                    ..
                }
            ),
            "{kept:?}"
        );

        let partial = read((95, 72), true);
        let ProtoExpression::Concatenation {
            elements, width, ..
        } = &partial
        else {
            panic!("expected a concatenation: {partial:?}");
        };
        assert_eq!(*width, 24);
        assert_eq!(
            elements.iter().map(|x| x.2).collect::<Vec<_>>(),
            vec![16, 8]
        );
        let ProtoExpression::Value { value, .. } = elements[0].0.as_ref() else {
            panic!("expected an x fill: {:?}", elements[0].0);
        };
        assert!(value.is_xz(), "{value:?}");
        assert!(
            matches!(
                elements[1].0.as_ref(),
                ProtoExpression::Variable {
                    select: Some((79, 72)),
                    ..
                }
            ),
            "{:?}",
            elements[1].0
        );

        // Nothing of the variable survives in either state.
        for (use_4state, xz) in [(true, true), (false, false)] {
            let gone = read((119, 96), use_4state);
            let ProtoExpression::Value { value, width, .. } = &gone else {
                panic!("expected a folded value: {gone:?}");
            };
            assert_eq!(*width, 24);
            assert_eq!(value.is_xz(), xz, "{value:?}");
        }
    }
}
