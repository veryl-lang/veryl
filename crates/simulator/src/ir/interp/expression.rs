use crate::ir::sir;
use crate::ir::variable::{clip_select_to_width, read_native_value};
use crate::ir::{Op, Value};
use crate::string_pool;
use veryl_analyzer::value::MaskCache;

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
        let Some(idx) = dyn_sel.index_expr.eval(mask_cache).to_usize_saturating() else {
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
    expr_context: sir::ExpressionContext,
    use_4state: bool,
    build: impl FnOnce(Option<(usize, usize)>, usize, sir::ExpressionContext) -> sir::Expression,
) -> sir::Expression {
    let Some((beg, end)) = select else {
        return build(None, width, expr_context);
    };
    let span = beg - end + 1;
    if beg < var_width {
        return build(select, span, expr_context);
    }
    let Some((clipped_beg, clipped_end)) = clip_select_to_width(beg, end, var_width) else {
        return sir::Expression::Value {
            value: out_of_range_read(span, expr_context.signed, use_4state),
            width: span,
            expr_context,
        };
    };
    // Only the top overhangs, so the fill is the high element.
    let kept = clipped_beg - clipped_end + 1;
    let inner_context = sir::ExpressionContext {
        width: kept,
        signed: false,
    };
    let inner = build(Some((clipped_beg, clipped_end)), kept, inner_context);
    let lost = span - kept;
    let fill = sir::Expression::Value {
        value: out_of_range_read(lost, false, use_4state),
        width: lost,
        expr_context: sir::ExpressionContext {
            width: lost,
            signed: false,
        },
    };
    sir::Expression::Concatenation {
        elements: vec![(Box::new(fill), 1, lost), (Box::new(inner), 1, kept)],
        width: span,
        expr_context,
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
        expr_context: sir::ExpressionContext,
    },
    Binary {
        x: Box<Expression>,
        op: Op,
        y: Box<Expression>,
        operand_context: sir::ExpressionContext,
        /// Signedness of the result, which a cast may have changed.
        signed: bool,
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
        sign_extend: bool,
        /// Signedness of the result, which a cast may have changed.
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
    String(sir::StringOp<Expression>),
}

// SAFETY: Same as Statement — see statement.rs.
unsafe impl Send for Expression {}

impl sir::StringOp<Expression> {
    fn eval(&self, mask_cache: &mut MaskCache) -> Value {
        let handle = match self {
            sir::StringOp::Concat(elements) => {
                let mut bytes = Vec::new();
                for (x, repeat) in elements {
                    let text = crate::string_pool::bytes(x.eval(mask_cache).payload_u64());
                    for _ in 0..*repeat {
                        bytes.extend_from_slice(&text);
                    }
                }
                crate::string_pool::intern_bytes(&bytes)
            }
            sir::StringOp::FunctionCall { func, args } => {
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
                let mut value =
                    op.eval_value_unary(&x, expr_context.width, expr_context.signed, mask_cache);
                value.set_signed(expr_context.signed);
                value
            }
            Expression::Binary {
                x,
                op,
                y,
                operand_context,
                signed,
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
                value.set_signed(*signed);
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
                sign_extend,
                signed,
            } => {
                let cond = cond.eval(mask_cache);
                let ret = match cond.truth() {
                    Some(true) => true_expr.eval(mask_cache),
                    Some(false) => false_expr.eval(mask_cache),
                    None => {
                        let t = true_expr.eval(mask_cache);
                        let f = false_expr.eval(mask_cache);
                        cond.conditional(&t, &f, *width, *sign_extend)
                    }
                };
                // Extend the selected branch to the result width (LRM 11.4.11).
                let mut ret = if ret.width() < *width {
                    ret.expand(*width, *sign_extend).into_owned()
                } else {
                    ret
                };
                ret.set_signed(*signed);
                ret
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

/// Runtime dynamic bit selection (after bind).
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

/// Pointer-bound form of [`sir::Text`].
#[derive(Clone)]
pub struct Text(pub Expression);

impl Text {
    pub fn eval(&self, mask_cache: &mut MaskCache) -> String {
        string_pool::text(self.0.eval(mask_cache).payload_u64())
    }
}
