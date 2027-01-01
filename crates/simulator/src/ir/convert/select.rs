//! Indices and selects, down to offsets and bits.

use crate::ir::convert::call::snapshot_selectors;
use crate::ir::convert::context::{Context, Conv};
use crate::ir::sir::{self, resize_to_width};
use crate::ir::{Op, Value};
use crate::simulator_error::SimulatorError;
use veryl_analyzer::ir as air;

/// Whether the use-site bounds check covers every value a coordinate can take.
/// It compares against the element count, so a signed coordinate's negatives,
/// which arrive as the top half of its unsigned range, are covered only once
/// the array ends below that half. A width the host cannot shift by answers no.
fn use_site_check_suffices(coordinate: &sir::Expression, dim_size: usize) -> bool {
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
fn can_leave_dimension(coordinate: &sir::Expression, dim_size: usize) -> bool {
    if coordinate.expr_context().signed {
        return true;
    }
    u32::try_from(coordinate.width())
        .ok()
        .and_then(|bits| 1usize.checked_shl(bits))
        .is_none_or(|span| span > dim_size)
}

/// Build a Expression computing the linear index from a multi-dimensional VarIndex.
/// Equivalent to calc_index_expr but produces Expression directly with correct widths.
pub fn build_linear_index_expr(
    context: &mut Context,
    array: &veryl_analyzer::ir::ShapeRef,
    index: &air::VarIndex,
) -> Result<sir::Expression, SimulatorError> {
    let index_width = index
        .indices
        .iter()
        .map(|x| x.comptime().expr_context.width)
        .max()
        .unwrap_or(32)
        .max(64);
    let index_expr_context = sir::ExpressionContext {
        width: index_width,
        signed: false,
    };

    if array.is_empty() || (array.dims() == 1 && array[0] == Some(1) && index.indices.is_empty()) {
        return Ok(sir::Expression::Value {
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

    let mut ret: Option<sir::Expression> = None;
    let mut base: usize = 1;
    let mut valid: Option<sir::Expression> = None;

    for (i, dim_size) in array.iter().enumerate().rev() {
        let Some(dim_size) = *dim_size else {
            return Err(SimulatorError::unsupported_description(
                &index.indices[i].token_range(),
            ));
        };
        let mut index_sir: sir::Expression = Conv::conv(context, &index.indices[i])?;
        if !context.config.use_4state
            && let sir::Expression::Value { value, .. } = &mut index_sir
        {
            value.clear_xz();
        }
        // Dynamic reads and writes already bounds-check a flat index, which for
        // one dimension is the coordinate itself. Flattening dimensions, or
        // narrowing a wide coordinate, needs a check of its own first.
        if array.dims() == 1
            && (1..=64).contains(&index_sir.width())
            && use_site_check_suffices(&index_sir, dim_size)
        {
            return Ok(index_sir);
        }
        // Widening first keeps an invalid inner coordinate from aliasing the
        // next row, and a negative one from becoming a small positive offset.
        // One that stays inside needs neither, and the arithmetic below widens
        // it anyway.
        let index_sir = if can_leave_dimension(&index_sir, dim_size) {
            let index_sir = resize_to_width(index_sir, index_width, index_expr_context);
            let check = sir::Expression::Binary {
                x: Box::new(index_sir.clone()),
                op: Op::Less,
                y: Box::new(sir::Expression::Value {
                    value: Value::new(dim_size as u64, index_width, false),
                    width: index_width,
                    expr_context: index_expr_context,
                }),
                width: 1,
                expr_context: index_expr_context,
            };
            valid = Some(match valid {
                Some(previous) => sir::Expression::Binary {
                    x: Box::new(previous),
                    op: Op::LogicAnd,
                    y: Box::new(check),
                    width: 1,
                    expr_context: sir::ExpressionContext {
                        width: 1,
                        signed: false,
                    },
                },
                None => check,
            });
            index_sir
        } else {
            index_sir
        };

        let mul_expr = if base == 1 {
            index_sir
        } else {
            let base_val = sir::Expression::Value {
                value: Value::new(base as u64, index_width, false),
                width: index_width,
                expr_context: index_expr_context,
            };
            sir::Expression::Binary {
                x: Box::new(index_sir),
                op: Op::Mul,
                y: Box::new(base_val),
                width: index_width,
                expr_context: index_expr_context,
            }
        };

        ret = Some(if let Some(prev) = ret {
            sir::Expression::Binary {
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
    let native = sir::ExpressionContext {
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
    Ok(sir::Expression::Ternary {
        cond: Box::new(valid),
        true_expr: Box::new(ret),
        false_expr: Box::new(sir::Expression::Value {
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

/// Build a `DynamicBitSelect` from a `VarSelect` containing variable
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
) -> Result<sir::DynamicBitSelect, SimulatorError> {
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
        return Ok(sir::DynamicBitSelect {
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
    let index_expr_context = sir::ExpressionContext {
        width: index_width,
        signed: false,
    };

    let index_value = |x: usize| {
        let value = Value::new(x as u64, index_width.min(64), false);
        value.expand(index_width, false).into_owned()
    };

    let mut ret: Option<sir::Expression> = None;
    let mut base: usize = 1;

    for (i, &dim_size) in consumed_dims.iter().enumerate().rev() {
        let mut index_sir: sir::Expression = Conv::conv(context, &select.0[i])?;
        if !context.config.use_4state
            && let sir::Expression::Value { value, .. } = &mut index_sir
        {
            value.clear_xz();
        }

        let mul_expr = if base == 1 {
            index_sir
        } else {
            let base_val = sir::Expression::Value {
                value: index_value(base),
                width: index_width,
                expr_context: index_expr_context,
            };
            sir::Expression::Binary {
                x: Box::new(index_sir),
                op: Op::Mul,
                y: Box::new(base_val),
                width: index_width,
                expr_context: index_expr_context,
            }
        };

        ret = Some(if let Some(prev) = ret {
            sir::Expression::Binary {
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

    let index_expr = ret.unwrap_or(sir::Expression::Value {
        value: index_value(0),
        width: index_width,
        expr_context: index_expr_context,
    });

    // Fold a `+:`/`-:`/step part-select into the (elem_width, window) model:
    // `-:`/step adjust the start/stride via index_expr so every backend keeps the
    // plain `low = index*elem_width` formula.
    let const_op = |x: usize| sir::Expression::Value {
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
                air::VarSelectOp::MinusColon => sir::Expression::Binary {
                    x: Box::new(index_expr),
                    op: Op::Sub,
                    y: Box::new(const_op(w - 1)),
                    width: index_width,
                    expr_context: index_expr_context,
                },
                air::VarSelectOp::Step => sir::Expression::Binary {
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
                        sir::Expression::Binary {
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

    Ok(sir::DynamicBitSelect {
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
) -> Result<sir::DynamicBitSelect, SimulatorError> {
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
pub(crate) type PackedSelect = (Option<(usize, usize)>, Option<sir::DynamicBitSelect>);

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
) -> Result<sir::DynamicBitSelect, SimulatorError> {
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
    mut result: sir::DynamicBitSelect,
    select: &air::VarSelect,
) -> sir::DynamicBitSelect {
    if matches!(&select.1, Some((air::VarSelectOp::MinusColon, _))) {
        match *result.index_expr {
            sir::Expression::Binary { x, op: Op::Sub, .. } => {
                result.index_expr = x;
                result.low_adjust = result.window / result.elem_width - 1;
            }
            other => result.index_expr = Box::new(other),
        }
    }
    let step = matches!(&select.1, Some((air::VarSelectOp::Step, _)));
    let coordinate = match &*result.index_expr {
        sir::Expression::Binary { x, op: Op::Mul, .. } if step => x.as_ref(),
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
    let native = sir::ExpressionContext {
        width: 64,
        signed: false,
    };
    let signed = if matches!(&select.1, Some((air::VarSelectOp::Step, _))) {
        match *result.index_expr {
            sir::Expression::Binary {
                x, op: Op::Mul, y, ..
            } if x.expr_context().signed || x.width() > 64 => {
                let signed = x.expr_context().signed;
                result.index_expr = Box::new(sir::Expression::Binary {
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
        result.index_expr = Box::new(sir::Expression::Binary {
            x: result.index_expr,
            op: Op::Add,
            y: Box::new(sir::Expression::Value {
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
        result.index_expr = Box::new(sir::Expression::Ternary {
            cond: Box::new(valid),
            true_expr: result.index_expr,
            false_expr: Box::new(sir::Expression::Value {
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
    coordinate: sir::Expression,
    lower: i128,
    upper: usize,
) -> sir::Expression {
    let signed = coordinate.expr_context().signed;
    let width = coordinate.width().max(64);
    let context = sir::ExpressionContext { width, signed };
    let coordinate = resize_to_width(coordinate, width, context);
    let constant = |n: i128| sir::Expression::Value {
        value: Value::new(n as u64, 64, signed)
            .expand(width, true)
            .into_owned(),
        width,
        expr_context: context,
    };
    let below_end = sir::Expression::Binary {
        x: Box::new(coordinate.clone()),
        op: Op::Less,
        y: Box::new(constant(upper as i128)),
        width: 1,
        expr_context: context,
    };
    if !signed {
        return below_end;
    }
    let above_start = sir::Expression::Binary {
        x: Box::new(coordinate),
        op: Op::GreaterEq,
        y: Box::new(constant(lower)),
        width: 1,
        expr_context: context,
    };
    sir::Expression::Binary {
        x: Box::new(above_start),
        op: Op::LogicAnd,
        y: Box::new(below_end),
        width: 1,
        expr_context: sir::ExpressionContext {
            width: 1,
            signed: false,
        },
    }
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

pub(crate) fn build_packed_range_select(
    context: &mut Context,
    select: &air::VarSelect,
    width_shape: &veryl_analyzer::ir::ShapeRef,
    row_type: &air::Type,
) -> Result<sir::DynamicBitSelect, SimulatorError> {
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
    let ec = sir::ExpressionContext {
        width: 64,
        signed: false,
    };
    let constant = |n: usize| sir::Expression::Value {
        value: Value::new(n as u64, 64, false),
        width: 64,
        expr_context: ec,
    };
    let binary = |x: sir::Expression, op, y: sir::Expression, width| sir::Expression::Binary {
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
    result.index_expr = Box::new(sir::Expression::Ternary {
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
) -> Result<Option<Vec<sir::Expression>>, SimulatorError> {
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
            Some(target) => sir::Expression::conv_for(context, &element, target)?,
            None => Conv::conv(context, &element)?,
        };
        elements.push(element);
    }
    Ok(Some(elements))
}
