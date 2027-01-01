//! Expressions of the analyzer's IR as those of the simulation IR.

use crate::ir::convert::call::{
    conv_deferred, guard_deferred, inline_function_call, snapshot_expression,
};
use crate::ir::convert::context::{Context, Conv};
use crate::ir::convert::select::{
    build_linear_index_expr, build_packed_range_select, conv_packed_select, packed_range_row_type,
};
use crate::ir::convert::statement::extract_format_args;
use crate::ir::convert::string;
use crate::ir::sir::{self, extend_to_width, resize_to_width};
use crate::ir::variable::VarOffset;
use crate::ir::{Op, Value, interp};
use crate::simulator_error::SimulatorError;
use num_bigint::BigUint;
use num_traits::One;
use veryl_analyzer::ir as air;
use veryl_analyzer::value::MaskCache;

/// `x ==? k` (or `!=?`) against a constant with x/z digits, as a plain
/// equality over the digits `k` does specify: `(x & care) == (k & care)`.
///
/// The 2-state backends compare payloads only, so a wildcard digit would
/// otherwise be compared as whatever payload bit encodes it, and a `case`
/// label such as `2'bz1` would match `3` instead of both `1` and `3`.  Only
/// for 2-state: the 4-state `==?` keeps an x of the target in the result,
/// which `==` over the masked operands would turn into a known value.
fn lower_wildcard_const_compare(
    x: sir::Expression,
    op: Op,
    k: &Value,
    k_width: usize,
    width: usize,
    expr_context: sir::ExpressionContext,
) -> sir::Expression {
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
    let ctx = sir::ExpressionContext {
        width: cmp_width,
        signed: false,
    };
    let value_node = |payload: BigUint| sir::Expression::Value {
        value: Value::new_biguint(payload, cmp_width, false),
        width: cmp_width,
        expr_context: ctx,
    };
    let masked = sir::Expression::Binary {
        x: Box::new(x),
        op: Op::BitAnd,
        y: Box::new(value_node(care)),
        width: cmp_width,
        expr_context: ctx,
    };
    sir::Expression::Binary {
        x: Box::new(masked),
        op: if op == Op::EqWildcard { Op::Eq } else { Op::Ne },
        y: Box::new(value_node(known)),
        width,
        expr_context: sir::ExpressionContext {
            signed: false,
            ..expr_context
        },
    }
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
) -> Result<sir::Expression, SimulatorError> {
    let unsupported = || SimulatorError::unsupported_description(&call.comptime.token);
    let arg_width = input
        .comptime()
        .r#type
        .total_width()
        .filter(|&w| w > 0)
        .ok_or_else(unsupported)?;
    let unsigned = |width| sir::ExpressionContext {
        width,
        signed: false,
    };
    let arg: sir::Expression = Conv::conv(context, input)?;
    let (var_offset, var_full_width) = match arg {
        sir::Expression::Variable {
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
                sir::Expression::Variable { var_offset, .. } => (var_offset, arg_width),
                _ => unreachable!(),
            }
        }
    };
    let bit = |i: usize| sir::Expression::Variable {
        var_offset,
        select: Some((i, i)),
        dynamic_select: None,
        width: 1,
        var_full_width,
        expr_context: unsigned(1),
    };
    let whole = || sir::Expression::Variable {
        var_offset,
        select: None,
        dynamic_select: None,
        width: arg_width,
        var_full_width,
        expr_context: unsigned(arg_width),
    };
    let value = |payload: BigUint, width: usize| sir::Expression::Value {
        value: Value::new_biguint(payload, width, false),
        width,
        expr_context: unsigned(width),
    };
    let binary = |x, op, y, expr_context: sir::ExpressionContext| sir::Expression::Binary {
        x: Box::new(x),
        op,
        y: Box::new(y),
        width: expr_context.width,
        expr_context,
    };
    let count = sir::ExpressionContext {
        width: 32,
        signed: true,
    };
    let terms: Vec<sir::Expression> = match &call.kind {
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
    let mut sums: Vec<sir::Expression> = terms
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
    let expr_context: sir::ExpressionContext = (&call.comptime.expr_context).into();
    Ok(match call.kind {
        air::SystemFunctionKind::Clog2(_) => sir::Expression::Resize {
            x: Box::new(sum),
            width: 32,
            sign_extend: true,
            expr_context,
        },
        _ => {
            let one = sir::Expression::Value {
                value: Value::new(1, 32, true),
                width: 32,
                expr_context: count,
            };
            let onehot = binary(sum, Op::Eq, one, unsigned(1));
            sir::Expression::Resize {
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
) -> Result<sir::Expression, SimulatorError> {
    let expr_context: sir::ExpressionContext = (&call.comptime.expr_context).into();
    if !context.config.use_4state {
        return Ok(sir::Expression::Value {
            value: Value::new(0, 1, false),
            width: 1,
            expr_context,
        });
    }
    let bit = sir::ExpressionContext {
        width: 1,
        signed: false,
    };
    let arg: sir::Expression = Conv::conv(context, input)?;
    let parity = sir::Expression::Unary {
        op: Op::BitXor,
        x: Box::new(arg),
        width: 1,
        expr_context: bit,
    };
    let parity = snapshot_expression(context, parity);
    let matches = |value: u64| sir::Expression::Binary {
        x: Box::new(sir::Expression::Value {
            value: Value::new(value, 1, false),
            width: 1,
            expr_context: bit,
        }),
        op: Op::EqWildcard,
        y: Box::new(parity.clone()),
        width: 1,
        expr_context: bit,
    };
    let unknown = sir::Expression::Binary {
        x: Box::new(matches(0)),
        op: Op::BitAnd,
        y: Box::new(matches(1)),
        width: 1,
        expr_context: bit,
    };
    Ok(sir::Expression::Resize {
        x: Box::new(unknown),
        width: 1,
        sign_extend: false,
        expr_context,
    })
}

impl sir::Expression {
    /// `expr` converted for a destination or an operand peer of type
    /// `target`: a string going into a string is its handle; anything else
    /// (a string going into bits included) converts as usual, which reads a
    /// runtime `string` as the bytes of its text.
    pub(crate) fn conv_for(
        context: &mut Context,
        expr: &air::Expression,
        target: &air::Type,
    ) -> Result<sir::Expression, SimulatorError> {
        if !(target.is_string() && string::is_expr(expr)) {
            return Conv::conv(context, expr);
        }
        match expr {
            air::Expression::Concatenation(items, _) => string::conv_concat(context, items),
            // A branch may be a concatenation, which has no handle form in
            // the analyzer's IR.
            air::Expression::Ternary(cond, x, y, _) => {
                let width = crate::string_pool::HANDLE_WIDTH;
                Ok(sir::Expression::Ternary {
                    cond: Box::new(Conv::conv(context, cond.as_ref())?),
                    true_expr: Box::new(Self::conv_for(context, x, target)?),
                    false_expr: Box::new(Self::conv_for(context, y, target)?),
                    width,
                    expr_context: sir::ExpressionContext {
                        width,
                        signed: false,
                    },
                })
            }
            _ => {
                let expr = string::to_handle_expr(context, expr)?;
                Conv::conv(context, &expr)
            }
        }
    }
}

impl Conv<&air::Expression> for sir::Expression {
    fn conv(context: &mut Context, src: &air::Expression) -> Result<Self, SimulatorError> {
        match src {
            air::Expression::Term(x) => match x.as_ref() {
                air::Factor::HierVariable(x) => {
                    // Read as a string, the reference reads the handle
                    // (`Expression::conv_for`). Read as bits it would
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
                    Ok(sir::Expression::HierVariable(Box::new(sir::HierVariable {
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
                    // A runtime `string` read as bits (`Expression::conv_for`
                    // reads its handle where it goes into a string).
                    if comptime.r#type.is_string() && string::is_var(context, id) {
                        return string::conv_bits(context, id, index, select, comptime);
                    }
                    if let Some(row_type) = packed_range_row_type(context, *id, select) {
                        let meta = context.scope().variable_meta.get(id).unwrap().clone();
                        let dynamic_select = build_packed_range_select(
                            context,
                            select,
                            meta.r#type.width(),
                            &row_type,
                        )?;
                        return Ok(sir::Expression::Variable {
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
                    let mut expr_context: sir::ExpressionContext = (&comptime.expr_context).into();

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
                            return Ok(sir::Expression::Value {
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
                            return Ok(sir::Expression::Value {
                                value: interp::out_of_range_read(
                                    width,
                                    expr_context.signed,
                                    use_4state,
                                ),
                                width,
                                expr_context,
                            });
                        }
                        let index = meta.r#type.array.calc_index(&idx_vals).ok_or_else(|| {
                            SimulatorError::unsupported_description(&comptime.token)
                        })?;
                        let element = &meta.elements[index];
                        let var_full_width = meta.width;

                        Ok(interp::storage_bounded_read(
                            select_val,
                            limit.map_or(var_full_width, |limit| limit.min(var_full_width)),
                            width,
                            expr_context,
                            use_4state,
                            |select, width, expr_context| sir::Expression::Variable {
                                var_offset: element.current,
                                select,
                                dynamic_select: dynamic_select.map(Box::new),
                                width,
                                var_full_width,
                                expr_context,
                            },
                        ))
                    } else {
                        // Dynamic index: build linear index Expression directly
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

                        let index_sir = build_linear_index_expr(context, &array_shape, index)?;

                        Ok(interp::storage_bounded_read(
                            select_val,
                            limit.map_or(element_width, |limit| limit.min(element_width)),
                            width,
                            expr_context,
                            use_4state,
                            |select, width, expr_context| sir::Expression::DynamicVariable {
                                base_offset: VarOffset::new(is_ff, base_offset),
                                stride,
                                element_native_bytes: element_nb,
                                index_expr: Box::new(index_sir),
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
                    let expr_context: sir::ExpressionContext = (&comptime.expr_context).into();

                    Ok(sir::Expression::Value {
                        value,
                        width,
                        expr_context,
                    })
                }
                air::Factor::FunctionCall(call) => {
                    let ret_offsets = inline_function_call(context, call)?;
                    let expr_context: sir::ExpressionContext = (&call.comptime.expr_context).into();
                    // A `string` return value is a handle: read as a string
                    // (`Expression::conv_for`) it is the handle itself,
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
                        let read = sir::Expression::Variable {
                            var_offset: ret_offsets[0],
                            select: None,
                            dynamic_select: None,
                            width,
                            var_full_width: width,
                            expr_context: sir::ExpressionContext {
                                width,
                                signed: false,
                            },
                        };
                        return string::cast(
                            read,
                            string_width,
                            false,
                            "a bit operation",
                            &call.comptime.token,
                            expr_context,
                        );
                    }
                    let width = call.comptime.r#type.total_width().unwrap();
                    Ok(sir::Expression::Variable {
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
                        let mut inner: sir::Expression = Conv::conv(context, &input.0)?;
                        // Stamp the cast's signedness onto the inner
                        // expression's expr_context so downstream
                        // consumers see the post-cast flag.
                        let signed = matches!(call.kind, air::SystemFunctionKind::Signed(_));
                        let ctx = match &mut inner {
                            sir::Expression::HierVariable(x) => &mut x.expr_context,
                            sir::Expression::Variable { expr_context, .. }
                            | sir::Expression::Value { expr_context, .. }
                            | sir::Expression::Unary { expr_context, .. }
                            | sir::Expression::StringBytes { expr_context, .. }
                            | sir::Expression::String { expr_context, .. }
                            | sir::Expression::Resize { expr_context, .. }
                            | sir::Expression::Binary { expr_context, .. }
                            | sir::Expression::Concatenation { expr_context, .. }
                            | sir::Expression::Ternary { expr_context, .. }
                            | sir::Expression::DynamicVariable { expr_context, .. } => expr_context,
                        };
                        ctx.signed = signed;
                        // Constant folding extends by the value's own flag.
                        if let sir::Expression::Value { value, .. } = &mut inner {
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
                        let (format_str, args) =
                            extract_format_args(context, inputs, &call.comptime.token)?;
                        let width = crate::string_pool::HANDLE_WIDTH;
                        let handle = sir::Expression::String {
                            op: sir::StringOp::FunctionCall {
                                func: sir::StringFunc::Sformatf { format_str },
                                args,
                            },
                            expr_context: sir::ExpressionContext {
                                width,
                                signed: false,
                            },
                        };
                        // Read as a string (`Expression::conv_for`) the
                        // call is its handle; read as bits it is the bytes of
                        // a text whose length is known only at run time.
                        if call.comptime.r#type.is_string() {
                            string::cast(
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
                        let expr_context: sir::ExpressionContext =
                            (&call.comptime.expr_context).into();
                        Ok(sir::Expression::Value {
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
                    let expr_context: sir::ExpressionContext = (&comptime.expr_context).into();

                    Ok(sir::Expression::Value {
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
                let x: sir::Expression = Conv::conv(context, x.as_ref())?;
                let width = comptime.expr_context.width;
                let expr_context: sir::ExpressionContext = (&comptime.expr_context).into();

                // Float constant folding
                if x_kind.is_float()
                    && let sir::Expression::Value { value: xv, .. } = &x
                    && let Some(result) = op.eval_float_unary(xv, &x_kind)
                {
                    return Ok(sir::Expression::Value {
                        value: result,
                        width,
                        expr_context,
                    });
                }

                // Integer constant folding
                if let sir::Expression::Value {
                    value: xv @ Value::U64(_),
                    ..
                } = &x
                {
                    let mut mc = MaskCache::default();
                    let result = op.eval_value_unary(xv, width, expr_context.signed, &mut mc);
                    if matches!(&result, Value::U64(_)) {
                        return Ok(sir::Expression::Value {
                            value: result,
                            width,
                            expr_context,
                        });
                    }
                }

                Ok(sir::Expression::Unary {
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
                        let sir = Conv::conv(context, x.as_ref())?;
                        let dst_width = comptime.expr_context.width;
                        if let sir::Expression::Value { value: val, .. } = &sir {
                            let converted =
                                air::convert_cast(val.clone(), src_kind, dst_kind, dst_width);
                            let expr_context: sir::ExpressionContext =
                                (&comptime.expr_context).into();
                            return Ok(sir::Expression::Value {
                                value: converted,
                                width: dst_width,
                                expr_context,
                            });
                        }
                        // Non-constant float<->int: fall through (pass unchanged for now)
                        return Ok(sir);
                    }

                    let cast_width = comptime
                        .r#type
                        .total_width()
                        .ok_or_else(|| SimulatorError::unresolved_expression(&comptime.token))?;
                    let sir: sir::Expression = Conv::conv(context, x.as_ref())?;
                    let outer: sir::ExpressionContext = (&comptime.expr_context).into();
                    return Ok(resize_to_width(sir, cast_width, outer));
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
                        sir::Expression::conv_for(context, x, &y_type)?,
                        sir::Expression::conv_for(context, y, &x_type)?,
                    )
                } else {
                    let x: sir::Expression = Conv::conv(context, x.as_ref())?;
                    match op {
                        // `&&` skips its right operand only when the left one
                        // is definitely zero: an X/Z left operand still
                        // evaluates it (IEEE 1800-2023 11.4.7).
                        Op::LogicAnd => {
                            let (y, y_stmts) = conv_deferred(context, y.as_ref())?;
                            let not_x = |x: &sir::Expression| sir::Expression::Unary {
                                op: Op::LogicNot,
                                x: Box::new(x.clone()),
                                width: 1,
                                expr_context: sir::ExpressionContext {
                                    width: 1,
                                    signed: false,
                                },
                            };
                            (guard_deferred(context, x, not_x, vec![], y_stmts), y)
                        }
                        // `||` skips it only when the left one is definitely
                        // nonzero, which is what `if` tests.
                        Op::LogicOr => {
                            let (y, y_stmts) = conv_deferred(context, y.as_ref())?;
                            (guard_deferred(context, x, Clone::clone, vec![], y_stmts), y)
                        }
                        _ => (x, Conv::conv(context, y.as_ref())?),
                    }
                };
                let width = comptime.expr_context.width;
                let expr_context: sir::ExpressionContext = (&comptime.expr_context).into();
                let operand_signed =
                    expr_context.binary_operand_signed(*op, x.expr_context(), y.expr_context());

                // Float constant folding
                if (x_kind.is_float() || y_kind.is_float())
                    && let (
                        sir::Expression::Value { value: xv, .. },
                        sir::Expression::Value { value: yv, .. },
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
                        return Ok(sir::Expression::Value {
                            value: result,
                            width,
                            expr_context,
                        });
                    }
                }

                // Integer constant folding
                if let (
                    sir::Expression::Value {
                        value: xv @ Value::U64(_),
                        ..
                    },
                    sir::Expression::Value {
                        value: yv @ Value::U64(_),
                        ..
                    },
                ) = (&x, &y)
                {
                    let mut mc = MaskCache::default();
                    let result = op.eval_value_binary(xv, yv, width, operand_signed, &mut mc);
                    if matches!(&result, Value::U64(_)) {
                        return Ok(sir::Expression::Value {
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
                fn is_zero_u64(e: &sir::Expression) -> bool {
                    matches!(
                        e,
                        sir::Expression::Value { value: Value::U64(v), .. }
                            if v.payload == 0 && v.mask_xz == 0
                    )
                }
                fn is_nonzero_u64(e: &sir::Expression) -> bool {
                    if let sir::Expression::Value {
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
                let zero_result = |w: usize, ec: sir::ExpressionContext| -> sir::Expression {
                    sir::Expression::Value {
                        value: Value::new(0, w, ec.signed),
                        width: w,
                        expr_context: ec,
                    }
                };
                let one_result = |w: usize, ec: sir::ExpressionContext| -> sir::Expression {
                    sir::Expression::Value {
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

                Ok(sir::Expression::Binary {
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
                    let mut converted: sir::Expression = Conv::conv(context, expr)?;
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
                let expr_context = sir::ExpressionContext {
                    width,
                    signed: comptime.r#type.signed,
                };

                Ok(sir::Expression::Concatenation {
                    elements,
                    width,
                    expr_context,
                })
            }
            air::Expression::Ternary(cond, true_expr, false_expr, comptime) => {
                let cond: sir::Expression = Conv::conv(context, cond.as_ref())?;
                // Only the arm the condition selects runs its calls; an X/Z
                // condition selects the false arm, as `if` does.
                let (true_expr, true_stmts) = conv_deferred(context, true_expr.as_ref())?;
                let (false_expr, false_stmts) = conv_deferred(context, false_expr.as_ref())?;
                let cond = guard_deferred(context, cond, Clone::clone, true_stmts, false_stmts);
                let width = comptime.expr_context.width;
                let expr_context: sir::ExpressionContext = (&comptime.expr_context).into();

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
                if let sir::Expression::Value {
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
                        sir::Expression::Value {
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
                    return Ok(sir::Expression::Ternary {
                        cond: Box::new(cond),
                        true_expr: Box::new(true_expr),
                        false_expr: Box::new(false_expr),
                        width,
                        expr_context,
                    });
                }

                Ok(sir::Expression::Ternary {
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
                    let converted: sir::Expression = Conv::conv(context, expr)?;
                    let elem_width = member_type.width().unwrap();
                    // A member occupies its declared width even when its value is
                    // a run-time expression with a wider self-determined width.
                    let converted = if converted.width() > elem_width {
                        let ctx = sir::ExpressionContext {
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
                let expr_context = sir::ExpressionContext {
                    width,
                    signed: false,
                };

                Ok(sir::Expression::Concatenation {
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
