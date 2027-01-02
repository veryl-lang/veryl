//! Statements of the analyzer's IR as those of the simulation IR.

use crate::ir::Value;
use crate::ir::analysis::access::ranges_overlap;
use crate::ir::convert::call::{inline_function_call, snapshot_expression, snapshot_selectors};
use crate::ir::convert::context::{Context, Conv};
use crate::ir::convert::partial_index::partial_index_base;
use crate::ir::convert::select::{
    array_slice_elements, build_dynamic_write_select, build_linear_index_expr,
    build_packed_range_select, packed_range_row_type, packed_select_needs_dynamic,
};
use crate::ir::convert::string;
use crate::ir::sir::{self, gather_assign_rhs_reads, readmemh_elements, size_literal_rhs};
use crate::ir::variable::{VarOffset, clip_select_to_width};
use crate::simulator_error::SimulatorError;
use std::collections::BTreeMap;
use veryl_analyzer::conv::utils::eval_array_literal;
use veryl_analyzer::ir as air;
use veryl_analyzer::ir::{
    FunctionCall, SystemFunctionInput, SystemFunctionKind, TypeKind, ValueVariant, VarId,
};
use veryl_parser::token_range::TokenRange;

/// The analyzer folds a const array to one value per element, which has no
/// single-width expression form -- every array destination copies it
/// element-wise instead.
fn const_array_operand(expr: &air::Expression) -> Option<(&air::Comptime, &[Value])> {
    let air::Expression::Term(factor) = expr else {
        return None;
    };
    let air::Factor::Value(comptime) = factor.as_ref() else {
        return None;
    };
    match &comptime.value {
        ValueVariant::NumericArray(values) => Some((comptime, values)),
        _ => None,
    }
}

/// Array shape an operand still has after its index prefix -- `s[0]` against
/// `logic<8> [2, 3]` leaves `[3]`. `None` when there is no element list to
/// expand over: a scalar or a fully indexed element.
fn remaining_array_shape(
    context: &mut Context,
    id: &air::VarId,
    index: &air::VarIndex,
) -> Option<air::Shape> {
    let shape = &context.scope().variable_meta.get(id)?.r#type.array;
    let dim = index.dimension();
    if dim >= shape.dims() {
        return None;
    }
    Some(air::Shape::new(shape.as_slice()[dim..].to_vec()))
}

/// `None` on a shape mismatch, leaving the caller's generic path to report it.
pub(crate) fn const_array_element_exprs(
    context: &mut Context,
    expr: &air::Expression,
    target: Option<&air::Type>,
    elements: usize,
) -> Result<Option<Vec<sir::Expression>>, SimulatorError> {
    let Some((comptime, values)) = const_array_operand(expr) else {
        return Ok(None);
    };
    if values.len() != elements {
        return Ok(None);
    }
    let Some(width) = comptime.r#type.total_width() else {
        return Ok(None);
    };
    if let Some(target) = target
        && comptime.r#type.is_string()
    {
        let mut element = comptime.clone();
        element.r#type.array.clear();
        element.value = ValueVariant::Unknown;

        let mut expressions = Vec::with_capacity(elements);
        for value in values {
            let mut comptime = element.clone();
            comptime.value = ValueVariant::Numeric(value.clone());
            let expr = air::Expression::Term(Box::new(air::Factor::Value(comptime)));
            expressions.push(sir::Expression::conv_for(context, &expr, target)?);
        }
        return Ok(Some(expressions));
    }

    let expr_context = (&comptime.expr_context).into();
    let expressions = values
        .iter()
        .map(|value| sir::Expression::Value {
            value: value.clone(),
            width,
            expr_context,
        })
        .collect();
    Ok(Some(expressions))
}

/// An array literal wired straight to an unpacked-array port, e.g.
/// `inst u: Sub (p: '{default: '0})`.  The literal carries no width of its
/// own, so it takes the child port's shape; the generic expression conversion
/// has no `ArrayLiteral` arm.  `None` unless one expression lands per element.
pub(crate) fn array_literal_element_exprs(
    context: &mut Context,
    expr: &air::Expression,
    r#type: &air::Type,
    elements: usize,
) -> Result<Option<Vec<sir::Expression>>, SimulatorError> {
    if !matches!(expr, air::Expression::ArrayLiteral(..)) {
        return Ok(None);
    }
    let mut expr = expr.clone();
    let Ok(Some(array_exprs)) = eval_array_literal(
        &mut context.scope().analyzer_context,
        Some(&r#type.array),
        Some(r#type.width()),
        r#type.kind.width().unwrap_or(1),
        &mut expr,
    ) else {
        return Ok(None);
    };

    // The expansion emits one entry per element in flattened order, so the
    // k-th entry belongs to the k-th element.  A non-empty `select` means the
    // literal filled a packed vector rather than the array; that is not this
    // wiring.
    if array_exprs.iter().any(|x| !x.select.is_empty()) {
        return Ok(None);
    }

    let mut out = Vec::with_capacity(elements);
    for array_expr in &array_exprs {
        if let Some(values) = array_slice_elements(context, &array_expr.expr, Some(r#type))? {
            out.extend(values);
        } else {
            out.push(sir::Expression::conv_for(
                context,
                &array_expr.expr,
                r#type,
            )?);
        }
    }
    Ok((out.len() == elements).then_some(out))
}

fn extract_display_args(
    context: &mut Context,
    inputs: &[SystemFunctionInput],
) -> Result<(String, Vec<sir::Expression>), SimulatorError> {
    // A leading string literal is the format string.
    let (mut format_str, args) = match inputs.first() {
        Some(first) if is_string_literal(&first.0) => (
            extract_string_value(&first.0)
                .ok_or_else(|| SimulatorError::unsupported_description(&first.0.token_range()))?,
            &inputs[1..],
        ),
        _ => (String::new(), inputs),
    };

    // Without a format string every argument prints in its default format,
    // which for a `string` is its text, not the hex of its bytes.
    if args.len() == inputs.len() && args.iter().any(|x| x.0.comptime().r#type.is_string()) {
        format_str = args
            .iter()
            .map(|x| {
                if x.0.comptime().r#type.is_string() {
                    "%s"
                } else {
                    "%h"
                }
            })
            .collect::<Vec<_>>()
            .join(" ");
    }

    conv_format_args(context, format_str, args)
}

/// `$sformatf`/`$sformat`'s arguments as `(format string, argument
/// expressions)`: unlike `$display`, the first argument is always the
/// format string, which must be a constant.
pub(crate) fn extract_format_args(
    context: &mut Context,
    inputs: &[SystemFunctionInput],
    token: &TokenRange,
) -> Result<(String, Vec<sir::Expression>), SimulatorError> {
    let Some(first) = inputs.first() else {
        return Err(SimulatorError::unsupported_description(token));
    };
    let format_str = if is_string_literal(&first.0) {
        extract_string_value(&first.0)
    } else {
        None
    }
    .ok_or_else(|| SimulatorError::unsupported_description(&first.0.token_range()))?;
    conv_format_args(context, format_str, &inputs[1..])
}

fn conv_format_args(
    context: &mut Context,
    mut format_str: String,
    args: &[SystemFunctionInput],
) -> Result<(String, Vec<sir::Expression>), SimulatorError> {
    let specs = string::format_arg_specs(&format_str, args.len());
    let mut exprs = Vec::new();
    // Whether each argument is a handle (printed by its text).
    let mut handle_args = Vec::new();
    for (input, spec) in args.iter().zip(&specs) {
        // A `string` constant has no simulator variable behind it, so its
        // bytes are taken here. A runtime `string` printed by `%s` passes its
        // handle; under any other conversion it prints the bytes of its text.
        let (sir, is_handle) = if let Some(x) = string_arg_expression(&input.0) {
            (x, false)
        } else if string::is_expr(&input.0) && matches!(spec, Some('s' | 'S')) {
            let r#type = input.0.comptime().r#type.clone();
            (sir::Expression::conv_for(context, &input.0, &r#type)?, true)
        } else {
            (Conv::conv(context, &input.0)?, false)
        };
        exprs.push(sir);
        handle_args.push(is_handle);
    }

    if handle_args.iter().any(|x| *x) {
        format_str = string::mark_handle_specs(&format_str, &handle_args);
    }

    Ok((format_str, exprs))
}

/// A constant `string` argument, as the byte value `%s` renders.
fn string_arg_expression(expr: &air::Expression) -> Option<sir::Expression> {
    let air::Expression::Term(factor) = expr else {
        return None;
    };
    let comptime = factor_comptime(factor.as_ref())?;
    if comptime.r#type.kind != TypeKind::String {
        return None;
    }
    let ValueVariant::Numeric(value) = &comptime.value else {
        return None;
    };
    Some(sir::Expression::Value {
        value: value.clone(),
        // The value's own width, not the type's: a `string` type carries no
        // usable width (`total_width()` is 1 for it).
        width: value.width(),
        expr_context: (&comptime.expr_context).into(),
    })
}

fn factor_comptime(factor: &air::Factor) -> Option<&veryl_analyzer::ir::Comptime> {
    match factor {
        air::Factor::Value(x) => Some(x),
        // A const parameter reference whose comptime value has already
        // been folded in by the analyzer.
        air::Factor::Variable(_, _, _, x) if x.is_const && x.evaluated => Some(x),
        _ => None,
    }
}

fn is_string_literal(expr: &air::Expression) -> bool {
    if let air::Expression::Term(factor) = expr
        && let Some(comptime) = factor_comptime(factor.as_ref())
    {
        return comptime.r#type.kind == TypeKind::String;
    }
    false
}

fn extract_string_value(expr: &air::Expression) -> Option<String> {
    if let air::Expression::Term(factor) = expr
        && let Some(comptime) = factor_comptime(factor.as_ref())
        && let ValueVariant::Numeric(value) = &comptime.value
    {
        return veryl_analyzer::value::byte_value_to_string(value);
    }
    None
}

impl Conv<&air::Statement> for Vec<sir::Statement> {
    fn conv(context: &mut Context, src: &air::Statement) -> Result<Self, SimulatorError> {
        let mut result = match src {
            air::Statement::Assign(x) => Conv::conv(context, x)?,
            air::Statement::FunctionCall(x) => Conv::conv(context, x.as_ref())?,
            air::Statement::If(x) => {
                let x: sir::IfStatement = Conv::conv(context, x)?;
                vec![sir::Statement::If(x)]
            }
            air::Statement::Case(c) => {
                // Isolate the `pending_statements` each arm condition produces (an
                // inlined function in the case target or a pattern) — whether any
                // arm has such pending decides flat vs. nested lowering below.
                let mut converted: Vec<(
                    sir::Expression,
                    Vec<sir::Statement>,
                    Vec<sir::Statement>,
                )> = Vec::new();
                let mut any_cond_pending = false;
                for (arm, mut cond_expr) in c.arms.iter().zip(c.arm_conditions()) {
                    // An arm condition is built unevaluated, and evaluating
                    // it sizes each comparison as in an `if`.
                    cond_expr.eval_comptime(&mut context.scope().analyzer_context, None);
                    let cond: sir::Expression = Conv::conv(context, &cond_expr)?;
                    let cond_pending = std::mem::take(&mut context.pending_statements);
                    any_cond_pending |= !cond_pending.is_empty();
                    let mut body: Vec<sir::Statement> = Vec::new();
                    for s in &arm.body {
                        let v: Vec<sir::Statement> = Conv::conv(context, s)?;
                        body.extend(v);
                    }
                    converted.push((cond, cond_pending, body));
                }
                let mut default: Vec<sir::Statement> = Vec::new();
                for s in &c.default {
                    let v: Vec<sir::Statement> = Conv::conv(context, s)?;
                    default.extend(v);
                }

                if any_cond_pending {
                    // An inlined function in a condition must run lazily per
                    // arm-tried, not once per arm — else its side effect /
                    // output-arg write fires for every arm. Fall back to nested
                    // `if/else` (each condition's pending in the prior arm's else),
                    // byte-identical to the pre-flattening lowering; such a `case`
                    // is tiny, so the depth is harmless.
                    let mut tail = default;
                    for (cond, mut cond_pending, body) in converted.into_iter().rev() {
                        let if_stmt = sir::IfStatement {
                            cond: Some(cond),
                            true_side: body,
                            false_side: std::mem::take(&mut tail),
                        };
                        cond_pending.push(sir::Statement::If(if_stmt));
                        tail = cond_pending;
                    }
                    tail
                } else {
                    // Pure conditions: keep the arms flat (the whole point — a
                    // deep nested tree is what overflows on a big `case`).
                    let arms = converted
                        .into_iter()
                        .map(|(cond, _pending, body)| sir::CaseArm { cond, body })
                        .collect();
                    vec![sir::Statement::Case(sir::CaseStatement { arms, default })]
                }
            }
            air::Statement::IfReset(x) => {
                let x: sir::IfStatement = Conv::conv(context, x)?;
                vec![sir::Statement::If(x)]
            }
            air::Statement::SystemFunctionCall(x) => match &x.kind {
                SystemFunctionKind::Display(inputs) => {
                    let (format_str, exprs) = extract_display_args(context, inputs)?;
                    vec![sir::Statement::SystemFunctionCall(
                        sir::SystemFunctionCall::Display {
                            format_str,
                            args: exprs,
                        },
                    )]
                }
                SystemFunctionKind::Write(inputs) => {
                    let (format_str, exprs) = extract_display_args(context, inputs)?;
                    vec![sir::Statement::SystemFunctionCall(
                        sir::SystemFunctionCall::Write {
                            format_str,
                            args: exprs,
                        },
                    )]
                }
                SystemFunctionKind::Readmemh(input, output) => {
                    let filename = string::conv_text(context, &input.0)?.ok_or_else(|| {
                        SimulatorError::unsupported_description(&x.comptime.token)
                    })?;
                    let call = match output {
                        // Left for `resolve_hier_refs` (see the `hier` field).
                        air::SystemFunctionOutput::Hier(hier) => {
                            sir::SystemFunctionCall::Readmemh {
                                filename,
                                elements: Vec::new(),
                                width: 0,
                                hier: Some(Box::new(sir::ReadmemhHier {
                                    inst_path: hier.inst_path.clone(),
                                    var_path: hier.var_path.clone(),
                                    token: hier.comptime.token,
                                })),
                            }
                        }
                        air::SystemFunctionOutput::Local(dst) => {
                            let dst = dst.first().ok_or_else(|| {
                                SimulatorError::unsupported_description(&x.comptime.token)
                            })?;
                            let scope = context.scope();
                            let meta = scope.variable_meta.get(&dst.id).ok_or_else(|| {
                                SimulatorError::unsupported_description(&dst.token)
                            })?;
                            sir::SystemFunctionCall::Readmemh {
                                filename,
                                elements: readmemh_elements(meta),
                                width: meta.width,
                                hier: None,
                            }
                        }
                    };
                    vec![sir::Statement::SystemFunctionCall(call)]
                }
                SystemFunctionKind::Assert { kind, cond, args } => {
                    let condition: sir::Expression = Conv::conv(context, &cond.0)?;
                    let (format_str, exprs) = extract_display_args(context, args)?;
                    vec![sir::Statement::SystemFunctionCall(
                        sir::SystemFunctionCall::Assert {
                            kind: *kind,
                            condition,
                            format_str,
                            args: exprs,
                        },
                    )]
                }
                SystemFunctionKind::Finish => {
                    vec![sir::Statement::SystemFunctionCall(
                        sir::SystemFunctionCall::Finish,
                    )]
                }
                // `$sformat(dst, ...)` is `dst = $sformatf(...)`.
                SystemFunctionKind::Sformat(air::SystemFunctionOutput::Local(dst), inputs)
                    if dst.len() == 1 =>
                {
                    let dst = dst[0].clone();
                    let mut comptime = x.comptime.clone();
                    comptime.r#type = air::Type::new(TypeKind::String);
                    let call = air::SystemFunctionCall {
                        kind: SystemFunctionKind::Sformatf(inputs.clone()),
                        comptime,
                    };
                    let width = dst.total_width(&mut context.scope().analyzer_context);
                    let assign = air::AssignStatement {
                        dst: vec![dst],
                        hier_dst: None,
                        width,
                        expr: air::Expression::Term(Box::new(air::Factor::SystemFunctionCall(
                            call,
                        ))),
                        token: x.comptime.token,
                    };
                    Conv::conv(context, &assign)?
                }
                _ => {
                    return Err(SimulatorError::unsupported_description(&x.comptime.token));
                }
            },
            air::Statement::TbMethodCall(x) => {
                // The return destination depends only on the assignment form,
                // not the method kind, so resolve it once for every returning
                // method (component + random get/get_range/get_seed).
                let tb_ret: Option<(VarId, sir::RetWidthCheck)> = match &x.ret {
                    None => None,
                    Some(dst) => {
                        if dst.index.indices.is_empty()
                            && dst.select.0.is_empty()
                            && dst.select.1.is_none()
                        {
                            let check = if let Some(w) = x.ret_width {
                                sir::RetWidthCheck::Exact(w)
                            } else if x.ret_strict {
                                sir::RetWidthCheck::Max64
                            } else {
                                sir::RetWidthCheck::Dst
                            };
                            Some((dst.id, check))
                        } else {
                            // Only a plain variable can receive a method
                            // return value.
                            return Err(SimulatorError::unsupported_description(&dst.token));
                        }
                    }
                };
                let method = match &x.method {
                    air::TbMethod::ClockNext { count, period }
                    | air::TbMethod::ClockStart {
                        max_cycles: count,
                        period,
                    } => {
                        let count = if let Some(expr) = count {
                            Some(Conv::conv(context, expr)?)
                        } else {
                            None
                        };
                        let period = if let Some(expr) = period {
                            Some(Conv::conv(context, expr.as_ref())?)
                        } else {
                            None
                        };
                        if matches!(x.method, air::TbMethod::ClockNext { .. }) {
                            sir::TbMethodKind::ClockNext { count, period }
                        } else {
                            sir::TbMethodKind::ClockStart {
                                max_cycles: count,
                                period,
                            }
                        }
                    }
                    air::TbMethod::ResetAssert { clock, duration } => {
                        let duration = if let Some(expr) = duration {
                            Some(Conv::conv(context, expr)?)
                        } else {
                            None
                        };
                        sir::TbMethodKind::ResetAssert {
                            clock: *clock,
                            duration,
                        }
                    }
                    air::TbMethod::FileOpen { name, append } => {
                        let path = string::conv_text(context, &name.0)?.ok_or_else(|| {
                            SimulatorError::unsupported_description(&name.0.token_range())
                        })?;
                        sir::TbMethodKind::FileOpen {
                            path,
                            append: *append,
                        }
                    }
                    air::TbMethod::FileWrite { args } => {
                        let (format_str, exprs) = extract_display_args(context, args)?;
                        sir::TbMethodKind::FileWrite {
                            format_str,
                            args: exprs,
                        }
                    }
                    air::TbMethod::FileClose => sir::TbMethodKind::FileClose,
                    air::TbMethod::FileFlush => sir::TbMethodKind::FileFlush,
                    air::TbMethod::Component { method, args } => {
                        let args = args
                            .iter()
                            .map(|a| match a {
                                air::ComponentArg::Ref(r) => Ok(sir::ComponentArg::Ref(Box::new(
                                    conv_component_ref(context, r)?,
                                ))),
                                air::ComponentArg::Value(a) => {
                                    if let Some(text) = string::conv_text(context, &a.0)? {
                                        Ok(sir::ComponentArg::Text(text))
                                    } else {
                                        let expr: sir::Expression = Conv::conv(context, &a.0)?;
                                        Ok(sir::ComponentArg::Expr(expr))
                                    }
                                }
                            })
                            .collect::<Result<Vec<_>, SimulatorError>>()?;
                        sir::TbMethodKind::Component {
                            method: *method,
                            args,
                            ret: tb_ret,
                        }
                    }
                    air::TbMethod::RandomSeed { value } => {
                        let value: sir::Expression = Conv::conv(context, value)?;
                        sir::TbMethodKind::RandomSeed { value }
                    }
                    air::TbMethod::RandomGet { width, signed } => sir::TbMethodKind::RandomGet {
                        width: *width,
                        signed: *signed,
                        ret: tb_ret,
                    },
                    air::TbMethod::RandomGetRange {
                        min,
                        max,
                        width,
                        signed,
                    } => {
                        let min: sir::Expression = Conv::conv(context, min)?;
                        let max: sir::Expression = Conv::conv(context, max)?;
                        sir::TbMethodKind::RandomGetRange {
                            min,
                            max,
                            width: *width,
                            signed: *signed,
                            ret: tb_ret,
                        }
                    }
                    air::TbMethod::RandomGetSeed => {
                        sir::TbMethodKind::RandomGetSeed { ret: tb_ret }
                    }
                    air::TbMethod::Queue {
                        op,
                        value,
                        width,
                        signed,
                        four_state,
                        capacity,
                    } => {
                        let value: Option<sir::Expression> = match value {
                            Some(v) => Some(Conv::conv(context, v)?),
                            None => None,
                        };
                        sir::TbMethodKind::Queue {
                            op: *op,
                            value,
                            width: *width,
                            signed: *signed,
                            four_state: *four_state,
                            capacity: *capacity,
                            ret: tb_ret,
                        }
                    }
                    air::TbMethod::RuntimeArg { name, op } => {
                        let text = |context: &mut Context, x: &air::Expression| {
                            string::conv_text(context, x)?.ok_or_else(|| {
                                SimulatorError::unsupported_description(&x.token_range())
                            })
                        };
                        let name = text(context, name)?;
                        let op = match op {
                            air::RuntimeArgOp::Exists => sir::RuntimeArgOp::Exists,
                            air::RuntimeArgOp::GetInt { default } => {
                                sir::RuntimeArgOp::GetInt(Conv::conv(context, default)?)
                            }
                            air::RuntimeArgOp::GetString { default } => {
                                // The text, whose length is known only at run
                                // time, lands in a `string` as its handle;
                                // bits of it would need that length.
                                if let Some(dst) = &x.ret
                                    && !string::is_var(context, &dst.id)
                                {
                                    return Err(SimulatorError::unsupported_string_operation(
                                        "a bit operation",
                                        &dst.token,
                                    ));
                                }
                                sir::RuntimeArgOp::GetString(text(context, default)?)
                            }
                        };
                        sir::TbMethodKind::RuntimeArg {
                            name,
                            op,
                            ret: tb_ret,
                        }
                    }
                };
                vec![sir::Statement::TbMethodCall {
                    inst: x.inst,
                    method,
                }]
            }
            air::Statement::For(x) => {
                let scope = context.scope();
                let meta = scope
                    .variable_meta
                    .get(&x.var_id)
                    .ok_or_else(|| SimulatorError::unsupported_description(&x.token))?;
                let var_offset = meta.elements[0].current;
                let var_width = meta.width;
                let var_native_bytes = meta.native_bytes;
                let var_signed = x.var_type.signed;

                let mut body = vec![];
                for stmt in &x.body {
                    let stmts: Vec<sir::Statement> = Conv::conv(context, stmt)?;
                    body.extend(stmts);
                }

                let token = x.token;
                let resolve_bound = |b: &air::ForBound,
                                     ctx: &mut Context|
                 -> Result<sir::ForBound, SimulatorError> {
                    match b {
                        air::ForBound::Const(v, signed) => {
                            Ok(sir::ForBound::Const(*v as u64, *signed))
                        }
                        air::ForBound::Expression(expr) => {
                            // Must not fold via eval_value: the analyzer's
                            // Context holds the last-tracked value of any
                            // mutable variable in `expr`, not its value at
                            // each runtime iteration of an enclosing loop.
                            let sir_expr: sir::Expression = Conv::conv(ctx, expr.as_ref())
                                .map_err(|_| SimulatorError::unsupported_description(&token))?;
                            Ok(sir::ForBound::Dynamic(sir_expr))
                        }
                    }
                };
                let range = match &x.range {
                    air::ForRange::Forward {
                        start,
                        end,
                        inclusive,
                        step,
                    } => sir::ForRange::Forward {
                        start: resolve_bound(start, context)?,
                        end: resolve_bound(end, context)?,
                        inclusive: *inclusive,
                        step: *step as u64,
                    },
                    air::ForRange::Reverse {
                        start,
                        end,
                        inclusive,
                        step,
                    } => sir::ForRange::Reverse {
                        start: resolve_bound(start, context)?,
                        end: resolve_bound(end, context)?,
                        inclusive: *inclusive,
                        step: *step as u64,
                    },
                    air::ForRange::Stepped {
                        start,
                        end,
                        inclusive,
                        step,
                        op,
                    } => sir::ForRange::Stepped {
                        start: resolve_bound(start, context)?,
                        end: resolve_bound(end, context)?,
                        inclusive: *inclusive,
                        step: *step as u64,
                        op: *op,
                    },
                };

                vec![sir::Statement::For(Box::new(sir::ForStatement {
                    var_offset,
                    var_width,
                    var_native_bytes,
                    var_signed,
                    range,
                    body,
                    token: x.token,
                }))]
            }
            air::Statement::Unsupported(token) => {
                return Err(SimulatorError::unsupported_description(token));
            }
            air::Statement::Break => vec![sir::Statement::Break],
            air::Statement::Null => vec![],
        };

        // Drain pending statements from function calls within expressions
        let mut pending = std::mem::take(&mut context.pending_statements);
        if !pending.is_empty() {
            pending.append(&mut result);
            result = pending;
        }

        Ok(result)
    }
}

impl Conv<&air::AssignStatement> for Vec<sir::Statement> {
    fn conv(context: &mut Context, src: &air::AssignStatement) -> Result<Self, SimulatorError> {
        let mut result = conv_assign_statements(context, src)?;
        sample_overwritten_reads(context, &mut result);
        if context.in_initial {
            append_ff_next_copies(context.scope(), &mut result);
        }
        result.append(&mut context.comb_ff_mirror);
        Ok(result)
    }
}

/// The stores of one assignment happen at once: sample each value that reads
/// what a store before it overwrites.
fn sample_overwritten_reads(context: &mut Context, stores: &mut [sir::Statement]) {
    if stores.len() < 2 {
        return;
    }
    let mut stored: BTreeMap<VarOffset, Vec<Option<(usize, usize)>>> = BTreeMap::new();
    // First and last element of each store through a runtime index.
    let mut stored_spans: Vec<(VarOffset, VarOffset)> = vec![];
    let span = |base: VarOffset, stride: isize, num: usize| {
        let last = VarOffset::new(
            base.is_ff(),
            base.raw() + stride * (num.max(1) as isize - 1),
        );
        (base.min(last), base.max(last))
    };
    let mut reads = vec![];
    let mut read_ranges = vec![];
    for x in stores.iter_mut() {
        let (expr, rhs_select, (first, last), select, next_slot) = match x {
            sir::Statement::Assign(x) => {
                let select = x.select.filter(|_| x.dynamic_select.is_none());
                let next_slot = x.dst.is_ff() && !x.comb_direct;
                (&mut x.expr, x.rhs_select, (x.dst, x.dst), select, next_slot)
            }
            sir::Statement::AssignDynamic(x) => {
                let span = span(x.dst_base, x.dst_stride, x.dst_num_elements);
                let next_slot = x.dst_base.is_ff() && !x.comb_direct;
                (&mut x.expr, x.rhs_select, span, None, next_slot)
            }
            _ => continue,
        };
        if !stored.is_empty() {
            reads.clear();
            gather_assign_rhs_reads(expr, rhs_select, &mut reads);
            read_ranges.clear();
            expr.gather_dynamic_read_ranges(&mut read_ranges);
            let overwritten = reads.iter().any(|(var, range)| {
                stored
                    .get(var)
                    .is_some_and(|x| x.iter().any(|x| ranges_overlap(*x, *range)))
                    || stored_spans.iter().any(|(a, b)| a <= var && var <= b)
            }) || read_ranges.iter().any(|&(is_ff, base, stride, num)| {
                let (first, last) = span(VarOffset::new(is_ff, base), stride, num);
                stored.range(first..=last).next().is_some()
                    || stored_spans.iter().any(|(a, b)| *a <= last && first <= *b)
            });
            if overwritten {
                *expr = snapshot_expression(context, expr.clone());
            }
        }
        // Nothing in the event reads the next value of a register.
        if next_slot && !context.in_initial {
            continue;
        }
        stored.entry(first).or_default().push(select);
        if first != last {
            stored.entry(last).or_default().push(select);
            stored_spans.push((first, last));
        }
    }
}

fn conv_assign_statements(
    context: &mut Context,
    src: &air::AssignStatement,
) -> Result<Vec<sir::Statement>, SimulatorError> {
    let [dst] = src.dst.as_slice() else {
        return conv_assign_statements_inner(context, src);
    };
    if !string::is_var(context, &dst.id) {
        // A non-string destination reads a string as bits.
        return conv_assign_statements_inner(context, src);
    }

    // A runtime `string` destination stores the handle of the string it is
    // given (the analyzer rejects anything else).
    string::check_dst(
        &dst.comptime.r#type,
        &dst.select,
        "a bit operation",
        &dst.token,
    )?;
    if remaining_array_shape(context, &dst.id, &dst.index).is_none() {
        let expr = sir::Expression::conv_for(context, &src.expr, &dst.comptime.r#type)?;
        return Ok(vec![sir::Statement::conv_local_assignment(
            context,
            src,
            dst,
            Some(expr),
        )?]);
    }
    // A whole array of `string`s, copied element by element.
    let mut x = src.clone();
    x.expr = string::to_handle_expr(context, &src.expr)?;
    x.width = Some(crate::string_pool::HANDLE_WIDTH);
    conv_assign_statements_inner(context, &x)
}

fn conv_assign_statements_inner(
    context: &mut Context,
    src: &air::AssignStatement,
) -> Result<Vec<sir::Statement>, SimulatorError> {
    {
        let in_initial = context.in_initial;
        let in_comb = context.in_comb;

        // Array-shaped assignment (`assign out = arr;`, `s[0] = arr;`), which
        // the single-stmt conv path below can't address.
        if src.dst.len() == 1 {
            let dst0 = &src.dst[0];
            if let Some(dst_shape) = remaining_array_shape(context, &dst0.id, &dst0.index) {
                let total: usize = dst_shape.iter().map(|d| d.unwrap_or(1)).product();
                if let Some(elements) = array_slice_elements(context, &src.expr, None)? {
                    if elements.len() != total {
                        return Err(SimulatorError::unsupported_description(&src.token));
                    }
                    let mut result = Vec::with_capacity(total);
                    let elements = elements
                        .into_iter()
                        .map(|expr| snapshot_expression(context, expr))
                        .collect::<Vec<_>>();
                    let mut sampled_dst = dst0.clone();
                    snapshot_selectors(context, &mut sampled_dst.index.indices)?;
                    snapshot_selectors(context, &mut sampled_dst.select.0)?;
                    for (i, expr) in elements.into_iter().enumerate() {
                        let mut dst = sampled_dst.clone();
                        dst.index.append(&air::VarIndex::from_index(i, &dst_shape));
                        dst.comptime.r#type.array.clear();
                        let assign =
                            sir::Statement::conv_local_assignment(context, src, &dst, Some(expr))?;
                        result.push(assign);
                    }
                    return Ok(result);
                }

                if dst0.index.is_const()
                    && let air::Expression::Term(factor) = &src.expr
                    && let air::Factor::Variable(rhs_id, rhs_index, _, _) = factor.as_ref()
                    && rhs_index.is_const()
                    && let Some(rhs_shape) = remaining_array_shape(context, rhs_id, rhs_index)
                    && rhs_shape.iter().map(|d| d.unwrap_or(1)).product::<usize>() == total
                {
                    let mut result = Vec::with_capacity(total);
                    for i in 0..total {
                        let mut new_dst = dst0.clone();
                        new_dst
                            .index
                            .append(&air::VarIndex::from_index(i, &dst_shape));
                        let mut new_expr = src.expr.clone();
                        if let air::Expression::Term(ref mut fbox) = new_expr
                            && let air::Factor::Variable(_, vidx, _, _) = fbox.as_mut()
                        {
                            vidx.append(&air::VarIndex::from_index(i, &rhs_shape));
                        }
                        let element_assign = air::AssignStatement {
                            hier_dst: None,
                            dst: vec![new_dst],
                            width: src.width,
                            expr: new_expr,
                            token: src.token,
                        };
                        let sir: sir::AssignStatement = Conv::conv(context, &element_assign)?;
                        result.push(sir::Statement::Assign(sir));
                    }
                    return Ok(result);
                }

                // The unsized all-bit fill (`arr = '0;`).  It carries no
                // width of its own -- the sentinel is a zero-width value --
                // so SystemVerilog replicates it into every element, and the
                // single-statement path below, which needs one destination
                // shape to size it against, declines the design instead.
                if dst0.index.is_const()
                    && dst0.select.is_empty()
                    && let air::Expression::Term(factor) = &src.expr
                    && let air::Factor::Value(comptime) = factor.as_ref()
                    && comptime.r#type.array.is_empty()
                    && matches!(&comptime.value, ValueVariant::Numeric(v) if v.width() == 0)
                {
                    let mut result = Vec::with_capacity(total);
                    for i in 0..total {
                        let mut new_dst = dst0.clone();
                        new_dst
                            .index
                            .append(&air::VarIndex::from_index(i, &dst_shape));
                        let element_assign = air::AssignStatement {
                            hier_dst: None,
                            dst: vec![new_dst],
                            width: src.width,
                            expr: src.expr.clone(),
                            token: src.token,
                        };
                        let sir: sir::AssignStatement = Conv::conv(context, &element_assign)?;
                        result.push(sir::Statement::Assign(sir));
                    }
                    return Ok(result);
                }

                // A const array on the RHS (`s = pk::TBL;`).
                if dst0.index.is_const()
                    && dst0.select.is_empty()
                    && let Some((comptime, values)) = const_array_operand(&src.expr)
                {
                    if values.len() != total {
                        return Err(SimulatorError::unsupported_description(&src.token));
                    }
                    let mut element_comptime = comptime.clone();
                    element_comptime.r#type.array.clear();

                    let mut result = Vec::with_capacity(total);
                    for (i, value) in values.iter().enumerate() {
                        let mut new_dst = dst0.clone();
                        new_dst
                            .index
                            .append(&air::VarIndex::from_index(i, &dst_shape));
                        let mut element_comptime = element_comptime.clone();
                        element_comptime.value = ValueVariant::Numeric(value.clone());
                        let element_assign = air::AssignStatement {
                            hier_dst: None,
                            dst: vec![new_dst],
                            width: src.width,
                            expr: air::Expression::Term(Box::new(air::Factor::Value(
                                element_comptime,
                            ))),
                            token: src.token,
                        };
                        let sir: sir::AssignStatement = Conv::conv(context, &element_assign)?;
                        result.push(sir::Statement::Assign(sir));
                    }
                    return Ok(result);
                }

                // An array-returning call on the RHS (`state = round(state);`).
                // Inlined once: re-converting the call per element would
                // inline the body N times.
                if dst0.index.is_const()
                    && dst0.select.is_empty()
                    && let air::Expression::Term(factor) = &src.expr
                    && let air::Factor::FunctionCall(call) = factor.as_ref()
                {
                    let ret_offsets = inline_function_call(context, call)?;
                    let expr_context: sir::ExpressionContext = (&call.comptime.expr_context).into();
                    let ret_width = call
                        .comptime
                        .r#type
                        .total_width()
                        .ok_or_else(|| SimulatorError::unsupported_description(&src.token))?;
                    let (elements, dst_width, dims) = {
                        let scope = context.scope();
                        let meta = scope.variable_meta.get(&dst0.id).unwrap();
                        (
                            meta.elements.clone(),
                            meta.width,
                            meta.r#type.array.as_slice().to_vec(),
                        )
                    };
                    // An empty index prefix resolves to 0, so a bare dst needs
                    // no special case here.
                    let base = dst0
                        .index
                        .eval_value(&mut context.scope().analyzer_context)
                        .and_then(|v| partial_index_base(&dims, &v, total, elements.len()));
                    let Some(base) = base else {
                        return Err(SimulatorError::unsupported_description(&src.token));
                    };
                    if ret_offsets.len() != total {
                        return Err(SimulatorError::unsupported_description(&src.token));
                    }

                    let mut result = Vec::with_capacity(total);
                    for (element, ret_offset) in
                        elements[base..base + total].iter().zip(ret_offsets)
                    {
                        let current_offset = element.current_offset();
                        let comb_direct = element.is_ff() && in_comb && !in_initial;
                        let dst = if element.is_ff() {
                            if in_initial || comb_direct {
                                VarOffset::Ff(current_offset)
                            } else {
                                VarOffset::Ff(element.next_offset)
                            }
                        } else {
                            VarOffset::Comb(current_offset)
                        };
                        result.push(sir::Statement::Assign(sir::AssignStatement {
                            dst,
                            dst_width,
                            select: None,
                            dynamic_select: None,
                            rhs_select: None,
                            expr: sir::Expression::Variable {
                                var_offset: ret_offset,
                                select: None,
                                dynamic_select: None,
                                width: ret_width,
                                var_full_width: ret_width,
                                expr_context,
                            },
                            dst_ff_current_offset: current_offset,
                            comb_direct,
                            token: src.token,
                        }));
                    }
                    return Ok(result);
                }
            }
        }

        // A hierarchical destination carries no local variable, so `dst` is
        // empty; the branches around this one guard on its length for the same
        // reason.
        if matches!(src.expr, air::Expression::ArrayLiteral(..)) && src.dst.len() == 1 {
            let dst = &src.dst[0];
            let scope = context.scope();
            let meta = scope.variable_meta.get(&dst.id).unwrap();
            let dst_type = meta.r#type.clone();
            let mut expr_clone = src.expr.clone();

            let array_exprs = eval_array_literal(
                &mut scope.analyzer_context,
                Some(&dst_type.array),
                Some(dst_type.width()),
                dst_type.kind.width().unwrap_or(1),
                &mut expr_clone,
            )
            .unwrap()
            .unwrap();

            let mut result = Vec::new();
            for array_expr in array_exprs {
                let index = array_expr.to_var_index();
                let select = array_expr.to_var_select();
                let mut new_dst = dst.clone();
                new_dst.index.append(&index);
                new_dst.select = select;

                let element_assign = air::AssignStatement {
                    hier_dst: None,
                    dst: vec![new_dst],
                    width: src.width,
                    expr: array_expr.expr,
                    token: src.token,
                };
                let sir: sir::AssignStatement = Conv::conv(context, &element_assign)?;
                result.push(sir::Statement::Assign(sir));
            }
            return Ok(result);
        }

        if src.dst.len() <= 1 {
            let stmt: sir::Statement = Conv::conv(context, src)?;
            return Ok(vec![stmt]);
        }

        // Each destination takes a window of its type's width, which for a
        // `string` is the nominal 1 bit, not the text.
        if let Some(dst) = src.dst.iter().find(|x| x.comptime.r#type.is_string()) {
            return Err(SimulatorError::unsupported_string(
                "a concatenation destination",
                &dst.token,
            ));
        }

        let mut expr: sir::Expression = Conv::conv(context, &src.expr)?;
        // Size before the windows slice the RHS: a width-0 sentinel would
        // slice as zero, and an unsized signed literal would leave the high
        // windows reading zero instead of sign bits.
        let width = src.width.unwrap();
        size_literal_rhs(&mut expr, None, None, width);
        // The store of a window extends no further than that window.
        if expr.store_sign_extend_from(width).is_some() {
            expr = sir::Expression::Resize {
                x: Box::new(expr),
                width,
                sign_extend: true,
                expr_context: sir::ExpressionContext {
                    width,
                    signed: false,
                },
            };
        }

        let mut result = Vec::new();
        let mut remaining = width;

        for dst in &src.dst {
            let id = dst.id;
            let (
                select,
                need_dynamic,
                const_index,
                width_shape,
                kind_width,
                index_is_absolute_bits,
            ) = {
                let scope = context.scope();
                let meta = scope.variable_meta.get(&id).unwrap();

                let need_dynamic = packed_select_needs_dynamic(
                    &dst.select,
                    meta.r#type.width(),
                    &mut scope.analyzer_context,
                );

                let select = if !dst.select.is_empty() && !need_dynamic {
                    dst.select
                        .eval_value(&mut scope.analyzer_context, &dst.comptime.r#type, false)
                } else {
                    None
                };
                let const_index = if dst.index.is_const() {
                    dst.index.eval_value(&mut scope.analyzer_context)
                } else {
                    None
                };
                let width_shape = meta.r#type.width().clone();
                let kind_width = meta.r#type.kind.width().unwrap_or(1);
                let index_is_absolute_bits = !meta.r#type.kind.is_enum();
                (
                    select,
                    need_dynamic,
                    const_index,
                    width_shape,
                    kind_width,
                    index_is_absolute_bits,
                )
            };

            let dynamic_select = if need_dynamic {
                Some(build_dynamic_write_select(
                    context,
                    &width_shape,
                    &dst.select,
                    kind_width,
                    index_is_absolute_bits,
                )?)
            } else {
                None
            };

            let dst_elem_width = if let Some(d) = &dynamic_select {
                d.window
            } else if let Some((beg, end)) = select {
                beg - end + 1
            } else {
                dst.comptime.r#type.total_width().unwrap()
            };

            let window = msb_first_window(&mut remaining, dst_elem_width);
            let (dst_expr, rhs_select) = narrow_destructure_rhs(&expr, window)
                .unwrap_or_else(|| (expr.clone(), Some(window)));

            let scope = context.scope();
            let meta = scope.variable_meta.get(&id).unwrap();
            if let Some(idx_vals) = const_index {
                let index = meta.r#type.array.calc_index(&idx_vals).unwrap();
                let element = &meta.elements[index];
                let is_ff = element.is_ff();
                let dst_width = meta.width;
                // FF assignment writes to next; an initial block and a
                // combinational one write to current.  See `comb_direct`.
                let comb_direct = is_ff && in_comb && !in_initial;
                let dst_var = if is_ff {
                    if in_initial || comb_direct {
                        VarOffset::Ff(element.current_offset())
                    } else {
                        VarOffset::Ff(element.next_offset)
                    }
                } else {
                    VarOffset::Comb(element.current_offset())
                };

                result.push(sir::Statement::Assign(sir::AssignStatement {
                    dst: dst_var,
                    dst_width,
                    select,
                    dynamic_select: dynamic_select.map(Box::new),
                    rhs_select,
                    expr: dst_expr,
                    dst_ff_current_offset: element.current_offset(),
                    comb_direct,
                    token: src.token,
                }));
            } else {
                let array_shape = meta.r#type.array.clone();
                let dyn_info = meta
                    .dynamic_index_info()
                    .ok_or_else(|| SimulatorError::unsupported_description(&src.token))?;
                let num_elements = meta.elements.len();
                let (base_current, base_next, stride, is_ff) = dyn_info;
                // FF assignment writes to next; an initial block and a
                // combinational one write to current.  See `comb_direct`.
                let comb_direct = is_ff && in_comb && !in_initial;
                let dst_base = if is_ff {
                    if in_initial || comb_direct {
                        VarOffset::Ff(base_current)
                    } else {
                        VarOffset::Ff(base_next)
                    }
                } else {
                    VarOffset::Comb(base_current)
                };
                let dst_width = meta.width;

                let index_sir = build_linear_index_expr(context, &array_shape, &dst.index)?;

                result.push(sir::Statement::AssignDynamic(Box::new(
                    sir::AssignDynamicStatement {
                        dst_base,
                        dst_stride: stride,
                        dst_num_elements: num_elements,
                        dst_index_expr: index_sir,
                        dst_width,
                        select,
                        dynamic_select: dynamic_select.map(Box::new),
                        rhs_select,
                        expr: dst_expr,
                        dst_ff_current_base_offset: base_current,
                        comb_direct,
                    },
                )));
            }
        }
        Ok(result)
    }
}

/// Initial writes mirror to a distinct next slot only when the layout has one.
fn append_ff_next_copies(
    scope: &mut crate::ir::convert::context::ScopeContext,
    stmts: &mut Vec<sir::Statement>,
) {
    let mut extras = Vec::new();
    for s in stmts.iter() {
        match s {
            sir::Statement::Assign(a) if a.dst.is_ff() => {
                if let Some(offset) = scope.ff_shadow_offset(a.dst_ff_current_offset) {
                    extras.push(sir::Statement::Assign(sir::AssignStatement {
                        dst: VarOffset::Ff(offset),
                        ..a.clone()
                    }));
                }
            }
            sir::Statement::AssignDynamic(a) if a.dst_base.is_ff() => {
                if let Some(offset) = scope.ff_shadow_offset(a.dst_ff_current_base_offset) {
                    extras.push(sir::Statement::AssignDynamic(Box::new(
                        sir::AssignDynamicStatement {
                            dst_base: VarOffset::Ff(offset),
                            ..(**a).clone()
                        },
                    )));
                }
            }
            _ => {}
        }
    }
    stmts.extend(extras);
}

/// MSB-first concat-destructure window: take `elem_width` bits off the
/// top of the `remaining` unassigned RHS bits, as an inclusive (msb, lsb)
/// rhs_select window.
pub(crate) fn msb_first_window(remaining: &mut usize, elem_width: usize) -> (usize, usize) {
    *remaining -= elem_width;
    (*remaining + elem_width - 1, *remaining)
}

/// Narrows a destructured concatenation to the parts under `(hi, lo)`, so each
/// destination stops rebuilding the whole of it. A window above the
/// concatenation gets `None`: only the whole source zero-extends.
fn narrow_destructure_rhs(
    expr: &sir::Expression,
    (hi, lo): (usize, usize),
) -> Option<(sir::Expression, Option<(usize, usize)>)> {
    let sir::Expression::Concatenation {
        elements,
        expr_context,
        ..
    } = expr
    else {
        return None;
    };
    let total: usize = elements.iter().map(|(_, r, w)| r * w).sum();
    if expr_context.signed || hi < lo || hi >= total {
        return None;
    }
    let mut lsb = 0usize;
    let mut first = None;
    let mut last = None;
    for (i, (_, repeat, elem_width)) in elements.iter().enumerate().rev() {
        let width = repeat * elem_width;
        if width == 0 {
            continue;
        }
        let msb = lsb + width - 1;
        if msb >= lo && lsb <= hi {
            if first.is_none() {
                first = Some((i, lsb));
            }
            last = Some(i);
        }
        lsb += width;
    }
    let ((lo_idx, base), hi_idx) = (first?, last?);
    if hi_idx == 0 && lo_idx == elements.len() - 1 {
        return None;
    }
    let (rel_hi, rel_lo) = (hi - base, lo - base);
    if hi_idx == lo_idx {
        let (elem, repeat, elem_width) = &elements[lo_idx];
        if *repeat == 1
            && let sir::Expression::Variable {
                var_offset,
                select,
                dynamic_select: None,
                width,
                var_full_width,
                ..
            } = elem.as_ref()
            && *width == *elem_width
        {
            let sel_lo = select.map_or(0, |(_, l)| l);
            let w = rel_hi - rel_lo + 1;
            return Some((
                sir::Expression::Variable {
                    var_offset: *var_offset,
                    select: Some((sel_lo + rel_hi, sel_lo + rel_lo)),
                    dynamic_select: None,
                    width: w,
                    var_full_width: *var_full_width,
                    expr_context: sir::ExpressionContext {
                        width: w,
                        signed: false,
                    },
                },
                None,
            ));
        }
    }
    let part = &elements[hi_idx..=lo_idx];
    let width = part.iter().map(|(_, r, w)| r * w).sum();
    Some((
        sir::Expression::Concatenation {
            elements: part.to_vec(),
            width,
            expr_context: sir::ExpressionContext {
                width,
                signed: false,
            },
        },
        Some((rel_hi, rel_lo)),
    ))
}

impl Conv<&air::AssignStatement> for sir::Statement {
    fn conv(context: &mut Context, src: &air::AssignStatement) -> Result<Self, SimulatorError> {
        // A child-instance destination has no offset yet — the instance tree is
        // not assembled at conv time — so it travels as a path.
        if let Some(hier) = &src.hier_dst {
            string::check_dst(
                &hier.comptime.r#type,
                &hier.select,
                "a hierarchical reference",
                &hier.token,
            )?;
            // An array literal is lowered per element against the destination's
            // shape, which a hierarchical path does not carry at conv time.
            if matches!(src.expr, air::Expression::ArrayLiteral(..)) {
                return Err(SimulatorError::unsupported_description(&hier.token));
            }
            // A child's `string` takes the handle of the text it is given.
            let expr = sir::Expression::conv_for(context, &src.expr, &hier.comptime.r#type)?;
            return Ok(sir::Statement::HierAssign(Box::new(sir::HierAssign {
                inst_path: hier.inst_path.clone(),
                var_path: hier.var_path.clone(),
                index: hier.index.clone(),
                select: hier.select.clone(),
                expr,
                token: hier.token,
            })));
        }

        // TODO multiple dst
        Self::conv_local_assignment(context, src, &src.dst[0], None)
    }
}

impl sir::Statement {
    /// Aggregate lowering supplies an already sampled RHS for each projected
    /// destination. Keep address handling and FF mirroring on the scalar path.
    fn conv_local_assignment(
        context: &mut Context,
        src: &air::AssignStatement,
        dst: &air::AssignDestination,
        rhs: Option<sir::Expression>,
    ) -> Result<Self, SimulatorError> {
        let id = dst.id;
        let in_initial = context.in_initial;
        let in_comb = context.in_comb;

        if !in_initial
            && src.dst.len() == 1
            && let Some(row_type) = packed_range_row_type(context, id, &dst.select)
        {
            let mut expr = match rhs {
                Some(expr) => expr,
                None => Conv::conv(context, &src.expr)?,
            };
            let width = src.width.unwrap_or(expr.width());
            size_literal_rhs(&mut expr, None, Some(width), width);
            let expr = snapshot_expression(context, expr);
            let meta = context.scope().variable_meta.get(&id).unwrap().clone();
            let dynamic_select =
                build_packed_range_select(context, &dst.select, meta.r#type.width(), &row_type)?;
            let element = &meta.elements[0];
            let comb_direct = element.is_ff() && in_comb && !in_initial;
            let offset = if element.is_ff() && !in_initial && !comb_direct {
                VarOffset::Ff(element.next_offset)
            } else {
                element.current
            };
            return Ok(sir::Statement::Assign(sir::AssignStatement {
                dst: offset,
                dst_width: meta.width,
                select: None,
                dynamic_select: Some(Box::new(dynamic_select)),
                rhs_select: None,
                expr,
                dst_ff_current_offset: element.current_offset(),
                comb_direct,
                token: src.token,
            }));
        }

        let (
            select,
            dst_width,
            const_index,
            need_dynamic_select,
            width_shape,
            kind_width,
            index_is_absolute_bits,
        ) = {
            let scope = context.scope();
            let meta = scope.variable_meta.get(&id).unwrap();
            let need_dynamic = packed_select_needs_dynamic(
                &dst.select,
                meta.r#type.width(),
                &mut scope.analyzer_context,
            );
            let select = if !dst.select.is_empty() && !need_dynamic {
                dst.select
                    .eval_value(&mut scope.analyzer_context, &dst.comptime.r#type, false)
            } else {
                None
            };
            let dst_width = meta.width;
            let const_index = if dst.index.is_const() {
                dst.index.eval_value(&mut scope.analyzer_context)
            } else {
                None
            };
            let select = if need_dynamic { None } else { select };
            let width_shape = meta.r#type.width().clone();
            let kind_width = meta.r#type.kind.width().unwrap_or(1);
            let index_is_absolute_bits = !meta.r#type.kind.is_enum();
            (
                select,
                dst_width,
                const_index,
                need_dynamic,
                width_shape,
                kind_width,
                index_is_absolute_bits,
            )
        };

        // A constant select can name bits the destination does not have: the
        // bounds check does not unroll the `for` the simulator unrolls.  The
        // interpreter's `Value::assign` masks to the width on its own, but the
        // compiling backends shift by the window's position, which wraps once
        // it passes the register and lands on bits that do exist.
        let top = dst.select.2.map_or(dst_width, |limit| limit.min(dst_width));
        let select = match select {
            Some((beg, end)) if beg >= top => {
                let Some(clipped) = clip_select_to_width(beg, end, top) else {
                    return Ok(sir::Statement::SequentialBlock(Vec::new()));
                };
                Some(clipped)
            }
            select => select,
        };

        let dynamic_select = if need_dynamic_select {
            Some(build_dynamic_write_select(
                context,
                &width_shape,
                &dst.select,
                kind_width,
                index_is_absolute_bits,
            )?)
        } else {
            None
        };

        if let Some(idx_vals) = const_index {
            let scope = context.scope();
            let meta = scope.variable_meta.get(&id).unwrap();
            let index = meta
                .r#type
                .array
                .calc_index(&idx_vals)
                .ok_or_else(|| SimulatorError::unsupported_description(&dst.token))?;
            let element = &meta.elements[index];
            let is_ff = element.is_ff();
            let current_offset = element.current_offset();
            let next_offset = element.next_offset;
            // FF assignment writes to next; an initial block and a
            // combinational one write to current.  See `comb_direct`.
            let comb_direct = is_ff && in_comb && !in_initial;
            let dst = if is_ff {
                if in_initial || comb_direct {
                    VarOffset::Ff(current_offset)
                } else {
                    VarOffset::Ff(next_offset)
                }
            } else {
                VarOffset::Comb(current_offset)
            };

            let mut expr = match rhs {
                Some(expr) => expr,
                None => Conv::conv(context, &src.expr)?,
            };
            size_literal_rhs(
                &mut expr,
                select,
                dynamic_select.as_ref().map(|d| d.window),
                dst_width,
            );

            // A dual-slot element's `always_ff` read-modify-write reads the
            // NEXT slot and logs the WHOLE word, so without the same bits
            // there the commit carries a stale copy of them back over the
            // current slot.  The mirror is `comb_direct` too: it stores and
            // logs nothing.
            if comb_direct && next_offset != current_offset {
                context
                    .comb_ff_mirror
                    .push(sir::Statement::Assign(sir::AssignStatement {
                        dst: VarOffset::Ff(next_offset),
                        dst_width,
                        select,
                        dynamic_select: dynamic_select.clone().map(Box::new),
                        rhs_select: None,
                        expr: expr.clone(),
                        dst_ff_current_offset: current_offset,
                        comb_direct: true,
                        token: src.token,
                    }));
            }

            Ok(sir::Statement::Assign(sir::AssignStatement {
                dst,
                dst_width,
                select,
                dynamic_select: dynamic_select.map(Box::new),
                rhs_select: None,
                expr,
                dst_ff_current_offset: current_offset,
                comb_direct,
                token: src.token,
            }))
        } else {
            // Dynamic index
            let scope = context.scope();
            let meta = scope.variable_meta.get(&id).unwrap();
            let array_shape = meta.r#type.array.clone();
            let dyn_info = meta
                .dynamic_index_info()
                .ok_or_else(|| SimulatorError::unsupported_description(&src.token))?;
            let num_elements = meta.elements.len();
            let (base_current, base_next, stride, is_ff) = dyn_info;
            // FF assignment writes to next; an initial block and a
            // combinational one write to current.  See `comb_direct`.
            let comb_direct = is_ff && in_comb && !in_initial;
            let dst_base = if is_ff {
                if in_initial || comb_direct {
                    VarOffset::Ff(base_current)
                } else {
                    VarOffset::Ff(base_next)
                }
            } else {
                VarOffset::Comb(base_current)
            };

            let index_sir = build_linear_index_expr(context, &array_shape, &dst.index)?;
            let mut expr = match rhs {
                Some(expr) => expr,
                None => Conv::conv(context, &src.expr)?,
            };
            size_literal_rhs(
                &mut expr,
                select,
                dynamic_select.as_ref().map(|d| d.window),
                dst_width,
            );

            Ok(sir::Statement::AssignDynamic(Box::new(
                sir::AssignDynamicStatement {
                    dst_base,
                    dst_stride: stride,
                    dst_num_elements: num_elements,
                    dst_index_expr: index_sir,
                    dst_width,
                    select,
                    dynamic_select: dynamic_select.map(Box::new),
                    rhs_select: None,
                    expr,
                    dst_ff_current_base_offset: base_current,
                    comb_direct,
                },
            )))
        }
    }
}

impl Conv<&air::AssignStatement> for sir::AssignStatement {
    fn conv(context: &mut Context, src: &air::AssignStatement) -> Result<Self, SimulatorError> {
        let in_initial = context.in_initial;
        let in_comb = context.in_comb;

        // TODO multiple dst
        let dst = &src.dst[0];
        let id = dst.id;

        let (
            _index,
            select,
            is_ff,
            current_offset,
            next_offset,
            dst_width,
            need_dynamic_select,
            width_shape,
            kind_width,
            index_is_absolute_bits,
        ) = {
            let scope = context.scope();
            let unsupported = || SimulatorError::unsupported_description(&dst.token);
            let meta = scope.variable_meta.get(&id).ok_or_else(unsupported)?;

            let index = dst
                .index
                .eval_value(&mut scope.analyzer_context)
                .ok_or_else(unsupported)?;
            let index = meta
                .r#type
                .array
                .calc_index(&index)
                .ok_or_else(unsupported)?;

            let need_dynamic = packed_select_needs_dynamic(
                &dst.select,
                meta.r#type.width(),
                &mut scope.analyzer_context,
            );

            let select = if !dst.select.is_empty() && !need_dynamic {
                dst.select
                    .eval_value(&mut scope.analyzer_context, &dst.comptime.r#type, false)
            } else {
                None
            };

            let element = &meta.elements[index];
            let is_ff = element.is_ff();
            let current_offset = element.current_offset();
            let next_offset = element.next_offset;
            let dst_width = meta.width;
            let select = if need_dynamic { None } else { select };
            let width_shape = meta.r#type.width().clone();
            let kind_width = meta.r#type.kind.width().unwrap_or(1);
            let index_is_absolute_bits = !meta.r#type.kind.is_enum();
            (
                index,
                select,
                is_ff,
                current_offset,
                next_offset,
                dst_width,
                need_dynamic,
                width_shape,
                kind_width,
                index_is_absolute_bits,
            )
        };

        let dynamic_select = if need_dynamic_select {
            Some(build_dynamic_write_select(
                context,
                &width_shape,
                &dst.select,
                kind_width,
                index_is_absolute_bits,
            )?)
        } else {
            None
        };

        // FF assignment writes to next; an initial block and a combinational
        // one write to current.  See `comb_direct`.
        let comb_direct = is_ff && in_comb && !in_initial;
        let dst_var = if is_ff {
            if in_initial || comb_direct {
                VarOffset::Ff(current_offset)
            } else {
                VarOffset::Ff(next_offset)
            }
        } else {
            VarOffset::Comb(current_offset)
        };

        let mut expr: sir::Expression = Conv::conv(context, &src.expr)?;
        size_literal_rhs(
            &mut expr,
            select,
            dynamic_select.as_ref().map(|d| d.window),
            dst_width,
        );

        Ok(sir::AssignStatement {
            dst: dst_var,
            dst_width,
            select,
            dynamic_select: dynamic_select.map(Box::new),
            rhs_select: None,
            expr,
            dst_ff_current_offset: current_offset,
            comb_direct,
            token: src.token,
        })
    }
}

impl Conv<&air::IfStatement> for sir::IfStatement {
    fn conv(context: &mut Context, src: &air::IfStatement) -> Result<Self, SimulatorError> {
        let cond: sir::Expression = Conv::conv(context, &src.cond)?;

        // A function call in the condition inlined its body into
        // `pending_statements` (these compute the condition). Capture it so the
        // per-statement drain below can't pull it into a branch, past the
        // condition read — `if f(x) {…}` would then read an uninitialised return
        // slot and never take. Restored before the `if`.
        let cond_pending = std::mem::take(&mut context.pending_statements);

        let mut true_side = vec![];
        for x in &src.true_side {
            let stmts: Vec<sir::Statement> = Conv::conv(context, x)?;
            true_side.extend(stmts);
        }

        let mut false_side = vec![];
        for x in &src.false_side {
            let stmts: Vec<sir::Statement> = Conv::conv(context, x)?;
            false_side.extend(stmts);
        }

        // Branch conversions drain their own per-statement pending, so anything
        // left now belongs after the condition's: keep condition-pending first.
        let mut pending = cond_pending;
        pending.append(&mut context.pending_statements);
        context.pending_statements = pending;

        Ok(sir::IfStatement {
            cond: Some(cond),
            true_side,
            false_side,
        })
    }
}

impl Conv<&air::IfResetStatement> for sir::IfStatement {
    fn conv(context: &mut Context, src: &air::IfResetStatement) -> Result<Self, SimulatorError> {
        let mut true_side = vec![];
        for x in &src.true_side {
            let stmts: Vec<sir::Statement> = Conv::conv(context, x)?;
            true_side.extend(stmts);
        }

        let mut false_side = vec![];
        for x in &src.false_side {
            let stmts: Vec<sir::Statement> = Conv::conv(context, x)?;
            false_side.extend(stmts);
        }

        Ok(sir::IfStatement {
            cond: None,
            true_side,
            false_side,
        })
    }
}

impl Conv<&FunctionCall> for Vec<sir::Statement> {
    fn conv(context: &mut Context, src: &FunctionCall) -> Result<Self, SimulatorError> {
        let mut result = Vec::new();

        // Clone to avoid borrow conflict with context
        let unsupported = || SimulatorError::unsupported_description(&src.comptime.token);
        let body = context
            .scope()
            .analyzer_context
            .functions
            .get(&src.id)
            .ok_or_else(unsupported)?
            .get_function(src.index.as_deref().unwrap_or(&[]))
            .ok_or_else(unsupported)?;

        for (var_path, expr) in &src.inputs {
            let arg_var_id = body.arg_map.get(var_path).unwrap();

            let arg_meta_clone = context.scope().variable_meta.get(arg_var_id).cloned();
            // Array literals need the formal argument shape before their elements
            // can be converted into scalar simulator expressions.
            if let Some(arg_meta) = arg_meta_clone.as_ref()
                && matches!(expr, air::Expression::ArrayLiteral(..))
            {
                let mut expr = expr.clone();
                let array_exprs = eval_array_literal(
                    &mut context.scope().analyzer_context,
                    Some(&arg_meta.r#type.array),
                    Some(arg_meta.r#type.width()),
                    arg_meta.r#type.kind.width().unwrap_or(1),
                    &mut expr,
                )
                .map_err(|_| SimulatorError::unsupported_description(&src.comptime.token))?
                .ok_or_else(|| SimulatorError::unsupported_description(&src.comptime.token))?;

                for array_expr in array_exprs {
                    let arg_index = arg_meta
                        .r#type
                        .array
                        .calc_index(&array_expr.index)
                        .ok_or_else(|| {
                            SimulatorError::unsupported_description(&src.comptime.token)
                        })?;
                    let select = if array_expr.select.is_empty() {
                        None
                    } else {
                        Some(
                            array_expr
                                .to_var_select()
                                .eval_value(
                                    &mut context.scope().analyzer_context,
                                    &arg_meta.r#type,
                                    false,
                                )
                                .ok_or_else(|| {
                                    SimulatorError::unsupported_description(&src.comptime.token)
                                })?,
                        )
                    };
                    let mut sir_expr: sir::Expression = Conv::conv(context, &array_expr.expr)?;
                    size_literal_rhs(&mut sir_expr, select, None, arg_meta.width);
                    let arg_element = &arg_meta.elements[arg_index];
                    result.push(sir::Statement::Assign(sir::AssignStatement {
                        dst: arg_element.current,
                        dst_width: arg_meta.width,
                        select,
                        dynamic_select: None,
                        rhs_select: None,
                        expr: sir_expr,
                        dst_ff_current_offset: 0,
                        comb_direct: false,
                        token: TokenRange::default(),
                    }));
                }
                continue;
            }

            if let Some(arg_meta) = arg_meta_clone.as_ref()
                && let Some(elements) = array_slice_elements(context, expr, None)?
            {
                if elements.len() != arg_meta.elements.len() {
                    return Err(SimulatorError::unsupported_description(&src.comptime.token));
                }
                result.append(&mut context.pending_statements);
                for (element, mut expr) in arg_meta.elements.iter().zip(elements) {
                    size_literal_rhs(&mut expr, None, None, arg_meta.width);
                    result.push(sir::Statement::Assign(sir::AssignStatement {
                        dst: element.current,
                        dst_width: arg_meta.width,
                        select: None,
                        dynamic_select: None,
                        rhs_select: None,
                        expr,
                        dst_ff_current_offset: 0,
                        comb_direct: false,
                        token: src.comptime.token,
                    }));
                }
                continue;
            }

            // Array argument fed by a const array (`f(pk::TBL)`).
            if let Some(arg_meta) = arg_meta_clone.as_ref()
                && let Some(exprs) =
                    const_array_element_exprs(context, expr, None, arg_meta.elements.len())?
            {
                for (arg_element, expr) in arg_meta.elements.iter().zip(exprs) {
                    result.push(sir::Statement::Assign(sir::AssignStatement {
                        dst: arg_element.current,
                        dst_width: arg_meta.width,
                        select: None,
                        dynamic_select: None,
                        rhs_select: None,
                        expr,
                        dst_ff_current_offset: 0, // not FF
                        comb_direct: false,
                        token: TokenRange::default(),
                    }));
                }
                continue;
            }

            // Array argument fed by a bare or constant partial-index
            // variable (`arr` or `arr[0]`): copy per-element. The generic
            // path treats the argument as a scalar and panics at
            // `calc_index().unwrap()` on a whole-array reference.
            if let Some(arg_meta) = arg_meta_clone.as_ref()
                && arg_meta.elements.len() > 1
                && let air::Expression::Term(factor) = expr
                && let air::Factor::Variable(parent_id, index, select, _) = factor.as_ref()
                && select.is_empty()
            {
                let parent_scope = context.scope();
                if let Some(parent_meta) = parent_scope.variable_meta.get(parent_id).cloned() {
                    let base_index = if index.indices.is_empty() {
                        Some(0)
                    } else if let Some(idx_vals) =
                        index.eval_value(&mut parent_scope.analyzer_context)
                    {
                        partial_index_base(
                            parent_meta.r#type.array.as_slice(),
                            &idx_vals,
                            arg_meta.elements.len(),
                            parent_meta.elements.len(),
                        )
                    } else {
                        None
                    };

                    if let Some(base) = base_index {
                        for i in 0..arg_meta.elements.len() {
                            let arg_element = &arg_meta.elements[i];
                            let parent_element = &parent_meta.elements[base + i];
                            let parent_expr = sir::Expression::Variable {
                                var_offset: parent_element.current,
                                select: None,
                                dynamic_select: None,
                                width: arg_meta.width,
                                var_full_width: arg_meta.width,
                                expr_context: sir::ExpressionContext {
                                    width: arg_meta.width,
                                    signed: false,
                                },
                            };
                            result.push(sir::Statement::Assign(sir::AssignStatement {
                                dst: arg_element.current,
                                dst_width: arg_meta.width,
                                select: None,
                                dynamic_select: None,
                                rhs_select: None,
                                expr: parent_expr,
                                dst_ff_current_offset: 0, // not FF
                                comb_direct: false,
                                token: TokenRange::default(),
                            }));
                        }
                        continue;
                    }
                }
            }

            // A `string` argument takes the handle of the text it is given.
            let mut sir_expr: sir::Expression = match &arg_meta_clone {
                Some(meta) => sir::Expression::conv_for(context, expr, &meta.r#type)?,
                None => Conv::conv(context, expr)?,
            };
            let scope = context.scope();
            let meta = scope.variable_meta.get(arg_var_id).unwrap();
            let element = &meta.elements[0];
            // No assignment statement here to size the literal.
            size_literal_rhs(&mut sir_expr, None, None, meta.width);
            result.push(sir::Statement::Assign(sir::AssignStatement {
                dst: element.current,
                dst_width: meta.width,
                select: None,
                dynamic_select: None,
                rhs_select: None,
                expr: sir_expr,
                dst_ff_current_offset: 0, // not FF
                comb_direct: false,
                token: TokenRange::default(),
            }));
        }

        // Drain pending statements from nested function calls in input expressions
        let mut pending = std::mem::take(&mut context.pending_statements);
        pending.append(&mut result);
        result = pending;

        // Only the BODY can recurse. An argument is evaluated at the call site
        // before the call happens, so `f(f(x))` is composition, not recursion --
        // guarding the argument conversion too rejected it, and rejected a
        // sibling call in an argument with it.
        if !context.expanding_functions.insert(src.id) {
            let name = context
                .scope()
                .analyzer_context
                .functions
                .get(&src.id)
                .unwrap()
                .name
                .to_string();
            return Err(SimulatorError::recursive_function(
                &name,
                &src.comptime.token,
            ));
        }

        for stmt in &body.statements {
            let stmts: Vec<sir::Statement> = Conv::conv(context, stmt)?;
            result.extend(stmts);
        }

        let (in_comb, in_initial) = (context.in_comb, context.in_initial);
        for (var_path, destinations) in &src.outputs {
            let arg_var_id = body.arg_map.get(var_path).unwrap();
            let scope = context.scope();
            let arg_meta = scope.variable_meta.get(arg_var_id).unwrap().clone();
            for dst in destinations {
                let scope = context.scope();
                let dst_meta = scope.variable_meta.get(&dst.id).unwrap();
                let dst_is_string = dst_meta.r#type.is_string();
                string::check_dst(&dst_meta.r#type, &dst.select, "a bit operation", &dst.token)?;
                // An array output binds a whole array or a constant partial
                // index (`o` / `o[i]`).
                let (first, last) = dst
                    .index
                    .eval_value(&mut scope.analyzer_context)
                    .and_then(|x| dst_meta.r#type.array.calc_range(&x))
                    .filter(|(beg, end)| end - beg + 1 == arg_meta.elements.len())
                    .ok_or_else(|| SimulatorError::unsupported_description(&dst.token))?;

                let select = if !dst.select.is_empty() {
                    dst.select
                        .eval_value(&mut scope.analyzer_context, &dst.comptime.r#type, false)
                } else {
                    None
                };

                for (arg_element, dst_index) in arg_meta.elements.iter().zip(first..=last) {
                    let dst_element = &dst_meta.elements[dst_index];
                    let arg_expr = sir::Expression::Variable {
                        var_offset: arg_element.current,
                        select: None,
                        dynamic_select: None,
                        width: arg_meta.width,
                        var_full_width: arg_meta.width,
                        expr_context: sir::ExpressionContext {
                            width: arg_meta.width,
                            signed: false,
                        },
                    };
                    // A `string` argument's handle moves into a `string`; a
                    // non-string reads it as the bytes of its text, at the
                    // width of the function's longest text for it.
                    let arg_expr = if arg_meta.r#type.is_string() {
                        string::cast(
                            arg_expr,
                            arg_meta.string_width,
                            dst_is_string,
                            "a bit operation",
                            &dst.token,
                            // No context of its own: the bytes' width.
                            sir::ExpressionContext {
                                width: 0,
                                signed: false,
                            },
                        )?
                    } else {
                        arg_expr
                    };

                    // Same slot choice as an assignment statement: a
                    // combinational write into FF storage has no NBA delay, so a
                    // later read in the same block (a loop's `break` test) sees it.
                    let is_ff = dst_element.is_ff();
                    let current_offset = dst_element.current_offset();
                    let next_offset = dst_element.next_offset;
                    let comb_direct = is_ff && in_comb && !in_initial;
                    let dst_var = if !is_ff {
                        VarOffset::Comb(current_offset)
                    } else if in_initial || comb_direct {
                        VarOffset::Ff(current_offset)
                    } else {
                        VarOffset::Ff(next_offset)
                    };

                    result.push(sir::Statement::Assign(sir::AssignStatement {
                        dst: dst_var,
                        dst_width: dst_meta.width,
                        select,
                        dynamic_select: None,
                        rhs_select: None,
                        expr: arg_expr.clone(),
                        dst_ff_current_offset: current_offset,
                        comb_direct,
                        token: TokenRange::default(),
                    }));
                    // As for an assignment, the next slot gets the value too: an
                    // `always_ff` read-modify-write reads it, and an initial value
                    // must survive the swap.
                    if (comb_direct || in_initial) && is_ff && next_offset != current_offset {
                        result.push(sir::Statement::Assign(sir::AssignStatement {
                            dst: VarOffset::Ff(next_offset),
                            dst_width: dst_meta.width,
                            select,
                            dynamic_select: None,
                            rhs_select: None,
                            expr: arg_expr.clone(),
                            dst_ff_current_offset: current_offset,
                            comb_direct,
                            token: TokenRange::default(),
                        }));
                    }
                }
            }
        }

        context.expanding_functions.remove(&src.id);
        Ok(result)
    }
}

/// Lowers a reference argument, describing each member for `port_desc`.
fn conv_component_ref(
    context: &mut Context,
    r: &air::ComponentRef,
) -> Result<sir::ComponentRef, SimulatorError> {
    use veryl_component_sys::{PortDesc, PortDescDir};

    let (kind, interface, modport) = match &r.modport {
        Some((interface, modport)) => (
            veryl_component_sys::VRL_REF_MODPORT,
            interface.clone(),
            modport.to_string(),
        ),
        None => (
            veryl_component_sys::VRL_REF_SIGNAL,
            String::new(),
            String::new(),
        ),
    };
    let mut members = Vec::with_capacity(r.members.len());
    for m in &r.members {
        let expr: sir::Expression = Conv::conv(context, &m.expr)?;
        let (dir, event_var) = match &m.role {
            air::ComponentRefRole::Input => (PortDescDir::Input, None),
            air::ComponentRefRole::Output(_) => (PortDescDir::Output, None),
            air::ComponentRefRole::Clock(id, element) => {
                (PortDescDir::Clock, Some((*id, *element)))
            }
            air::ComponentRefRole::Reset(id, element) => {
                (PortDescDir::Reset, Some((*id, *element)))
            }
        };
        // The component writes an output back into the storage `expr` reads.
        if dir == PortDescDir::Output
            && !matches!(
                expr,
                sir::Expression::Variable {
                    select: None,
                    dynamic_select: None,
                    ..
                }
            )
        {
            return Err(SimulatorError::unsupported_description(&m.token));
        }
        members.push(sir::ComponentRefMember {
            expr,
            event_var,
            desc: PortDesc {
                dir,
                width: m.width,
                dims: m.dims.clone(),
                unpacked_dims: vec![],
                path: m.path.clone(),
                member: m.member.map(|x| x.to_string()).unwrap_or_default(),
                interface: interface.clone(),
                modport: modport.clone(),
            },
        });
    }
    let token = r.members.first().map(|m| m.token).unwrap_or_default();
    Ok(sir::ComponentRef::Unbound {
        kind,
        members,
        token,
    })
}

#[cfg(test)]
mod narrow_destructure_rhs_tests {
    use super::narrow_destructure_rhs;
    use crate::ir::{VarOffset, sir};

    fn ctx(width: usize) -> sir::ExpressionContext {
        sir::ExpressionContext {
            width,
            signed: false,
        }
    }

    fn var(off: isize, width: usize) -> sir::Expression {
        sir::Expression::Variable {
            var_offset: VarOffset::Comb(off),
            select: None,
            dynamic_select: None,
            width,
            var_full_width: width,
            expr_context: ctx(width),
        }
    }

    /// `{a, b, c}` with a, b, c 40 bits each: c holds bits [39:0].
    fn concat3() -> sir::Expression {
        sir::Expression::Concatenation {
            elements: vec![
                (Box::new(var(0x10, 40)), 1, 40),
                (Box::new(var(0x20, 40)), 1, 40),
                (Box::new(var(0x30, 40)), 1, 40),
            ],
            width: 120,
            expr_context: ctx(120),
        }
    }

    #[test]
    fn a_window_inside_one_variable_becomes_its_select() {
        let (e, rhs_select) = narrow_destructure_rhs(&concat3(), (59, 45)).unwrap();
        assert_eq!(rhs_select, None);
        let sir::Expression::Variable {
            var_offset,
            select,
            width,
            ..
        } = e
        else {
            panic!("expected a variable, got {e:?}");
        };
        assert_eq!(
            (var_offset, select, width),
            (VarOffset::Comb(0x20), Some((19, 5)), 15)
        );
    }

    #[test]
    fn a_straddling_window_keeps_only_the_parts_it_reads() {
        let (e, rhs_select) = narrow_destructure_rhs(&concat3(), (99, 50)).unwrap();
        // a and b span bits [119:40]; the window rebases onto b's lsb.
        assert_eq!(rhs_select, Some((59, 10)));
        let sir::Expression::Concatenation {
            elements, width, ..
        } = e
        else {
            panic!("expected a concatenation, got {e:?}");
        };
        assert_eq!(width, 80);
        let offsets: Vec<_> = elements
            .iter()
            .map(|(x, _, _)| match x.as_ref() {
                sir::Expression::Variable { var_offset, .. } => *var_offset,
                other => panic!("unexpected part {other:?}"),
            })
            .collect();
        assert_eq!(offsets, vec![VarOffset::Comb(0x10), VarOffset::Comb(0x20)]);
    }

    #[test]
    fn a_window_over_every_part_is_left_alone() {
        assert!(narrow_destructure_rhs(&concat3(), (119, 0)).is_none());
        assert!(narrow_destructure_rhs(&concat3(), (129, 90)).is_none());
        assert!(narrow_destructure_rhs(&var(0x10, 40), (9, 0)).is_none());
    }
}
