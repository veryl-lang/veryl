use crate::analyzer_error::{
    AnalyzerError, CaseLabelMismatch, ComponentInterfaceMismatchKind, ExceedLimitKind,
    IncompatibleAssignmentKind, InvalidForRangeKind, InvalidForStepKind, MismatchAssignmentKind,
    MismatchTypeKind, MultipleDefaultKind, UnevaluableValueKind,
};
use crate::conv::checker::anonymous::check_anonymous;
use crate::conv::checker::clock_domain::check_clock_domain;
use crate::conv::checker::generic::check_generic_refereence;
use crate::conv::checker::portability::check_initial_assign_system_function_args;
use crate::conv::component_ref::conv_component_ref;
use crate::conv::context::RuntimeFunctionEffect;
use crate::conv::expression::integral_comptime;
use crate::conv::instance::InstanceHistoryError;
use crate::conv::package_const::PackageConstUse;
use crate::conv::unit_cache::{self, ChildReach, UnitEvent, UnitRecord};
use crate::conv::{Context, Conv};
use crate::definition_table::{self, Definition, DefinitionId};
use crate::ir::{
    self, Arguments, Comptime, FuncPath, FuncProto, IrResult, Op, PartSelectPath, QueueOp,
    RuntimeArgOp, Shape, ShapeRef, Signature, SystemFunctionInput, TbMethod, TbMethodCall,
    ValueVariant, VarIndex, VarKind, VarPath, VarPathSelect, VarSelect, Variable,
};
use crate::symbol::{
    self, Affiliation, ClockDomain, EnumMemberValue, GenericBoundKind, GenericMap, ProtoBound,
    Symbol, SymbolKind, TbComponentKind, TypeKind,
};
use crate::symbol_path::{
    GenericSymbolPath, GenericSymbolPathKind, SymbolPath, SymbolPathNamespace,
};
use crate::symbol_table::{self, ResolveResult};
use crate::tb_component::is_tb_namespace;
use crate::r#unsafe::Unsafe;
use crate::unsafe_table;
use crate::value::{Value, parse_integral_literal};
use crate::{HashMap, HashSet, ir_error};
use std::rc::Rc;
use std::sync::Arc;
use veryl_parser::resource_table::{self, PathId, StrId};
use veryl_parser::token_range::TokenRange;
use veryl_parser::veryl_grammar_trait::*;

/// True for "atomic" expressions whose result type is unambiguous:
/// variable references, sized / real / boolean literals, function
/// calls, and parenthesized recursions. Operators, casts, concatenation
/// and unsized literals are rejected.
pub fn is_inferable_expression(expr: &Expression) -> bool {
    let if_expr = &*expr.if_expression;
    if !if_expr.if_expression_list.is_empty() {
        return false;
    }
    let e01 = &*if_expr.expression01;
    if !e01.expression01_list.is_empty() {
        return false;
    }
    let e02 = &*e01.expression02;
    if !e02.expression02_list.is_empty() || e02.expression02_opt.is_some() {
        return false;
    }
    is_inferable_factor(&e02.factor)
}

fn is_inferable_factor(factor: &Factor) -> bool {
    match factor {
        Factor::IdentifierFactor(_) => true,
        Factor::BooleanLiteral(_) => true,
        Factor::LParenExpressionRParen(x) => is_inferable_expression(&x.expression),
        Factor::Number(x) => match x.number.as_ref() {
            Number::IntegralNumber(x) => match x.integral_number.as_ref() {
                IntegralNumber::Based(_) => true,
                IntegralNumber::BaseLess(_) | IntegralNumber::AllBit(_) => false,
            },
            Number::RealNumber(_) => true,
        },
        _ => false,
    }
}

/// Inference for `var X;` (no type) from a single assignment.
/// Returns the evaluation pair so the caller avoids re-walking the
/// expression. Subsequent conflicting assigns are rejected.
pub fn try_infer_var_assign(
    context: &mut Context,
    dst_symbol: &Symbol,
    expr: &Expression,
    token: TokenRange,
) -> IrResult<Option<(Comptime, ir::Expression)>> {
    let SymbolKind::Variable(var_prop) = &dst_symbol.kind else {
        return Ok(None);
    };
    if !var_prop.r#type.is_inferred() {
        return Ok(None);
    }

    if !is_inferable_expression(expr) {
        context.insert_error(AnalyzerError::type_inference_not_supported(&expr.into()));
        return Err(ir_error!(token));
    }
    let (comptime, ir_expr) = eval_expr(context, None, expr, false)?;
    let inferred = comptime.r#type.clone();
    check_inferred_type_emittable(context, &inferred, expr, token)?;

    let stable = unit_cache::is_active().then(|| crate::ir::stable_type(&inferred));
    if let Some(stable) = &stable {
        unit_cache::check_replayed_type(&dst_symbol.token.id, stable);
    }
    if let Some(existing) = crate::resolved_type_table::get(&dst_symbol.token.id) {
        if existing != inferred {
            context.insert_error(AnalyzerError::type_inference_conflict(
                &dst_symbol.token.text.to_string(),
                &expr.into(),
            ));
            return Err(ir_error!(token));
        }
    } else {
        crate::resolved_type_table::insert(dst_symbol.token.id, inferred.clone());
    }
    // Also when it agrees: a replay skips entering it, and the conversion that
    // entered it first may be one that does not run again.
    if let Some(stable) = stable {
        context.record_resolved_type(dst_symbol.token.id, stable);
    }
    // The table outlives a conversion; the placeholder does not.
    let path = VarPath::new(dst_symbol.token.text);
    if let Some((id, mut ct)) = context.find_path(&path)
        && ct.r#type != inferred
    {
        ct.r#type = inferred.clone();
        context.insert_var_path_with_id(path, id, ct);
    }
    Ok(Some((comptime, ir_expr)))
}

/// Inference for `let`/`const` declarations. Returns `None` when the
/// type is not `Inferred`.
pub fn try_infer_decl_type(
    context: &mut Context,
    sym_type: &symbol::Type,
    expr: &Expression,
    decl_token_id: veryl_parser::resource_table::TokenId,
    token: TokenRange,
) -> IrResult<Option<(Comptime, ir::Expression)>> {
    if !sym_type.is_inferred() {
        return Ok(None);
    }
    if !is_inferable_expression(expr) {
        context.insert_error(AnalyzerError::type_inference_not_supported(&expr.into()));
        return Err(ir_error!(token));
    }
    let (comptime, ir_expr) = eval_expr(context, None, expr, false)?;
    check_inferred_type_emittable(context, &comptime.r#type, expr, token)?;
    crate::resolved_type_table::insert(decl_token_id, comptime.r#type.clone());
    Ok(Some((comptime, ir_expr)))
}

/// The emitter declares an inferred variable by its SV scalar type name;
/// a struct/union/enum has none and would silently emit a 1-bit `logic`,
/// so reject the inference instead of miscompiling.
fn check_inferred_type_emittable(
    context: &mut Context,
    r#type: &ir::Type,
    expr: &Expression,
    token: TokenRange,
) -> IrResult<()> {
    if matches!(
        r#type.kind,
        ir::TypeKind::Struct(_) | ir::TypeKind::Union(_) | ir::TypeKind::Enum(_)
    ) {
        context.insert_error(AnalyzerError::type_inference_not_supported(&expr.into()));
        return Err(ir_error!(token));
    }
    Ok(())
}

fn format_positive_type_name(r#type: &ir::Type) -> Option<String> {
    if !r#type.is_positive {
        return None;
    }

    if let Some(width) = r#type.width().first()
        && let Some(w) = width
    {
        return Some(match *w {
            8 => "p8".to_string(),
            16 => "p16".to_string(),
            32 => "p32".to_string(),
            64 => "p64".to_string(),
            _ => r#type.to_string(),
        });
    }

    Some(r#type.to_string())
}

pub fn eval_expr(
    context: &mut Context,
    dst_type: Option<ir::Type>,
    syntax: &Expression,
    allow_anonymous: bool,
) -> IrResult<(Comptime, ir::Expression)> {
    eval_expr_inner(context, |_, _| dst_type, syntax, allow_anonymous, None)
}

// Assignment-like contexts (10.8) supply both a packed width and the type
// of each pattern. Check both conditional arms before folding discards one.
pub(crate) fn eval_assignment_rhs(
    context: &mut Context,
    expr: &mut ir::Expression,
    dst: &ir::Type,
) -> Option<AnalyzerError> {
    let mut error = None;
    expr.eval_comptime_with(context, dst.total_width(), |context, expr| {
        if has_pattern(expr) || (dst.is_array() && matches!(expr, ir::Expression::Ternary(..))) {
            error = check_pattern(context, expr, dst);
        }
        if error.is_none()
            && dst.is_array()
            && (dst.is_scalar_enum() || dst.is_string())
            && check_strict_array_literal(context, dst, expr)
        {
            // The initializer takes its array type from the destination. The
            // packed type inferred for a concatenation loses enum identity.
            expr.comptime_mut().r#type = dst.clone();
        }
        // A packed fold would discard the item boundaries of an unpacked
        // concatenation, including one selected by a constant condition.
        !(dst.is_array()
            && matches!(
                expr,
                ir::Expression::Concatenation(..) | ir::Expression::Ternary(..)
            ))
    });
    error
}

fn eval_expr_inner(
    context: &mut Context,
    dst_type: impl FnOnce(&mut Context, &ir::Expression) -> Option<ir::Type>,
    syntax: &Expression,
    allow_anonymous: bool,
    port: Option<(&ShapeRef, TokenRange)>,
) -> IrResult<(Comptime, ir::Expression)> {
    let token: TokenRange = syntax.into();
    let expr: IrResult<ir::Expression> = Conv::conv(context, syntax);

    if let Ok(mut expr) = expr {
        check_anonymous(context, &expr, allow_anonymous, token);

        let mut comptime = if let Some(dst_type) = dst_type(context, &expr) {
            // Folding can discard the operands that determine an instance
            // array connection's width, or a conditional's untaken pattern.
            let instance_array = port.is_some_and(|(instances, _)| !instances.is_empty());
            let fill = instance_array && is_fill_expression(&expr);
            let pattern = instance_array && has_pattern(&expr);
            let pattern_error = eval_assignment_rhs(context, &mut expr, &dst_type);
            let mut comptime = expr.comptime().clone();

            if let Some(error) = pattern_error {
                // A mixed concatenation/pattern with the wrong shape cannot
                // use the contextual unpacked concatenation exception.
                if dst_type.array_shape_mismatch(&comptime) {
                    check_compatibility_inner(context, &dst_type, &comptime, &token, None);
                } else {
                    context.insert_error(error);
                }
                comptime.r#type = dst_type;
                return Ok((comptime, expr));
            }
            if let Some((instances, port_token)) = port {
                if context.inst_port_kind == Some(VarKind::Input)
                    && dst_type.include_clock_reset()
                    && is_unpacked_array_expression(&dst_type, syntax)
                {
                    check_clock_array_elements(context, &dst_type, &expr);
                } else {
                    let width = match (fill, allow_anonymous) {
                        (true, _) => PortWidth::Fill,
                        _ if pattern => PortWidth::Pattern,
                        (_, true) if has_port_destination(&expr) => PortWidth::SelfDetermined,
                        (_, false) if expr.is_self_determined() => PortWidth::SelfDetermined,
                        _ => PortWidth::Contextual,
                    };
                    check_port_assignment(
                        context,
                        &dst_type,
                        &comptime,
                        instances,
                        port_token,
                        Some(syntax),
                        width,
                    );
                }
            } else {
                check_compatibility_inner(context, &dst_type, &comptime, &token, Some(syntax));
            }
            if dst_type.is_array() || port.is_some() {
                lower_assignment_pattern(context, &mut expr, &dst_type);
            }

            comptime.r#type = dst_type;
            comptime
        } else {
            expr.eval_comptime(context, None).clone()
        };

        // Scalar evaluation cannot carry an unpacked aggregate. Resolve array
        // literals and constant conditional arms with their destination shape.
        if !comptime.r#type.array.is_empty()
            && let Some(values) = eval_array_literal_values(context, &comptime.r#type, &mut expr)?
        {
            comptime.value = ValueVariant::NumericArray(values);
        }

        if comptime.is_const
            && let ir::Expression::Term(factor) = &expr
            && factor.array_index().is_some_and(VarIndex::is_range)
            && let Some(values) = factor.array_values(context)
        {
            comptime.value = ValueVariant::NumericArray(values);
        }

        Ok((comptime, expr))
    } else {
        let comptime = Comptime::create_unknown(token);
        let expr = ir::Expression::Term(Box::new(ir::Factor::Unknown(comptime.clone())));
        Ok((comptime, expr))
    }
}

pub fn eval_generic_expr(
    context: &mut Context,
    expr: &Expression,
) -> IrResult<(Comptime, ir::Expression)> {
    let allow_component_as_factor = context.allow_component_as_factor;
    context.allow_component_as_factor = true;
    let ret = eval_expr(context, None, expr, false);
    context.allow_component_as_factor = allow_component_as_factor;
    ret
}

pub fn eval_range(
    context: &mut Context,
    range: &Range,
) -> IrResult<(ir::ForBound, ir::ForBound, bool)> {
    eval_range_inner(context, range, false)
}

pub fn eval_range_const(
    context: &mut Context,
    range: &Range,
) -> IrResult<(ir::ForBound, ir::ForBound, bool)> {
    eval_range_inner(context, range, true)
}

/// A signed bound is read back as an `i64`, where a saturated value would
/// wrap negative.
fn const_for_bound(value: &Value, signed: bool) -> usize {
    let val = value.to_usize_saturating().unwrap_or(0);
    if signed {
        val.min(i64::MAX as usize)
    } else {
        val
    }
}

fn eval_range_inner(
    context: &mut Context,
    range: &Range,
    require_const: bool,
) -> IrResult<(ir::ForBound, ir::ForBound, bool)> {
    // The emitted SV compares an `int` iterator against the bound, so the
    // bound is evaluated at no less than 32 bits.
    let mut beg: ir::Expression = Conv::conv(context, range.expression.as_ref())?;
    let beg_comptime = beg.eval_comptime(context, Some(32));
    if require_const && !beg_comptime.is_const {
        context.insert_error(AnalyzerError::unevaluable_value(
            UnevaluableValueKind::ForRange,
            &range.into(),
        ));
    }
    // A const bound may still have no value, e.g. a proto package constant
    // seen from inside a generic; it stays an expression to evaluate later.
    let beg = if beg_comptime.is_const
        && let Ok(value) = beg_comptime.get_value()
    {
        // A strictly negative bound (signed value <= 0, nonzero payload)
        // would wrap through to_usize into a huge unsigned ForBound.
        if value.is_semantically_not_positive() && value.is_positive() {
            let token: TokenRange = range.into();
            context.insert_error(AnalyzerError::invalid_for_range(
                InvalidForRangeKind::NegativeBound,
                &token,
            ));
            return Err(ir_error!(token));
        }
        let signed = beg_comptime.r#type.signed;
        ir::ForBound::Const(const_for_bound(value, signed), signed)
    } else {
        ir::ForBound::Expression(Box::new(beg))
    };

    let (end, inclusive) = if let Some(x) = &range.range_opt {
        let mut end: ir::Expression = Conv::conv(context, x.expression.as_ref())?;
        let end_comptime = end.eval_comptime(context, Some(32));
        if require_const && !end_comptime.is_const {
            context.insert_error(AnalyzerError::unevaluable_value(
                UnevaluableValueKind::ForRange,
                &range.into(),
            ));
        }
        let end = if end_comptime.is_const
            && let Ok(value) = end_comptime.get_value()
        {
            if value.is_semantically_not_positive() && value.is_positive() {
                let token: TokenRange = range.into();
                context.insert_error(AnalyzerError::invalid_for_range(
                    InvalidForRangeKind::NegativeBound,
                    &token,
                ));
                return Err(ir_error!(token));
            }
            let signed = end_comptime.r#type.signed;
            ir::ForBound::Const(const_for_bound(value, signed), signed)
        } else {
            ir::ForBound::Expression(Box::new(end))
        };

        if matches!(x.range_operator.as_ref(), RangeOperator::DotDotEqu(_)) {
            (end, true)
        } else {
            (end, false)
        }
    } else {
        (beg.clone(), false)
    };

    Ok((beg, end, inclusive))
}

#[derive(Clone)]
pub struct ArrayLiteralExpression {
    pub index: Vec<usize>,
    pub select: Vec<usize>,
    pub expr: ir::Expression,
}

impl ArrayLiteralExpression {
    /// A conditional can supply a row at any nesting depth. Its two arms
    /// share the dimensions not consumed by the surrounding braces.
    pub fn conditional_row_type(&self, dst: &ir::Type) -> Option<ir::Type> {
        if self.index.len() >= dst.array.dims() || !matches!(self.expr, ir::Expression::Ternary(..))
        {
            return None;
        }
        let mut row = dst.clone();
        row.array.drain(..self.index.len());
        Some(row)
    }

    /// An item can supply several elements through a whole row or a slice.
    pub fn array_reference(&self) -> Option<&ir::Factor> {
        if let ir::Expression::Term(factor) = &self.expr
            && factor.comptime().r#type.is_array()
            && factor.array_index().is_some()
        {
            Some(factor)
        } else {
            None
        }
    }

    pub fn to_var_index(&self) -> VarIndex {
        let mut ret = vec![];
        for i in &self.index {
            let expr = ir::Expression::create_value(
                Value::new(*i as u64, 32, false),
                TokenRange::default(),
            );
            ret.push(expr);
        }
        VarIndex::new(ret)
    }

    pub fn to_var_select(&self) -> VarSelect {
        let mut ret = vec![];
        for i in &self.select {
            let expr = ir::Expression::create_value(
                Value::new(*i as u64, 32, false),
                TokenRange::default(),
            );
            ret.push(expr);
        }
        VarSelect(ret, None)
    }
}

/// A const array declared in another namespace arrives folded to one value per
/// element instead of an array literal; left whole it lowers to `unknown`.
fn eval_const_array(
    context_array: Option<&ShapeRef>,
    expr: &ir::Expression,
) -> Option<Vec<ArrayLiteralExpression>> {
    let array = context_array?;
    if array.is_empty() {
        return None;
    }

    let ir::Expression::Term(factor) = expr else {
        return None;
    };
    let ir::Factor::Value(comptime) = factor.as_ref() else {
        return None;
    };
    let ValueVariant::NumericArray(values) = &comptime.value else {
        return None;
    };
    // Same total but a different shape (`[2, 3]` into `[3, 2]`) is a type
    // error; expanding it would silently reshape instead.
    if comptime.r#type.array.as_slice() != array.as_slice() {
        return None;
    }
    let dims: Vec<usize> = array.iter().copied().collect::<Option<_>>()?;
    // A zero-length dimension would expand to no statement, dropping the assignment.
    if dims.contains(&0) || array.total()? != values.len() {
        return None;
    }

    // Cloned per element, so keeping the element list here would be quadratic.
    let mut element = comptime.clone();
    element.r#type.array = Shape::default();
    element.value = ValueVariant::Unknown;

    let ret = values
        .iter()
        .enumerate()
        .map(|(flat, value)| {
            // Row-major, matching `ShapeRef::calc_index`.
            let mut index = vec![0; dims.len()];
            let mut rest = flat;
            for (i, dim) in dims.iter().enumerate().rev() {
                index[i] = rest % dim;
                rest /= dim;
            }

            let mut comptime = element.clone();
            comptime.value = ValueVariant::Numeric(value.clone());
            ArrayLiteralExpression {
                index,
                select: vec![],
                expr: ir::Expression::Term(Box::new(ir::Factor::Value(comptime))),
            }
        })
        .collect();
    Some(ret)
}

pub fn eval_array_literal(
    context: &mut Context,
    context_array: Option<&ShapeRef>,
    context_width: Option<&ShapeRef>,
    expr: &mut ir::Expression,
) -> IrResult<Option<Vec<ArrayLiteralExpression>>> {
    let token = expr.token_range();

    if let Some(x) = eval_const_array(context_array, expr) {
        return Ok(Some(x));
    }

    let ir::Expression::ArrayLiteral(items, _) = expr else {
        return Ok(None);
    };

    let (is_array, context_array_width) = if let Some(x) = context_array
        && !x.is_empty()
    {
        (true, context_array)
    } else {
        (false, context_width)
    };

    let mut ret = vec![];
    if let Some(array_width) = context_array_width {
        let mut default = None;
        let mut len = 0;
        let mut index = 0;

        for item in items {
            // context_array/context_width for inner item
            let next_array_width: Option<&ShapeRef> = if array_width.dims() < 2 {
                None
            } else {
                Some(array_width[1..].into())
            };
            let (next_array, next_width) = if is_array {
                (next_array_width, context_width)
            } else {
                (None, next_array_width)
            };

            match item {
                ir::ArrayLiteralItem::Value(expr, repeat) => {
                    let repeat = if let Some(repeat) = repeat {
                        let repeat =
                            eval_repeat(context, repeat).ok_or_else(|| ir_error!(token))?;
                        let repeat = repeat.to_usize_saturating().unwrap_or(0);
                        context
                            .check_size(repeat, token)
                            .ok_or_else(|| ir_error!(token))?
                    } else {
                        1
                    };

                    let exprs = if let Some(x) =
                        eval_array_literal(context, next_array, next_width, expr)?
                    {
                        x
                    } else {
                        vec![ArrayLiteralExpression {
                            index: vec![],
                            select: vec![],
                            expr: expr.as_ref().clone(),
                        }]
                    };

                    for _ in 0..repeat {
                        let mut exprs = exprs.clone();
                        for expr in &mut exprs {
                            if is_array {
                                expr.index.insert(0, index);
                            } else {
                                expr.select.insert(0, index);
                            }
                        }
                        ret.append(&mut exprs);
                        index += 1;
                    }

                    len += repeat;
                }
                ir::ArrayLiteralItem::Defaul(expr) => {
                    let exprs = if let Some(x) =
                        eval_array_literal(context, next_array, next_width, expr)?
                    {
                        x
                    } else {
                        vec![ArrayLiteralExpression {
                            index: vec![],
                            select: vec![],
                            expr: expr.as_ref().clone(),
                        }]
                    };

                    if default.is_none() {
                        default = Some(exprs);
                    } else {
                        context.insert_error(AnalyzerError::multiple_default(
                            MultipleDefaultKind::ArrayLiteral,
                            "default",
                            &token,
                        ));
                        return Err(ir_error!(token));
                    }
                }
            }
        }

        if let Some(Some(target_len)) = array_width.get(0) {
            if let Some(x) = default {
                let remaining = target_len.checked_sub(len);
                if let Some(remaining) = remaining {
                    for _ in 0..remaining {
                        let mut exprs = x.clone();
                        for expr in &mut exprs {
                            if is_array {
                                expr.index.insert(0, index);
                            } else {
                                expr.select.insert(0, index);
                            }
                        }
                        ret.append(&mut exprs);
                        index += 1;
                    }
                } else {
                    context.insert_error(AnalyzerError::mismatch_type(
                        MismatchTypeKind::ArrayDimension {
                            expected: *target_len,
                            actual: len,
                        },
                        &token,
                    ));
                    return Err(ir_error!(token));
                }
            } else if *target_len != len {
                context.insert_error(AnalyzerError::mismatch_type(
                    MismatchTypeKind::ArrayDimension {
                        expected: *target_len,
                        actual: len,
                    },
                    &token,
                ));
                return Err(ir_error!(token));
            }
        } else {
            // TODO target_len is unknown
            return Err(ir_error!(token));
        }
    } else {
        // TODO error, not array context
        return Err(ir_error!(token));
    }

    Ok(Some(ret))
}

pub fn eval_repeat(context: &mut Context, expr: &mut ir::Expression) -> Option<Value> {
    let token = expr.token_range();
    let repeat = expr.eval_comptime(context, None);

    // array / type can't be operated
    if repeat.r#type.is_array() | repeat.r#type.is_type() {
        context.insert_error(AnalyzerError::invalid_operand(
            &repeat.r#type.to_string(),
            &Op::Repeat.to_string(),
            &token,
        ));
        return None;
    }

    if !repeat.is_const {
        context.insert_error(AnalyzerError::invalid_operand(
            "non const value",
            &Op::Repeat.to_string(),
            &token,
        ));
        return None;
    }

    match &repeat.value {
        ValueVariant::Numeric(repeat) => Some(repeat.clone()),
        ValueVariant::NumericArray(_) | ValueVariant::Type(_) => {
            context.insert_error(AnalyzerError::invalid_operand(
                &repeat.r#type.to_string(),
                &Op::Repeat.to_string(),
                &token,
            ));
            None
        }
        ValueVariant::Unknown => None,
    }
}

pub fn eval_size(
    context: &mut Context,
    expr: &Expression,
    allow_inferable_size: bool,
) -> IrResult<(Comptime, Option<usize>)> {
    let (comptime, expr) = eval_expr(context, None, expr, allow_inferable_size)?;
    if comptime.r#type.is_type() {
        let token = expr.token_range();
        context.insert_error(AnalyzerError::invalid_size_type(&token));
        return Err(ir_error!(token));
    }
    // Only a value that is really zero is a zero size. One with X/Z bits, or
    // one too wide for `usize`, is not known and must not be reported as
    // zero; a non-constant cast operand reaches here the same way.
    if let Ok(x) = comptime.get_value()
        && let Some(value) = x.to_usize_saturating()
    {
        let value = context.check_size(value, expr.token_range());
        // A zero size emits `[X-1:0]`, which tools disagree on: Verilator
        // rejects it and most others silently make it 2 bits.
        if value == Some(0) {
            context.insert_error(AnalyzerError::zero_size(&expr.token_range()));
            Ok((comptime, None))
        } else {
            Ok((comptime, value))
        }
    } else {
        Ok((comptime, None))
    }
}

/// Per-destination clock/CDC checks for an assignment (invalid clock assign,
/// domain inference, dst-vs-RHS and dst-vs-always_ff domain). Shared
/// by the scalar and concatenation-LHS paths, which build AssignStatement directly.
pub fn check_assign_clock_domain(
    context: &mut Context,
    dst: &mut ir::AssignDestination,
    comptime: &ir::Comptime,
    token: &TokenRange,
) {
    if (dst.comptime.r#type.is_clock() || dst.comptime.r#type.is_reset())
        && context.is_affiliated(Affiliation::AlwaysFf)
    {
        context.insert_error(AnalyzerError::invalid_clock_assignment(
            &dst.comptime.r#type.to_string(),
            token,
        ));
    }

    if dst.comptime.clock_domain == ClockDomain::Inferable {
        let inferred = if context.is_affiliated(Affiliation::AlwaysFf) {
            context
                .current_clock
                .as_ref()
                .and_then(|c| c.clock_domain.domain_id())
        } else if unsafe_table::contains(&token.beg, Unsafe::Cdc) {
            // A declared crossing does not move the destination into the source domain
            None
        } else {
            comptime.clock_domain.domain_id()
        };
        if let Some(id) = inferred {
            dst.comptime.clock_domain = ClockDomain::Inferred(id);
            if let Some((_, path_comptime)) = context.var_paths.get_mut(&dst.path) {
                path_comptime.clock_domain = ClockDomain::Inferred(id);
            }
        }
    }

    let mut dst_comptime_for_cdc = dst.comptime.clone();
    dst_comptime_for_cdc.token = dst.token;
    check_clock_domain(context, &dst_comptime_for_cdc, comptime, &token.beg);

    if context.is_affiliated(Affiliation::AlwaysFf)
        && let Some(clock) = context.current_clock.clone()
    {
        check_clock_domain(context, &dst_comptime_for_cdc, &clock, &token.beg);
    }

    // A statement condition gates the write like a mux select: a foreign-domain
    // if/case/switch condition is the same CDC as the expression form
    // (`x = if c {..}`) that the ternary path already reports.
    for cond in context.condition_domains.clone() {
        check_clock_domain(context, &dst_comptime_for_cdc, &cond, &token.beg);
    }
}

pub fn eval_assignment(
    context: &mut Context,
    lhs: VarPathSelect,
    rhs: &Expression,
    inferred: Option<(Comptime, ir::Expression)>,
    token: TokenRange,
) -> IrResult<Option<Vec<ir::Statement>>> {
    // Lowering maps member and struct array writes to a flat bit range.
    // Keep the original coordinates for the pattern's assignment context.
    let dims = lhs.1.dimension();
    let range = lhs.1.is_range();
    let Some(mut dst) = lhs.to_assign_destination(context, false) else {
        return Ok(None);
    };
    let mut expr = if let Some(inferred) = inferred {
        inferred
    } else {
        eval_expr_inner(
            context,
            |context, expr| {
                if !dst.select.is_empty()
                    && has_pattern(expr)
                    && let Some(ty) = selected_pattern_type(context, &dst, dims, range)
                {
                    return Some(ty);
                }
                Some(assign_rhs_context_type(context, &dst))
            },
            rhs,
            false,
            None,
        )?
    };
    eval_assign_statement(context, &mut dst, &mut expr, token).map(Some)
}

fn has_pattern(expr: &ir::Expression) -> bool {
    match expr {
        ir::Expression::ArrayLiteral(..) => true,
        ir::Expression::Ternary(_, yes, no, _) => has_pattern(yes) || has_pattern(no),
        _ => false,
    }
}

fn selected_pattern_type(
    context: &mut Context,
    dst: &ir::AssignDestination,
    dims: usize,
    range: bool,
) -> Option<ir::Type> {
    let mut packed = dims.checked_sub(dst.index.dimension())?;
    let mut ty = if let Some(path) = &dst.comptime.part_select {
        let (member, prefix) = path.part_select.split_last()?;
        packed = packed.checked_sub(path.base.width().dims())?;
        for part in prefix {
            packed = packed.checked_sub(part.r#type.width().dims())?;
        }
        member.r#type.clone()
    } else {
        dst.comptime.r#type.clone()
    };
    ty.array = dst.comptime.r#type.array.clone();
    if packed != 0 {
        let rest = ty.width().as_slice().get(packed..)?.to_vec();
        ty.set_concrete_width(Shape::new(rest));
        // Even a one-element slice keeps its outer dimension (7.4.5).
        if range {
            let len = dst.total_width(context)?.checked_div(ty.total_width()?)?;
            let mut shape = vec![Some(len)];
            shape.extend_from_slice(ty.width().as_slice());
            ty.set_concrete_width(Shape::new(shape));
        }
    }
    Some(ty)
}

// A default stops at a matching subaggregate or a simple bit vector.
// Otherwise it applies recursively (IEEE 1800-2023 6.11.1, 10.9.1–2).
fn nested_default(value: ir::Expression) -> ir::Expression {
    let token = value.token_range();
    ir::Expression::ArrayLiteral(
        vec![ir::ArrayLiteralItem::Defaul(Box::new(value))],
        Box::new(Comptime::create_unknown(token)),
    )
}

fn default_descends(ty: &ir::Type, value: &ir::Expression) -> bool {
    if has_pattern(value) {
        return false;
    }
    let src = &value.comptime().r#type;
    if ty.is_array() || src.is_array() {
        return ty.array.dims() > src.array.dims();
    }
    (ty.is_struct() || ty.width().dims() > 1)
        && (ty.kind != src.kind || ty.width() != src.width() || ty.signed != src.signed)
}

// Keep unpacked indices in ascending order. At the packed boundary use
// the same item sizing and bit order as a standalone packed assignment.
pub(crate) fn lower_assignment_pattern(
    context: &mut Context,
    expr: &mut ir::Expression,
    ty: &ir::Type,
) {
    if !ty.is_array() {
        if has_pattern(expr) && pack_pattern(expr, ty).is_some() {
            expr.eval_comptime(context, ty.total_width());
        }
        return;
    }
    // In an unpacked concatenation each operand supplies one element
    // here (10.10). A packed replication stays inside that element.
    if let ir::Expression::Concatenation(items, comptime) = expr
        && matches_unpacked_concatenation(ty, items.len())
    {
        let mut values = Vec::with_capacity(items.len());
        for (mut value, repeat) in std::mem::take(items) {
            if repeat.is_some() {
                let token = value.token_range();
                value = ir::Expression::Concatenation(
                    vec![(value, repeat)],
                    Box::new(Comptime::create_unknown(token)),
                );
                value.eval_comptime(context, None);
            }
            values.push(ir::ArrayLiteralItem::Value(Box::new(value), None));
        }
        *expr = ir::Expression::ArrayLiteral(values, comptime.clone());
    }
    match expr {
        ir::Expression::Ternary(_, yes, no, _) => {
            lower_assignment_pattern(context, yes, ty);
            lower_assignment_pattern(context, no, ty);
        }
        ir::Expression::ArrayLiteral(items, _) => {
            let mut element = ty.clone();
            element.array.drain(..1);
            for item in items {
                let value = match item {
                    ir::ArrayLiteralItem::Value(value, _) | ir::ArrayLiteralItem::Defaul(value) => {
                        value
                    }
                };
                if !element.is_array() && !has_pattern(value) {
                    // Apply the element width before arithmetic can discard
                    // a carry or shift out a bit (IEEE 1800-2023 10.9.1).
                    let mut item = value.comptime().expr_context;
                    if let Some(width) = element.total_width()
                        && width > item.width
                    {
                        item.width = width;
                        value.apply_context(context, item);
                    }
                } else {
                    lower_assignment_pattern(context, value, &element);
                }
            }
        }
        _ => {}
    }
}

// Positional packed patterns run from the most significant element down.
// Size each item before concatenating so its neighbors cannot affect its width.
fn pack_pattern(expr: &mut ir::Expression, ty: &ir::Type) -> Option<()> {
    if let ir::Expression::Ternary(_, yes, no, comptime) = expr {
        pack_pattern(yes, ty)?;
        pack_pattern(no, ty)?;
        comptime.evaluated = false;
        return Some(());
    }
    let ir::Expression::ArrayLiteral(items, literal) = expr else {
        return Some(());
    };
    let token = literal.token;
    let PatternLayout {
        element,
        size,
        members,
    } = pattern_layout(ty)?;
    let size = size?;
    let mut parts = vec![];
    let mut pos = 0usize;
    let mut default = None;
    let number = |n: usize| ir::Expression::create_value(Value::new(n as u64, 32, false), token);
    let mut append =
        |value: &ir::Expression, item: &ir::Type, count: usize, default: bool| -> Option<()> {
            if value.comptime().r#type.is_array() {
                return None;
            }
            let mut value = if default && default_descends(item, value) {
                nested_default(value.clone())
            } else {
                value.clone()
            };
            pack_pattern(&mut value, item)?;
            let cast = ir::Expression::Binary(
                Box::new(value),
                Op::As,
                Box::new(number(item.total_width()?)),
                Box::new(Comptime::create_unknown(token)),
            );
            parts.push((cast, (count > 1).then(|| number(count))));
            Some(())
        };
    let mut emit =
        |value: &ir::Expression, start: usize, end: usize, default: bool| -> Option<()> {
            if let Some(members) = members {
                for member in members.get(start..end)? {
                    append(value, &member.r#type, 1, default)?;
                }
            } else if end > start {
                append(value, &element, end - start, default)?;
            }
            Some(())
        };
    for item in items {
        match item {
            ir::ArrayLiteralItem::Value(value, repeat) => {
                let count = match repeat {
                    Some(n) => n.comptime().get_value().ok()?.to_usize_saturating()?,
                    None => 1,
                };
                let end = pos.checked_add(count)?;
                if end > size {
                    return None;
                }
                emit(value, pos, end, false)?;
                pos = end;
            }
            ir::ArrayLiteralItem::Defaul(value) => default = Some(value),
        }
    }
    if pos < size {
        emit(default?, pos, size, true)?;
    }
    *expr = ir::Expression::Concatenation(parts, Box::new(Comptime::create_unknown(token)));
    Some(())
}

pub fn eval_assign_statement(
    context: &mut Context,
    dst: &mut ir::AssignDestination,
    expr: &mut (ir::Comptime, ir::Expression),
    token: TokenRange,
) -> IrResult<Vec<ir::Statement>> {
    let (comptime, expr) = expr;

    check_assign_clock_domain(context, dst, comptime, &token);

    let width = dst.total_width(context);
    let mut ret = vec![];

    // Use the same MSB-first order for a whole packed value and a slice.
    // Keeping one write also preserves dynamic selects and member offsets.
    let array_exprs = if !comptime.r#type.is_array() && has_pattern(expr) {
        if pack_pattern(expr, &comptime.r#type).is_some() {
            expr.eval_comptime(context, width);
        }
        None
    } else if matches!(expr, ir::Expression::ArrayLiteral(..))
        && ir::peel::reads_variable(expr, dst.id)
    {
        // Keep one assignment so all RHS elements see the pre-write value.
        None
    } else {
        eval_array_literal(
            context,
            Some(&dst.comptime.r#type.array),
            Some(dst.comptime.r#type.width()),
            expr,
        )?
    };
    if let Some(exprs) = array_exprs {
        for mut expr in exprs {
            check_reset_non_elaborative(context, &mut expr.expr);

            let index = expr.to_var_index();
            let select = expr.to_var_select();

            let mut dst = dst.clone();
            dst.index.append(&index);
            // The emitted RHS initializes the indexed element. Preserve only
            // dimensions not consumed by this lowering; explicit LHS indices
            // have already been removed from the destination type.
            dst.comptime.r#type.array.drain(0..index.dimension());
            dst.select = select;

            let statement = ir::Statement::Assign(ir::AssignStatement {
                hier_dst: None,
                dst: vec![dst],
                width,
                expr: expr.expr,
                token,
            });
            ret.push(statement);
        }
    } else {
        check_reset_non_elaborative(context, expr);

        let statement = ir::Statement::Assign(ir::AssignStatement {
            hier_dst: None,
            dst: vec![dst.clone()],
            width,
            expr: expr.clone(),
            token,
        });
        ret.push(statement);
    }

    Ok(ret)
}

/// IEEE 1800 sizes an assignment RHS against the LHS *select*, not the whole
/// variable.  Only observable when the RHS is no wider than the select, since
/// the context is the max of the two: with an 8-bit `y`, `x[7:0] = (y << 4)
/// >> 4` is 0x0d at 8 bits and 0xcd at a 32-bit `x`'s width.
pub fn assign_rhs_context_type(context: &mut Context, dst: &ir::AssignDestination) -> ir::Type {
    let mut full = dst.comptime.r#type.clone();
    if dst.comptime.part_select.is_some() {
        if let Some(member_enum) = &dst.comptime.member_enum {
            return (**member_enum).clone();
        }
        // A member destination carries the whole variable's type. It must not
        // be checked as a whole struct having clock/reset members, so it is
        // flattened, which keeps the width of the RHS context.
        if full.has_clock_reset_member() {
            full.flatten_struct_union_enum();
        }
        return full;
    }
    if dst.select.is_empty() {
        return full;
    }
    if full.writes_packed_enum_element(&dst.select) {
        full.set_concrete_width(Shape::default());
        return full;
    }
    if !matches!(full.kind, ir::TypeKind::Logic | ir::TypeKind::Bit) {
        return full;
    }
    // Keep the remaining packed dimensions for assignment patterns. A
    // two-row slice of logic<8, 2> takes two pairs of bits.
    if dst.select.dimension() < full.width().dims() {
        if let Some(shape) = dst.select.eval_comptime(context, &full, false) {
            full.set_concrete_width(shape);
        }
        return full;
    }
    let Some(w) = dst.total_width(context) else {
        return full;
    };
    if w == 0 || full.total_width().is_none_or(|fw| w >= fw) {
        return full;
    }
    let mut t = full;
    t.set_concrete_width(Shape::new(vec![Some(w)]));
    t
}

/// Expand an array-range assignment LHS (`o[0+:N] = '{...}`) into one assignment
/// per covered element (recursing inner dims for multi-dim arrays). Returns `None`
/// to defer to the scalar path when the LHS isn't a range or the RHS isn't an array
/// literal; an invalid slice is rejected.
pub fn eval_array_range_assign(
    context: &mut Context,
    lhs: &VarPathSelect,
    rhs: &Expression,
    token: TokenRange,
) -> IrResult<Option<Vec<ir::Statement>>> {
    let (_, select, _) = lhs.clone().into();
    let Some((_, mut comptime)) = context.find_path(&lhs.0) else {
        return Ok(None);
    };
    let array_dims = comptime.rebase_part_select();
    let (array_select, _) = select.split(array_dims);
    if !array_select.is_range() {
        return Ok(None);
    }

    let dsts = lhs.clone().to_assign_destinations(context, false);
    if dsts.is_empty() {
        // Invalid range (to_assign_destinations validates and reports it). Type-check
        // the RHS, but with no `?`: a propagated error would roll back that diagnostic.
        let _ = eval_expr(context, None, rhs, false);
        return Ok(Some(vec![]));
    }

    // Type-check the RHS against the slice type ([n] prepended to the element dims).
    let n = dsts.len();
    let elem_type = dsts[0].comptime.r#type.clone();
    let mut sub_type = elem_type.clone();
    let mut dims = vec![Some(n)];
    dims.extend(elem_type.array.iter().copied());
    sub_type.array = Shape::new(dims);
    let (rhs_comptime, mut rhs_expr) = eval_expr(context, Some(sub_type), rhs, false)?;

    // Pair each outer literal item with one element dst; `eval_assign_statement`
    // recurses the element's inner dims. (A flat `eval_array_literal` would over-
    // recurse and mis-decompose a multi-dim element.) A non-literal RHS has no
    // lowering: the scalar path can't take a range either.
    let ir::Expression::ArrayLiteral(items, _) = &mut rhs_expr else {
        context.insert_error(AnalyzerError::invalid_range_assign(&token));
        return Ok(Some(vec![]));
    };
    let mut outer: Vec<ir::Expression> = Vec::new();
    let mut default: Option<ir::Expression> = None;
    let mut repeat_unresolved = false;
    for item in items.iter_mut() {
        match item {
            ir::ArrayLiteralItem::Value(expr, repeat) => {
                let count = if let Some(repeat) = repeat {
                    match eval_repeat(context, repeat)
                        .and_then(|v| v.to_usize_saturating())
                        .and_then(|n| context.check_size(n, token))
                    {
                        Some(count) => count,
                        // Non-const repeat: already reported by eval_repeat. Skip the
                        // count below so we don't pile on a spurious dimension error.
                        None => {
                            repeat_unresolved = true;
                            0
                        }
                    }
                } else {
                    1
                };
                for _ in 0..count {
                    outer.push(expr.as_ref().clone());
                }
            }
            ir::ArrayLiteralItem::Defaul(expr) => {
                if default.is_some() {
                    context.insert_error(AnalyzerError::multiple_default(
                        MultipleDefaultKind::ArrayLiteral,
                        "default",
                        &token,
                    ));
                    return Ok(Some(vec![]));
                }
                default = Some(expr.as_ref().clone());
            }
        }
    }
    if let Some(def) = default {
        while outer.len() < n {
            outer.push(def.clone());
        }
    }
    // The one-level walk bypasses `eval_array_literal`'s count check, so verify the
    // item count here (else a mismatch is silently dropped and emits illegal SV).
    if outer.len() != n && !repeat_unresolved {
        context.insert_error(AnalyzerError::mismatch_type(
            MismatchTypeKind::ArrayDimension {
                expected: n,
                actual: outer.len(),
            },
            &token,
        ));
        return Ok(Some(vec![]));
    }

    // A slice is one assignment (IEEE 1800-2023 7.6). For overlapping
    // reads, initialize a local let before writing any of the destinations.
    let mut statements = vec![];
    let mut writes = vec![];
    // A nonblocking write already samples the old state. Locals of an
    // always_ff block still use blocking assignments.
    let id = dsts[0].id;
    let nonblocking = context.is_affiliated(Affiliation::AlwaysFf)
        && context
            .variables
            .get(&id)
            .is_some_and(|v| matches!(v.affiliation, Affiliation::Module | Affiliation::Interface));
    let sample = if !nonblocking && n > 1 && ir::peel::reads_variable(&rhs_expr, id) {
        let path = VarPath::new(resource_table::insert_str(&format!(
            "$slice_{}",
            context.var_id
        )));
        let id = eval_variable(
            context,
            &path,
            VarKind::Let,
            &rhs_comptime.r#type,
            rhs_comptime.clock_domain,
            token,
        );
        Some((id, path))
    } else {
        None
    };
    for (i, (mut dst, sub_expr)) in dsts.into_iter().zip(outer).enumerate() {
        let mut expr = (rhs_comptime.clone(), sub_expr);
        expr.0.r#type = elem_type.clone();
        if let Some((id, path)) = &sample {
            let index = VarIndex::from_position(&[i]);
            let comptime = Comptime::from_type(elem_type.clone(), rhs_comptime.clock_domain, token);
            let mut temp = ir::AssignDestination {
                id: *id,
                path: path.clone(),
                index: index.clone(),
                select: VarSelect::default(),
                comptime: comptime.clone(),
                token,
            };
            statements.extend(eval_assign_statement(context, &mut temp, &mut expr, token)?);
            let mut read = ir::Expression::Term(Box::new(ir::Factor::Variable(
                *id,
                index,
                VarSelect::default(),
                comptime,
            )));
            read.eval_comptime(context, elem_type.total_width());
            writes.extend(eval_assign_statement(
                context,
                &mut dst,
                &mut (read.comptime().clone(), read),
                token,
            )?);
        } else {
            statements.extend(eval_assign_statement(context, &mut dst, &mut expr, token)?);
        }
    }
    statements.extend(writes);
    Ok(Some(statements))
}

fn eval_array_literal_expressions(
    context: &mut Context,
    r#type: &ir::Type,
    exprs: Vec<ArrayLiteralExpression>,
) -> IrResult<Option<Vec<Value>>> {
    let mut ret = vec![];

    let mut value: Option<Value> = None;
    let mut prev = None;
    for mut expr in exprs {
        if prev.as_ref() != Some(&expr.index)
            && let Some(part) = value.take()
        {
            ret.push(part);
        }
        if let Some(ty) = expr.conditional_row_type(r#type) {
            let Some(values) = eval_array_literal_values(context, &ty, &mut expr.expr)? else {
                return Ok(None);
            };
            ret.extend(values);
            continue;
        }
        if let Some(factor) = expr.array_reference() {
            let Some(values) = factor.array_values(context) else {
                return Ok(None);
            };
            ret.extend(values);
            continue;
        }

        let mut part_type = r#type.clone();
        part_type.width_mut().drain(0..expr.select.len());

        if let Some(mut part_value) = expr.expr.eval_value(context) {
            // A `string` has no declared width -- `total_width()` answers 1 for
            // it -- so the element carries its own, and truncating to the
            // declared type would leave one bit of the text.
            if !part_type.is_string() {
                // The parts of one element are concatenated, so a width that
                // will not resolve would lay them out at their own widths.
                let Some(part_width) = part_type.total_width() else {
                    return Ok(None);
                };
                part_value.trunc(part_width);
            }

            value = if let Some(x) = value {
                Some(x.concat(&part_value))
            } else {
                Some(part_value)
            };
        } else {
            value = None;
        }

        prev = Some(expr.index);
    }

    if let Some(x) = value {
        ret.push(x);
    }

    Ok(Some(ret))
}

/// Fold an array-literal expression into its per-element values, or `None`
/// when it isn't a resolvable array literal.
pub(crate) fn eval_array_literal_values(
    context: &mut Context,
    r#type: &ir::Type,
    expr: &mut ir::Expression,
) -> IrResult<Option<Vec<Value>>> {
    if let ir::Expression::Ternary(condition, yes, no, _) = expr {
        // During evaluation of a function body the caller has already
        // supplied values for its formals, even though they aren't constants.
        if !condition.comptime().is_const && context.function_ret_var.is_none() {
            return Ok(None);
        }
        let Some(condition) = condition.eval_value(context) else {
            return Ok(None);
        };
        if let Some(taken) = condition.truth() {
            let arm = if taken { yes } else { no };
            return eval_array_literal_values(context, r#type, arm);
        }
        if r#type.is_string() || r#type.kind.is_float() {
            return eval_array_literal_values(context, r#type, no);
        }
        // An unknown condition merges corresponding integral elements, not
        // the array as one packed scalar and not an arbitrarily selected arm.
        let Some(yes) = eval_array_literal_values(context, r#type, yes)? else {
            return Ok(None);
        };
        let Some(no) = eval_array_literal_values(context, r#type, no)? else {
            return Ok(None);
        };
        if yes.len() != no.len() {
            return Ok(None);
        }
        let Some(width) = r#type.total_width() else {
            return Ok(None);
        };
        return Ok(Some(
            yes.iter()
                .zip(&no)
                .map(|(yes, no)| condition.conditional(yes, no, width, r#type.signed))
                .collect(),
        ));
    }
    let Some(exprs) = eval_array_literal(context, Some(&r#type.array), Some(r#type.width()), expr)?
    else {
        return Ok(None);
    };
    eval_array_literal_expressions(context, r#type, exprs)
}

/// Register a const/param variable from its element `values`. The scalar arm
/// of `eval_const_assign` also expands struct/union members, so it can't use
/// this.
fn insert_const_variable(
    context: &mut Context,
    dst: &ir::AssignDestination,
    kind: VarKind,
    r#type: &ir::Type,
    comptime: Comptime,
    values: Vec<Value>,
) {
    let token = comptime.token;
    let id = context.insert_var_path(dst.path.clone(), comptime);

    // Without member paths, `X[i].member` falls back to the symbol route, which
    // re-evaluates the declared type outside the component and loses its
    // earlier parameters.
    for x in r#type.expand_struct_union(&dst.path, &[], None) {
        let r#type = x.part_select.last().unwrap().r#type.clone();
        let mut comptime = Comptime::from_type(r#type, ClockDomain::None, token);
        comptime.is_const = true;
        let path = x.path.clone();
        comptime.part_select = Some(Box::new(x));
        context.insert_var_path_with_id(path, id, comptime);
    }

    let array_limit = context.config.evaluate_array_limit;
    let variable = Variable::new(
        id,
        dst.path.clone(),
        kind,
        r#type.clone(),
        values,
        context.get_affiliation(),
        &dst.token,
        array_limit,
    );
    context.insert_variable(id, variable);
}

/// Fit each element to the destination element width. Values copied from a
/// source variable (inherited/sliced array params) keep the source width, so a
/// narrower signed source must be sign-extended -- the array-literal path can't
/// hit this because it evaluates each element in the destination type context.
/// A width that isn't a real one is left untouched: `None`, and `string`, whose
/// `total_width()` answers 1 while the text lives in the element itself.
pub(crate) fn fit_array_elements(mut values: Vec<Value>, r#type: &ir::Type) -> Vec<Value> {
    if r#type.is_string() {
        return values;
    }
    if let Some(total_width) = r#type.total_width() {
        for value in &mut values {
            if value.width() > total_width {
                value.trunc(total_width);
            } else if value.width() < total_width {
                *value = value.expand(total_width, value.signed()).into_owned();
            }
            // Adopt the destination type's signedness (see eval_const_assign).
            value.set_signed(r#type.signed);
        }
    }
    values
}

/// `overridden` tells that `expr` is a parameter override: it was built, and
/// already folded as far as it goes, by `get_overridden_params` in the
/// instantiating component, so its variable references index that
/// component's variable table, not the one of `context`.
pub fn eval_const_assign(
    context: &mut Context,
    kind: VarKind,
    dst: &ir::AssignDestination,
    expr: &mut (ir::Comptime, ir::Expression),
    overridden: bool,
) -> IrResult<()> {
    let (comptime, expr) = expr;
    // Same unfolded form `get_overridden_params` handles: an indexed read of
    // an unpacked-array const arrives const but valueless, and left alone the
    // const stays unresolved.  An array literal keeps its own path.
    //
    // An override is not folded again here: evaluated against this
    // component's variables, a reference to a parent's parameter the parent
    // could not fold (a `$sv::` or `$define::` default) reads whatever
    // variable of this component happens to have the same id.
    if !overridden
        && comptime.value.is_unknown()
        && comptime.is_const
        && let Some(value) = expr.eval_value(context)
    {
        comptime.value = ValueVariant::Numeric(value);
    }
    let mut comptime = comptime.clone();
    let path = &dst.path;
    let r#type = &dst.comptime.r#type;
    let token = expr.token_range();

    // As with scalar overrides above, an unresolved conditional array still
    // refers to the caller's variables, not this component's variable table.
    if !overridden
        && comptime.value.is_unknown()
        && !r#type.array.is_empty()
        && matches!(expr, ir::Expression::Ternary(..))
        && let Some(values) = eval_array_literal_values(context, r#type, expr)?
    {
        comptime.value = ValueVariant::NumericArray(values);
    }

    match expr {
        // The guard skips an override literal, which already carries its values
        // as a NumericArray (below), so the literal isn't folded twice.
        ir::Expression::ArrayLiteral(_, _)
            if !matches!(comptime.value, ValueVariant::NumericArray(_)) =>
        {
            // A constant absent from the path table reads as one placed ahead
            // of its own declaration, so it is bound valueless instead.
            let values = eval_array_literal_values(context, r#type, expr)?.unwrap_or_default();
            insert_const_variable(context, dst, kind, r#type, comptime, values);
        }
        _ => {
            match &comptime.value {
                ValueVariant::Numeric(value) => {
                    let mut value = value.clone();
                    // Giving up on a width that will not resolve would leave the
                    // constant out of the path table, where a later reference to
                    // it reads as one placed ahead of its own declaration.
                    if !comptime.r#type.is_string() {
                        // Normalize to the declared type: extend by the RHS's own
                        // signedness, then adopt the type's signed flag — downstream folds
                        // (==, <:, /, ternary, casts) trust it, and a stray RHS flag
                        // diverges from the emitted SV.
                        if let Some(total_width) = comptime.r#type.total_width() {
                            if value.width() < total_width && value.width() != 0 {
                                value = value.expand(total_width, value.signed()).into_owned();
                            }
                            value.trunc(total_width);
                        }
                        value.set_signed(r#type.signed);
                    }

                    // Keep constant metadata consistent with the stored Variable:
                    // later folds can also read the value without a variable table.
                    comptime.value = ValueVariant::Numeric(value.clone());
                    // A later reference has its own expression context, not the
                    // initializer's width/signedness cached by eval_expr.
                    comptime.evaluated = false;
                    let id = context.insert_var_path(path.clone(), comptime);

                    for x in r#type.expand_struct_union(path, &[], None) {
                        let r#type = x.part_select.last().unwrap().r#type.clone();
                        let mut comptime = Comptime::from_type(r#type, ClockDomain::None, token);
                        comptime.is_const = true;
                        let path = x.path.clone();
                        // Carry the field's bit offset so a member read selects
                        // that field instead of truncating the whole struct to
                        // its lowest field.
                        comptime.part_select = Some(Box::new(x));
                        context.insert_var_path_with_id(path, id, comptime);
                    }

                    let array_limit = context.config.evaluate_array_limit;
                    let variable = Variable::new(
                        id,
                        path.clone(),
                        kind,
                        r#type.clone(),
                        vec![value],
                        context.get_affiliation(),
                        &dst.token,
                        array_limit,
                    );
                    context.insert_variable(id, variable);
                }
                ValueVariant::NumericArray(values) => {
                    // An array override resolved by `get_overridden_params`
                    // (inheriting `#(XS)` or slicing `#(YS: XS[0])`). Not
                    // materializing it would leave later `XS[0]` reads dangling.
                    let values = fit_array_elements(values.clone(), r#type);
                    insert_const_variable(context, dst, kind, r#type, comptime, values);
                }
                ValueVariant::Type(x) => {
                    let mut comptime = comptime.clone();
                    comptime.value = ValueVariant::Type(x.clone());
                    context.insert_var_path(path.clone(), comptime);
                }
                ValueVariant::Unknown => {
                    // A later reference has its own expression context, not the
                    // initializer's width/signedness cached by eval_expr.
                    comptime.evaluated = false;
                    // The variable behind the path is what the const-assignment
                    // check and the simulator look for.
                    insert_const_variable(context, dst, kind, r#type, comptime, vec![]);
                }
            }
        }
    }

    Ok(())
}

pub fn eval_variable(
    context: &mut Context,
    path: &VarPath,
    kind: VarKind,
    r#type: &ir::Type,
    clock_domain: ClockDomain,
    token: TokenRange,
) -> ir::VarId {
    let comptime = Comptime::from_type(r#type.clone(), clock_domain, token);
    let signed = comptime.r#type.signed;
    let id = context.insert_var_path(path.clone(), comptime);

    // Every element starts as the same x-state template, so store it once;
    // the simulator replicates it across the full `r#type.total_array()` at
    // fill time. Const/param arrays with per-element literals go through
    // `eval_array_literal` instead and keep their Vec<Value> intact.
    let values = if let Some(total_width) = r#type.total_width() {
        vec![Value::new_x(total_width, signed)]
    } else {
        vec![]
    };

    for x in r#type.expand_struct_union(path, &[], None) {
        let r#type = x.part_select.last().unwrap().r#type.clone();
        let mut comptime = Comptime::from_type(r#type, clock_domain, token);
        let path = x.path.clone();
        comptime.part_select = Some(Box::new(x));
        context.insert_var_path_with_id(path, id, comptime);
    }

    let array_limit = context.config.evaluate_array_limit;
    let variable = Variable::new(
        id,
        path.clone(),
        kind,
        r#type.clone(),
        values,
        context.get_affiliation(),
        &token,
        array_limit,
    );
    context.insert_variable(id, variable);
    id
}

fn check_reset_non_elaborative(context: &mut Context, expr: &mut ir::Expression) {
    let comptime = expr.eval_comptime(context, None);
    if !context.in_if_reset || comptime.is_const {
        return;
    }
    let token = comptime.token;
    // A constant-range iterator is elaborative for reset-value checks, but
    // remains a variable in the shared IR. Check a temporary expression so
    // each iteration still computes its own value at runtime.
    let elaborative = if context.for_ranges.is_empty() {
        false
    } else {
        let mut specialized = Some(expr.clone());
        for (id, range) in context.for_ranges.clone() {
            // A const bound without a value yet, like a proto package constant
            // inside a generic, still makes the iterator elaborative; any value
            // shows whether the rest is.
            let iteration = match range.eval_iter(context) {
                Some(iterations) => match iterations.first() {
                    Some(x) => *x,
                    None => continue,
                },
                None if range.has_const_bounds() => 0,
                None => continue,
            };
            let variable = &context.variables[&id];
            let Some(width) = variable.r#type.total_width() else {
                continue;
            };
            let value = Value::new(iteration as u64, width, variable.r#type.signed);
            specialized = specialized
                .and_then(|expr| ir::peel::specialize_expression(context, &expr, id, value));
        }
        specialized.is_some_and(|mut expr| expr.gather_context(context).is_const)
    };
    if !elaborative {
        context.insert_error(AnalyzerError::unevaluable_value(
            UnevaluableValueKind::ResetValue,
            &token,
        ));
    }
}

pub fn eval_struct_member(
    context: &mut Context,
    member_symbol: &Symbol,
    path: &GenericSymbolPath,
    mut member_path: VarPath,
    token: TokenRange,
) -> IrResult<ir::Factor> {
    fn get_member_type(context: &mut Context, member_symbol: &Symbol) -> IrResult<ir::Type> {
        let SymbolKind::StructMember(member) = &member_symbol.kind else {
            unreachable!();
        };

        member.r#type.to_ir_type(context, TypePosition::Variable)
    }

    let mut parent_path = path.clone();
    if let Some(x) = parent_path.paths.pop() {
        member_path.add_prelude(&[x.base.text]);
    }

    if let Ok(symbol) = symbol_table::resolve(&parent_path) {
        match &symbol.found.kind {
            SymbolKind::Parameter(x) if !x.is_proto => {
                let path = VarPath::new(symbol.found.token.text);
                // A member of an overridden parameter is not the member of the
                // declaration default.
                let overridden = context
                    .get_override(&symbol.found.namespace, &path)
                    .map(|(c, _)| c.clone());

                if overridden.is_some() || x.value.is_some() {
                    let r#type = x.r#type.to_ir_type(context, TypePosition::Variable)?;
                    let whole = if let Some(x) = overridden {
                        x
                    } else {
                        let expr = x.value.as_ref().ok_or_else(|| ir_error!(token))?;
                        context.eval_package_const(
                            &symbol.found,
                            PackageConstUse::StructWhole,
                            |c| {
                                let (comptime, mut expr) =
                                    eval_expr(c, Some(r#type.clone()), expr, false)?;
                                // An array literal's per-element values are carried by
                                // the comptime `eval_expr` builds; `eval_comptime`
                                // alone leaves an array literal unevaluated.
                                Ok(if matches!(comptime.value, ValueVariant::NumericArray(_)) {
                                    comptime
                                } else {
                                    expr.eval_comptime(c, None).clone()
                                })
                            },
                        )?
                    };

                    member_path.add_prelude(&path.0);
                    for x in r#type.expand_struct_union(&path, &[], None) {
                        if x.path == member_path {
                            let mut comptime = whole.clone();
                            comptime.token = token;
                            // Extract the field value from the full struct value.
                            // part_select encodes the bit position of the field: the sum of
                            // all pos values gives the LSB (end), and the last entry's type
                            // width gives the field width (beg = end + width - 1).
                            let end: usize = x.part_select.iter().map(|ps| ps.pos).sum();
                            let mut member_type = get_member_type(context, member_symbol)?;
                            member_type.array = r#type.array.clone();
                            if let Some(width) =
                                x.part_select.last().and_then(|ps| ps.r#type.total_width())
                            {
                                let beg = end + width - 1;
                                // `Value::select` drops the member's sign.
                                let field = |v: &Value| {
                                    let mut v = v.select(beg, end);
                                    v.set_signed(member_type.signed);
                                    v
                                };
                                comptime.value = match &comptime.value {
                                    ValueVariant::Numeric(v) => ValueVariant::Numeric(field(v)),
                                    // Every element holds a whole struct, so the
                                    // field is taken element by element and the
                                    // array dimension stays on the type.
                                    ValueVariant::NumericArray(v) => {
                                        ValueVariant::NumericArray(v.iter().map(field).collect())
                                    }
                                    v => v.clone(),
                                };
                            }
                            comptime.r#type = member_type;
                            return Ok(ir::Factor::Value(comptime));
                        }
                    }
                }
                Err(ir_error!(token))
            }
            SymbolKind::Parameter(x) if x.is_proto => {
                let path = VarPath::new(symbol.found.token.text);
                let r#type = x.r#type.to_ir_type(context, TypePosition::Variable)?;
                member_path.add_prelude(&path.0);
                for x in r#type.expand_struct_union(&path, &[], None) {
                    if x.path == member_path {
                        let member_type = get_member_type(context, member_symbol)?;
                        let mut comptime =
                            Comptime::from_type(member_type, ClockDomain::None, token);
                        comptime.is_const = true;
                        return Ok(ir::Factor::Value(comptime));
                    }
                }
                Err(ir_error!(token))
            }
            SymbolKind::GenericParameter(x) => match &x.bound {
                GenericBoundKind::Type => {
                    let mut comptime = Comptime::create_unknown(token);
                    comptime.is_const = true;
                    Ok(ir::Factor::Value(comptime))
                }
                GenericBoundKind::Proto(x) => {
                    let r#type = x.to_ir_type(context, TypePosition::Variable)?;
                    let mut comptime = Comptime::from_type(r#type, ClockDomain::None, token);
                    comptime.is_const = true;
                    Ok(ir::Factor::Value(comptime))
                }
                _ => Err(ir_error!(token)),
            },
            SymbolKind::StructMember(_) => {
                eval_struct_member(context, member_symbol, &parent_path, member_path, token)
            }
            _ => Err(ir_error!(token)),
        }
    } else {
        Err(ir_error!(token))
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum TypePosition {
    Variable,
    Modport,
    Cast,
    Enum,
    Generic,
    TypeDef,
}

pub fn eval_type(
    context: &mut Context,
    path: &GenericSymbolPath,
    pos: TypePosition,
) -> IrResult<ir::Type> {
    // `_` is not a type; without this the decl emits an empty type keyword (invalid SV).
    if path.is_anonymous() {
        let token: TokenRange = path.range;
        context.insert_error(AnalyzerError::anonymous_identifier_usage(&token));
        return Err(ir_error!(token));
    }

    let mut width = Shape::default();
    let mut array = Shape::default();
    let mut signed = false;
    let mut is_positive = false;

    let (resolved, mapped) = context.resolve_path_mapped(path.clone());
    let var_path = if context.is_foreign_package_member(&resolved) {
        None
    } else if mapped {
        resolved.to_var_path()
    } else {
        path.to_var_path()
    };

    // The `var_paths` shortcut below turns a constant into a width, which is what
    // makes `x as W` work -- so a variable position has to be rejected ahead of it.
    if matches!(pos, TypePosition::Variable)
        && let Ok(symbol) = symbol_table::resolve(&resolved)
        && !symbol.found.is_variable_type()
    {
        context.insert_error(AnalyzerError::mismatch_type(
            MismatchTypeKind::SymbolKind {
                name: symbol.found.token.to_string(),
                expected: "enum, union, struct or typedef".to_string(),
                actual: symbol.found.kind.to_kind_name(),
            },
            &path.range,
        ));
    }

    let non_const_cast = matches!(pos, TypePosition::Cast)
        && var_path
            .as_ref()
            .is_some_and(|x| context.var_paths.get(x).is_some_and(|x| !x.1.is_const));
    if non_const_cast && let Ok(symbol) = symbol_table::resolve(&resolved) {
        context.insert_error(AnalyzerError::mismatch_type(
            MismatchTypeKind::SymbolKind {
                name: symbol.found.token.to_string(),
                expected: "enum, union, struct, typedef or integer constant".to_string(),
                actual: symbol.found.kind.to_kind_name(),
            },
            &path.range,
        ));
    }

    let kind = if let Some(x) = &var_path
        && let Some(x) = context.var_paths.get(x)
    {
        match &x.1.value {
            ValueVariant::Type(x) => {
                let mut x = x.clone();

                // append internal width/array
                width.append(x.width_mut());
                array.append(&mut x.array);
                signed = x.signed;

                x.kind
            }
            ValueVariant::Numeric(value) => {
                let size = value.to_usize_saturating();
                match size {
                    None => {
                        let r#type = x.1.r#type.to_string();
                        context.insert_error(AnalyzerError::invalid_operand(
                            &r#type,
                            &Op::As.to_string(),
                            &path.paths[0].base.into(),
                        ));
                    }
                    Some(0) => {
                        context.insert_error(AnalyzerError::zero_size(&path.paths[0].base.into()));
                    }
                    _ => (),
                }
                let value = context.check_size(size.unwrap_or(0), path.paths[0].base.into());
                width.push(value);
                ir::TypeKind::Bit
            }
            _ => ir::TypeKind::Unknown,
        }
    } else {
        let mut path = resolved;
        // Before unaliasing: a declared alias is not a generic reference here.
        check_generic_refereence(context, &path);

        let use_site_range = path.range;
        path.unalias(None);
        let map = path.to_generic_maps();
        if let Ok(symbol) = symbol_table::resolve(&path) {
            if matches!(pos, TypePosition::Cast) && !symbol.found.is_casting_type() {
                context.insert_error(AnalyzerError::mismatch_type(
                    MismatchTypeKind::SymbolKind {
                        name: symbol.found.token.to_string(),
                        expected: "enum, union, struct, typedef or integer constant".to_string(),
                        actual: symbol.found.kind.to_kind_name(),
                    },
                    &use_site_range,
                ));
            }

            match &symbol.found.kind {
                SymbolKind::Struct(x) => {
                    context.push_generic_map(map.clone());

                    let members = context.block(|c| {
                        let mut members = vec![];
                        for x in &x.members {
                            let member = symbol_table::get_rc(*x).unwrap();
                            let name = member.token.text;

                            if let SymbolKind::StructMember(x) = &member.kind {
                                if symbol.found.token.text == x.r#type.token.beg.text {
                                    // Prevent cyclic reference
                                    continue;
                                }

                                let r#type = x.r#type.to_ir_type(c, TypePosition::Variable)?;
                                check_unpacked_member(c, &member, &x.r#type.token, &r#type);
                                members.push(ir::TypeKindMember { name, r#type });
                            }
                        }

                        check_struct_union_members(c, &members, &symbol.found);
                        check_clock_reset_struct_members(c, &members, &symbol.found);
                        Ok(members)
                    });

                    context.pop_generic_map();

                    ir::TypeKind::Struct(Arc::new(ir::TypeKindStruct {
                        id: symbol.found.id,
                        members: members?,
                    }))
                }
                SymbolKind::Union(x) => {
                    context.push_generic_map(map.clone());

                    let members = context.block(|c| {
                        let mut members = vec![];
                        for x in &x.members {
                            let member = symbol_table::get_rc(*x).unwrap();
                            let name = member.token.text;
                            if let SymbolKind::UnionMember(x) = &member.kind {
                                if symbol.found.token.text == x.r#type.token.beg.text {
                                    // Prevent cyclic reference
                                    continue;
                                }

                                let r#type = x.r#type.to_ir_type(c, TypePosition::Variable)?;
                                check_unpacked_member(c, &member, &x.r#type.token, &r#type);
                                check_clock_reset_union_member(
                                    c,
                                    &member,
                                    &x.r#type.token,
                                    &r#type,
                                );
                                members.push(ir::TypeKindMember { name, r#type });
                            }
                        }

                        check_struct_union_members(c, &members, &symbol.found);
                        Ok(members)
                    });

                    context.pop_generic_map();

                    ir::TypeKind::Union(Arc::new(ir::TypeKindUnion {
                        id: symbol.found.id,
                        members: members?,
                    }))
                }
                SymbolKind::Enum(x) => {
                    let r#type = if let Some(enum_type) = &x.r#type {
                        context.push_generic_map(map.clone());

                        let mut ret =
                            context.block(|c| enum_type.to_ir_type(c, TypePosition::Enum));
                        if let Ok(r#type) = ret.as_mut() {
                            // Infer width from member variants
                            if r#type.is_inferable_width() {
                                r#type.width_mut().replace(0, Some(x.width));
                            }
                        }

                        context.pop_generic_map();

                        ret?
                    } else {
                        {
                            let mut t = ir::Type::new(ir::TypeKind::Logic);
                            t.set_concrete_width(Shape::new(vec![Some(x.width)]));
                            t
                        }
                    };
                    ir::TypeKind::Enum(Arc::new(ir::TypeKindEnum {
                        id: symbol.found.id,
                        r#type: Box::new(r#type),
                    }))
                }
                SymbolKind::Modport(_) => {
                    // Remove modport name
                    path.paths.pop();
                    let token: TokenRange = symbol.found.token.into();
                    let sig =
                        Signature::from_path(context, path).ok_or_else(|| ir_error!(token))?;
                    ir::TypeKind::Modport(sig.into(), symbol.found.token.text)
                }
                SymbolKind::TypeDef(x) if !x.is_proto => {
                    if let Some(ty) = &x.r#type
                        && context.push_typedef_visiting(symbol.found.id)
                    {
                        context.push_generic_map(map.clone());

                        let r#type = context.block(|c| ty.to_ir_type(c, TypePosition::TypeDef));

                        context.pop_generic_map();
                        context.pop_typedef_visiting();

                        let mut r#type = r#type?;

                        width.append(r#type.width_mut());
                        array.append(&mut r#type.array);
                        signed = r#type.signed;

                        r#type.kind
                    } else {
                        // Cyclic typedef chain (type_dag already reports it);
                        // stop expanding instead of recursing forever.
                        ir::TypeKind::Unknown
                    }
                }
                SymbolKind::Parameter(x) if x.is_proto => {
                    if x.r#type.kind.is_type() {
                        ir::TypeKind::Unknown
                    } else {
                        let token: TokenRange = symbol.found.token.into();
                        return Err(ir_error!(token));
                    }
                }
                SymbolKind::TypeDef(x) if x.is_proto => {
                    if let Some(x) = &x.r#type {
                        let mut r#type = x.to_ir_type(context, TypePosition::TypeDef)?;
                        width.append(r#type.width_mut());
                        array.append(&mut r#type.array);
                        signed = r#type.signed;

                        r#type.kind
                    } else {
                        ir::TypeKind::Unknown
                    }
                }
                SymbolKind::SystemVerilog => ir::TypeKind::SystemVerilog,
                SymbolKind::Interface(_) => {
                    let token: TokenRange = symbol.found.token.into();
                    let sig =
                        Signature::from_path(context, path).ok_or_else(|| ir_error!(token))?;
                    ir::TypeKind::Interface(sig.into())
                }
                SymbolKind::GenericParameter(x) => match &x.bound {
                    GenericBoundKind::Proto(x) => {
                        let mut r#type = x.to_ir_type(context, pos)?;
                        width.append(r#type.width_mut());
                        array.append(&mut r#type.array);
                        signed = r#type.signed;

                        r#type.kind
                    }
                    GenericBoundKind::Type => {
                        if let Some(x) = &x.default_value {
                            return eval_type(context, x, pos);
                        } else {
                            ir::TypeKind::Unknown
                        }
                    }
                    _ => ir::TypeKind::Unknown,
                },
                SymbolKind::GenericConst(x) => match &x.bound {
                    GenericBoundKind::Proto(x) => {
                        let mut r#type = x.to_ir_type(context, pos)?;
                        width.append(r#type.width_mut());
                        array.append(&mut r#type.array);
                        signed = r#type.signed;

                        r#type.kind
                    }
                    GenericBoundKind::Type => {
                        let (comptime, _) = eval_generic_expr(context, &x.value)?;
                        if let ValueVariant::Type(mut x) = comptime.value {
                            width.append(x.width_mut());
                            array.append(&mut x.array);
                            signed = x.signed;
                            x.kind
                        } else {
                            ir::TypeKind::Unknown
                        }
                    }
                    _ => ir::TypeKind::Unknown,
                },
                SymbolKind::Parameter(x) if !x.is_proto => {
                    if x.r#type.kind.is_type() {
                        if let Some(expr) = &x.value {
                            context.push_generic_map(map.clone());

                            let expr = context.block(|c| eval_expr(c, None, expr, false));

                            context.pop_generic_map();

                            let (comptime, _) = expr?;
                            if let ValueVariant::Type(mut r#type) = comptime.value {
                                width.append(r#type.width_mut());
                                array.append(&mut r#type.array);
                                signed = r#type.signed;
                                r#type.kind
                            } else {
                                ir::TypeKind::Unknown
                            }
                        } else {
                            ir::TypeKind::Unknown
                        }
                    } else {
                        let token: TokenRange = symbol.found.token.into();
                        return Err(ir_error!(token));
                    }
                }
                SymbolKind::TbComponent(x) if x.kind.is_variable() => {
                    // A direct `$tb`/`$comp` path is reported by `CheckStatement`.
                    if !context.in_test_module && !is_tb_namespace(path.paths[0].base.text) {
                        let token: TokenRange = path.paths[0].base.into();
                        context.insert_error(AnalyzerError::invalid_tb_usage(&token));
                    }

                    if x.kind.is_generic()
                        && let Some(arg) =
                            path.paths.last().and_then(|p| p.arguments.first()).cloned()
                    {
                        // The first generic argument is the element type; its validity
                        // is diagnosed by `check_generic_refereence`.
                        return eval_type(context, &arg, pos);
                    }

                    // The file/component descriptor lives in the simulator, so its
                    // slot is backed by a throwaway 32-bit width.
                    width.push(Some(32));
                    ir::TypeKind::Bit
                }
                _ => {
                    let token: TokenRange = symbol.found.token.into();
                    return Err(ir_error!(token));
                }
            }
        } else if matches!(path.kind, GenericSymbolPathKind::TypeLiteral)
            && path.paths.len() == 1
            && path.paths[0].arguments.is_empty()
        {
            // Fixed type given as generic arg
            match path.paths[0].base.to_string().as_str() {
                "p8" => {
                    width.push(Some(8));
                    is_positive = true;
                    ir::TypeKind::Bit
                }
                "p16" => {
                    width.push(Some(16));
                    is_positive = true;
                    ir::TypeKind::Bit
                }
                "p32" => {
                    width.push(Some(32));
                    is_positive = true;
                    ir::TypeKind::Bit
                }
                "p64" => {
                    width.push(Some(64));
                    is_positive = true;
                    ir::TypeKind::Bit
                }
                "u8" => {
                    width.push(Some(8));
                    ir::TypeKind::Bit
                }
                "u16" => {
                    width.push(Some(16));
                    ir::TypeKind::Bit
                }
                "u32" => {
                    width.push(Some(32));
                    ir::TypeKind::Bit
                }
                "u64" => {
                    width.push(Some(64));
                    ir::TypeKind::Bit
                }
                "i8" => {
                    width.push(Some(8));
                    signed = true;
                    ir::TypeKind::Bit
                }
                "i16" => {
                    width.push(Some(16));
                    signed = true;
                    ir::TypeKind::Bit
                }
                "i32" | "f32" => {
                    width.push(Some(32));
                    signed = true;
                    ir::TypeKind::Bit
                }
                "i64" | "f64" => {
                    width.push(Some(64));
                    signed = true;
                    ir::TypeKind::Bit
                }
                "bbool" => ir::TypeKind::Bit,
                "lbool" => ir::TypeKind::Logic,
                "string" => ir::TypeKind::String,
                _ => ir::TypeKind::Unknown,
            }
        } else if let GenericSymbolPathKind::VariableType(widths) = &path.kind {
            // A variable type (`bit<N>` / `logic<N>`) passed as a generic
            // argument carries its width in the path kind; `logic` is 4-state,
            // `bit` (and anything else here) is 2-state.
            for w in widths {
                width.push(Some(*w));
            }
            if path.paths.last().map(|p| p.base.to_string()).as_deref() == Some("logic") {
                ir::TypeKind::Logic
            } else {
                ir::TypeKind::Bit
            }
        } else {
            ir::TypeKind::Unknown
        }
    };

    let width_expr = ir::WidthExpr::from_shape(&width);
    let mut r#type = ir::Type::new(kind);
    r#type.signed = signed;
    r#type.is_positive = is_positive;
    r#type.array = array;
    if width_expr.len() == width.as_slice().len() {
        r#type.set_parametric_width(width, width_expr);
    } else {
        r#type.set_concrete_width(width);
    }
    Ok(r#type)
}

/// A struct/union member is emitted inside a `struct packed`, where an unpacked
/// array is illegal SystemVerilog. Spelling one directly (`m: t [8]`) is a
/// parse error, but a `type` alias carries one past the grammar.
fn check_unpacked_member(
    context: &mut Context,
    member: &Symbol,
    token: &TokenRange,
    r#type: &ir::Type,
) {
    if context.in_generic || r#type.array.is_empty() {
        return;
    }

    context.insert_error(AnalyzerError::unpacked_struct_union_member(
        &member.token.to_string(),
        token,
    ));
}

/// Another member of a union could reinterpret a clock/reset member as a value
/// of another type, which is not allowed outside an explicit cast.
fn check_clock_reset_union_member(
    context: &mut Context,
    member: &Symbol,
    token: &TokenRange,
    r#type: &ir::Type,
) {
    if context.in_generic || !r#type.include_clock_reset() {
        return;
    }

    context.insert_error(AnalyzerError::clock_reset_union_member(
        &member.token.to_string(),
        token,
    ));
}

/// A struct having a clock/reset member, nested ones included, has to be made
/// of that kind only, so that any bit of it is of that kind.
fn check_clock_reset_struct_members(
    context: &mut Context,
    members: &[ir::TypeKindMember],
    symbol: &Symbol,
) {
    if context.in_generic {
        return;
    }

    let kinds: Vec<_> = members.iter().flat_map(|x| x.r#type.leaf_kinds()).collect();
    if kinds.contains(&&ir::TypeKind::Unknown) {
        return;
    }

    let has_clock_reset = members.iter().any(|x| x.r#type.include_clock_reset());
    if has_clock_reset && kinds.iter().any(|x| *x != kinds[0]) {
        let token: TokenRange = symbol.token.into();
        context.insert_error(AnalyzerError::mixed_clock_reset_struct_member(&token));
    }
}

fn check_struct_union_members(
    context: &mut Context,
    members: &[ir::TypeKindMember],
    symbol: &Symbol,
) {
    if context.in_generic {
        return;
    }

    // SV-imported and unknown types have indeterminate 2/4-state, so accept them as either.
    let is_indeterminate = |t: &ir::Type| t.is_systemverilog() || t.is_unknown();
    let all_4state = members
        .iter()
        .all(|x| x.r#type.is_4state() || is_indeterminate(&x.r#type));
    let all_2state = members
        .iter()
        .all(|x| x.r#type.is_2state() || is_indeterminate(&x.r#type));
    if !(all_4state || all_2state) {
        let token: TokenRange = symbol.token.into();
        context.insert_error(AnalyzerError::mixed_struct_union_member(&token));
    }
}

pub fn eval_clock(context: &mut Context, value: &AlwaysFfDeclaration) -> IrResult<ir::FfClock> {
    let token: TokenRange = value.into();

    if let Some(x) = &value.always_ff_declaration_opt {
        let path = x
            .always_ff_event_list
            .always_ff_clock
            .hierarchical_identifier
            .as_ref();

        let path: VarPathSelect = Conv::conv(context, path)?;
        let (path, select, token) = path.into();

        if let Some((id, comptime)) = context.find_path(&path) {
            let (index, select) = select.split(comptime.r#type.array.dims());

            // Array select type check
            let _ = index.eval_comptime(context, &comptime.r#type, true);

            let index = index.to_index();

            let dim = comptime.r#type.selected_dimension(&index, &select);
            if !comptime.r#type.is_clock() || dim.0 != 0 || dim.1 != 0 || select.is_range() {
                context.insert_error(AnalyzerError::invalid_clock(
                    &path.to_string(),
                    &comptime.token,
                ));
            }

            Ok(ir::FfClock {
                id,
                index,
                select,
                comptime,
            })
        } else {
            Err(ir_error!(token))
        }
    } else if let Some((x, id)) = context.get_default_clock() {
        let token = value.always_ff.always_ff_token.token;
        context.add_reference(id, token);
        Ok(x)
    } else {
        context.insert_error(AnalyzerError::missing_clock_signal(&token));
        Err(ir_error!(token))
    }
}

pub fn eval_reset(
    context: &mut Context,
    value: &AlwaysFfDeclaration,
) -> IrResult<Option<ir::FfReset>> {
    let token: TokenRange = value.into();

    if !value.has_if_reset() {
        if value.has_explicit_reset() {
            context.insert_error(AnalyzerError::missing_if_reset(&token));
        }
        return Ok(None);
    }

    if let Some(x) = &value.always_ff_declaration_opt
        && let Some(x) = &x.always_ff_event_list.always_ff_event_list_opt
    {
        let path = x.always_ff_reset.hierarchical_identifier.as_ref();
        let path: VarPathSelect = Conv::conv(context, path)?;
        let (path, select, token) = path.into();

        if let Some((id, comptime)) = context.find_path(&path) {
            let (index, select) = select.split(comptime.r#type.array.dims());

            // Array select type check
            let _ = index.eval_comptime(context, &comptime.r#type, true);

            let index = index.to_index();

            let dim = comptime.r#type.selected_dimension(&index, &select);
            if !comptime.r#type.is_reset() || dim.0 != 0 || dim.1 != 0 || select.is_range() {
                context.insert_error(AnalyzerError::invalid_reset(
                    &path.to_string(),
                    &comptime.token,
                ));
            }

            Ok(Some(ir::FfReset {
                id,
                index,
                select,
                comptime,
            }))
        } else {
            Err(ir_error!(token))
        }
    } else if let Some((x, id)) = context.get_default_reset() {
        let token = value.always_ff.always_ff_token.token;
        context.add_reference(id, token);
        Ok(Some(x))
    } else {
        context.insert_error(AnalyzerError::missing_reset_signal(&token));
        Err(ir_error!(token))
    }
}

pub fn eval_width_select(
    context: &mut Context,
    path: &VarPath,
    r#type: &ir::Type,
    width_select: VarSelect,
) -> Option<VarSelect> {
    if r#type.is_struct_union() && !r#type.width().is_empty() && !width_select.is_empty() {
        let part_select = PartSelectPath {
            base: r#type.clone(),
            path: path.clone(),
            part_select: vec![],
        };
        part_select.to_base_select(context, &width_select)
    } else {
        Some(width_select)
    }
}

pub fn eval_generate_for_range(
    context: &mut Context,
    range: &Range,
    rev: bool,
    step: Option<(&AssignmentOperator, &Expression)>,
    token: TokenRange,
) -> IrResult<Vec<usize>> {
    let for_range = build_for_range_inner(context, range, rev, step, true)?;
    for_range.eval_iter(context).ok_or_else(|| ir_error!(token))
}

/// Build a `ForRange` from syntactic elements of a for-loop.
pub fn build_for_range(
    context: &mut Context,
    range: &Range,
    rev: bool,
    step: Option<(&AssignmentOperator, &Expression)>,
) -> IrResult<ir::ForRange> {
    build_for_range_inner(context, range, rev, step, false)
}

fn build_for_range_inner(
    context: &mut Context,
    range: &Range,
    rev: bool,
    step: Option<(&AssignmentOperator, &Expression)>,
    require_const: bool,
) -> IrResult<ir::ForRange> {
    let (beg, end, inclusive) = if require_const {
        eval_range_const(context, range)?
    } else {
        eval_range(context, range)?
    };

    if let Some((op, expr)) = step {
        let mut step_expr: ir::Expression = Conv::conv(context, expr)?;
        let step_comptime = step_expr.eval_comptime(context, None);
        let step_value = step_comptime.get_value()?;
        let step_val = step_value.to_usize_saturating().unwrap_or(0);
        let step_negative = step_value.is_semantically_not_positive() && step_val != 0;
        let op: ir::Op = Conv::conv(context, op)?;

        if matches!(op, ir::Op::Add) {
            // An additive step of 0 never advances the induction variable. The
            // unroll path bails in eval_iter, but a dynamic-range loop reaches
            // build_for_statement and would emit an infinite `for (; ; i += 0)`.
            if step_val == 0 {
                let token: TokenRange = expr.into();
                context.insert_error(AnalyzerError::invalid_for_step(
                    InvalidForStepKind::ZeroStep,
                    &token,
                ));
                return Err(ir_error!(token));
            }
            if step_negative {
                let token: TokenRange = expr.into();
                context.insert_error(AnalyzerError::invalid_for_step(
                    InvalidForStepKind::NeverAdvances,
                    &token,
                ));
                return Err(ir_error!(token));
            }
            // Honor `rev` for additive steps so the unrolled iteration order
            // matches the emitted descending `for (i = hi; i >= lo; i -= step)`.
            if rev {
                Ok(ir::ForRange::Reverse {
                    start: beg,
                    end,
                    inclusive,
                    step: step_val,
                })
            } else {
                Ok(ir::ForRange::Forward {
                    start: beg,
                    end,
                    inclusive,
                    step: step_val,
                })
            }
        } else if rev {
            // A reverse loop is emitted as `for (i = hi; i >= lo; <step>)`, so a
            // non-additive step (`*=`, `<<=`, ...) cannot be inverted to descend
            // toward the lower bound and would never terminate. Reject it rather
            // than emit a broken loop.
            let token: TokenRange = range.into();
            context.insert_error(AnalyzerError::invalid_for_step(
                InvalidForStepKind::NonAdditiveReverse,
                &token,
            ));
            Err(ir_error!(token))
        } else {
            // A forward stepped loop runs while `i < end`, so the step must
            // strictly increase the induction variable. Ops that can only
            // hold or decrease it (and identity step values) would emit an
            // infinite SV loop while the unroller sees ≤1 iteration.
            let never_advances = match op {
                ir::Op::Sub
                | ir::Op::Div
                | ir::Op::Rem
                | ir::Op::BitAnd
                | ir::Op::ArithShiftR
                | ir::Op::LogicShiftR => true,
                ir::Op::Mul => step_val <= 1,
                ir::Op::BitOr | ir::Op::BitXor | ir::Op::ArithShiftL | ir::Op::LogicShiftL => {
                    step_val == 0
                }
                _ => false,
            };
            if never_advances {
                let token: TokenRange = expr.into();
                context.insert_error(AnalyzerError::invalid_for_step(
                    InvalidForStepKind::NeverAdvances,
                    &token,
                ));
                return Err(ir_error!(token));
            }
            const INDUCTION_MAX: usize = i32::MAX as usize;
            let end_val = end.eval_value(context).map(|end_val| {
                if inclusive {
                    end_val.saturating_add(1)
                } else {
                    end_val
                }
            });
            let scannable = end_val.is_some() || !matches!(op, ir::Op::Add);
            if let Some(start_val) = beg.eval_value(context)
                && scannable
            {
                let limit = context.config.evaluate_size_limit;
                let mut i = start_val;
                let mut n = 0usize;
                while end_val.is_none_or(|end_val| i < end_val) && n <= limit {
                    match op.eval(i, step_val) {
                        Some(next) if next > INDUCTION_MAX => {
                            let token: TokenRange = expr.into();
                            context.insert_error(AnalyzerError::for_loop_overflow(&token));
                            return Err(ir_error!(token));
                        }
                        Some(next) if next > i => i = next,
                        _ if end_val.is_some() => {
                            let token: TokenRange = expr.into();
                            context.insert_error(AnalyzerError::invalid_for_step(
                                InvalidForStepKind::StopsAdvancing,
                                &token,
                            ));
                            return Err(ir_error!(token));
                        }
                        _ => break,
                    }
                    n += 1;
                }
            }
            Ok(ir::ForRange::Stepped {
                start: beg,
                end,
                inclusive,
                step: step_val,
                op,
            })
        }
    } else if rev {
        Ok(ir::ForRange::Reverse {
            start: beg,
            end,
            inclusive,
            step: 1,
        })
    } else {
        Ok(ir::ForRange::Forward {
            start: beg,
            end,
            inclusive,
            step: 1,
        })
    }
}

/// Preserve a procedural loop, including constant ranges, in the shared IR.
pub fn build_for_statement(
    context: &mut Context,
    value: &ForStatement,
    r#type: &ir::Type,
    clock_domain: ClockDomain,
    for_range: ir::ForRange,
    token: TokenRange,
) -> IrResult<ir::StatementBlock> {
    let var_name = value.identifier.text();

    let index = value.identifier.text();
    let path = VarPath::new(index);
    let kind = VarKind::Const;
    let comptime = Comptime::from_type(r#type.clone(), clock_domain, token);

    let loop_var_id = context.insert_var_path(path.clone(), comptime.clone());
    let values = if let Some(total_width) = r#type.total_width() {
        vec![Value::new_x(total_width, r#type.signed)]
    } else {
        vec![]
    };
    let array_limit = context.config.evaluate_array_limit;
    let variable = Variable::new(
        loop_var_id,
        path,
        kind,
        comptime.r#type.clone(),
        values,
        context.get_affiliation(),
        &token,
        array_limit,
    );
    context.insert_variable(loop_var_id, variable);

    context.for_ranges.push((loop_var_id, for_range.clone()));
    let body: IrResult<ir::StatementBlock> = Conv::conv(context, value.statement_block.as_ref());
    context.for_ranges.pop();
    let body = body?;

    Ok(ir::StatementBlock(vec![ir::Statement::For(Box::new(
        ir::ForStatement {
            var_id: loop_var_id,
            var_name,
            var_type: r#type.clone(),
            range: for_range,
            body: body.0,
            token,
        },
    ))]))
}

/// Whether a call of `symbol` has a value.  What is not known to have none, as
/// a SystemVerilog function, is taken to have one.
fn has_return_value(symbol: &Symbol) -> bool {
    match &symbol.kind {
        SymbolKind::SystemFunction(x) => !x.is_task,
        SymbolKind::Function(x) => x.ret.is_some(),
        SymbolKind::ModportFunctionMember(x) => {
            symbol_table::get(x.function).is_none_or(|x| has_return_value(&x))
        }
        _ => true,
    }
}

pub fn eval_function_call(
    context: &mut Context,
    value: &IdentifierFactor,
    token: TokenRange,
) -> IrResult<ir::Expression> {
    if let Some(x) = &value.identifier_factor_opt
        && let IdentifierFactorOptGroup::FunctionCall(x) = x.identifier_factor_opt_group.as_ref()
    {
        // A component method call in expression position hoists to its own
        // zero-time statement; builtin $tb methods return nothing. Testbench
        // components only exist inside #[test] modules, so the probe (one
        // extra resolve per multi-segment call) is skipped elsewhere.
        if context.in_test_module
            && let Some(tb_stmt) = tb_method_call(
                context,
                value.expression_identifier.as_ref(),
                &x.function_call,
                token,
                TbMethodCallPosition::Value,
            )?
        {
            let ir::Statement::TbMethodCall(method_call) = tb_stmt else {
                unreachable!()
            };
            if method_call.method.has_return_value() {
                return hoist_component_method_call(context, method_call, token);
            }
            context.insert_error(AnalyzerError::invalid_factor(
                None,
                "testbench method without return value",
                &token,
                &[],
            ));
            return Err(ir_error!(token));
        }

        let mut args = if let Some(x) = &x.function_call.function_call_opt {
            argument_list(context, x.argument_list.as_ref())?
        } else {
            ir::Arguments::Null
        };

        let resolved_path = context.resolve_path(value.expression_identifier.as_ref().into());
        let symbol = symbol_table::resolve(&resolved_path).map_err(|_| ir_error!(token))?;

        if !has_return_value(&symbol.found) {
            context.insert_error(AnalyzerError::invalid_factor(
                Some(&symbol.found.token.text.to_string()),
                "function without return value",
                &token,
                &[],
            ));
            return Err(ir_error!(token));
        }

        match &symbol.found.kind {
            SymbolKind::SystemFunction(_) => {
                let name = symbol.found.token.text;
                let args = args.to_system_function_args(context, &symbol.found);
                check_initial_assign_system_function_args(context, &symbol.found, &args);
                let ret = ir::SystemFunctionCall::new(context, name, args, token)?;
                Ok(ir::Expression::Term(Box::new(
                    ir::Factor::SystemFunctionCall(ret),
                )))
            }
            SymbolKind::Function(x) if x.is_proto => {
                if context.in_generic {
                    let ret =
                        function_call(context, value.expression_identifier.as_ref(), args, token)?;

                    Ok(ir::Expression::Term(Box::new(ir::Factor::FunctionCall(
                        ret,
                    ))))
                } else {
                    Err(ir_error!(token))
                }
            }
            SymbolKind::Function(_) | SymbolKind::ModportFunctionMember(_) => {
                let ret =
                    function_call(context, value.expression_identifier.as_ref(), args, token)?;

                Ok(ir::Expression::Term(Box::new(ir::Factor::FunctionCall(
                    ret,
                ))))
            }
            SymbolKind::SystemVerilog => {
                let mut x = Comptime::create_unknown(token);
                x.is_const = true;
                // The external function is opaque, but its arguments are not.
                x.runtime_dependent = !args.eval_elaboration_const(context);
                Ok(ir::Expression::Term(Box::new(ir::Factor::Value(x))))
            }
            _ => {
                let name = symbol.found.token.text.to_string();
                let kind = symbol.found.kind.to_kind_name();
                context.insert_error(AnalyzerError::call_non_function(&name, &kind, &token));
                Err(ir_error!(token))
            }
        }
    } else {
        unreachable!();
    }
}

pub fn eval_struct_constructor(
    context: &mut Context,
    value: &IdentifierFactor,
    token: TokenRange,
) -> IrResult<ir::Expression> {
    if let Some(x) = &value.identifier_factor_opt
        && let IdentifierFactorOptGroup::StructConstructor(x) =
            x.identifier_factor_opt_group.as_ref()
    {
        let items: Vec<_> = x.struct_constructor.struct_constructor_list.as_ref().into();
        let default = &x.struct_constructor.struct_constructor_opt;

        let path: GenericSymbolPath = value.expression_identifier.as_ref().into();
        let r#type = symbol::Type {
            modifier: vec![],
            kind: symbol::TypeKind::UserDefined(symbol::UserDefinedType { path, symbol: None }),
            width: vec![],
            array: vec![],
            array_type: None,
            is_const: false,
            token,
        };
        let r#type = r#type.to_ir_type(context, TypePosition::Variable)?;

        let members = match &r#type.kind {
            ir::TypeKind::Struct(x) => &x.members,
            ir::TypeKind::SystemVerilog => &vec![],
            // A union stores one member at a time, so a pattern naming its
            // members has no value to build. SystemVerilog leaves the case to
            // the tool -- implementations disagree on which forms are legal
            // and on what they mean -- so emitting one is not portable.
            ir::TypeKind::Union(_) => {
                context.insert_error(AnalyzerError::mismatch_type(
                    MismatchTypeKind::UnionConstructor,
                    &token,
                ));
                return Err(ir_error!(token));
            }
            _ => {
                context.insert_error(AnalyzerError::mismatch_type(
                    MismatchTypeKind::NonStructType {
                        actual: r#type.kind.to_string(),
                    },
                    &token,
                ));
                return Err(ir_error!(token));
            }
        };

        let mut exprs = HashMap::default();
        for item in items {
            let name = item.identifier.text();
            exprs.insert(name, item.expression.as_ref().clone());
        }

        let mut ret = vec![];
        for x in members {
            let (_, expr) = if let Some(expr) = exprs.get(&x.name) {
                eval_expr(context, Some(x.r#type.clone()), expr, false)?
            } else if let Some(expr) = default {
                eval_expr(context, Some(x.r#type.clone()), &expr.expression, false)?
            } else {
                context.insert_error(AnalyzerError::unknown_member(
                    "struct constructor",
                    &x.name.to_string(),
                    &token,
                ));
                return Err(ir_error!(token));
            };

            ret.push((x.name, expr));
        }

        let comptime = Box::new(Comptime::create_unknown(token));
        Ok(ir::Expression::StructConstructor(
            Box::new(r#type),
            ret,
            comptime,
        ))
    } else {
        unreachable!();
    }
}

/// A member path whose first segment is a module instance: a hierarchical
/// testbench reference (`dut.u_core.pc`) or one of its misuse forms.
enum HierReference {
    Resolved {
        /// Instance names from the referencing module down to the target.
        inst_path: Vec<StrId>,
        var_path: VarPath,
        r#type: Box<ir::Type>,
        /// A struct/union member named by trailing segments, read as a bit
        /// range of the whole variable.
        part_select: Option<Box<PartSelectPath>>,
    },
    UnknownMember {
        owner: String,
        member: StrId,
    },
    /// First segment is a scalar module instance that has not been
    /// converted yet (declared after the referencing statement).
    NotDeclaredYet,
    InstanceArray(StrId),
    NotHier,
}

fn classify_hier_reference(context: &Context, path: &VarPath) -> HierReference {
    let segs = &path.0;
    if segs.len() < 2 {
        return HierReference::NotHier;
    }

    if let Some(component) = context.inst_components.get(&segs[0]) {
        let mut component = component.as_ref();
        let mut inst_path = vec![segs[0]];
        let mut i = 1;

        loop {
            let ir::Component::Module(module) = component else {
                return HierReference::NotHier;
            };

            // The remaining segments may be a variable path in this module
            // (multi-segment for interface-flattened members) ...
            let var_path = VarPath::from_slice(&segs[i..]);
            if let Some(variable) = module.variables.values().find(|v| v.path == var_path) {
                return HierReference::Resolved {
                    inst_path,
                    var_path,
                    r#type: Box::new(variable.r#type.clone()),
                    part_select: None,
                };
            }

            // ... or a struct/union member of one. A struct is a single
            // variable, so the member resolves against its type, not the
            // variable list. Longest prefix wins: an interface flattens into
            // multi-segment variable paths.
            let holder = module
                .variables
                .values()
                .filter(|v| v.path.0.len() < var_path.0.len() && var_path.0.starts_with(&v.path.0))
                .max_by_key(|v| v.path.0.len());
            if let Some(variable) = holder
                && let Some(part_select) = variable
                    .r#type
                    .expand_struct_union(&variable.path, &[], None)
                    .into_iter()
                    .find(|x| x.path == var_path)
            {
                return HierReference::Resolved {
                    inst_path,
                    var_path: variable.path.clone(),
                    r#type: Box::new(variable.r#type.clone()),
                    part_select: Some(Box::new(part_select)),
                };
            }

            // ... or descend into the child instance whose qualified path
            // (generate prefix then name) begins the remaining segments.
            let child = module.declarations.iter().find_map(|x| {
                let ir::Declaration::Inst(inst) = x else {
                    return None;
                };
                let consumed = ir::qualified_prefix_len(&inst.hierarchy, inst.name, &segs[i..])?;
                Some((&inst.component, consumed))
            });
            let Some((child, consumed)) = child else {
                // Name the struct, not the instance, when a variable path
                // matched but its trailing member did not.
                let (owner_tail, member) = match holder {
                    Some(v) => (v.path.0.as_slice(), segs[i + v.path.0.len()]),
                    None => (&[][..], segs[i]),
                };
                let owner = inst_path
                    .iter()
                    .chain(owner_tail)
                    .map(|x| x.to_string())
                    .collect::<Vec<_>>()
                    .join(".");
                return HierReference::UnknownMember { owner, member };
            };
            inst_path.extend_from_slice(&segs[i..i + consumed]);
            component = child.as_ref();
            i += consumed;
            if i >= segs.len() {
                let owner = inst_path
                    .iter()
                    .map(|x| x.to_string())
                    .collect::<Vec<_>>()
                    .join(".");
                return HierReference::UnknownMember {
                    owner,
                    member: *segs.last().unwrap(),
                };
            }
        }
    }

    // Not converted (yet); classify through the symbol table so misuse gets
    // a diagnostic instead of a silent conversion failure.
    let Some(namespace) = context.current_namespace() else {
        return HierReference::NotHier;
    };
    let Ok(symbol) = symbol_table::resolve((segs[0], &namespace)) else {
        return HierReference::NotHier;
    };
    let SymbolKind::Instance(prop) = &symbol.found.kind else {
        return HierReference::NotHier;
    };
    let Ok(type_symbol) =
        symbol_table::resolve((&prop.type_name.generic_path(), &symbol.found.namespace))
    else {
        return HierReference::NotHier;
    };
    let is_module = match &type_symbol.found.kind {
        SymbolKind::Module(_) | SymbolKind::AliasModule(_) => true,
        SymbolKind::GenericInstance(x) => matches!(
            symbol_table::get_rc(x.base).as_deref().map(|x| &x.kind),
            Some(SymbolKind::Module(_))
        ),
        _ => false,
    };
    if !is_module {
        return HierReference::NotHier;
    }

    if prop.array.is_empty() {
        HierReference::NotDeclaredYet
    } else {
        HierReference::InstanceArray(segs[0])
    }
}

/// The write-side counterpart of the `HierReference::Resolved` arm in
/// [`eval_factor_path_inner`]: turns `dut.u_core.mem[0]` on the left of an
/// assignment into a [`ir::HierAssignDestination`], which the simulator
/// resolves to a buffer offset after elaboration.
///
/// Returns `None` when the path is not a hierarchical reference at all, so the
/// caller can fall through to its ordinary "destination not found" handling.
/// Like the read side this is testbench-only; a hierarchical write from RTL is
/// reported as an invisible identifier.
pub fn to_hier_assign_destination(
    context: &mut Context,
    dst: VarPathSelect,
) -> IrResult<Option<ir::HierAssignDestination>> {
    let (path, select, token) = dst.into();
    let HierReference::Resolved {
        inst_path,
        var_path,
        r#type,
        part_select,
    } = classify_hier_reference(context, &path)
    else {
        return Ok(None);
    };

    if !context.in_tb_block {
        context.insert_error(AnalyzerError::invisible_identifier(
            &path.0[1].to_string(),
            &token,
        ));
        return Err(ir_error!(token));
    }

    let mut comptime = Comptime::from_type(*r#type, ClockDomain::None, token);

    let (array_select, width_select) = select.split(comptime.r#type.array.dims());
    let _ = array_select.eval_comptime(context, &comptime.r#type, true);
    comptime.member_enum = if let Some(part_select) = &part_select {
        part_select.selected_enum_write(&width_select)
    } else if comptime.r#type.writes_packed_enum_element(&width_select) {
        let mut elem = comptime.r#type.clone();
        elem.array.drain(0..array_select.dimension());
        elem.set_concrete_width(Shape::default());
        Some(elem)
    } else {
        None
    }
    .map(Box::new);
    let width_select = if let Some(part_select) = &part_select {
        part_select.to_base_select(context, &width_select)
    } else {
        eval_width_select(context, &var_path, &comptime.r#type, width_select)
    }
    .ok_or_else(|| ir_error!(token))?;

    // An array RANGE destination would need one write per covered element;
    // `to_assign_destinations` does that for local paths and has no
    // hierarchical twin, so reject it rather than write the wrong element.
    if array_select.is_range() {
        return Err(ir_error!(token));
    }

    let index = array_select.to_index();
    comptime.r#type.array.drain(0..index.dimension());
    if !width_select.is_empty() {
        comptime.r#type.flatten_struct_union_enum();
        if let Some(width) = width_select.eval_comptime(context, &comptime.r#type, false) {
            comptime.r#type.set_concrete_width(width);
        }
    }
    comptime.token = token;

    Ok(Some(ir::HierAssignDestination {
        inst_path,
        var_path,
        index,
        select: width_select,
        comptime,
        token,
    }))
}

pub fn eval_factor_path(
    context: &mut Context,
    symbol_path: GenericSymbolPath,
    var_path: VarPathSelect,
    allow_unknown_value: bool,
    token: TokenRange,
) -> IrResult<ir::Factor> {
    // Bounds recursion when a recursive generic function's self-call can't be
    // resolved to a base case here; otherwise it recurses until the native
    // stack overflows.
    context.function_eval_depth += 1;
    context.function_eval_peak = context.function_eval_peak.max(context.function_eval_depth);
    let ret = if context.function_eval_depth > context.config.symbol_eval_depth_limit {
        if context.function_eval_overflow.is_none() {
            context.function_eval_overflow = Some((token, context.function_eval_depth));
        }
        Err(ir_error!(token))
    } else {
        eval_factor_path_inner(context, symbol_path, var_path, allow_unknown_value, token)
    };
    context.function_eval_depth -= 1;
    ret
}

fn eval_factor_path_inner(
    context: &mut Context,
    symbol_path: GenericSymbolPath,
    var_path: VarPathSelect,
    allow_unknown_value: bool,
    token: TokenRange,
) -> IrResult<ir::Factor> {
    let (path, select, _) = var_path.into();

    let (mut generic_path, mapped) = context.resolve_path_mapped(symbol_path);
    // Before unaliasing: a declared alias is not a generic reference here.
    check_generic_refereence(context, &generic_path);
    generic_path.unalias(None);

    // An anonymous loop variable is also registered as `_`.
    if generic_path.is_anonymous() {
        let mut comptime = Comptime::create_unknown(token);
        comptime.is_const = true;
        comptime.is_global = true;
        return Ok(ir::Factor::Anonymous(comptime));
    }

    let found = if context.is_foreign_package_member(&generic_path) {
        None
    } else if let Some(path) = generic_path.to_var_path()
        && let Some((var_id, comptime)) = context.find_path(&path)
    {
        Some((var_id, comptime))
    } else if mapped {
        None
    } else {
        context.find_path(&path)
    };

    // Classified even outside initial/final blocks: reference_table
    // suppresses invisible_identifier for these paths, so misuse inside a
    // test module must be diagnosed here.
    let hier = if found.is_none() && context.in_test_module {
        classify_hier_reference(context, &path)
    } else {
        HierReference::NotHier
    };

    if let Some((var_id, mut comptime)) = found {
        let array_dims = comptime.rebase_part_select();

        let (array_select, width_select) = select.split(array_dims);

        // Array select type check
        let _ = array_select.eval_comptime(context, &comptime.r#type, true);

        if !width_select.is_empty() {
            comptime.member_signed = None;
        }
        let width_select = if let Some(part_select) = &comptime.part_select {
            comptime.member_enum = part_select.selected_enum_read(&width_select).map(Box::new);
            let (select, domain) = part_select
                .to_base_select_with_domain(context, &width_select)
                .ok_or_else(|| ir_error!(token))?;
            comptime.member_select_domain = domain;
            Some(select)
        } else {
            eval_width_select(context, &path, &comptime.r#type, width_select)
        };
        let width_select = width_select.ok_or_else(|| ir_error!(token))?;

        comptime.is_global = false;

        let index = array_select.to_index();
        let array = comptime.r#type.array.clone();
        comptime.r#type.array = index.selected_shape(context, &array, token)?;

        comptime.is_const &= index.is_const() && width_select.is_const();

        // The whole-array value doesn't describe a selected part of it; drop
        // it so consumers resolve the selection from the variable table.
        if (index.dimension() > 0 || !width_select.is_empty())
            && let ValueVariant::NumericArray(values) = &comptime.value
        {
            // Except for a `string`: it has no width to lay out, so the
            // variable table holds nothing to resolve against and the
            // element has to be folded here.
            let element = if comptime.r#type.is_string() && width_select.is_empty() {
                index
                    .eval_value(context)
                    .and_then(|x| array.calc_index(&x))
                    .and_then(|x| values.get(x))
                    .cloned()
            } else {
                None
            };
            comptime.value = match element {
                Some(x) => ValueVariant::Numeric(x),
                None => ValueVariant::Unknown,
            };
        }

        comptime.token = token;
        // A `string` read is only ever its value: there is no variable
        // behind it for a later stage to look up.
        let is_folded_string = comptime.r#type.is_string()
            && width_select.is_empty()
            && matches!(comptime.value, ValueVariant::Numeric(_));
        if comptime.r#type.is_type() || is_folded_string {
            Ok(ir::Factor::Value(comptime))
        } else {
            // Params arrive with evaluated=true (set by eval_expr), which
            // would make gather_context skip applying the select width —
            // and skip the index/select clock-domain check, laundering a
            // foreign-domain index into a const lookup table.
            if !width_select.is_empty() || !index.is_const() || index.is_range() {
                comptime.evaluated = false;
            }
            Ok(ir::Factor::Variable(var_id, index, width_select, comptime))
        }
    } else if let HierReference::Resolved {
        inst_path,
        var_path,
        r#type,
        part_select,
    } = hier
    {
        if !context.in_tb_block {
            context.insert_error(AnalyzerError::invisible_identifier(
                &path.0[1].to_string(),
                &token,
            ));
            return Err(ir_error!(token));
        }

        let mut comptime = Comptime::from_type(*r#type, ClockDomain::None, token);

        let (array_select, width_select) = select.split(comptime.r#type.array.dims());
        let _ = array_select.eval_comptime(context, &comptime.r#type, true);
        // A part-select is unsigned; a whole member keeps its sign and enum type.
        let member_enum = part_select
            .as_ref()
            .and_then(|ps| ps.selected_enum_read(&width_select));
        let packed_enum_elem = if part_select.is_none() {
            comptime.r#type.selected_packed_enum(&width_select)
        } else {
            None
        };
        let member_signed = match part_select.as_ref().and_then(|x| x.part_select.last()) {
            Some(member) if width_select.is_empty() => {
                let mut member = member.r#type.clone();
                member.flatten_struct_union_enum();
                member.signed
            }
            _ => false,
        };
        let width_select = if let Some(part_select) = &part_select {
            part_select.to_base_select(context, &width_select)
        } else {
            eval_width_select(context, &var_path, &comptime.r#type, width_select)
        }
        .ok_or_else(|| ir_error!(token))?;

        let array = comptime.r#type.array.clone();
        let index = array_select.to_index();
        comptime.r#type.array = index.selected_shape(context, &array, token)?;
        if !width_select.is_empty() {
            comptime.r#type.flatten_struct_union_enum();
            if let Some(width) = width_select.eval_comptime(context, &comptime.r#type, false) {
                comptime.r#type.set_concrete_width(width);
            }
            comptime.r#type.signed = member_signed;
            comptime
                .r#type
                .restore_selected_enum(packed_enum_elem, member_enum.as_ref());
        }
        comptime.token = token;

        let source = ir::Factor::HierVariable(Box::new(ir::HierVarRef {
            inst_path,
            var_path,
            index,
            select: width_select,
            array,
            comptime,
        }));
        Ok(source)
    } else if !matches!(hier, HierReference::NotHier) {
        match hier {
            HierReference::UnknownMember { owner, member } => {
                context.insert_error(AnalyzerError::unknown_member(
                    &owner,
                    &member.to_string(),
                    &token,
                ));
            }
            HierReference::NotDeclaredYet => {
                // In a testbench name resolution reports the instance declared
                // below; elsewhere a hierarchical reference is never visible.
                if !context.in_tb_block {
                    context.insert_error(AnalyzerError::invisible_identifier(
                        &path.0[1].to_string(),
                        &token,
                    ));
                }
            }
            HierReference::InstanceArray(name) => {
                context.insert_error(AnalyzerError::invalid_factor(
                    Some(&name.to_string()),
                    "instance array",
                    &token,
                    &[],
                ));
            }
            HierReference::Resolved { .. } | HierReference::NotHier => unreachable!(),
        }
        Err(ir_error!(token))
    } else if let Some(x) = generic_path.to_literal() {
        let x = x.eval_comptime(token);
        Ok(ir::Factor::Value(x))
    } else if let Ok(symbol) = symbol_table::resolve(&generic_path) {
        let is_inernal = context
            .current_namespace()
            .map(|x| symbol.found.namespace.included(&x))
            .unwrap_or(false);
        let factor = if is_inernal {
            eval_factor_symbol(
                context,
                generic_path,
                (*symbol).clone(),
                allow_unknown_value,
                token,
            )?
        } else {
            let maps = generic_path.to_generic_maps();
            eval_factor_symbol_external(
                context,
                generic_path,
                (*symbol).clone(),
                maps,
                allow_unknown_value,
                token,
            )?
        };

        apply_symbol_select(context, factor, select, &symbol.found, token)
    } else {
        Err(ir_error!(token))
    }
}

/// Apply a `select` that the symbol route (`eval_factor_symbol[_external]`)
/// drops.
fn apply_symbol_select(
    context: &mut Context,
    factor: ir::Factor,
    mut select: VarSelect,
    symbol: &Symbol,
    token: TokenRange,
) -> IrResult<ir::Factor> {
    if select.is_empty() {
        return Ok(factor);
    }
    let ir::Factor::Value(mut comptime) = factor else {
        return Ok(factor);
    };
    // Selecting an external/parameter value may fold away the select itself.
    comptime.runtime_dependent |= !select.eval_elaboration_const(context);
    let values = match &comptime.value {
        ValueVariant::NumericArray(values) => values.clone(),
        ValueVariant::Numeric(value) => vec![value.clone()],
        // A value that can't be evaluated (e.g. a proto-bound const) still
        // has to shrink its type, or the select is invisible to the operand
        // and compatibility checks.
        _ => {
            let (array_select, _) = select.clone().split(comptime.r#type.array.dims());
            if array_select.is_range() {
                comptime.r#type.array = array_select.to_index().selected_shape(
                    context,
                    &comptime.r#type.array,
                    token,
                )?;
                return Ok(ir::Factor::Value(comptime));
            }
            reduce_unevaluable_select(context, &mut comptime, select, token);
            return Ok(ir::Factor::Value(comptime));
        }
    };

    let array = comptime.r#type.array.clone();
    let (array_select, width_select) = select.split(array.dims());
    // Array select type check (out-of-range / wrong-order).
    let _ = array_select.eval_comptime(context, &comptime.r#type, true);
    if array_select.is_range() {
        let id = materialize_const(context, &comptime, values, symbol, token)?;
        let index = array_select.to_index();
        comptime.r#type.array = index.selected_shape(context, &array, token)?;
        comptime.is_const &= index.is_const() && width_select.is_const_with_range();
        comptime.is_global &= comptime.is_const;
        comptime.value = ValueVariant::Unknown;
        comptime.evaluated = false;
        comptime.token = token;
        return Ok(ir::Factor::Variable(id, index, width_select, comptime));
    }
    let index = array_select.to_index();
    let is_const_select = index.is_const() && width_select.is_const_with_range();
    comptime.is_const &= is_const_select;
    comptime.is_global &= comptime.is_const;

    if is_const_select
        && let Some(comptime) = fold_symbol_select(
            context,
            &comptime,
            &values,
            &array,
            &index,
            &width_select,
            token,
        )
    {
        return Ok(ir::Factor::Value(comptime));
    }

    // A run-time select needs the whole const: read it as a variable, the same
    // way a local const is read.
    let id = materialize_const(context, &comptime, values, symbol, token)?;

    comptime.r#type.array.drain(0..index.dimension());
    comptime.value = ValueVariant::Unknown;
    comptime.token = token;
    // `gather_context` applies the select width and checks its clock domain
    // only while the comptime isn't evaluated.
    comptime.evaluated = false;
    Ok(ir::Factor::Variable(id, index, width_select, comptime))
}

/// Shrink a type by a select whose value can't be evaluated. A type name and
/// a `$sv` member have no shape to reduce.
fn reduce_unevaluable_select(
    context: &mut Context,
    comptime: &mut Comptime,
    select: VarSelect,
    token: TokenRange,
) {
    if comptime.r#type.is_type() || comptime.r#type.is_systemverilog() {
        return;
    }

    let (array_select, width_select) = select.split(comptime.r#type.array.dims());
    let _ = array_select.eval_comptime(context, &comptime.r#type, true);
    if array_select.is_range() {
        return;
    }

    comptime.r#type.array.drain(0..array_select.dimension());
    if !width_select.is_empty() {
        let clock_reset = comptime.select_clock_reset();
        let enum_elem = comptime.r#type.selected_packed_enum(&width_select);
        comptime.r#type.flatten_struct_union_enum();
        if let Some(width) = width_select.eval_comptime(context, &comptime.r#type, false) {
            comptime.r#type.set_concrete_width(width);
        }
        comptime
            .r#type
            .restore_member(comptime.member_signed, clock_reset.as_ref());
        comptime.r#type.restore_selected_enum(enum_elem, None);
    }
    comptime.token = token;
}

/// Fold a constant select into the selected value. `None` when it can't be
/// evaluated, leaving the caller to read the const at run time.
fn fold_symbol_select(
    context: &mut Context,
    comptime: &Comptime,
    values: &[Value],
    array: &Shape,
    index: &VarIndex,
    select: &VarSelect,
    token: TokenRange,
) -> Option<Comptime> {
    let mut comptime = comptime.clone();
    comptime.r#type.array.drain(0..index.dimension());
    comptime.token = token;
    let indices = index.eval_value(context)?;

    // A partial array index selects a sub-array, which has no single value to
    // fold to. The width select is necessarily empty: it splits off only once
    // every array dimension is indexed.
    if !comptime.r#type.array.is_empty() {
        let (beg, end) = array.calc_range(&indices)?;
        comptime.value = ValueVariant::NumericArray(values.get(beg..=end)?.to_vec());
        return Some(comptime);
    }

    // The select resolves against the element type: the reduction below
    // replaces its width dimensions by the selected width.
    let mut element = comptime.r#type.clone();
    if !select.is_empty() {
        let clock_reset = comptime.select_clock_reset();
        let enum_elem = element.selected_packed_enum(select);
        element.flatten_struct_union_enum();
        comptime.r#type = element.clone();
        if let Some(width) = select.eval_comptime(context, &element, false) {
            comptime.r#type.set_concrete_width(width);
        }
        comptime
            .r#type
            .restore_member(comptime.member_signed, clock_reset.as_ref());
        comptime.r#type.restore_selected_enum(enum_elem, None);
    }

    let flat = array.calc_index(&indices)?;
    let value = values.get(flat)?;
    comptime.value = if comptime.r#type.is_string() && select.is_empty() {
        // An empty select reads the declared width, which for a `string` is the
        // nominal 1 bit rather than the text the element holds.
        ValueVariant::Numeric(value.clone())
    } else {
        let (beg, end) = select.eval_value(context, &element, false)?;
        let mut value = value.select(beg, end);
        value.set_signed(comptime.r#type.signed);
        ValueVariant::Numeric(value)
    };
    Some(comptime)
}

/// Materialize a symbol-resolved const as a variable of the current component.
/// References from the same scope share one variable.
fn materialize_const(
    context: &mut Context,
    comptime: &Comptime,
    values: Vec<Value>,
    symbol: &Symbol,
    token: TokenRange,
) -> IrResult<ir::VarId> {
    let r#type = comptime.r#type.clone();
    let values = fit_array_elements(values, &r#type);
    // An index only resolves when every element of the const is known.
    if values.len() != r#type.total_array().unwrap_or(1).max(1) {
        return Err(ir_error!(token));
    }

    // The namespace keeps generic instances apart: theirs are mangled.
    let name: String = format!("__const_{}_{}", symbol.namespace, symbol.token)
        .chars()
        .map(|x| if x.is_ascii_alphanumeric() { x } else { '_' })
        .collect();
    let affiliation = context.get_affiliation();
    let mut path = VarPath::new(resource_table::insert_str(&name));
    if let Some(id) = reusable_const(context, &path, affiliation, &r#type, &values) {
        return Ok(id);
    }
    if context.find_path(&path).is_some() {
        // Distinct paths can sanitize alike: disambiguate rather than share
        // another const's values.
        path = VarPath::new(resource_table::insert_str(&format!(
            "{name}_{}",
            symbol.id.0
        )));
        if let Some(id) = reusable_const(context, &path, affiliation, &r#type, &values) {
            return Ok(id);
        }
    }

    let mut comptime = comptime.clone();
    comptime.token = token;
    let id = context.insert_var_path(path.clone(), comptime);
    let array_limit = context.config.evaluate_array_limit;
    let variable = Variable::new(
        id,
        path,
        VarKind::Const,
        r#type,
        values,
        affiliation,
        &token,
        array_limit,
    );
    context.insert_variable(id, variable);
    Ok(id)
}

fn reusable_const(
    context: &Context,
    path: &VarPath,
    affiliation: Affiliation,
    r#type: &ir::Type,
    values: &[Value],
) -> Option<ir::VarId> {
    let (id, _) = context.find_path(path)?;
    let variable = context.variables.get(&id)?;
    let reusable = variable.kind == VarKind::Const
        && variable.affiliation == affiliation
        && variable.r#type == *r#type
        && variable.value == values;
    reusable.then_some(id)
}

/// Evaluates a resolved symbol that lives outside the current module: an
/// independent context avoids name conflicts, with the given generic
/// arguments applied.
pub fn eval_factor_symbol_external(
    context: &mut Context,
    path: GenericSymbolPath,
    symbol: ResolveResult,
    maps: Vec<GenericMap>,
    allow_unknown_value: bool,
    token: TokenRange,
) -> IrResult<ir::Factor> {
    let mut external_context = Context::default();
    external_context.inherit(context);

    external_context.push_generic_map(maps);
    let ret =
        external_context.block(|c| eval_factor_symbol(c, path, symbol, allow_unknown_value, token));

    external_context.pop_generic_map();
    context.inherit(&mut external_context);

    ret
}

/// The value of `$define::NAME` given by a numeric `NAME=VALUE` define. Any
/// other value stays opaque, as SystemVerilog text substitution.
fn eval_define_value(
    context: &mut Context,
    path: &GenericSymbolPath,
    token: TokenRange,
) -> Option<Comptime> {
    let [namespace, name] = path.paths.as_slice() else {
        return None;
    };
    let value = context.config.define_values.get(&name.base())?;
    if namespace.base() != resource_table::insert_str("$define") || !name.arguments.is_empty() {
        return None;
    }
    let value = value.to_string();
    let literal = parse_integral_literal(&value)?;
    Some(integral_comptime(context, literal, token))
}

pub fn eval_factor_symbol(
    context: &mut Context,
    path: GenericSymbolPath,
    symbol: ResolveResult,
    allow_unknown_value: bool,
    token: TokenRange,
) -> IrResult<ir::Factor> {
    match &symbol.found.kind {
        SymbolKind::Parameter(x) if !x.is_proto => {
            // Reached while a width names a parameter of a component whose body
            // has not been converted yet, so the declaration default is not
            // what that parameter stands for.
            if let Some((comptime, _)) = context.get_override(
                &symbol.found.namespace,
                &VarPath::new(symbol.found.token.text),
            ) {
                let mut comptime = comptime.clone();
                // A value whose representation is narrower than its type
                // reaches the back end as a store the variable's width does
                // not match.
                if let Some(width) = comptime.r#type.total_width() {
                    comptime.value.expand_value(width);
                }

                comptime.token = token;
                return Ok(ir::Factor::Value(comptime));
            }

            if let Some(expr) = &x.value {
                let mut comptime =
                    context.eval_package_const(&symbol.found, PackageConstUse::Factor, |c| {
                        let r#type = x.r#type.to_ir_type(c, TypePosition::Variable)?;
                        let (mut comptime, _) =
                            c.block(|c| eval_expr(c, Some(r#type), expr, false))?;

                        if let Some(width) = comptime.r#type.total_width() {
                            comptime.value.expand_value(width);
                        }
                        Ok(comptime)
                    })?;

                comptime.token = token;
                return Ok(ir::Factor::Value(comptime));
            }
        }
        SymbolKind::GenericParameter(x) => {
            let default_value = if let Some(x) = &x.default_value
                && let Some(x) = x.to_literal()
            {
                let x = x.eval_comptime(token);
                Some(x)
            } else if allow_unknown_value {
                None
            } else {
                return Err(ir_error!(token));
            };

            if let Ok(proto) = x.bound.resolve_proto_bound(&symbol.found.namespace) {
                match proto {
                    ProtoBound::ProtoModule(_)
                    | ProtoBound::ProtoInterface(_)
                    | ProtoBound::ProtoPackage(_)
                        if context.allow_component_as_factor =>
                    {
                        context.allow_component_as_factor = false;
                        return Ok(ir::Factor::from_component_symbol(&symbol.found, token));
                    }
                    ProtoBound::FactorType(x)
                    | ProtoBound::Enum((_, x))
                    | ProtoBound::Struct((_, x))
                    | ProtoBound::Union((_, x)) => {
                        let r#type = x.to_ir_type(context, TypePosition::Generic)?;
                        let mut x = Comptime::from_type(r#type, ClockDomain::None, token);

                        if let Some(val) = default_value {
                            x.value = val.value;
                        }

                        // GenericParameter is const and global
                        x.is_const = true;
                        x.is_global = true;

                        return Ok(ir::Factor::Value(x));
                    }
                    _ => {}
                }
            } else if matches!(x.bound, GenericBoundKind::Type) {
                let mut x = Comptime::create_unknown(token);

                if let Some(val) = default_value {
                    x.value = val.value;
                }

                // GenericParameter is const and global
                x.is_const = true;
                x.is_global = true;
                x.r#type.kind = ir::TypeKind::Type;

                return Ok(ir::Factor::Value(x));
            } else {
                context.insert_error(AnalyzerError::invalid_factor(
                    Some(&symbol.found.token.to_string()),
                    &symbol.found.kind.to_kind_name(),
                    &token,
                    &[],
                ));
            }
        }
        SymbolKind::GenericConst(x) => {
            if let Ok(proto) = x.bound.resolve_proto_bound(&symbol.found.namespace) {
                match proto {
                    ProtoBound::ProtoModule(_)
                    | ProtoBound::ProtoInterface(_)
                    | ProtoBound::ProtoPackage(_)
                        if context.allow_component_as_factor =>
                    {
                        context.allow_component_as_factor = false;
                        return Ok(ir::Factor::from_component_symbol(&symbol.found, token));
                    }
                    ProtoBound::FactorType(t)
                    | ProtoBound::Enum((_, t))
                    | ProtoBound::Struct((_, t))
                    | ProtoBound::Union((_, t)) => {
                        let r#type = t.to_ir_type(context, TypePosition::Generic)?;

                        let mut comptime = if context.in_generic {
                            // RHS value of generic const may not be evaluated in generic component
                            Comptime::from_type(r#type.clone(), ClockDomain::None, token)
                        } else {
                            let (mut comptime, _) = eval_generic_expr(context, &x.value)?;
                            comptime.r#type = r#type;
                            comptime
                        };
                        comptime.is_const = true;
                        comptime.is_global = true;
                        comptime.token = token;
                        return Ok(ir::Factor::Value(comptime));
                    }
                    _ => {}
                }
            } else if matches!(x.bound, GenericBoundKind::Type) {
                let (mut comptime, _) = eval_generic_expr(context, &x.value)?;
                comptime.is_const = true;
                comptime.is_global = true;
                comptime.token = token;
                return Ok(ir::Factor::Value(comptime));
            }
        }
        SymbolKind::Parameter(x) if x.is_proto && allow_unknown_value => {
            let r#type = x.r#type.to_ir_type(context, TypePosition::Variable)?;
            let mut x = Comptime::from_type(r#type, ClockDomain::None, token);

            x.is_const = true;
            x.is_global = true;

            return Ok(ir::Factor::Value(x));
        }
        SymbolKind::TypeDef(x) if x.is_proto => {
            if allow_unknown_value {
                let mut x = Comptime::create_unknown(token);

                x.is_const = true;
                x.is_global = true;

                return Ok(ir::Factor::Value(x));
            }
        }
        SymbolKind::EnumMember(x) => {
            let enum_symbol = symbol.found.get_parent().unwrap();
            let SymbolKind::Enum(r#enum) = &enum_symbol.kind else {
                unreachable!();
            };

            let factor = match &x.value {
                EnumMemberValue::Unresolved => {
                    context.insert_error(AnalyzerError::referring_before_definition(
                        &symbol.found.token.to_string(),
                        &token,
                    ));
                    None
                }
                EnumMemberValue::ImplicitValue(x) => {
                    let value = Value::new_biguint(x.clone(), r#enum.width, false);
                    Some(ir::Factor::create_value(value, token))
                }
                EnumMemberValue::ExplicitValue(x, _) => {
                    let (mut x, _) = eval_expr(context, None, x, false)?;
                    x.token = token;
                    // Coerce to the enum width like the ImplicitValue arm: otherwise the
                    // expression's own width (32 for a bare literal) becomes the member's
                    // IR width, while the emitted SV casts every member to enum width.
                    // Untyped enums keep width 0 in EnumProperty, so leave those alone.
                    if r#enum.width > 0
                        && let Ok(value) = x.get_value()
                    {
                        let mut value = value.clone();
                        if value.width() < r#enum.width {
                            value = value.expand(r#enum.width, value.signed()).into_owned();
                        }
                        value.trunc(r#enum.width);
                        // Match the ImplicitValue arm's unsigned values.
                        value.set_signed(false);
                        Some(ir::Factor::create_value(value, token))
                    } else {
                        Some(ir::Factor::Value(x))
                    }
                }
                EnumMemberValue::UnevaluableValue => None,
            };

            if let Some(mut factor) = factor {
                let enum_type = factor.comptime().r#type.clone();
                let type_kind = ir::TypeKind::Enum(Arc::new(ir::TypeKindEnum {
                    id: enum_symbol.id,
                    r#type: Box::new(enum_type),
                }));

                let factor_comptime = factor.comptime_mut();
                factor_comptime.r#type.kind = type_kind;
                // The member width lives in TypeKindEnum, so the outer shape must
                // be scalar (else total_width squares it), like to_ir_type's enums.
                factor_comptime.r#type.set_concrete_width(Shape::default());

                return Ok(factor);
            }
        }
        SymbolKind::StructMember(_) => {
            return eval_struct_member(context, &symbol.found, &path, VarPath::default(), token);
        }
        SymbolKind::SystemVerilog => {
            if let Some(x) = eval_define_value(context, &path, token) {
                return Ok(ir::Factor::Value(x));
            }

            let r#type = ir::Type::new(ir::TypeKind::SystemVerilog);
            let mut x = Comptime::from_type(r#type, ClockDomain::None, token);

            // $sv member is const / global
            x.is_const = true;
            x.is_global = true;

            return Ok(ir::Factor::Value(x));
        }
        SymbolKind::Module(_)
        | SymbolKind::AliasModule(_)
        | SymbolKind::Interface(_)
        | SymbolKind::AliasInterface(_)
        | SymbolKind::Package(_)
        | SymbolKind::AliasPackage(_) => {
            if context.allow_component_as_factor {
                context.allow_component_as_factor = false;
                return Ok(ir::Factor::from_component_symbol(&symbol.found, token));
            } else {
                context.insert_error(AnalyzerError::invalid_factor(
                    Some(&symbol.found.token.to_string()),
                    &symbol.found.kind.to_kind_name(),
                    &token,
                    &[],
                ));
            }
        }
        SymbolKind::Instance(x) if context.allow_component_as_factor => {
            context.allow_component_as_factor = false;
            if let Ok(component) =
                symbol_table::resolve_generic_structural(&x.type_name, &symbol.found.namespace)
            {
                let sig = Arc::new(Signature::new(component.found.id));
                let kind = if symbol.found.is_module(true) {
                    ir::TypeKind::Instance(sig.clone(), ir::InstanceKind::Module)
                } else if symbol.found.is_interface(true) {
                    ir::TypeKind::Instance(sig.clone(), ir::InstanceKind::Interface)
                } else {
                    ir::TypeKind::Instance(sig.clone(), ir::InstanceKind::SystemVerilog)
                };
                let r#type = ir::Type::new(kind);

                let comptime = Comptime::from_type(r#type, ClockDomain::None, token);
                return Ok(ir::Factor::Value(comptime));
            }
        }
        SymbolKind::Function(x) if !x.is_proto => {
            context.insert_error(AnalyzerError::invalid_factor(
                Some(&symbol.found.token.to_string()),
                &symbol.found.kind.to_kind_name(),
                &token,
                &[],
            ));
        }
        SymbolKind::SystemFunction(_) => {
            context.insert_error(AnalyzerError::invalid_factor(
                Some(&symbol.found.token.to_string()),
                &symbol.found.kind.to_kind_name(),
                &token,
                &[],
            ));
        }
        // Mangled enum member can't be used directly
        SymbolKind::EnumMemberMangled => {
            context.insert_error(AnalyzerError::undefined_identifier(
                &symbol.found.token.to_string(),
                &symbol.found.token.into(),
            ));
        }
        SymbolKind::Variable(x) => {
            let r#type = x.r#type.to_ir_type(context, TypePosition::Variable)?;
            let x = Comptime::from_type(r#type, x.clock_domain, token);

            return Ok(ir::Factor::Value(x));
        }
        // Reached only when evaluated without IR context (e.g. cast emit in emitter)
        SymbolKind::Port(x) => {
            let r#type = x.r#type.to_ir_type(context, TypePosition::Variable)?;
            let x = Comptime::from_type(r#type, x.clock_domain, token);

            return Ok(ir::Factor::Value(x));
        }
        SymbolKind::ModportVariableMember(x) => {
            let variable = symbol_table::get_rc(x.variable).unwrap();
            if let SymbolKind::Variable(x) = &variable.kind {
                let r#type = x.r#type.to_ir_type(context, TypePosition::Variable)?;
                let x = Comptime::from_type(r#type, x.clock_domain, token);

                return Ok(ir::Factor::Value(x));
            }
        }
        SymbolKind::Enum(_)
        | SymbolKind::Struct(_)
        | SymbolKind::Union(_)
        | SymbolKind::TypeDef(_) => {
            let r#type = symbol::Type {
                modifier: vec![],
                kind: symbol::TypeKind::UserDefined(symbol::UserDefinedType { path, symbol: None }),
                width: vec![],
                array: vec![],
                array_type: None,
                is_const: true,
                token,
            };
            let r#type = r#type.to_ir_type(context, TypePosition::Variable)?;
            let x = Comptime {
                value: ValueVariant::Type(Box::new(r#type)),
                r#type: ir::Type::new(ir::TypeKind::Type),
                is_const: true,
                is_global: true,
                token,
                ..Default::default()
            };

            return Ok(ir::Factor::Value(x));
        }
        SymbolKind::ProjectProperty(x) => {
            let value = match &x.value {
                veryl_metadata::ProjectProperty::Int(x) => Value::new(*x as u64, 64, true),
                veryl_metadata::ProjectProperty::Bool(x) => {
                    if *x {
                        Value::new(1, 1, false)
                    } else {
                        Value::new(0, 1, false)
                    }
                }
            };
            let comptime = Comptime::create_value(value, symbol.found.token.into());
            return Ok(ir::Factor::Value(comptime));
        }
        _ => (),
    }
    Err(ir_error!(token))
}

/// A target that is not self-determined stays unfolded, so that each
/// comparison can size it again.
pub fn eval_case_target(context: &mut Context, tgt: &mut ir::Expression) -> Comptime {
    let prev = context.disalbe_const_opt;
    context.disalbe_const_opt |= !tgt.is_self_determined();
    let ret = tgt.eval_comptime(context, None).clone();
    context.disalbe_const_opt = prev;
    ret
}

/// The sign and width a `case` target or pattern value has on its own.
#[derive(Clone, Copy)]
pub struct CaseOperand {
    signed: bool,
    width: usize,
    /// The width it adds to the one SystemVerilog sizes the whole `case` at.
    sv_width: usize,
    /// Its value can change with the width it is evaluated at.
    widens: bool,
    /// Its value can change with the sign it is evaluated with.
    sign_sensitive: bool,
    /// The bit length of a non-negative constant.
    magnitude: Option<usize>,
    /// It is a range bound, compared by order rather than equality.
    bound: bool,
    /// An exclusive upper bound, emitted as `(hi)-1`.
    exclusive: bool,
    is_const: bool,
    is_zero: bool,
    is_min: bool,
    known: bool,
    is_string: bool,
    token: TokenRange,
}

impl CaseOperand {
    /// `expr` is not yet evaluated, or was evaluated by `eval_case_target`.
    pub fn new(context: &mut Context, expr: &ir::Expression) -> Self {
        let mut probe = expr.clone();
        let comptime = probe.eval_comptime(context, None);
        let r#type = &comptime.r#type;
        let known = !(r#type.is_unknown() || r#type.is_systemverilog() || r#type.is_type());
        let self_determined = expr.is_self_determined();
        let width = comptime.expr_context.width;
        let signed = comptime.expr_context.signed;
        let value = comptime
            .get_value()
            .ok()
            .filter(|x| comptime.is_const && width > 0 && !x.is_xz());
        let msb_set = value.is_some_and(|x| !x.select(width - 1, width - 1).is_zero());
        let non_negative = value.is_some() && !(signed && msb_set);
        let is_zero = value.is_some_and(|x| x.is_zero());
        let is_min = signed
            && msb_set
            && value.is_some_and(|x| width == 1 || x.select(width - 2, 0).is_zero());
        let magnitude = value
            .filter(|_| non_negative)
            .and_then(|x| x.to_u64())
            .map(|x| (u64::BITS - x.leading_zeros()) as usize);
        Self {
            signed,
            width,
            sv_width: width,
            // An unsized fill takes the context's width; only `'0` is the
            // same at every width.
            widens: !self_determined
                || (width == 0 && !comptime.get_value().is_ok_and(|x| x.is_zero())),
            sign_sensitive: !(non_negative && self_determined),
            magnitude,
            bound: false,
            exclusive: false,
            is_const: comptime.is_const,
            is_zero,
            is_min,
            known,
            is_string: r#type.is_string(),
            token: expr.token_range(),
        }
    }

    fn bound(self) -> Self {
        Self {
            bound: true,
            ..self
        }
    }

    /// `(hi)-1` has at least the 32 bits of `1`.
    fn exclusive_bound(self) -> Self {
        Self {
            sv_width: self.width.max(32),
            exclusive: true,
            ..self.bound()
        }
    }

    /// The `values` SystemVerilog, sizing and signing `target` and all of
    /// them together, may compare differently from Veryl, which compares each
    /// with the target alone.
    fn mismatches<'a>(target: &Self, values: &'a [Self]) -> Vec<(&'a Self, CaseLabelMismatch)> {
        if !target.known || values.iter().any(|x| !x.known) {
            return Vec::new();
        }
        let width = values
            .iter()
            .map(|x| x.sv_width)
            .fold(target.width, usize::max);
        let signed = target.signed && values.iter().all(|x| x.signed);
        values
            .iter()
            .filter_map(|x| {
                // `(hi)-1` wraps at the minimum of the type it is evaluated
                // in, which a signed bound reaches only if nothing widens it.
                let wraps = !x.is_const
                    || (!signed && x.is_zero)
                    || (signed && x.is_min && x.width >= width);
                if x.exclusive && wraps {
                    return Some((x, CaseLabelMismatch::ExclusiveBound));
                }
                let widens = x.widens || target.widens;
                let width_kept = x.width.max(target.width) == width || !widens;
                // A negative target extended either way differs from a
                // non-negative constant narrower than its sign bit.
                let below_target_sign = x.magnitude.is_some_and(|m| m < target.width);
                let sign_kept = (target.signed && x.signed) == signed
                    || !(target.sign_sensitive || x.sign_sensitive)
                    || (!x.bound && !widens && target.width == width && x.width == width)
                    || (!x.bound && !widens && !x.sign_sensitive && below_target_sign);
                (!(width_kept && sign_kept)).then_some((x, CaseLabelMismatch::Joint))
            })
            .collect()
    }

    pub fn check(context: &mut Context, target: &Self, values: &[Self]) {
        // A generic definition's widths are known only per instance.
        if context.in_generic {
            return;
        }
        for (x, kind) in Self::mismatches(target, values) {
            context.insert_error(AnalyzerError::mismatch_case_label(kind, &x.token));
        }
    }
}

/// Each value is evaluated within its comparison with `tgt`, as in an `if`,
/// and its own shape appended to `operands`.
pub fn case_patterns(
    context: &mut Context,
    cond: &CaseCondition,
    tgt: &ir::Expression,
    operands: &mut Vec<CaseOperand>,
) -> IrResult<Vec<ir::CasePattern>> {
    let mut ret = Vec::with_capacity(1 + cond.case_condition_list.len());
    ret.push(range_item_pattern(
        context,
        &cond.range_item,
        tgt,
        operands,
    )?);
    for x in &cond.case_condition_list {
        ret.push(range_item_pattern(context, &x.range_item, tgt, operands)?);
    }
    Ok(ret)
}

/// Gives `value` the context of its comparison with `tgt`.
fn eval_against_target(
    context: &mut Context,
    tgt: &ir::Expression,
    op: Op,
    value: ir::Expression,
    value_first: bool,
) -> ir::Expression {
    let comptime = Box::new(Comptime::create_unknown(value.token_range()));
    let (x, y) = if value_first {
        (Box::new(value), Box::new(tgt.clone()))
    } else {
        (Box::new(tgt.clone()), Box::new(value))
    };
    let mut cond = ir::Expression::Binary(x, op, y, comptime);
    let expr_context = cond.gather_context(context);
    cond.apply_context(context, expr_context);
    let ir::Expression::Binary(x, _, y, _) = cond else {
        unreachable!()
    };
    if value_first { *x } else { *y }
}

fn range_item_pattern(
    context: &mut Context,
    range_item: &RangeItem,
    tgt: &ir::Expression,
    operands: &mut Vec<CaseOperand>,
) -> IrResult<ir::CasePattern> {
    let lo: ir::Expression = Conv::conv(context, range_item.range.expression.as_ref())?;
    let lo_operand = CaseOperand::new(context, &lo);
    operands.push(lo_operand);

    let Some(opt) = &range_item.range.range_opt else {
        // A string has no wildcard digits, and `==?` does not take one.
        let op = if lo_operand.is_string {
            Op::Eq
        } else {
            Op::EqWildcard
        };
        let lo = eval_against_target(context, tgt, op, lo, false);
        if !lo.comptime().is_const {
            context.insert_error(AnalyzerError::unevaluable_value(
                UnevaluableValueKind::CaseCondition,
                &range_item.into(),
            ));
        }
        return Ok(ir::CasePattern::Eq(Box::new(lo)));
    };
    let lo = eval_against_target(context, tgt, Op::LessEq, lo, true);
    let hi: ir::Expression = Conv::conv(context, opt.expression.as_ref())?;
    let inclusive = matches!(opt.range_operator.as_ref(), RangeOperator::DotDotEqu(_));
    if let Some(lo) = operands.last_mut() {
        *lo = lo.bound();
    }
    let hi_operand = CaseOperand::new(context, &hi);
    operands.push(if inclusive {
        hi_operand.bound()
    } else {
        hi_operand.exclusive_bound()
    });

    let op = if inclusive { Op::LessEq } else { Op::Less };
    let hi = eval_against_target(context, tgt, op, hi, false);
    Ok(ir::CasePattern::Range {
        lo: Box::new(lo),
        hi: Box::new(hi),
        inclusive,
    })
}

pub fn case_condition(
    context: &mut Context,
    tgt: &ir::Expression,
    cond: &CaseCondition,
) -> IrResult<ir::Expression> {
    let target = Some(CaseOperand::new(context, tgt));
    let mut ret = range_item(context, tgt, &cond.range_item, target)?;
    for x in &cond.case_condition_list {
        let item = range_item(context, tgt, &x.range_item, target)?;
        let comptime = Box::new(Comptime::create_unknown(item.token_range()));
        ret = ir::Expression::Binary(Box::new(ret), Op::LogicOr, Box::new(item), comptime);
    }
    Ok(ret)
}

pub fn range_list(
    context: &mut Context,
    tgt: &ir::Expression,
    list: &RangeList,
) -> IrResult<ir::Expression> {
    let mut ret = range_item(context, tgt, &list.range_item, None)?;
    for x in &list.range_list_list {
        let item = range_item(context, tgt, &x.range_item, None)?;
        let comptime = Box::new(Comptime::create_unknown(item.token_range()));
        ret = ir::Expression::Binary(Box::new(ret), Op::LogicOr, Box::new(item), comptime);
    }
    Ok(ret)
}

/// A `case` item's values (`target` set) are left for their comparisons
/// with the target to evaluate, as in an `if`.
fn range_item(
    context: &mut Context,
    tgt: &ir::Expression,
    range_item: &RangeItem,
    target: Option<CaseOperand>,
) -> IrResult<ir::Expression> {
    fn eval(context: &mut Context, exp: &mut ir::Expression, in_case: bool) -> Comptime {
        if in_case {
            exp.clone().eval_comptime(context, None).clone()
        } else {
            exp.eval_comptime(context, None).clone()
        }
    }

    let mut exp: ir::Expression = Conv::conv(context, range_item.range.expression.as_ref())?;
    let lo_operand = target.map(|_| CaseOperand::new(context, &exp));

    let comptime = eval(context, &mut exp, target.is_some());
    let lo_value = comptime.get_value().ok().and_then(|v| v.to_usize());
    let lo_is_string = comptime.r#type.is_string();
    if !comptime.is_const && range_item.range.range_opt.is_none() {
        context.insert_error(AnalyzerError::unevaluable_value(
            UnevaluableValueKind::CaseCondition,
            &range_item.into(),
        ));
    }

    let ret = if let Some(x) = &range_item.range.range_opt {
        let mut exp0: ir::Expression = Conv::conv(context, x.expression.as_ref())?;

        let token: TokenRange = range_item.into();
        if let (Some(target), Some(lo)) = (target, lo_operand) {
            let hi = CaseOperand::new(context, &exp0);
            let hi = match x.range_operator.as_ref() {
                RangeOperator::DotDot(_) => hi.exclusive_bound(),
                RangeOperator::DotDotEqu(_) => hi.bound(),
            };
            CaseOperand::check(context, &target, &[lo.bound(), hi]);
        }
        let comptime = eval(context, &mut exp0, target.is_some());

        // An empty exclusive range (constant `lo >= hi`) miscompiles: the emitter's
        // `(hi)-1` underflows an unsigned `hi == 0` to a near-universal range.
        if matches!(x.range_operator.as_ref(), RangeOperator::DotDot(_))
            && let (Some(lo), Some(hi)) = (
                lo_value,
                comptime.get_value().ok().and_then(|v| v.to_usize()),
            )
            && lo >= hi
        {
            context.insert_error(AnalyzerError::invalid_range(
                "the lower bound of an exclusive range is not less than the upper bound",
                &token,
            ));
        }

        let comptime = Box::new(Comptime::create_unknown(token));

        match x.range_operator.as_ref() {
            RangeOperator::DotDot(_) => {
                let cond0 = ir::Expression::Binary(
                    Box::new(exp.clone()),
                    Op::LessEq,
                    Box::new(tgt.clone()),
                    comptime.clone(),
                );
                let cond1 = ir::Expression::Binary(
                    Box::new(tgt.clone()),
                    Op::Less,
                    Box::new(exp0.clone()),
                    comptime.clone(),
                );
                ir::Expression::Binary(Box::new(cond0), Op::LogicAnd, Box::new(cond1), comptime)
            }
            RangeOperator::DotDotEqu(_) => {
                let cond0 = ir::Expression::Binary(
                    Box::new(exp.clone()),
                    Op::LessEq,
                    Box::new(tgt.clone()),
                    comptime.clone(),
                );
                let cond1 = ir::Expression::Binary(
                    Box::new(tgt.clone()),
                    Op::LessEq,
                    Box::new(exp0.clone()),
                    comptime.clone(),
                );
                ir::Expression::Binary(Box::new(cond0), Op::LogicAnd, Box::new(cond1), comptime)
            }
        }
    } else {
        let token: TokenRange = range_item.into();
        let comptime = Box::new(Comptime::create_unknown(token));
        // A string has no wildcard digits, and `==?` does not take one.
        let op = if lo_is_string { Op::Eq } else { Op::EqWildcard };
        ir::Expression::Binary(Box::new(tgt.clone()), op, Box::new(exp), comptime)
    };
    Ok(ret)
}

pub fn switch_condition(context: &mut Context, cond: &SwitchCondition) -> IrResult<ir::Expression> {
    let mut ret: ir::Expression = Conv::conv(context, cond.expression.as_ref())?;
    for x in &cond.switch_condition_list {
        let exp: ir::Expression = Conv::conv(context, x.expression.as_ref())?;
        let comptime = Box::new(Comptime::create_unknown(exp.token_range()));
        ret = ir::Expression::Binary(Box::new(ret), Op::LogicOr, Box::new(exp), comptime);
    }
    // Resolve comptime widths like `if` conditions / `case` targets do;
    // otherwise a compound condition's sub-expression widths stay unevaluated.
    ret.eval_comptime(context, None);
    Ok(ret)
}

pub fn argument_list(context: &mut Context, value: &ArgumentList) -> IrResult<Arguments> {
    let mut positional = vec![];
    let mut named = vec![];
    let mut seen_named = HashSet::default();
    let x: Vec<_> = value.into();
    for arg in x {
        if let Some(x) = &arg.argument_item_opt {
            if let Some(name) = arg.argument_expression.expression.unwrap_identifier() {
                let name_token = name.identifier().token;
                let name = name_token.text;
                let token: TokenRange = x.expression.as_ref().into();
                if !seen_named.insert(name) {
                    context.insert_error(AnalyzerError::duplicate_argument(
                        &name_token.to_string(),
                        &token,
                    ));
                }
                let expr = Conv::conv(context, x.expression.as_ref())?;
                let dst: Vec<VarPathSelect> = Conv::conv(context, x.expression.as_ref())?;
                named.push((name, (expr, dst, token)));
            } else {
                // TODO error
            }
        } else {
            let token: TokenRange = arg.argument_expression.expression.as_ref().into();
            let expr = Conv::conv(context, arg.argument_expression.expression.as_ref())?;
            let dst: Vec<VarPathSelect> =
                Conv::conv(context, arg.argument_expression.expression.as_ref())?;
            positional.push((expr, dst, token));
        }
    }

    if !positional.is_empty() && !named.is_empty() {
        context.insert_error(AnalyzerError::mixed_function_argument(&value.into()));
    }

    let ret = if !positional.is_empty() && !named.is_empty() {
        Arguments::Mixed(positional, named)
    } else if !named.is_empty() {
        Arguments::Named(named)
    } else if !positional.is_empty() {
        Arguments::Positional(positional)
    } else {
        Arguments::Null
    };
    Ok(ret)
}

pub fn get_component(
    context: &mut Context,
    sig: &Signature,
    token: TokenRange,
) -> IrResult<Arc<ir::Component>> {
    get_component_at(context, sig, token, None)
}

/// Like [`get_component`], with the body its file's checks read even when
/// the component was replayed from the unit cache, which converts its header
/// alone.
pub fn get_component_body(
    context: &mut Context,
    sig: &Signature,
    token: TokenRange,
) -> IrResult<Arc<ir::Component>> {
    let ret = get_component(context, sig, token)?;
    let mut sig = sig.clone();
    sig.normalize();
    if !unit_cache::is_header_only(&sig) {
        return Ok(ret);
    }
    let symbol = symbol_table::get_rc(sig.symbol).unwrap();
    convert_whole(context, &symbol, &sig, token, None, None)
}

/// The identifiers written in `module`.
pub fn identifiers_in(module: &ModuleDeclaration) -> HashSet<StrId> {
    use veryl_parser::veryl_walker::VerylWalker;

    struct Collector(HashSet<StrId>);
    impl VerylWalker for Collector {
        fn identifier(&mut self, arg: &Identifier) {
            self.0.insert(arg.identifier_token.token.text);
        }
    }

    let mut collector = Collector(HashSet::default());
    collector.module_declaration(module);
    collector.0
}

/// Converts a component replayed from its header alone again, whole and
/// without its diagnostics, which were replayed.
fn convert_whole(
    context: &mut Context,
    symbol: &Symbol,
    sig: &Signature,
    token: TokenRange,
    site: Option<TokenRange>,
    body_names: Option<Arc<HashSet<StrId>>>,
) -> IrResult<Arc<ir::Component>> {
    context
        .instance_history
        .push_materialized(sig.clone(), site);
    context.push_generic_map(sig.to_generic_map());
    let (ret, _) = context.in_unit(
        &symbol.inner_namespace(),
        site.is_some(),
        false,
        true,
        body_names,
        |c| convert_component(c, symbol, sig, token, false),
    );
    context.pop_instance_history();
    context.pop_generic_map();
    if ret.is_ok() {
        unit_cache::mark_whole(sig.clone());
    }
    ret
}

/// Records `token` as the instantiation site for diagnostics raised inside.
pub fn get_instantiated_component(
    context: &mut Context,
    sig: &Signature,
    token: TokenRange,
) -> IrResult<Arc<ir::Component>> {
    get_component_at(context, sig, token, Some(token))
}

fn get_component_at(
    context: &mut Context,
    sig: &Signature,
    token: TokenRange,
    site: Option<TokenRange>,
) -> IrResult<Arc<ir::Component>> {
    // Normalize before any cache operations so keys always match what push() stores.
    let mut sig = sig.clone();
    sig.normalize();
    let sig = &sig;

    let symbol = symbol_table::get_rc(sig.symbol).unwrap();
    if let SymbolKind::SystemVerilog = symbol.kind {
        let component = ir::SystemVerilog {
            name: symbol.token.text,
            connects: vec![],
        };
        return Ok(Arc::new(ir::Component::SystemVerilog(component)));
    }

    let key = context
        .instance_history
        .tracks_keys()
        .then(|| sig.stable_key());
    if let Some(key) = &key {
        context.record_child_reach(ChildReach {
            key: key.clone(),
            overridden: sig.to_overridden_string(),
            has_overrides: sig.has_overrides(),
            site,
            token,
        });
    }

    let body_names = context.body_names_at(site);
    if let Some((component, in_generic)) = context.get_instance_history(sig) {
        if let Some(names) = &body_names
            && unit_cache::has_header_only_under(&component, names)
        {
            return convert_whole(context, &symbol, sig, token, site, body_names);
        }
        if !in_generic || context.in_generic {
            return Ok(component);
        }
        // The IR result gotten from the cache may be incomplete
        // if the `in_generic` flag is set.
        // Such result should be removed from the cache and be created again.
        context.remove_instance_history(sig);
    }

    let namespace = symbol.inner_namespace();
    let instantiated = site.is_some();

    if let Some(key) = &key
        && context.instance_history.is_memoized_ghost(key)
    {
        context
            .instance_history
            .push_materialized(sig.clone(), site);
        context.push_generic_map(sig.to_generic_map());
        let ret = convert_replayed(context, &symbol, sig, token, key, body_names);
        context.pop_instance_history();
        context.pop_generic_map();
        return ret;
    }

    if let Err(x) = context.push_instance_history(sig.clone(), site) {
        insert_reach_error(context, x, &token);
        return Err(ir_error!(token));
    }

    context.push_generic_map(sig.to_generic_map());

    let cacheable = key.is_some()
        && !context.in_generic
        && matches!(
            symbol.kind,
            SymbolKind::Module(_) | SymbolKind::Interface(_)
        );
    let replay = key
        .as_ref()
        .filter(|key| cacheable && unit_cache::is_replayable(key))
        .and_then(|key| unit_cache::get(key));
    let ret = if let Some(record) = replay {
        replay_record(context, &record);
        convert_replayed(
            context,
            &symbol,
            sig,
            token,
            key.as_ref().unwrap(),
            body_names,
        )
    } else {
        let record = cacheable && unit_cache::is_recording();
        let (ret, events) =
            context.in_unit(&namespace, instantiated, record, false, body_names, |c| {
                convert_component(c, &symbol, sig, token, false)
            });
        if let (Some(key), Some(events), Some(file)) = (key, events, symbol.token.source.get_path())
        {
            // A conflict depends on the other signatures entering the type first.
            let conflict = events.iter().any(|x| {
                matches!(
                    x,
                    UnitEvent::Error(AnalyzerError::TypeInferenceConflict { .. })
                )
            });
            match signature_input_files(sig) {
                Some(inputs) if !conflict => {
                    let ok = ret.is_ok();
                    let needs_body = match ret.as_deref() {
                        Ok(ir::Component::Module(x)) => x.writes_through_interfaces(),
                        _ => true,
                    };
                    unit_cache::insert(
                        key,
                        UnitRecord {
                            file,
                            inputs,
                            events,
                            ok,
                            needs_body,
                        },
                    );
                }
                _ => unit_cache::remove(&key, file),
            }
        }
        ret
    };

    // Outside the unit so an early `?` in it cannot skip the pop.
    context.pop_instance_history();
    context.pop_generic_map();
    ret
}

fn insert_reach_error(context: &mut Context, error: InstanceHistoryError, token: &TokenRange) {
    let error = match error {
        InstanceHistoryError::ExceedDepthLimit(x) => {
            AnalyzerError::exceed_limit(ExceedLimitKind::HierarchyDepth, x, token)
        }
        InstanceHistoryError::ExceedTotalLimit(x) => {
            AnalyzerError::exceed_limit(ExceedLimitKind::TotalInstance, x, token)
        }
        InstanceHistoryError::InfiniteRecursion => AnalyzerError::infinite_recursion(token),
    };
    // Raised again whenever the reach is replayed, so not part of the record.
    context.insert_error_unrecorded(error);
}

/// The files defining what the generic arguments of `sig` name, which the
/// conversion reads besides the component's own file and its dependencies;
/// `None` when one does not resolve.
fn signature_input_files(sig: &Signature) -> Option<Vec<PathId>> {
    fn path_files(path: &GenericSymbolPath, out: &mut Vec<PathId>) -> Option<()> {
        if !path.is_resolvable() {
            return Some(());
        }
        let symbol = symbol_table::resolve(path).ok()?;
        out.extend(symbol.found.token.source.get_path());
        for x in &path.paths {
            for arg in &x.arguments {
                path_files(arg, out)?;
            }
        }
        Some(())
    }
    fn sig_files(sig: &Signature, out: &mut Vec<PathId>) -> Option<()> {
        for (_, path) in &sig.generic_parameters {
            path_files(path, out)?;
        }
        for (_, x) in &sig.modport_signatures {
            sig_files(x, out)?;
        }
        Some(())
    }
    let mut ret = Vec::new();
    sig_files(sig, &mut ret)?;
    ret.sort();
    ret.dedup();
    Some(ret)
}

/// Replays what converting a unit did to the diagnostics, reaching its
/// children as the conversion did.
fn replay_record(context: &mut Context, record: &UnitRecord) {
    for event in &record.events {
        let UnitEvent::Child(reach) = event else {
            context.replay_event(event);
            continue;
        };
        if context
            .instance_history
            .is_reached(&reach.key, context.in_generic)
        {
            continue;
        }
        let pushed = context.instance_history.push_ghost(
            &reach.key,
            &reach.overridden,
            reach.has_overrides,
            reach.site,
            &context.config,
        );
        if let Err(x) = pushed {
            insert_reach_error(context, x, &reach.token);
            continue;
        }
        let record = unit_cache::get(&reach.key);
        if let Some(record) = &record {
            replay_record(context, record);
        }
        context
            .instance_history
            .pop_ghost(record.is_some_and(|x| x.ok));
    }
}

/// Converts a component whose diagnostics were replayed, as far as its
/// parents read it: a module's header alone, unless its body drives the
/// interfaces connected to it or a test reads it.
fn convert_replayed(
    context: &mut Context,
    symbol: &Symbol,
    sig: &Signature,
    token: TokenRange,
    key: &str,
    body_names: Option<Arc<HashSet<StrId>>>,
) -> IrResult<Arc<ir::Component>> {
    let header_only = matches!(symbol.kind, SymbolKind::Module(_))
        && body_names.is_none()
        && unit_cache::get(key).is_some_and(|x| !x.needs_body);
    let instantiated = context.get_current_site().is_some();
    let (ret, _) = context.in_unit(
        &symbol.inner_namespace(),
        instantiated,
        false,
        true,
        body_names,
        |c| convert_component(c, symbol, sig, token, header_only),
    );
    if header_only && let Ok(component) = &ret {
        unit_cache::register_stub(sig.clone(), key.to_string(), component);
    }
    ret
}

fn convert_component(
    c: &mut Context,
    symbol: &Symbol,
    sig: &Signature,
    token: TokenRange,
    header_only: bool,
) -> IrResult<Arc<ir::Component>> {
    match &symbol.kind {
        SymbolKind::Module(x) if !x.is_proto => {
            let definition = definition_table::get(x.definition).ok_or_else(|| ir_error!(token))?;
            let Definition::Module(x) = definition.as_ref() else {
                unreachable!()
            };

            let header_only = header_only || c.in_generic;
            let component: IrResult<ir::Module> = Conv::conv(c, (x, header_only));
            match component {
                Ok(mut component) => {
                    component.signature = sig.clone();
                    if !c.config.retain_component_body {
                        component.functions.clear();
                        component.declarations.clear();
                    }

                    let component = Arc::new(ir::Component::Module(component));
                    c.set_instance_history(sig, component.clone());
                    Ok(component)
                }
                Err(x) => Err(x),
            }
        }
        SymbolKind::Interface(x) if !x.is_proto => {
            let definition = x
                .definition
                .and_then(definition_table::get)
                .ok_or_else(|| ir_error!(token))?;
            let Definition::Interface(x) = definition.as_ref() else {
                unreachable!()
            };

            let component: IrResult<ir::Interface> = Conv::conv(c, x);
            component.map(|component| {
                let component = Arc::new(ir::Component::Interface(component));
                c.set_instance_history(sig, component.clone());
                component
            })
        }
        SymbolKind::Module(x) if x.is_proto => {
            let definition = definition_table::get(x.definition).ok_or_else(|| ir_error!(token))?;
            let Definition::ProtoModule(x) = definition.as_ref() else {
                unreachable!()
            };

            let component: IrResult<ir::Module> = Conv::conv(c, x);
            match component {
                Ok(mut component) => {
                    component.signature = sig.clone();
                    if !c.config.retain_component_body {
                        component.functions.clear();
                        component.declarations.clear();
                    }

                    let component = Arc::new(ir::Component::Module(component));
                    c.set_instance_history(sig, component.clone());
                    Ok(component)
                }
                Err(x) => Err(x),
            }
        }
        _ => Err(ir_error!(token)),
    }
}

/// Resolve the per-element values of an array-typed parameter override.
///
/// `eval_expr` leaves an array value `Unknown` (only scalars fold to
/// `Numeric`), so this must run while the source variables are still in scope,
/// letting the caller carry the values in the override comptime for the
/// instance signature and `eval_const_assign`.
fn resolve_array_value(
    context: &mut Context,
    r#type: &ir::Type,
    expr: &ir::Expression,
) -> Option<Vec<Value>> {
    if r#type.array.is_empty() {
        return None;
    }

    match expr {
        ir::Expression::ArrayLiteral(_, _) => {
            // Clone so folding's constant-fold side effects don't mutate the
            // stored override expression.
            let mut expr = expr.clone();
            eval_array_literal_values(context, r#type, &mut expr)
                .ok()
                .flatten()
        }
        ir::Expression::Term(factor) => {
            let ir::Factor::Variable(id, index, select, _) = factor.as_ref() else {
                return None;
            };
            // A bit/part select can't be copied element-wise.
            if !select.is_empty() {
                return None;
            }
            if index.dimension() == 0 {
                // Whole-array reference; a single-entry template is preserved.
                return context.variables.get(id).map(|v| v.value.clone());
            }
            // Constant-indexed sub-array reference, e.g. `XS[0]` selecting a row
            // of a 2-D source into a 1-D parameter.
            if !index.is_const() {
                return None;
            }
            let idx = index.eval_value(context)?;
            let var = context.variables.get(id)?;
            let shape = &var.r#type.array;
            // calc_range/calc_index don't bounds-check, so an out-of-range index
            // would silently pick the wrong sub-array; reject it here.
            if idx
                .iter()
                .enumerate()
                .any(|(i, &v)| matches!(shape.get(i), Some(&Some(dim)) if v >= dim))
            {
                return None;
            }
            let (beg, end) = shape.calc_range(&idx)?;
            let inner_total = end - beg + 1;
            let total = var.r#type.total_array().unwrap_or(var.value.len());
            if var.value.len() == total {
                var.value.get(beg..=end).map(<[Value]>::to_vec)
            } else if var.value.len() == 1 {
                // All-same array stored as a single template value.
                Some(vec![var.value[0].clone(); inner_total])
            } else {
                None
            }
        }
        _ => None,
    }
}

/// The width expression names the component's scope, so the instantiating
/// module's variables must not be in reach: they resolve first, and a parameter
/// the two modules happen to give the same name would answer with the caller's
/// value. With none, resolution goes through the symbol route, where this
/// instantiation's overrides are what a parameter stands for.
fn size_in_component_scope(
    context: &mut Context,
    r#type: &crate::symbol::Type,
) -> IrResult<ir::Type> {
    let mut external = Context::default();
    external.inherit(context);
    let ret = external.block(|c| r#type.to_ir_type(c, TypePosition::Variable));
    context.inherit(&mut external);
    ret
}

/// Follow `alias module` / `alias interface` to the symbol that declares the
/// parameters. The chain is bounded the way the instantiation checker bounds
/// it: a revisited symbol ends the walk rather than looping.
fn resolve_alias_target(symbol: &Rc<Symbol>) -> Rc<Symbol> {
    let mut current = Rc::clone(symbol);
    let mut visited = vec![current.id];
    loop {
        let target = match &current.kind {
            SymbolKind::AliasModule(x) => &x.target,
            SymbolKind::AliasInterface(x) => &x.target,
            _ => return current,
        };
        let path: SymbolPathNamespace = (&target.generic_path(), &current.namespace).into();
        let Ok(resolved) = symbol_table::resolve(&path) else {
            return current;
        };
        if visited.contains(&resolved.found.id) {
            return current;
        }
        visited.push(resolved.found.id);
        current = Rc::clone(&resolved.found);
    }
}

pub fn get_overridden_params(
    context: &mut Context,
    arg: &ComponentInstantiation,
) -> IrResult<HashMap<VarPath, (Comptime, ir::Expression)>> {
    let token: TokenRange = arg.scoped_identifier.as_ref().into();
    let path = context.resolve_path(arg.scoped_identifier.as_ref().into());
    let symbol = symbol_table::resolve(&path).map_err(|_| ir_error!(token))?;
    // An `alias module` has its own namespace, and the parameters live in the
    // TARGET's. Resolving them in the alias's finds nothing, and the loop
    // below skips what it cannot resolve -- so every override through an
    // alias was dropped in silence. `get_parameters` is empty for an alias
    // too, which would leave the declaration order below unknown.
    let component = resolve_alias_target(&symbol.found);
    let component_namespace = component.inner_namespace();

    let params: Vec<_> = if let Some(ref x) = arg.component_instantiation_opt1 {
        if let Some(x) = &x.inst_parameter.inst_parameter_opt {
            x.inst_parameter_list.as_ref().into()
        } else {
            Vec::new()
        }
    } else {
        Vec::new()
    };

    // A parameter's declared width can name a parameter that precedes it, so
    // the values are bound in declaration order: by the time one is sized,
    // everything its width may legally name is already bound. An instantiation
    // may write them in any order.
    let order: HashMap<StrId, usize> = component
        .kind
        .get_parameters()
        .iter()
        .enumerate()
        .map(|(i, x)| (x.name, i))
        .collect();
    let mut params: Vec<_> = params.into_iter().enumerate().collect();
    params.sort_by_key(|(i, param)| {
        (
            order
                .get(&param.identifier.text())
                .copied()
                .unwrap_or(usize::MAX),
            *i,
        )
    });

    context.push_override(component_namespace.clone(), HashMap::default());
    let result = (|| -> IrResult<()> {
        for (_, param) in params {
            let name = param.identifier.text();

            let Ok(target) =
                symbol_table::resolve((param.identifier.as_ref(), &component_namespace))
                    .map(|x| Rc::clone(&x.found))
            else {
                continue;
            };

            // A type that will not size is no reason to drop the binding; a
            // parameter declaring no type takes this same route.
            let target_type = target
                .kind
                .get_type()
                .and_then(|x| size_in_component_scope(context, x).ok());

            let mut expr = if let Some(x) = &param.inst_parameter_item_opt {
                eval_expr(context, target_type.clone(), &x.expression, false)?
            } else {
                let src: Expression = param.identifier.as_ref().into();
                eval_expr(context, target_type.clone(), &src, false)?
            };

            // Carry an array override's element values as a NumericArray so the
            // signature distinguishes them and eval_const_assign can materialize it.
            if expr.0.value.is_unknown()
                && let Some(r#type) = &target_type
                && let Some(values) = resolve_array_value(context, r#type, &expr.1)
            {
                expr.0.value = ValueVariant::NumericArray(values);
            }

            // An element of an unpacked-array parameter arrives const but
            // unfolded, so no instance is specialised and a width derived from it
            // stays symbolic — which the simulator cannot elaborate.
            if expr.0.value.is_unknown()
                && expr.0.is_const
                && let Some(value) = expr.1.eval_value(context)
            {
                expr.0.value = ValueVariant::Numeric(value);
            }

            let is_type_param = matches!(
                &target.kind,
                SymbolKind::Parameter(x) if !x.is_proto && matches!(x.r#type.kind, TypeKind::Type)
            );
            if !is_type_param && !expr.0.is_const {
                let token: TokenRange = param.identifier.as_ref().into();
                context.insert_error(AnalyzerError::unevaluable_value(
                    UnevaluableValueKind::ParameterValue,
                    &token,
                ));
            }

            // An override is converted to the parameter's DECLARED type
            // (IEEE 1800-2023 23.10), so a wider value keeps only the low
            // bits. The variable the parameter becomes is fitted on its own,
            // which is why the wrapper reads correctly; what is stored here is
            // what the next level down is handed, and an untruncated value
            // there reaches a wider child parameter whole.
            //
            // `is_bit_sized` is the gate, not the presence of a width:
            // `TypeKind::width` answers `Some(1)` for `string` as well, and
            // fitting a `string` parameter to one bit loses the text.
            if !is_type_param
                && let Some(r#type) = &target_type
                && r#type.kind.is_bit_sized()
                && let Some(width) = r#type
                    .total_width()
                    .zip(r#type.total_array())
                    .map(|(w, n)| w * n)
            {
                expr.0.value.trunc_value(width);
            }

            context.insert_override(VarPath::new(name), expr);
        }

        Ok(())
    })();
    let ret = context.take_override();
    result?;

    Ok(ret)
}

pub fn get_return_str() -> StrId {
    resource_table::insert_str("return")
}

pub struct PortConnects {
    pub connects: Vec<(VarPath, Vec<VarPathSelect>, ir::Expression)>,
    pub interface_binding: Option<VarPathSelect>,
}

pub fn get_port_connects(
    context: &mut Context,
    port: &InstPortItem,
    port_path: &VarPath,
    port_type: &ir::Type,
    instances: &ShapeRef,
    token: TokenRange,
) -> IrResult<PortConnects> {
    let mut ret = vec![];
    let mut interface_binding = None;
    let is_output = context.inst_port_kind == Some(VarKind::Output);
    if matches!(
        port_type.kind,
        ir::TypeKind::Modport(_, _) | ir::TypeKind::AbstractInterface(_)
    ) {
        // Check the same interface type and instance dimensions for both
        // `p` and `p: p`, before expanding the modport's members.
        let shorthand;
        let expression = if let Some(x) = &port.inst_port_item_opt {
            x.expression.as_ref()
        } else {
            shorthand = Expression::from(port.identifier.as_ref());
            &shorthand
        };
        eval_expr_inner(
            context,
            |_, _| Some(port_type.clone()),
            expression,
            false,
            Some((instances, token)),
        )?;

        let (dst_path, dst_select) = if let Some(x) = &port.inst_port_item_opt {
            let dst: Vec<VarPathSelect> = Conv::conv(context, x.expression.as_ref())?;
            let dst = dst.first().ok_or_else(|| ir_error!(token))?;
            let mut path = dst.0.clone();
            // An explicit modport selects a view of the interface; its members
            // still live under the interface instance, not under that view.
            if let Some(identifier) = x.expression.unwrap_identifier()
                && let Ok(symbol) = symbol_table::resolve(identifier)
                && matches!(symbol.found.kind, SymbolKind::Modport(_))
            {
                path.0.pop();
            }
            (path, dst.1.clone())
        } else {
            (port_path.clone(), VarSelect::default())
        };
        interface_binding = Some(VarPathSelect(dst_path.clone(), dst_select.clone(), token));

        if matches!(port_type.kind, ir::TypeKind::AbstractInterface(_)) {
            // Direction-free members use reference bindings. Their masks
            // cannot be represented by ordinary whole-signal output ports.
            return Ok(PortConnects {
                connects: ret,
                interface_binding,
            });
        }
        let members = port_type.expand_modport(context, &dst_path, token)?;
        for member in members {
            if member.1.is_input() | member.1.is_output() {
                let member_path = member.0.clone();
                let expr = if let Some((var_id, mut comptime)) = context.find_path(&member_path) {
                    comptime.token = token;
                    // Apply dst_select (e.g. `[i]` in `port: s_port[i]`):
                    // array dims go to the variable's index, the rest to a bit select.
                    let (array_select, width_select) =
                        dst_select.clone().split(comptime.r#type.array.dims());
                    let index = array_select.to_index();
                    comptime.r#type.array =
                        index.selected_shape(context, &comptime.r#type.array, token)?;
                    ir::Expression::Term(Box::new(ir::Factor::Variable(
                        var_id,
                        index,
                        width_select,
                        comptime,
                    )))
                } else {
                    let comptime = Comptime::create_unknown(token);
                    ir::Expression::Term(Box::new(ir::Factor::Unknown(comptime)))
                };
                let dst = vec![VarPathSelect(
                    member_path.clone(),
                    dst_select.clone(),
                    token,
                )];

                // append member name to port_path
                let mut port_path = port_path.clone();
                let mut member_name = member_path.0.clone();
                member_name.drain(..dst_path.0.len());
                port_path.append(&member_name);

                ret.push((port_path.clone(), dst, expr));
            }
        }
    } else if let Some(x) = &port.inst_port_item_opt {
        let allow_anonymous = context.inst_port_kind != Some(VarKind::Input);
        let (_, expr) = eval_expr_inner(
            context,
            |_, _| (!is_output).then(|| port_type.clone()),
            &x.expression,
            allow_anonymous,
            Some((instances, token)),
        )?;

        // An output has no destination type until the connection is evaluated.
        if is_output && has_port_destination(&expr) {
            check_port_assignment(
                context,
                port_type,
                expr.comptime(),
                instances,
                token,
                None,
                PortWidth::SelfDetermined,
            );
        }

        let dst: Vec<VarPathSelect> = Conv::conv(context, x.expression.as_ref())?;

        ret.push((port_path.clone(), dst, expr));
    } else if let Some((var_id, mut comptime)) = context.find_path(port_path) {
        check_port_assignment(
            context,
            port_type,
            &comptime,
            instances,
            token,
            None,
            PortWidth::SelfDetermined,
        );

        comptime.token = token;
        let expr = ir::Expression::Term(Box::new(ir::Factor::Variable(
            var_id,
            VarIndex::default(),
            VarSelect::default(),
            comptime,
        )));
        let dst = vec![VarPathSelect(
            port_path.clone(),
            VarSelect::default(),
            token,
        )];
        ret.push((port_path.clone(), dst, expr));
    }

    Ok(PortConnects {
        connects: ret,
        interface_binding,
    })
}

pub fn insert_port_connect(
    context: &mut Context,
    variable: &ir::Variable,
    dst: Vec<VarPathSelect>,
    expr: ir::Expression,
    inputs: &mut Vec<ir::InstInput>,
    outputs: &mut Vec<ir::InstOutput>,
) {
    match variable.kind {
        VarKind::Input => {
            inputs.push(ir::InstInput {
                id: variable.id,
                expr,
            });
        }
        VarKind::Output => {
            if !expr.is_assignable() {
                context.insert_error(AnalyzerError::unassignable_output(&expr.token_range()));
            }
            // An output connection is a continuous assignment, whose packed selects
            // must be constant.
            for VarPathSelect(_, select, _) in &dst {
                let part_select = select.1.iter().map(|(_, x)| x);
                for x in select.0.iter().chain(part_select) {
                    if !x.comptime().is_const {
                        context.insert_error(AnalyzerError::non_constant_output_select(
                            &x.token_range(),
                        ));
                    }
                }
            }
            let dst = var_path_to_assign_destination(context, dst, false);
            outputs.push(ir::InstOutput {
                id: variable.id,
                dst,
            });
        }
        _ => (),
    }
}

pub fn expand_connect(
    context: &mut Context,
    lhs: VarPathSelect,
    rhs: VarPathSelect,
    token: TokenRange,
) -> IrResult<Vec<ir::Statement>> {
    let mut ret = vec![];

    let (lhs_path, lhs_select, lhs_token) = lhs.into();
    let (rhs_path, rhs_select, rhs_token) = rhs.into();

    if let Some((_, lhs_comptime)) = context.find_path(&lhs_path)
        && let Some((_, rhs_comptime)) = context.find_path(&rhs_path)
    {
        // remove modport name from path
        let mut lhs_base = lhs_path.clone();
        let mut rhs_base = rhs_path.clone();
        if lhs_base.0.len() != 1 {
            lhs_base.pop();
        }
        if rhs_base.0.len() != 1 {
            rhs_base.pop();
        }

        let lhs_members = lhs_comptime
            .r#type
            .expand_modport(context, &lhs_base, lhs_token)?;
        let rhs_members = rhs_comptime
            .r#type
            .expand_modport(context, &rhs_base, rhs_token)?;

        let rhs_members: HashMap<_, _> = rhs_members
            .into_iter()
            .map(|(path, dir)| {
                let mut key = path.clone();
                key.remove_prelude(&rhs_base.0);
                (key, (path, dir))
            })
            .collect();

        for lhs in &lhs_members {
            let mut key = lhs.0.clone();
            key.remove_prelude(&lhs_base.0);
            if let Some(rhs) = rhs_members.get(&key) {
                let lhs_path = lhs.0.clone();
                let rhs_path = rhs.0.clone();
                let lhs_direction = lhs.1;
                let rhs_direction = rhs.1;
                let lhs = VarPathSelect(lhs_path, lhs_select.clone(), lhs_token);
                let rhs = VarPathSelect(rhs_path, rhs_select.clone(), rhs_token);

                let (dst, src) = if lhs_direction.is_output() && rhs_direction.is_input() {
                    (lhs, rhs)
                } else if rhs_direction.is_output() && lhs_direction.is_input() {
                    (rhs, lhs)
                } else {
                    // Leave out only this member, as the emitted SystemVerilog does
                    // (e.g. a clock which is input in both modports).
                    // TODO inout pairs are emitted as `tran`, but are not connected here.
                    continue;
                };

                if let Some((_, mut dst_comptime)) = context.find_path(&dst.0)
                    && let Some((_, mut src_comptime)) = context.find_path(&src.0)
                {
                    dst_comptime.token = dst.2;
                    src_comptime.token = src.2;
                    check_clock_domain(context, &dst_comptime, &src_comptime, &token.beg);
                }

                if let Some(src) = src.to_expression(context)
                    && let Some(dst) = dst.to_assign_destination(context, false)
                {
                    let width = dst.total_width(context);
                    let statement = ir::Statement::Assign(ir::AssignStatement {
                        hier_dst: None,
                        dst: vec![dst],
                        width,
                        expr: src,
                        token,
                    });
                    ret.push(statement);
                } else {
                    // TODO unknown member error
                }
            }
        }
    }

    Ok(ret)
}

pub fn expand_connect_const(
    context: &mut Context,
    lhs: VarPathSelect,
    comptime: Comptime,
    token: TokenRange,
) -> IrResult<Vec<ir::Statement>> {
    let mut ret = vec![];

    let (lhs_path, lhs_select, lhs_token) = lhs.into();

    if let Some((_, lhs_comptime)) = context.find_path(&lhs_path) {
        // remove modport name from path
        let mut lhs_base = lhs_path.clone();
        if lhs_base.0.len() != 1 {
            lhs_base.pop();
        }

        let lhs_members = lhs_comptime
            .r#type
            .expand_modport(context, &lhs_base, lhs_token)?;

        for lhs in lhs_members {
            if lhs.1.is_output() {
                let dst = VarPathSelect(lhs.0, lhs_select.clone(), lhs_token);
                let mut comptime = comptime.clone();
                comptime.token = token;
                let src = ir::Factor::Value(comptime);
                let src = ir::Expression::Term(Box::new(src));

                if let Some(dst) = dst.to_assign_destination(context, false) {
                    let width = dst.total_width(context);
                    let statement = ir::Statement::Assign(ir::AssignStatement {
                        hier_dst: None,
                        dst: vec![dst],
                        width,
                        expr: src,
                        token,
                    });
                    ret.push(statement);
                } else {
                    // TODO unknown member error
                }
            }
        }
    }

    Ok(ret)
}

pub fn var_path_to_assign_destination(
    context: &mut Context,
    path: Vec<VarPathSelect>,
    ignore_error: bool,
) -> Vec<ir::AssignDestination> {
    path.into_iter()
        .flat_map(|x| x.to_assign_destinations(context, ignore_error))
        .collect()
}

fn get_function(context: &mut Context, path: &FuncPath, token: TokenRange) -> IrResult<FuncProto> {
    fn conv_function(
        context: &mut Context,
        definition: DefinitionId,
        path: &FuncPath,
    ) -> IrResult<()> {
        let definition = definition_table::get(definition).unwrap();
        match definition.as_ref() {
            Definition::Function(x) => Conv::conv(context, (x, Some(path))),
            Definition::ProtoFunction(x) => Conv::conv(context, (x, Some(path))),
            _ => unreachable!(),
        }
    }

    if !context.func_paths.contains_key(path) {
        let symbol = symbol_table::get_rc(path.sig.symbol).unwrap();
        let definition = match &symbol.kind {
            SymbolKind::Function(x) => x.definition.unwrap(),
            SymbolKind::ModportFunctionMember(x) => {
                let symbol = symbol_table::get_rc(x.function).unwrap();
                let SymbolKind::Function(x) = &symbol.kind else {
                    unreachable!();
                };
                x.definition.unwrap()
            }
            _ => return Err(ir_error!(token)),
        };

        let array = if let Some((_, comptime)) = context.find_path(&path.path) {
            comptime.r#type.array
        } else {
            Shape::default()
        };

        let is_local_func = context
            .current_namespace()
            .map(|namespace| symbol.namespace.included(&namespace))
            .unwrap_or(false);
        if is_local_func {
            let ret = conv_function(context, definition, path);
            ret?;
        } else {
            let mut local_context = Context::default();
            local_context.var_id = context.var_id;
            local_context.inherit(context);
            local_context.extract_var_paths(context, &path.path, &array);

            let ret = conv_function(&mut local_context, definition, path);

            context.extract_function(&mut local_context, &path.path, &array);
            context.inherit(&mut local_context);
            context.var_id = local_context.var_id;

            ret?;
        }
    }

    let Some(id) = context.func_paths.get(path) else {
        return Err(ir_error!(token));
    };
    context
        .functions
        .get(id)
        .map(|func| func.to_proto())
        .ok_or_else(|| ir_error!(token))
}

pub fn function_call(
    context: &mut Context,
    path: &ExpressionIdentifier,
    args: Arguments,
    token: TokenRange,
) -> IrResult<ir::FunctionCall> {
    let generic_path: GenericSymbolPath = path.into();

    check_generic_refereence(context, &generic_path);

    let mut sig =
        Signature::from_path(context, generic_path.clone()).ok_or_else(|| ir_error!(token))?;
    sig.normalize();

    // same signature re-entered => true infinite recursion
    if context.function_call_stack.contains(&sig) {
        context.insert_error(AnalyzerError::infinite_recursion(&token));
        return Err(ir_error!(token));
    }

    let path: VarPathSelect = Conv::conv(context, path)?;
    let (mut base_path, select, _) = path.into();
    let index = select.to_index();
    let index = index.eval_value(context);

    // remove function name
    base_path.pop();

    let path = ir::FuncPath {
        path: base_path.clone(),
        sig: sig.clone(),
    };

    let map = symbol_table::function_call_generic_maps(&sig, &generic_path);

    context.push_generic_map(map);
    context.function_call_stack.push(sig.clone());

    let ret = context.block(|c| {
        let func = get_function(c, &path, token)?;
        let (mut inputs, outputs) = args.to_function_args(c, &func, token)?;

        let symbol = symbol_table::get_rc(sig.symbol);
        let mut effect = symbol
            .as_ref()
            .and_then(|symbol| match &symbol.kind {
                SymbolKind::Function(func) => Some(RuntimeFunctionEffect {
                    external_write: func.has_side_effect_in(&c.config.defines),
                    written_outputs: func
                        .written_output_paths(&c.config.defines)
                        .into_iter()
                        .filter_map(|path| path.to_var_path())
                        .collect(),
                }),
                _ => None,
            })
            .unwrap_or_default();
        if let Some(runtime_effect) = c.function_effect(&path) {
            effect.external_write |= runtime_effect.external_write;
            effect
                .written_outputs
                .extend(runtime_effect.written_outputs);
        }
        c.record_function_call_effect(&effect, &outputs);

        if c.is_affiliated(Affiliation::AlwaysFf)
            && effect.external_write
            && let Some(symbol) = &symbol
        {
            let definition = TokenRange::from(&symbol.token);
            let external_write = symbol_table::find_external_write(symbol, &sig, c);
            let (calls, external_writes) = external_write
                .map(|trace| (trace.calls, vec![trace.write]))
                .unwrap_or_default();
            c.insert_error(AnalyzerError::side_effect_function_call_in_always_ff(
                &symbol.token.text.to_string(),
                &token,
                &definition,
                &calls,
                &external_writes,
            ));
        }

        if c.is_affiliated(Affiliation::AlwaysFf) {
            for (formal, dsts) in &outputs {
                let Some(formal_name) = formal.0.first() else {
                    continue;
                };
                if effect.written_paths_for(formal).next().is_none() {
                    continue;
                }
                let output = resource_table::get_str_value(*formal_name).unwrap_or_default();
                let output_port = symbol.as_ref().and_then(|symbol| match &symbol.kind {
                    SymbolKind::Function(function) => function.ports.iter().find(|port| {
                        port.token.token.text == *formal_name
                            && symbol_table::get_rc(port.symbol).is_some_and(|symbol| {
                                matches!(symbol.kind, SymbolKind::Port(ref port) if port.direction == symbol::Direction::Output)
                            })
                    }),
                    _ => None,
                });
                let Some(output_port) = output_port else {
                    continue;
                };
                let declaration = TokenRange::from(&output_port.token.token);
                for dst in dsts {
                    if c.get_variable_info(dst.id)
                        .is_some_and(|variable| variable.affiliation != Affiliation::AlwaysFf)
                    {
                        c.insert_error(AnalyzerError::function_output_in_always_ff(
                            &func.name.to_string(),
                            &output,
                            &dst.path.to_string(),
                            &dst.token,
                            Some(&declaration),
                        ));
                    }
                }
            }
        }

        // IEEE 1800-2023 13.4: a function with an output argument can't be
        // called outside a procedural statement, and a port connection is
        // emitted as an expression.
        if c.inst_port_kind == Some(VarKind::Input)
            && !c.is_affiliated(Affiliation::Function)
            && let Some(symbol) = &symbol
            && let SymbolKind::Function(function) = &symbol.kind
            && let Some(output_port) = function.ports.iter().find(|port| {
                symbol_table::get_rc(port.symbol).is_some_and(|x| {
                    matches!(
                        x.kind,
                        SymbolKind::Port(ref p)
                            if matches!(
                                p.direction,
                                symbol::Direction::Output | symbol::Direction::Inout
                            )
                    )
                })
            })
        {
            let declaration = TokenRange::from(&output_port.token.token);
            c.insert_error(AnalyzerError::function_output_in_port_connection(
                &func.name.to_string(),
                &output_port.token.token.text.to_string(),
                &token,
                Some(&declaration),
            ));
        }

        let mut comptime = func.r#type.clone();
        comptime.token = token;

        // Merge the inputs' clock domains into the result and cross-check, so a
        // call can't launder a domain crossing (mirrors Op::eval_type_binary);
        // also check output-arg destinations against the merged domain.
        for expr in inputs.values_mut() {
            let x = expr.eval_comptime(c, None);
            check_clock_domain(c, &comptime, x, &token.beg);
            comptime.clock_domain = comptime.clock_domain.merge(&x.clock_domain);
        }
        for dsts in outputs.values() {
            for dst in dsts {
                let mut dst_comptime = dst.comptime.clone();
                dst_comptime.token = dst.token;
                check_clock_domain(c, &dst_comptime, &comptime, &token.beg);
            }
        }

        Ok(ir::FunctionCall {
            id: func.id,
            index,
            comptime,
            inputs,
            outputs,
        })
    });

    context.pop_generic_map();
    context.function_call_stack.pop();
    ret
}

/// Report a value of another type stored into a `string` or `enum`. Both read
/// as bits but accept only a value of the same type. Returns whether it was
/// reported.
pub fn check_strict_type_assignment(
    context: &mut Context,
    dst: &ir::Type,
    src: &ir::Type,
    token: &TokenRange,
) -> bool {
    if src.is_unknown() || src.is_systemverilog() {
        return false;
    }
    let mismatch = if dst.is_string() {
        !src.is_string()
    } else if let ir::TypeKind::Enum(dst_enum) = &dst.kind
        && dst.width().is_empty()
    {
        !matches!(&src.kind, ir::TypeKind::Enum(src_enum) if src_enum.id == dst_enum.id)
            || (dst.array == src.array && !src.width().is_empty())
    } else {
        false
    };
    if mismatch {
        context.insert_error(AnalyzerError::mismatch_type(
            MismatchTypeKind::Assignment {
                src: assignment_type_name(src),
                dst: assignment_type_name(dst),
                to_enum: dst.is_enum(),
            },
            token,
        ));
        return true;
    }
    false
}

/// An enum reads as its base type in `Type`'s own text, which leaves two
/// different enums indistinguishable, so it is named here. A bare `'0`/`'x`
/// is typed with an internal width of zero, which is not shown either.
fn assignment_type_name(r#type: &ir::Type) -> String {
    let name = match &r#type.kind {
        ir::TypeKind::Enum(x) => {
            symbol_table::get(x.id).map(|symbol| format!("enum {}", symbol.token))
        }
        ir::TypeKind::Bit | ir::TypeKind::Logic if r#type.total_width() == Some(0) => {
            return "fill literal".to_string();
        }
        _ => None,
    };
    let Some(mut name) = name else {
        return r#type.to_string();
    };
    if !r#type.width().is_empty() {
        name.push_str(&format!("<{}>", r#type.width()));
    }
    if !r#type.array.is_empty() {
        name.push_str(&format!("[{}]", r#type.array));
    }
    name
}

/// Check a contextual initializer before folding can remove a conditional arm.
/// Ordinary array references are checked by the caller as a whole.
fn check_strict_array_literal(
    context: &mut Context,
    dst: &ir::Type,
    expr: &ir::Expression,
) -> bool {
    let check = |context: &mut Context, ty: &ir::Type, value: &ir::Expression| {
        if !check_strict_array_literal(context, ty, value) {
            check_strict_type_assignment(
                context,
                ty,
                &value.comptime().r#type,
                &value.token_range(),
            );
        }
    };
    if let ir::Expression::Ternary(_, yes, no, _) = expr {
        check(context, dst, yes);
        check(context, dst, no);
        return true;
    }
    if !dst.is_array() {
        return false;
    }
    let mut element = dst.clone();
    element.array.drain(..1);
    match expr {
        ir::Expression::ArrayLiteral(items, _) => {
            for item in items {
                let value = match item {
                    ir::ArrayLiteralItem::Value(x, _) | ir::ArrayLiteralItem::Defaul(x) => x,
                };
                check(context, &element, value);
            }
        }
        ir::Expression::Concatenation(items, _)
            if matches_unpacked_concatenation(dst, items.len()) =>
        {
            for (value, repeat) in items {
                // A replication is itself a packed concatenation.
                check(
                    context,
                    &element,
                    if repeat.is_some() { expr } else { value },
                );
            }
        }
        _ => return false,
    }
    true
}

pub fn check_compatibility(
    context: &mut Context,
    dst: &ir::Type,
    src: &ir::Comptime,
    token: &TokenRange,
) {
    check_compatibility_inner(context, dst, src, token, None);
}

// Folding can hide both a concatenation and the difference between a string
// literal and a string object. Inspect the original result expressions only,
// excluding conditions, case labels and replication counts.
fn all_results(expr: &Expression, matches: &mut impl FnMut(&Factor) -> bool) -> bool {
    let conditional = &expr.if_expression;
    let last = &conditional.expression01;
    let operand = &last.expression02;
    if !last.expression01_list.is_empty()
        || !operand.expression02_list.is_empty()
        || operand.expression02_opt.is_some()
        || !conditional
            .if_expression_list
            .iter()
            .all(|x| all_results(&x.expression0, matches))
    {
        return false;
    }
    match operand.factor.as_ref() {
        Factor::LParenExpressionRParen(x) => all_results(&x.expression, matches),
        Factor::CaseExpression(x) => {
            let x = &x.case_expression;
            all_results(&x.expression0, matches)
                && all_results(&x.expression1, matches)
                && x.case_expression_list
                    .iter()
                    .all(|arm| all_results(&arm.expression, matches))
        }
        Factor::SwitchExpression(x) => {
            let x = &x.switch_expression;
            all_results(&x.expression, matches)
                && all_results(&x.expression0, matches)
                && x.switch_expression_list
                    .iter()
                    .all(|arm| all_results(&arm.expression, matches))
        }
        factor => matches(factor),
    }
}

// IEEE 1800-2023 6.16 and 11.4.12.2 allow a concatenation of literals
// to act as an integral value, even when the analyzer gives it type string.
fn is_literal_string(expr: &Expression) -> bool {
    all_results(expr, &mut |factor| match factor {
        Factor::StringLiteral(_) => true,
        Factor::LBraceConcatenationListRBrace(x) => {
            let items: Vec<_> = x.concatenation_list.as_ref().into();
            items.iter().all(|item| is_literal_string(&item.expression))
        }
        _ => false,
    })
}

// Each conditional result has its own assignment context (IEEE 1800-2023
// 10.8). A concatenation and an assignment pattern can therefore supply the
// same unpacked array even when the inferred expression type is packed.
fn is_unpacked_array_expression(dst: &ir::Type, expr: &Expression) -> bool {
    dst.is_array()
        && all_results(expr, &mut |factor| match factor {
            Factor::LBraceConcatenationListRBrace(x) => matches_unpacked_concatenation(
                dst,
                x.concatenation_list.concatenation_list_list.len() + 1,
            ),
            // Conditional patterns have already been sized before folding.
            Factor::QuoteLBraceArrayLiteralListRBrace(_) => true,
            _ => false,
        })
}

// The concatenation evaluator accepts only scalar operands here, so
// each item supplies one element of the final unpacked dimension (10.10).
fn matches_unpacked_concatenation(dst: &ir::Type, len: usize) -> bool {
    matches!(dst.array.as_slice(), [size] if size.is_none_or(|n| n == len))
}

// Validation and lowering must consume the same dimension at each brace.
struct PatternLayout<'a> {
    element: ir::Type,
    size: Option<usize>,
    members: Option<&'a [ir::TypeKindMember]>,
}

fn pattern_layout(dst: &ir::Type) -> Option<PatternLayout<'_>> {
    let mut element = dst.clone();
    let (size, members) = if let Some(size) = dst.array.first() {
        element.array.drain(..1);
        (*size, None)
    } else if let Some(size) = dst.width().first() {
        element.width_mut().drain(..1);
        (*size, None)
    } else if let ir::TypeKind::Struct(s) = &dst.kind {
        (Some(s.members.len()), Some(s.members.as_slice()))
    } else {
        return None;
    };
    Some(PatternLayout {
        element,
        size,
        members,
    })
}

// Match positional items against the next dimension or structure member.
// Count repetitions without materializing them, even in an untaken arm.
fn check_pattern(
    context: &mut Context,
    expr: &mut ir::Expression,
    dst: &ir::Type,
) -> Option<AnalyzerError> {
    if let ir::Expression::Ternary(_, yes, no, _) = expr {
        return check_pattern(context, yes, dst).or_else(|| check_pattern(context, no, dst));
    }
    let ir::Expression::ArrayLiteral(items, literal) = expr else {
        return subarray_error(dst, expr);
    };

    let Some(PatternLayout {
        element,
        size,
        members,
    }) = pattern_layout(dst)
    else {
        if !matches!(dst.kind, ir::TypeKind::Bit | ir::TypeKind::Logic) {
            return None;
        }
        // All packed dimensions have already been consumed.
        return Some(AnalyzerError::mismatch_type(
            MismatchTypeKind::Assignment {
                src: "assignment pattern".into(),
                dst: dst.to_string(),
                to_enum: false,
            },
            &literal.token,
        ));
    };

    let mut actual = 0usize;
    let mut default = None;
    for item in items {
        let (value, count) = match item {
            ir::ArrayLiteralItem::Value(value, repeat) => {
                let n = if let Some(repeat) = repeat {
                    eval_repeat(context, repeat)?.to_usize_saturating()?
                } else {
                    1
                };
                (value, n)
            }
            ir::ArrayLiteralItem::Defaul(value) => {
                if default.replace(value.as_mut()).is_some() {
                    return Some(AnalyzerError::multiple_default(
                        MultipleDefaultKind::ArrayLiteral,
                        "default",
                        &literal.token,
                    ));
                }
                continue;
            }
        };
        let end = actual.saturating_add(count);
        if let Some(members) = members {
            for member in members.iter().take(end).skip(actual) {
                if let Some(error) = check_pattern(context, value, &member.r#type) {
                    return Some(error);
                }
            }
        } else if count != 0
            && let Some(error) = check_pattern(context, value, &element)
        {
            return Some(error);
        }
        actual = end;
    }
    if let Some(value) = default.as_deref_mut() {
        // A row can initialize every matching inner subarray. Make each
        // implicit level explicit for subsequent IR lowering (10.9.1).
        if dst.is_array() && default_descends(&element, value) {
            *value = nested_default(value.clone());
        }
        if has_pattern(value) || value.comptime().r#type.is_array() {
            if let Some(members) = members {
                // Each remaining member supplies its own context (10.9.2).
                for member in members.iter().skip(actual) {
                    if let Some(error) = check_pattern(context, value, &member.r#type) {
                        return Some(error);
                    }
                }
            } else if let Some(error) = check_pattern(context, value, &element) {
                return Some(error);
            }
        }
    }
    let mut expected = size?;
    if default.is_some() {
        // A wider vector arm can supply additional positions for a default.
        // Positional patterns still have to cover the declared destination.
        if !dst.is_array() && dst.width().dims() == 1 && !dst.is_struct() {
            expected = expected.max(literal.expr_context.width);
        }
        if actual <= expected {
            return None;
        }
    }
    (actual != expected).then(|| {
        let kind = if members.is_some() {
            MismatchTypeKind::StructMemberCount { expected, actual }
        } else {
            MismatchTypeKind::ArrayDimension { expected, actual }
        };
        AnalyzerError::mismatch_type(kind, &literal.token)
    })
}

// Patterns and conditional arms were checked before folding. A direct
// argument must match the formal shape before per-element copy-in.
pub(crate) fn check_input_array(dst: &ir::Type, expr: &ir::Expression) -> Option<AnalyzerError> {
    if (dst.is_array() || expr.comptime().r#type.is_array())
        && !matches!(
            expr,
            ir::Expression::ArrayLiteral(..) | ir::Expression::Ternary(..)
        )
    {
        subarray_error(dst, expr)
    } else {
        None
    }
}

// A positional item representing a whole row needs a compatible subarray.
fn subarray_error(dst: &ir::Type, expr: &ir::Expression) -> Option<AnalyzerError> {
    if let ir::Expression::Concatenation(items, _) = expr
        && matches_unpacked_concatenation(dst, items.len())
    {
        return None;
    }
    let src = expr.comptime();
    let kind = if dst.array_shape_mismatch(src) {
        IncompatibleAssignmentKind::ArrayShape
    } else if array_elements_mismatch(dst, &src.r#type) {
        IncompatibleAssignmentKind::ArrayElement
    } else {
        return None;
    };
    Some(AnalyzerError::incompatible_assignment(
        &src.r#type.to_string(),
        &dst.to_string(),
        kind,
        &expr.token_range(),
        &[],
    ))
}

// Unpacked array assignments require equivalent element types (IEEE
// 1800-2023 7.6, 6.22.2). Enum destinations are checked separately.
fn array_elements_mismatch(dst: &ir::Type, src: &ir::Type) -> bool {
    if !dst.is_array() || !src.is_array() || dst.is_scalar_enum() {
        return false;
    }
    if dst.kind.is_float() || src.kind.is_float() {
        return !dst.is_unknown()
            && !src.is_unknown()
            && !dst.is_systemverilog()
            && !src.is_systemverilog()
            && dst.kind != src.kind;
    }
    if !dst.kind.is_bit_sized() || !src.kind.is_bit_sized() {
        return false;
    }
    let width_mismatch = dst
        .total_width()
        .zip(src.total_width())
        .is_some_and(|(a, b)| a != b);
    width_mismatch
        || dst.is_4state() != src.is_4state()
        || dst.signed != src.signed
        || src.is_scalar_enum()
}

fn check_compatibility_inner(
    context: &mut Context,
    dst: &ir::Type,
    src: &ir::Comptime,
    token: &TokenRange,
    syntax: Option<&Expression>,
) {
    if check_strict_type_assignment(context, dst, &src.r#type, token)
        || (context.inst_port_kind == Some(VarKind::Inout)
            && check_strict_type_assignment(context, &src.r#type, dst, token))
    {
        return;
    }

    if dst.is_positive
        && let Ok(value) = src.get_value()
        && !(src.r#type.is_positive && value.is_xz())
        && (!value.is_positive() || value.is_semantically_not_positive())
    {
        context.insert_error(AnalyzerError::non_positive_value(
            "non-positive",
            &format_positive_type_name(dst).unwrap(),
            token,
        ));
    }
    let from = &src.r#type;
    let shape_mismatch = dst.array_shape_mismatch(src);
    if !shape_mismatch {
        if array_elements_mismatch(dst, from) {
            context.insert_error(AnalyzerError::incompatible_assignment(
                &from.to_string(),
                &dst.to_string(),
                IncompatibleAssignmentKind::ArrayElement,
                token,
                &[],
            ));
            return;
        }
        if context.inst_port_kind == Some(VarKind::Input) && dst.include_clock_reset() {
            check_implicit_clock_conversion(context, dst, src, token);
            return;
        }
        if dst.compatible(src, context.in_generic) {
            return;
        }
    }

    let warning = if shape_mismatch {
        syntax.is_some_and(|expr| is_unpacked_array_expression(dst, expr))
    } else if dst.is_array() || from.is_array() {
        // Equivalent packed elements can still differ in Veryl clock annotations.
        dst.has_clock_reset_member() && from.is_4state()
    } else {
        // Integral and real conversions can lose information (6.22.3).
        !dst.is_scalar_enum()
            && (dst.is_2state() || dst.is_clock() || dst.is_reset() || dst.has_clock_reset_member())
            && (from.kind.is_bit_sized()
                || from.kind.is_float()
                || (from.is_string() && syntax.is_some_and(is_literal_string)))
    };
    let src_type = assignment_type_name(from);
    let dst_type = dst.to_string();
    let error = if warning {
        AnalyzerError::mismatch_assignment(
            &src_type,
            &dst_type,
            MismatchAssignmentKind::Normal,
            token,
            &[],
        )
    } else {
        let kind = if shape_mismatch {
            IncompatibleAssignmentKind::ArrayShape
        } else {
            IncompatibleAssignmentKind::Normal
        };
        AnalyzerError::incompatible_assignment(&src_type, &dst_type, kind, token, &[])
    };
    context.insert_error(error);
}

fn has_port_destination(expr: &ir::Expression) -> bool {
    expr.is_assignable()
        && !matches!(expr, ir::Expression::Term(x) if matches!(x.as_ref(), ir::Factor::Anonymous(_)))
}

enum PortWidth {
    SelfDetermined,
    Contextual,
    Fill,
    Pattern,
}

// Explicit and shorthand connections use the same direction and instance
// selection. For explicit inputs, retain the syntax before constant folding.
fn check_port_assignment(
    context: &mut Context,
    port: &ir::Type,
    actual: &Comptime,
    instances: &ShapeRef,
    token: TokenRange,
    syntax: Option<&Expression>,
    width: PortWidth,
) {
    if invalid_instance_width(context, port, &actual.r#type, instances, &token, &width) {
        return;
    }
    let element = actual.for_instance_port(port, instances);
    let source;
    let (dst, src) = if context.inst_port_kind == Some(VarKind::Output) {
        // The child output drives the connected variable (IEEE 1800-2023 23.3.3).
        source = Comptime::from_type(port.clone(), ClockDomain::None, token);
        (&element.r#type, &source)
    } else {
        (port, element.as_ref())
    };
    // Forwarded generic interfaces have no signature before specialization.
    if dst.is_interface()
        && matches!(src.r#type.kind, ir::TypeKind::AbstractInterface(_))
        && !dst.array_shape_mismatch(src)
    {
        return;
    }
    let location = syntax.map(TokenRange::from).unwrap_or(token);
    check_compatibility_inner(context, dst, src, &location, syntax);
    if matches!(width, PortWidth::SelfDetermined)
        && (instances.is_empty() || actual.r#type.is_array())
    {
        check_port_width(context, dst, src, &token);
    }
}

// Determine which operands supply the width before folding (IEEE 1800-2023
// Table 11-21). A shift count, exponent or condition has its own width.
fn is_fill_expression(expr: &ir::Expression) -> bool {
    match expr {
        ir::Expression::Term(_) => expr.unbased_unsized_literal_token().is_some(),
        ir::Expression::Unary(op, x, _) => !op.unary_x_self_determined() && is_fill_expression(x),
        ir::Expression::Binary(x, op, y, _) => {
            *op != Op::As
                && !op.binary_op_self_determined()
                && !op.binary_x_self_determined()
                && is_fill_expression(x)
                && (op.binary_y_self_determined() || is_fill_expression(y))
        }
        ir::Expression::Ternary(_, yes, no, _) => is_fill_expression(yes) && is_fill_expression(no),
        _ => false,
    }
}

// A packed connection to an array of instances either broadcasts a single
// port value or supplies one part-select per instance (IEEE 1800-2023 23.3.3.5).
fn invalid_instance_width(
    context: &mut Context,
    port: &ir::Type,
    actual: &ir::Type,
    instances: &ShapeRef,
    token: &TokenRange,
    sizing: &PortWidth,
) -> bool {
    if instances.is_empty()
        || context.in_generic
        || port.is_array()
        || actual.is_array()
        || !port.kind.is_bit_sized()
        || !actual.kind.is_bit_sized()
    {
        return false;
    }
    let (Some(width), Some(connection)) = (port.total_width(), actual.total_width()) else {
        return false;
    };
    let connection = match (sizing, connection) {
        // An assignment pattern takes the port type even in a conditional
        // arm (10.8). A wider opposite arm still widens the result.
        (PortWidth::Pattern, n) => n.max(width),
        // An unsized fill is one bit in a self-determined context (5.7.1).
        (PortWidth::Fill, 0) => 1,
        (_, 0) => return false,
        (_, n) => n,
    };
    if width == 0 || width == connection {
        return false;
    }
    let Some(total) = instances.total().and_then(|n| n.checked_mul(width)) else {
        return false;
    };
    if connection == total {
        return false;
    }
    let (src, dst) = if context.inst_port_kind == Some(VarKind::Output) {
        (port, actual)
    } else {
        (actual, port)
    };
    context.insert_error(AnalyzerError::incompatible_assignment(
        &assignment_type_name(src),
        &dst.to_string(),
        IncompatibleAssignmentKind::InstanceWidth { width, total },
        token,
        &[],
    ));
    true
}

/// Report a port connected to a value of another width, which SystemVerilog
/// truncates or extends in silence. Only a value having a width of its own is
/// reported: an operation is evaluated at the port's width, and a constant
/// is sized by it.
fn check_port_width(context: &mut Context, dst: &ir::Type, src: &Comptime, token: &TokenRange) {
    let src_type = &src.r#type;
    // A generic body is analyzed without its arguments, so an instance of a
    // generic module parameter has the proto's port widths.
    if context.in_generic
        || src.is_const
        || dst.is_unknown()
        || dst.is_systemverilog()
        || src_type.is_unknown()
        || src_type.is_systemverilog()
        || dst.is_string()
        || src_type.is_string()
        || dst.is_array()
        || src_type.is_array()
        || !dst.compatible(src, false)
    {
        return;
    }
    let (Some(to), Some(from)) = (dst.total_width(), src_type.total_width()) else {
        return;
    };
    if to == from || to == 0 || from == 0 {
        return;
    }
    let (port, connection) = if context.inst_port_kind == Some(VarKind::Output) {
        (from, to)
    } else {
        (to, from)
    };
    context.insert_error(AnalyzerError::mismatch_assignment(
        &src_type.to_string(),
        &dst.to_string(),
        MismatchAssignmentKind::PortWidth {
            port,
            connection,
            truncated: from > to,
        },
        token,
        &[],
    ));
}

/// Report a struct or union bound to a function argument of another struct or
/// union type. The rest of `check_compatibility` is not applied to arguments,
/// but such a value would be silently truncated or zero-extended.
pub fn check_function_arg_aggregate(
    context: &mut Context,
    dst: &ir::Type,
    src: &ir::Type,
    token: &TokenRange,
) {
    // `check_implicit_clock_conversion` reports one having clock/reset
    // members.
    if let Some(dst_id) = dst.kind.aggregate_id()
        && let Some(src_id) = src.kind.aggregate_id()
        && dst_id != src_id
        && !dst.has_clock_reset_member()
    {
        context.insert_error(AnalyzerError::mismatch_assignment(
            &src.to_string(),
            &dst.to_string(),
            MismatchAssignmentKind::Normal,
            token,
            &[],
        ));
    }
}

// The packed type inferred for a concatenation loses the annotations
// of its individual elements. Check the original elements at the binding.
pub(crate) fn check_clock_array_elements(
    context: &mut Context,
    dst: &ir::Type,
    expr: &ir::Expression,
) -> bool {
    if !dst.is_array() {
        return check_implicit_clock_conversion(context, dst, expr.comptime(), &expr.token_range());
    }
    if let ir::Expression::Ternary(_, yes, no, _) = expr {
        return check_clock_array_elements(context, dst, yes)
            || check_clock_array_elements(context, dst, no);
    }
    let mut element = dst.clone();
    element.array.drain(..1);
    match expr {
        ir::Expression::Concatenation(items, _) => items
            .iter()
            .any(|(x, _)| check_clock_array_elements(context, &element, x)),
        ir::Expression::ArrayLiteral(items, _) => items.iter().any(|item| match item {
            ir::ArrayLiteralItem::Value(x, _) | ir::ArrayLiteralItem::Defaul(x) => {
                check_clock_array_elements(context, &element, x)
            }
        }),
        _ => check_implicit_clock_conversion(context, dst, expr.comptime(), &expr.token_range()),
    }
}

/// Reject implicit conversion to a clock/reset-typed input port or
/// function argument, or to a struct one having clock/reset members.
/// `$sv` ports are SystemVerilog-typed and never reach this check, which
/// keeps the SystemVerilog boundary unchecked by design. Returns true
/// after reporting a conversion so an array connection can stop at one.
pub fn check_implicit_clock_conversion(
    context: &mut Context,
    dst: &ir::Type,
    src: &Comptime,
    token: &TokenRange,
) -> bool {
    if !dst.include_clock_reset() {
        return false;
    }
    if src.r#type.is_unknown() || src.r#type.is_systemverilog() || src.is_const {
        return false;
    }
    let ok = if dst.is_clock() {
        src.r#type.is_clock()
    } else if dst.is_reset() {
        src.r#type.is_reset()
    } else {
        dst.accepts_clock_reset_aggregate(&src.r#type)
    };
    if !ok {
        context.insert_error(AnalyzerError::implicit_clock_conversion(
            &src.r#type.to_string(),
            &dst.to_string(),
            token,
            &[],
        ));
    }
    !ok
}

pub fn check_module_with_unevaluable_generic_parameters(ident: &Identifier) -> bool {
    if let Ok(symbol) = symbol_table::resolve(ident)
        && let SymbolKind::Module(x) = &symbol.found.kind
    {
        let mut ret = false;

        for x in &x.generic_parameters {
            let param = symbol_table::get_rc(*x).unwrap();
            if let SymbolKind::GenericParameter(x) = &param.kind {
                let has_default = x.default_value.is_some();
                ret |= match &x.bound {
                    GenericBoundKind::Type => false,
                    GenericBoundKind::Inst(_) => false,
                    GenericBoundKind::Proto(x) => {
                        // Fixed type or proto package with non-default may be unevaluable
                        if x.kind.is_fixed() && !has_default {
                            true
                        } else if let TypeKind::UserDefined(x) = &x.kind
                            && let Ok(symbol) = symbol_table::resolve(&x.path)
                            && (matches!(symbol.found.kind, SymbolKind::Package(ref x) if x.is_proto)
                                || matches!(&symbol.found.kind, SymbolKind::AliasPackage(x) if x.is_proto))
                            && !has_default
                        {
                            true
                        } else {
                            false
                        }
                    }
                };
            } else {
                unreachable!();
            }
        }

        ret
    } else {
        false
    }
}

#[cfg(test)]
pub fn parse_expression(s: &str) -> Expression {
    use veryl_parser::parser::Parser;
    use veryl_parser::veryl_walker::VerylWalker;

    let src = format!(
        r#"
        module A {{
            let a: bit = {s};
        }}
        "#
    );
    let parser = Parser::parse(&src, &"").unwrap();

    struct Extractor(Option<Expression>);
    impl VerylWalker for Extractor {
        fn expression(&mut self, arg: &Expression) {
            self.0 = Some(arg.clone());
        }
    }

    let mut extractor = Extractor(None);
    extractor.veryl(&parser.veryl);
    extractor.0.unwrap()
}

/// Where a testbench method call appears, for return-value diagnostics.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum TbMethodCallPosition {
    /// Bare statement: a declared return value would be silently dropped.
    Statement,
    /// Assignment or expression position: the value is consumed.
    Value,
}

/// Converts a method call on a user-defined `$comp` component into a
/// [`TbMethod::Component`], diagnosing the call against the interface
/// manifest when one is present. Returns the method and the resolved return
/// width (`None` when undeclared).
fn conv_external_method_call(
    context: &mut Context,
    component: resource_table::StrId,
    path: &GenericSymbolPath,
    args: Option<ir::Arguments>,
    inst_name: resource_table::StrId,
    position: TbMethodCallPosition,
    token: TokenRange,
) -> IrResult<(TbMethod, Option<u32>)> {
    // The testbench runs the call; elsewhere (e.g. `always_ff`) it would be
    // silently skipped.
    if !context.in_tb_block {
        context.insert_error(AnalyzerError::invalid_tb_usage(&token));
        return Err(ir_error!(token));
    }
    // Only the exact `instance.method(...)` shape reaches the component;
    // extra path segments or generic arguments would otherwise be silently
    // dropped.
    if path.paths.len() != 2 {
        context.insert_error(AnalyzerError::component_interface_mismatch(
            ComponentInterfaceMismatchKind::MethodCallForm,
            Some(component),
            &token,
        ));
        return Err(ir_error!(token));
    }
    if path.paths.iter().any(|x| !x.arguments.is_empty()) {
        context.insert_error(AnalyzerError::component_interface_mismatch(
            ComponentInterfaceMismatchKind::MethodNoGenericArgs,
            Some(component),
            &token,
        ));
        return Err(ir_error!(token));
    }
    let positional = match args {
        Some(ir::Arguments::Positional(positional)) => positional,
        None | Some(ir::Arguments::Null) => Vec::new(),
        // The ABI carries values only, no argument names.
        Some(ir::Arguments::Named(_)) | Some(ir::Arguments::Mixed(..)) => {
            context.insert_error(AnalyzerError::invalid_factor(
                None,
                "component method with named arguments",
                &token,
                &[],
            ));
            return Err(ir_error!(token));
        }
    };
    let mut args: Vec<ir::ComponentArg> = positional
        .iter()
        .map(|arg| {
            ir::ComponentArg::Value(SystemFunctionInput(self_determined_arg(context, &arg.0)))
        })
        .collect();
    // The manifest keys methods by their unrawed name.
    let method = resource_table::canonical_str_id(path.paths[path.paths.len() - 1].base.text);
    let mut ret_width = None;
    if let Some(manifest) = crate::component_manifest_table::get(component)
        && !manifest.methods.is_empty()
    {
        let name = method.to_string();
        match manifest.method(&name) {
            None => {
                context.insert_error(AnalyzerError::component_interface_mismatch(
                    ComponentInterfaceMismatchKind::UnknownMethod {
                        method: name.clone(),
                    },
                    Some(component),
                    &token,
                ));
            }
            Some(m) if m.args.len() != args.len() => {
                context.insert_error(AnalyzerError::mismatch_function_arity(
                    &name,
                    m.args.len(),
                    args.len(),
                    &token,
                ));
            }
            Some(m) => {
                match position {
                    TbMethodCallPosition::Statement if m.ret.is_some() => {
                        context.insert_error(AnalyzerError::unused_return(&name, &token));
                    }
                    TbMethodCallPosition::Value if m.ret.is_none() => {
                        context.insert_error(AnalyzerError::component_interface_mismatch(
                            ComponentInterfaceMismatchKind::MethodReturnsNoValue {
                                method: name.clone(),
                            },
                            Some(component),
                            &token,
                        ));
                    }
                    _ => {}
                }

                let inst_params = context
                    .tb_handles
                    .component_params
                    .get(&inst_name)
                    .cloned()
                    .unwrap_or_default();
                let resolve_width =
                    |context: &mut Context, expr: &veryl_metadata::WidthExpr, what: &str| {
                        match veryl_metadata::eval_width_expr(expr, &inst_params) {
                            Some(w) if w > 0 => Some(w as u32),
                            _ => {
                                context.insert_error(AnalyzerError::component_interface_mismatch(
                                    ComponentInterfaceMismatchKind::UnresolvableWidth {
                                        expr: expr.to_string(),
                                        what: what.to_string(),
                                    },
                                    Some(component),
                                    &token,
                                ));
                                None
                            }
                        }
                    };
                if let Some(expr) = &m.ret_width.clone() {
                    ret_width = resolve_width(context, expr, &format!("method `{name}`'s return"));
                    // Method return values cross the host ABI in a fixed
                    // 8 x 64-bit word buffer; wider declared returns can never
                    // be delivered.
                    const METHOD_RET_MAX_WIDTH: u32 = 512;
                    if let Some(w) = ret_width
                        && w > METHOD_RET_MAX_WIDTH
                    {
                        context.insert_error(AnalyzerError::component_interface_mismatch(
                            ComponentInterfaceMismatchKind::MethodReturnTooWide {
                                method: name.clone(),
                                declared: w,
                                max: METHOD_RET_MAX_WIDTH,
                            },
                            Some(component),
                            &token,
                        ));
                    }
                }
                // A `Value` argument's width is inferred from the call-site
                // expression, so there is nothing to check here. A reference
                // argument keeps the variables it names instead of a value.
                for (index, (param, arg)) in m.args.iter().zip(&positional).enumerate() {
                    if let Some(kind) = param.ref_kind()
                        && let Some(r) =
                            conv_component_ref(context, component, &name, kind, index, arg)
                    {
                        args[index] = ir::ComponentArg::Ref(r);
                    }
                }
            }
        }
    }
    Ok((TbMethod::Component { method, args }, ret_width))
}

pub fn tb_method_call(
    context: &mut Context,
    expr_id: &ExpressionIdentifier,
    func_call: &FunctionCall,
    token: TokenRange,
    position: TbMethodCallPosition,
) -> IrResult<Option<ir::Statement>> {
    let path: GenericSymbolPath = expr_id.into();

    // Need at least 2 path elements: instance.method
    if path.paths.len() < 2 {
        return Ok(None);
    }

    // Resolve just the first element (the instance name)
    let inst_name = path.paths[0].base.text;
    let inst_path = SymbolPath::new(&[inst_name]);
    let Some((inst_scope, inst_define_context)) = crate::scope::token_scope(path.paths[0].base.id)
    else {
        return Ok(None);
    };

    let inst_symbol = match symbol_table::resolve(SymbolPathNamespace::from_scope(
        inst_path,
        inst_scope,
        inst_define_context,
    )) {
        Ok(s) => s,
        Err(_) => {
            return Ok(None);
        }
    };

    // `$tb` methods are called on either an `inst` (clock_gen/reset_gen) or a
    // `var` (file). Pull the component type path from whichever form it is.
    let type_path = match &inst_symbol.found.kind {
        SymbolKind::Instance(x) => &x.type_name,
        SymbolKind::Variable(x) => {
            if let TypeKind::UserDefined(ref ud) = x.r#type.kind {
                &ud.path
            } else {
                return Ok(None);
            }
        }
        _ => {
            return Ok(None);
        }
    };

    let type_symbol =
        match symbol_table::resolve_generic_structural(type_path, &inst_symbol.found.namespace) {
            Ok(s) => s,
            Err(_) => {
                return Ok(None);
            }
        };

    let tb_kind = match &type_symbol.found.kind {
        SymbolKind::TbComponent(x) => &x.kind,
        SymbolKind::Module(_) => {
            // An instance array element or generate block would need an
            // index the instance path does not carry.
            let has_index = is_array(&inst_symbol.found.kind)
                || !expr_id.expression_identifier_list.is_empty()
                || expr_id
                    .expression_identifier_list0
                    .iter()
                    .any(|x| !x.expression_identifier_list0_list.is_empty());
            return hierarchical_component_method_call(
                context,
                &path,
                &type_symbol.found,
                has_index,
                func_call,
                position,
                token,
            );
        }
        _ => {
            return Ok(None);
        }
    };

    let method_name = resource_table::get_str_value(path.paths[path.paths.len() - 1].base.text);
    let method_name = method_name.as_deref().unwrap_or("");

    // Parse arguments for the method call
    let args = if let Some(ref arg_list) = func_call.function_call_opt {
        Some(argument_list(context, arg_list.argument_list.as_ref())?)
    } else {
        None
    };

    let mut ret_width = None;
    let mut ret_signed = false;
    let mut ret_4state = false;
    let mut ret_string = false;
    let method = match (tb_kind, method_name) {
        (TbComponentKind::ClockGen, "next" | "start") => {
            let count = if let Some(ir::Arguments::Positional(ref positional)) = args
                && !positional.is_empty()
            {
                Some(self_determined_arg(context, &positional[0].0))
            } else {
                None
            };
            let period = context
                .tb_clock_period
                .get(&inst_name)
                .cloned()
                .map(Box::new);
            if method_name == "next" {
                TbMethod::ClockNext { count, period }
            } else {
                TbMethod::ClockStart {
                    max_cycles: count,
                    period,
                }
            }
        }
        (TbComponentKind::ResetGen, "assert") => {
            let clock = context
                .tb_reset_clock
                .get(&inst_name)
                .copied()
                .ok_or_else(|| ir_error!(token))?;
            let duration = if let Some(ir::Arguments::Positional(ref positional)) = args
                && let Some(arg) = positional.first()
            {
                Some(self_determined_arg(context, &arg.0))
            } else {
                context.tb_reset_cycles.get(&inst_name).cloned()
            };
            TbMethod::ResetAssert { clock, duration }
        }
        (TbComponentKind::File, "open") | (TbComponentKind::File, "append") => {
            let name = if let Some(ir::Arguments::Positional(ref positional)) = args
                && let Some(arg) = positional.first()
            {
                SystemFunctionInput(arg.0.clone())
            } else {
                let actual = if let Some(ir::Arguments::Positional(ref positional)) = args {
                    positional.len()
                } else {
                    0
                };
                context.insert_error(AnalyzerError::mismatch_function_arity(
                    method_name,
                    1,
                    actual,
                    &token,
                ));
                return Err(ir_error!(token));
            };
            TbMethod::FileOpen {
                name,
                append: method_name == "append",
            }
        }
        (TbComponentKind::File, "write") => {
            let args = if let Some(ir::Arguments::Positional(ref positional)) = args {
                positional
                    .iter()
                    .map(|arg| SystemFunctionInput(self_determined_arg(context, &arg.0)))
                    .collect()
            } else {
                Vec::new()
            };
            TbMethod::FileWrite { args }
        }
        (TbComponentKind::File, "close") => TbMethod::FileClose,
        (TbComponentKind::File, "flush") => TbMethod::FileFlush,
        (TbComponentKind::Random, "seed") => {
            let value = random_arg(context, &args, 0, method_name, 1, &token)?;
            TbMethod::RandomSeed { value }
        }
        (TbComponentKind::Random, "get") => {
            let (width, signed) = resolve_random_elem_type(context, type_path);
            ret_width = Some(width);
            ret_signed = signed;
            TbMethod::RandomGet { width, signed }
        }
        (TbComponentKind::Random, "get_range") => {
            let min = random_arg(context, &args, 0, method_name, 2, &token)?;
            let max = random_arg(context, &args, 1, method_name, 2, &token)?;
            let (width, signed) = resolve_random_elem_type(context, type_path);
            ret_width = Some(width);
            ret_signed = signed;
            TbMethod::RandomGetRange {
                min,
                max,
                width,
                signed,
            }
        }
        (TbComponentKind::Random, "get_seed") => {
            ret_width = Some(64);
            TbMethod::RandomGetSeed
        }
        (TbComponentKind::Queue, _) => {
            let Some(op) = QueueOp::from_method_name(method_name) else {
                return Err(ir_error!(token));
            };
            let (width, signed, four_state) = resolve_queue_elem_type(context, type_path);
            let capacity = resolve_queue_capacity(context, type_path);
            let value = queue_arg(context, &args, op, width, method_name, &token)?;
            match op {
                QueueOp::Size => ret_width = Some(32),
                QueueOp::IsEmpty | QueueOp::IsFull => ret_width = Some(1),
                _ if op.returns_element() => {
                    ret_width = Some(width);
                    ret_signed = signed;
                    ret_4state = four_state;
                }
                _ => {}
            }
            TbMethod::Queue {
                op,
                value,
                width,
                signed,
                four_state,
                capacity,
            }
        }
        (TbComponentKind::RuntimeArgs, "exists" | "get_int" | "get_string") => {
            // Runtime arguments are read as the testbench runs, so the calls
            // belong to `initial`/`final`; elsewhere (e.g. `always_ff`) they
            // would be silently skipped.
            if !context.in_tb_block {
                context.insert_error(AnalyzerError::invalid_tb_usage(&token));
                return Err(ir_error!(token));
            }
            let arity = if method_name == "exists" { 1 } else { 2 };
            let name = random_arg(context, &args, 0, method_name, arity, &token)?;
            let op = match method_name {
                "exists" => {
                    ret_width = Some(1);
                    RuntimeArgOp::Exists
                }
                "get_int" => {
                    // The width is the destination's in the assignment form;
                    // the expression-position temporary is an `i64`.
                    ret_signed = true;
                    let default = random_arg(context, &args, 1, method_name, arity, &token)?;
                    RuntimeArgOp::GetInt { default }
                }
                _ => {
                    ret_string = true;
                    let default = random_arg(context, &args, 1, method_name, arity, &token)?;
                    RuntimeArgOp::GetString { default }
                }
            };
            if let Some(ir::Arguments::Positional(positional)) = &args
                && positional.len() > arity
            {
                context.insert_error(AnalyzerError::mismatch_function_arity(
                    method_name,
                    arity,
                    positional.len(),
                    &token,
                ));
                return Err(ir_error!(token));
            }
            TbMethod::RuntimeArg { name, op }
        }
        // Any method name is accepted on a user-defined component; the
        // component validates it at run time. With a manifest present the
        // name and arity are also diagnosed here.
        (TbComponentKind::External(component), _) => {
            let (method, rw) = conv_external_method_call(
                context, *component, &path, args, inst_name, position, token,
            )?;
            ret_width = rw;
            method
        }
        _ => return Err(ir_error!(token)),
    };

    Ok(Some(ir::Statement::TbMethodCall(TbMethodCall {
        inst: inst_name,
        method,
        ret: None,
        ret_strict: false,
        ret_width,
        ret_signed,
        ret_4state,
        ret_string,
    })))
}

/// A testbench method argument has no context to size it, so like a
/// `$display` argument it takes its own width. Without that, a binary
/// expression keeps a width-0 comptime type and folds to 0 in the simulator.
fn self_determined_arg(context: &mut Context, arg: &ir::Expression) -> ir::Expression {
    arg.check_self_determined_unsized(context);
    let mut expr = arg.clone();
    expr.eval_comptime(context, None);
    expr
}

fn is_array(kind: &SymbolKind) -> bool {
    match kind {
        SymbolKind::Instance(x) => !x.array.is_empty(),
        SymbolKind::Variable(x) => !x.r#type.array.is_empty(),
        _ => false,
    }
}

/// `u.csr.method(...)`: a method of a `$comp` instance inside a child
/// instance. The call names the component by its instance path, as the
/// simulator names a nested test module's components.
fn hierarchical_component_method_call(
    context: &mut Context,
    path: &GenericSymbolPath,
    module: &Symbol,
    mut has_index: bool,
    func_call: &FunctionCall,
    position: TbMethodCallPosition,
    token: TokenRange,
) -> IrResult<Option<ir::Statement>> {
    let method = path.paths.len() - 1;
    let mut namespace = module.inner_namespace();
    let mut names = vec![path.paths[0].base.text];
    for (i, segment) in path.paths.iter().enumerate().take(method).skip(1) {
        let Ok(inst) = symbol_table::resolve((&SymbolPath::new(&[segment.base.text]), &namespace))
        else {
            return Ok(None);
        };
        let type_path = match &inst.found.kind {
            SymbolKind::Instance(x) => &x.type_name,
            SymbolKind::Variable(x) => match &x.r#type.kind {
                TypeKind::UserDefined(x) => &x.path,
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        let Ok(type_symbol) =
            symbol_table::resolve_generic_structural(type_path, &inst.found.namespace)
        else {
            return Ok(None);
        };
        has_index |= is_array(&inst.found.kind);
        names.push(segment.base.text);
        match &type_symbol.found.kind {
            SymbolKind::Module(_) => namespace = type_symbol.found.inner_namespace(),
            SymbolKind::TbComponent(x) if i + 1 == method => {
                let TbComponentKind::External(component) = x.kind else {
                    return Ok(None);
                };
                if has_index || path.paths[..i].iter().any(|x| !x.arguments.is_empty()) {
                    context.insert_error(AnalyzerError::component_interface_mismatch(
                        ComponentInterfaceMismatchKind::MethodCallForm,
                        Some(component),
                        &token,
                    ));
                    return Err(ir_error!(token));
                }
                let inst_name = names
                    .iter()
                    .map(|x| x.to_string())
                    .collect::<Vec<_>>()
                    .join(".");
                let inst_name = resource_table::insert_str(&inst_name);
                let args = if let Some(ref arg_list) = func_call.function_call_opt {
                    Some(argument_list(context, arg_list.argument_list.as_ref())?)
                } else {
                    None
                };
                let call_path = GenericSymbolPath {
                    paths: path.paths[i..].to_vec(),
                    ..path.clone()
                };
                let (method, ret_width) = conv_external_method_call(
                    context, component, &call_path, args, inst_name, position, token,
                )?;
                return Ok(Some(ir::Statement::TbMethodCall(TbMethodCall {
                    inst: inst_name,
                    method,
                    ret: None,
                    ret_strict: false,
                    ret_width,
                    ret_signed: false,
                    ret_4state: false,
                    ret_string: false,
                })));
            }
            _ => return Ok(None),
        }
    }
    Ok(None)
}

/// Captures the `i`-th positional argument of a `$tb::random` method as a
/// self-determined expression (its width folds from the argument, as for
/// `$display`). Emits an arity error and fails when the argument is missing.
fn random_arg(
    context: &mut Context,
    args: &Option<ir::Arguments>,
    i: usize,
    method_name: &str,
    arity: usize,
    token: &TokenRange,
) -> IrResult<ir::Expression> {
    if let Some(ir::Arguments::Positional(positional)) = args
        && let Some(arg) = positional.get(i)
    {
        Ok(self_determined_arg(context, &arg.0))
    } else {
        let actual = if let Some(ir::Arguments::Positional(positional)) = args {
            positional.len()
        } else {
            0
        };
        context.insert_error(AnalyzerError::mismatch_function_arity(
            method_name,
            arity,
            actual,
            token,
        ));
        Err(ir_error!(*token))
    }
}

/// Captures the pushed value of a `$tb::queue` method, evaluated in the
/// element width like an assignment RHS. Emits an arity error and fails when
/// the argument count does not match the method.
fn queue_arg(
    context: &mut Context,
    args: &Option<ir::Arguments>,
    op: QueueOp,
    width: u32,
    method_name: &str,
    token: &TokenRange,
) -> IrResult<Option<ir::Expression>> {
    let positional: &[_] = if let Some(ir::Arguments::Positional(positional)) = args {
        positional
    } else {
        &[]
    };
    let arity = if matches!(op, QueueOp::PushBack | QueueOp::PushFront) {
        1
    } else {
        0
    };
    if positional.len() != arity {
        context.insert_error(AnalyzerError::mismatch_function_arity(
            method_name,
            arity,
            positional.len(),
            token,
        ));
        return Err(ir_error!(*token));
    }
    Ok(positional.first().map(|arg| {
        let mut expr = arg.0.clone();
        expr.eval_comptime(context, Some(width as usize));
        expr
    }))
}

/// Resolves the element type `T` of a `$tb::queue::<T, N>` variable, returning
/// its `(width, signed, four_state)`. Falls back to a 32-bit unsigned 2-state
/// type when resolution fails; the error is diagnosed by `check_generic_refereence`.
fn resolve_queue_elem_type(
    context: &mut Context,
    type_path: &GenericSymbolPath,
) -> (u32, bool, bool) {
    let resolved = context.resolve_path(type_path.clone());
    if let Some(arg) = resolved.paths.last().and_then(|p| p.arguments.first())
        && let Ok(ty) = eval_type(context, &arg.clone(), TypePosition::Variable)
        && let Some(width) = ty.total_width()
    {
        (width as u32, ty.signed, ty.is_4state())
    } else {
        (32, false, false)
    }
}

/// Resolves the capacity `N` of a `$tb::queue::<T, N>` variable (`0`, i.e.
/// unbounded, when omitted or unevaluable).
fn resolve_queue_capacity(context: &mut Context, type_path: &GenericSymbolPath) -> u32 {
    let resolved = context.resolve_path(type_path.clone());
    let Some(arg) = resolved.paths.last().and_then(|p| p.arguments.get(1)) else {
        return 0;
    };
    let range = arg.range;
    let Ok(factor) = eval_factor_path(context, arg.clone(), VarPathSelect::default(), false, range)
    else {
        return 0;
    };
    let comptime = factor.comptime();
    if comptime.is_const
        && let ValueVariant::Numeric(v) = &comptime.value
    {
        v.to_u64().map(|v| v as u32).unwrap_or(0)
    } else {
        0
    }
}

/// Resolves the element type `T` of a `$tb::random::<T>` variable through the
/// generic maps in effect, returning its `(width, signed)`. The element type's
/// validity (fixed integer / `bbool`) is diagnosed by `check_generic_refereence`;
/// this falls back to a 32-bit unsigned width when resolution fails so a broken
/// type does not also cause a spurious ICE.
fn resolve_random_elem_type(context: &mut Context, type_path: &GenericSymbolPath) -> (u32, bool) {
    let resolved = context.resolve_path(type_path.clone());
    if let Some(arg) = resolved.paths.last().and_then(|p| p.arguments.first())
        && let Ok(ty) = eval_type(context, &arg.clone(), TypePosition::Variable)
        && let Some(width) = ty.total_width()
    {
        (width as u32, ty.signed)
    } else {
        (32, false)
    }
}

/// Hoists a component method call out of an expression: the call runs as
/// its own zero-time statement immediately before the enclosing testbench
/// statement, its return value lands in a synthetic temporary, and the
/// expression reads the temporary. The temporary carries the declared
/// return width when the manifest provides one; otherwise it is 64 bits
/// and a wider return fails at run time (the direct assignment form
/// `x = inst.method(...)` then carries the declared width of `x`).
pub fn hoist_component_method_call(
    context: &mut Context,
    mut method_call: TbMethodCall,
    token: TokenRange,
) -> IrResult<ir::Expression> {
    if context.tb_hoist.is_none() {
        context.insert_error(AnalyzerError::invalid_factor(
            None,
            "component method call outside testbench statements",
            &token,
            &[],
        ));
        return Err(ir_error!(token));
    }

    let width = method_call.ret_width.unwrap_or(64) as usize;
    let signed = method_call.ret_signed;
    let name = format!("__tb_method_ret_{}", context.tb_hoist_count);
    context.tb_hoist_count += 1;
    let path = VarPath::new(resource_table::insert_str(&name));
    let r#type = if method_call.ret_string {
        // A string temporary; the simulator keeps its text in the
        // testbench string table, so it has no fixed width.
        ir::Type::new(ir::TypeKind::String)
    } else {
        let kind = if method_call.ret_4state {
            ir::TypeKind::Logic
        } else {
            ir::TypeKind::Bit
        };
        let mut r#type = ir::Type::new(kind);
        r#type.set_concrete_width(Shape::new(vec![Some(width)]));
        r#type.signed = signed;
        r#type
    };

    let comptime = Comptime::from_type(r#type.clone(), ClockDomain::None, token);
    let id = context.insert_var_path(path.clone(), comptime.clone());
    let array_limit = context.config.evaluate_array_limit;
    let variable = Variable::new(
        id,
        path.clone(),
        VarKind::Variable,
        r#type,
        vec![Value::new_x(width, signed)],
        context.get_affiliation(),
        &token,
        array_limit,
    );
    context.insert_variable(id, variable);

    method_call.ret = Some(Box::new(ir::AssignDestination {
        id,
        path,
        index: VarIndex::default(),
        select: VarSelect::default(),
        comptime: comptime.clone(),
        token,
    }));
    method_call.ret_strict = true;
    context
        .tb_hoist
        .as_mut()
        .unwrap()
        .push(ir::Statement::TbMethodCall(method_call));

    Ok(ir::Expression::Term(Box::new(ir::Factor::Variable(
        id,
        VarIndex::default(),
        VarSelect::default(),
        comptime,
    ))))
}

/// Extracts the sole `receiver.method(...)` call of an expression, when the
/// expression is exactly one identifier factor with a function call. Used to
/// intercept component method calls in assignment position.
pub fn single_function_call_factor(
    expr: &Expression,
) -> Option<(&ExpressionIdentifier, &FunctionCall)> {
    let if_expr = &*expr.if_expression;
    if !if_expr.if_expression_list.is_empty() {
        return None;
    }
    let e01 = &*if_expr.expression01;
    if !e01.expression01_list.is_empty() {
        return None;
    }
    let e02 = &*e01.expression02;
    if !e02.expression02_list.is_empty() || e02.expression02_opt.is_some() {
        return None;
    }
    if let Factor::IdentifierFactor(x) = e02.factor.as_ref()
        && let Some(opt) = &x.identifier_factor.identifier_factor_opt
        && let IdentifierFactorOptGroup::FunctionCall(call) =
            opt.identifier_factor_opt_group.as_ref()
    {
        return Some((
            x.identifier_factor.expression_identifier.as_ref(),
            call.function_call.as_ref(),
        ));
    }
    None
}

#[cfg(test)]
pub fn parse_number(s: &str) -> Number {
    use veryl_parser::parser::Parser;
    use veryl_parser::veryl_walker::VerylWalker;

    let src = format!(
        r#"
        module A {{
            let a: bit = {s};
        }}
        "#
    );
    let parser = Parser::parse(&src, &"").unwrap();

    struct Extractor(Option<Number>);
    impl VerylWalker for Extractor {
        fn number(&mut self, arg: &Number) {
            self.0 = Some(arg.clone());
        }
    }

    let mut extractor = Extractor(None);
    extractor.veryl(&parser.veryl);
    extractor.0.unwrap()
}
