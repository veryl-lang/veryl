use crate::AnalyzerError;
use crate::conv::Context;
use crate::conv::checker::clock_domain::check_clock_domain;
use crate::ir::assign_table::{AssignContext, AssignTable};
use crate::ir::ff_table::AssignTarget;
use crate::ir::utils::convert_cast;
use crate::ir::{
    Comptime, ExpressionContext, FfTable, FunctionCall, InstanceIndex, Op, Signature,
    SystemFunctionCall, SystemFunctionKind, Type, TypeKind, ValueVariant, VarId, VarIndex, VarPath,
    VarSelect,
};
use crate::symbol::{ClockDomain, Symbol, SymbolKind};
use crate::value::{Value, ValueBigUint};
use std::fmt;
use std::sync::Arc;
use veryl_parser::resource_table::StrId;
use veryl_parser::token_range::TokenRange;

#[derive(Clone, Debug)]
pub enum Expression {
    Term(Box<Factor>),
    Unary(Op, Box<Expression>, Box<Comptime>),
    Binary(Box<Expression>, Op, Box<Expression>, Box<Comptime>),
    Ternary(
        Box<Expression>,
        Box<Expression>,
        Box<Expression>,
        Box<Comptime>,
    ),
    Concatenation(Vec<(Expression, Option<Expression>)>, Box<Comptime>),
    ArrayLiteral(Vec<ArrayLiteralItem>, Box<Comptime>),
    StructConstructor(Box<Type>, Vec<(StrId, Expression)>, Box<Comptime>),
}

#[cfg(test)]
thread_local! {
    pub(crate) static ELABORATION_CLASSIFICATIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

impl Expression {
    pub fn create_value(value: Value, token: TokenRange) -> Self {
        Self::Term(Box::new(Factor::create_value(value, token)))
    }

    /// Classify the source expression before value evaluation or folding can
    /// erase operands. This tracks elaboration constness independently of
    /// facts learned by unrolling a procedural loop.
    pub fn eval_elaboration_const(&mut self, context: &Context) -> bool {
        if self.comptime().runtime_dependent {
            return false;
        }
        if let Some(result) = self.comptime().elaboration_const {
            return result;
        }
        #[cfg(test)]
        ELABORATION_CLASSIFICATIONS.set(ELABORATION_CLASSIFICATIONS.get() + 1);
        let result = match self {
            Self::Term(x) => x.eval_elaboration_const(context),
            Self::Unary(_, x, _) => x.eval_elaboration_const(context),
            Self::Binary(x, _, y, _) => {
                x.eval_elaboration_const(context) && y.eval_elaboration_const(context)
            }
            Self::Ternary(x, y, z, _) => {
                x.eval_elaboration_const(context)
                    && y.eval_elaboration_const(context)
                    && z.eval_elaboration_const(context)
            }
            Self::Concatenation(items, _) => items.iter_mut().all(|(expr, repeat)| {
                expr.eval_elaboration_const(context)
                    && repeat
                        .as_mut()
                        .is_none_or(|x| x.eval_elaboration_const(context))
            }),
            Self::ArrayLiteral(items, _) => items.iter_mut().all(|item| match item {
                ArrayLiteralItem::Value(expr, repeat) => {
                    expr.eval_elaboration_const(context)
                        && repeat
                            .as_mut()
                            .is_none_or(|x| x.eval_elaboration_const(context))
                }
                ArrayLiteralItem::Defaul(expr) => expr.eval_elaboration_const(context),
            }),
            Self::StructConstructor(_, items, _) => items
                .iter_mut()
                .all(|(_, x)| x.eval_elaboration_const(context)),
        };
        let comptime = self.comptime_mut();
        comptime.runtime_dependent |= !result;
        comptime.elaboration_const = Some(result);
        result
    }
}

impl fmt::Display for Expression {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let ret = match self {
            Expression::Term(x) => x.to_string(),
            Expression::Unary(x, y, _) => {
                format!("({x} {y})")
            }
            Expression::Binary(x, y, z, _) => {
                format!("({x} {y} {z})")
            }
            Expression::Ternary(x, y, z, _) => {
                format!("({x} ? {y} : {z})")
            }
            Expression::Concatenation(x, _) => {
                let mut ret = String::new();
                for (x, y) in x {
                    if let Some(y) = y {
                        ret = format!("{ret}, {x} repeat {y}")
                    } else {
                        ret = format!("{ret}, {x}")
                    }
                }
                format!("{{{}}}", &ret[2..])
            }
            Expression::ArrayLiteral(x, _) => {
                let mut ret = String::new();
                for x in x {
                    ret = format!("{ret}, {x}")
                }
                format!("'{{{}}}", &ret[2..])
            }
            Expression::StructConstructor(_, x, _) => {
                let mut ret = String::new();
                for x in x {
                    ret = format!("{ret}, {}: {}", x.0, x.1)
                }
                format!("'{{{}}}", &ret[2..])
            }
        };

        ret.fmt(f)
    }
}

impl Expression {
    pub fn is_assignable(&self) -> bool {
        match self {
            Expression::Term(x) => x.is_assignable(),
            Expression::Concatenation(x, _) => {
                x.iter().all(|x| x.0.is_assignable() && x.1.is_none())
            }
            _ => false,
        }
    }

    /// Token range when this expression is a bare unbased unsized literal
    /// Term (`'0`/`'1`/`'x`/`'z`); nested under an operator it is `None`.
    pub fn unbased_unsized_literal_token(&self) -> Option<&TokenRange> {
        match self {
            Expression::Term(x) => x.unbased_unsized_literal_token(),
            _ => None,
        }
    }

    /// Error if this is a bare unbased unsized literal in a self-determined
    /// position (concat operand, replication count, shift amount, logical
    /// operand, ternary condition), where it has no determinable width.
    pub(crate) fn check_self_determined_unsized(&self, context: &mut Context) {
        if let Some(token) = self.unbased_unsized_literal_token() {
            context.insert_error(AnalyzerError::invalid_unsized_literal(token));
        }
    }

    /// A base-less literal is 32-bit in Veryl but emitted verbatim as an
    /// unsized SV literal, which LRM 11.4.12 forbids in a concatenation.
    pub(crate) fn check_concat_operand_baseless(&self, context: &mut Context) {
        if let Expression::Term(x) = self
            && let Some(token) = x.baseless_literal_token()
        {
            context.insert_error(AnalyzerError::invalid_unsized_literal(token));
        }
    }

    pub fn gather_context(&mut self, context: &mut Context) -> ExpressionContext {
        match self {
            Expression::Term(x) => x.gather_context(context),
            Expression::Unary(op, x, comptime) => {
                let xc = if op.unary_x_self_determined() {
                    // Finalized with its own context here; `apply_context`
                    // skips self-determined operands.
                    x.check_self_determined_unsized(context);
                    let expr_context = x.gather_context(context);
                    x.apply_context(context, expr_context);
                    x.comptime().expr_context
                } else {
                    x.gather_context(context)
                };

                comptime.is_const = xc.is_const;
                comptime.is_global = xc.is_global;

                op.eval_context_unary(xc)
            }
            Expression::Binary(x, op, y, comptime) => {
                let mut as_target_is_type = false;
                let (xc, yc) = if *op == Op::As {
                    // `as` is a width-context boundary (LRM 6.24.1): the
                    // operand is sized as if assigned to a cast-width
                    // variable; the outer context never reaches inside.
                    let xc = x.gather_context(context);
                    let yc = y.gather_context(context);
                    // The target is self-contained (a type or a width
                    // literal): finalize it with its own context.
                    y.apply_context(context, yc);
                    // A numeric cast (`x as 16`) carries the width as the
                    // literal's VALUE; a type cast carries it in the target
                    // TYPE. The target's comptime `r#type` is the `Type`
                    // meta-type, whose width is the placeholder 1, so `yc.width`
                    // is not the cast width: reading it sized every named-type
                    // cast to 1 bit wherever no outer context overrode it.
                    let cast_width = match &y.comptime().value {
                        ValueVariant::Type(t) => {
                            as_target_is_type = true;
                            t.total_width().unwrap_or(0)
                        }
                        _ => y
                            .comptime()
                            .get_value()
                            .ok()
                            .and_then(|v| v.to_usize_saturating())
                            .unwrap_or(0),
                    };
                    let inner = xc.cast_operand(cast_width);
                    x.apply_context(context, inner);
                    (
                        x.comptime().expr_context,
                        ExpressionContext {
                            width: cast_width,
                            ..yc
                        },
                    )
                } else if op.binary_op_self_determined() {
                    let expr_context = x.gather_context(context).merge(y.gather_context(context));
                    x.apply_context(context, expr_context);
                    y.apply_context(context, expr_context);
                    (expr_context, expr_context)
                } else {
                    let xc = if op.binary_x_self_determined() {
                        x.check_self_determined_unsized(context);
                        let expr_context = x.gather_context(context);
                        x.apply_context(context, expr_context);
                        x.comptime().expr_context
                    } else {
                        x.gather_context(context)
                    };

                    let yc = if op.binary_y_self_determined() {
                        y.check_self_determined_unsized(context);
                        let expr_context = y.gather_context(context);
                        y.apply_context(context, expr_context);
                        y.comptime().expr_context
                    } else {
                        y.gather_context(context)
                    };

                    // `y` (the cast target) now has its comptime populated.
                    as_target_is_type = matches!(y.comptime().value, ValueVariant::Type(_));

                    (xc, yc)
                };

                comptime.is_const = xc.is_const & yc.is_const;
                comptime.is_global = xc.is_global & yc.is_global;

                // A numeric width cast (`x as N`, emitted as `N'(x)`) keeps
                // the operand's signedness. The width literal's signedness
                // determines neither sign extension nor arithmetic shifting.
                if *op == Op::As {
                    Op::eval_context_cast(xc, yc, as_target_is_type)
                } else {
                    op.eval_context_binary(xc, yc)
                }
            }
            Expression::Ternary(x, y, z, comptime) => {
                // x is self-determined
                x.check_self_determined_unsized(context);
                let expr_context = x.gather_context(context);
                x.apply_context(context, expr_context);
                let x = x.comptime();

                let y = y.gather_context(context);
                let z = z.gather_context(context);

                let is_const = x.is_const & y.is_const & z.is_const;
                let is_global = x.is_global & y.is_global & z.is_global;

                comptime.is_const = is_const;
                comptime.is_global = is_global;

                ExpressionContext {
                    width: y.width.max(z.width),
                    signed: y.signed & z.signed,
                    is_const,
                    is_global,
                }
            }
            Expression::Concatenation(x, comptime) => {
                let op = Op::Concatenation;
                op.eval_type_concatenation(context, x, comptime);
                comptime.evaluated = true;

                ExpressionContext {
                    width: comptime.r#type.total_width().unwrap_or(0),
                    signed: comptime.r#type.signed,
                    is_const: comptime.is_const,
                    is_global: comptime.is_global,
                }
            }
            Expression::StructConstructor(r#type, exprs, comptime) => {
                let mut is_const = true;
                let mut is_global = true;
                for (_, expr) in exprs {
                    let expr_context = expr.gather_context(context);
                    is_const &= expr_context.is_const;
                    is_global &= expr_context.is_global;

                    let expr = expr.comptime();
                    check_clock_domain(context, comptime, expr, &comptime.token.beg);
                    // accumulate a concrete domain (a trailing const field must
                    // not launder the struct's clock domain to None)
                    comptime.clock_domain = comptime.clock_domain.merge(&expr.clock_domain);
                }

                comptime.r#type = r#type.as_ref().clone();
                comptime.is_const = is_const;
                comptime.is_global = is_global;
                comptime.evaluated = true;

                ExpressionContext {
                    width: r#type.total_width().unwrap_or(0),
                    signed: false,
                    is_const,
                    is_global,
                }
            }
            Expression::ArrayLiteral(items, comptime) => {
                let mut is_const = true;
                let mut is_global = true;
                for item in items {
                    match item {
                        ArrayLiteralItem::Value(x, y) => {
                            let x_context = x.gather_context(context);
                            is_const &= x_context.is_const;
                            is_global &= x_context.is_global;
                            // Evaluate the element so a compound expression carries its
                            // operands' clock domains (mirrors eval_type_concatenation);
                            // else the check below launders a cross-domain element.
                            x.apply_context(context, x_context);
                            let x = x.comptime();
                            check_clock_domain(context, comptime, x, &comptime.token.beg);
                            comptime.clock_domain = comptime.clock_domain.merge(&x.clock_domain);
                            if let Some(y) = y {
                                let y_context = y.gather_context(context);
                                is_const &= y_context.is_const;
                                is_global &= y_context.is_global;
                            }
                        }
                        ArrayLiteralItem::Defaul(x) => {
                            let x_context = x.gather_context(context);
                            is_const &= x_context.is_const;
                            is_global &= x_context.is_global;
                            x.apply_context(context, x_context);
                            let x = x.comptime();
                            check_clock_domain(context, comptime, x, &comptime.token.beg);
                            comptime.clock_domain = comptime.clock_domain.merge(&x.clock_domain);
                        }
                    }
                }

                comptime.is_const = is_const;
                comptime.is_global = is_global;
                comptime.evaluated = true;

                // ArrayLiteral doesn't affect context width
                ExpressionContext {
                    width: 0,
                    signed: false,
                    is_const,
                    is_global,
                }
            }
        }
    }

    pub fn apply_context(&mut self, context: &mut Context, expr_context: ExpressionContext) {
        match self {
            Expression::Term(x) => x.apply_context(expr_context),
            Expression::Unary(op, x, comptime) => {
                if !op.unary_x_self_determined() {
                    x.apply_context(context, expr_context);
                }
                comptime.expr_context = expr_context;
                op.eval_type_unary(context, x.comptime(), comptime);
                comptime.evaluated = true;
            }
            Expression::Binary(x, op, y, comptime) => {
                // `as` operands were sized in gather_context; the outer
                // context must not leak inside the cast.
                if *op != Op::As && !op.binary_op_self_determined() {
                    if !op.binary_x_self_determined() {
                        x.apply_context(context, expr_context);
                    }
                    if !op.binary_y_self_determined() {
                        y.apply_context(context, expr_context);
                    }
                }

                comptime.expr_context = expr_context;
                op.eval_type_binary(context, x.comptime(), y.comptime(), comptime);
                comptime.evaluated = true;
            }
            Expression::Ternary(x, y, z, comptime) => {
                y.apply_context(context, expr_context);
                z.apply_context(context, expr_context);

                comptime.expr_context = expr_context;
                let op = Op::Ternary;
                op.eval_type_ternary(context, x.comptime(), y.comptime(), z.comptime(), comptime);
                comptime.evaluated = true;
            }
            Expression::Concatenation(_, comptime)
            | Expression::StructConstructor(_, _, comptime)
            | Expression::ArrayLiteral(_, comptime) => {
                // These are evaluated in `gather_context`, but their context (e.g.
                // is_const/is_global) must still be recorded so a parent reading
                // `comptime().expr_context` after `apply_context` (such as an `as`
                // cast) sees the gathered values instead of the default.
                comptime.expr_context = expr_context
            }
        }
    }

    pub fn eval_value(&self, context: &mut Context) -> Option<Value> {
        let context_width = self.comptime().expr_context.width;
        let signed = self.comptime().expr_context.signed;

        match self {
            Expression::Term(x) => x.eval_value(context),
            Expression::Unary(op, x, _) => {
                let ret = x.eval_value(context)?;
                let x_kind = &x.comptime().r#type.kind;
                if x_kind.is_float() {
                    op.eval_float_unary(&ret, x_kind)
                } else {
                    let ret =
                        op.eval_value_unary(&ret, context_width, signed, &mut context.mask_cache);
                    Some(ret)
                }
            }
            Expression::Binary(x, op, y, comptime) => {
                if op == &Op::As {
                    let src_kind = &x.comptime().r#type.kind;
                    let dst_kind = &comptime.r#type.kind;

                    let val = x.eval_value(context)?;
                    if src_kind.is_float() || dst_kind.is_float() {
                        return Some(convert_cast(val, src_kind, dst_kind, context_width));
                    }

                    let cast_width = comptime.r#type.total_width()?;
                    let val_width = val.width();
                    let cast_signed = comptime.r#type.signed;
                    if val_width > cast_width {
                        let mut val = val.clone();
                        val.trunc(cast_width);
                        val.set_signed(cast_signed);
                        return Some(convert_cast(val, src_kind, dst_kind, context_width));
                    } else if val_width < cast_width {
                        // SV's `N'(expr)` sign-extends a signed operand; widen by
                        // the source TYPE's signedness so comptime matches the
                        // emitted SV (the value flag can carry the init
                        // literal's signedness, e.g. `logic<8> = 200`).
                        let src_signed = x.comptime().r#type.signed;
                        let mut val = val.expand(cast_width, src_signed).into_owned();
                        val.set_signed(cast_signed);
                        return Some(convert_cast(val, src_kind, dst_kind, context_width));
                    } else {
                        let mut val = val.clone();
                        val.set_signed(cast_signed);
                        return Some(convert_cast(val, src_kind, dst_kind, context_width));
                    }
                }

                // Div/Rem and comparisons take signedness from their two
                // operands alone (SV 11.4.4); the outer expr_context may
                // have dropped signed via merge() with an unsigned sibling.
                let signed = if matches!(
                    op,
                    Op::Div | Op::Rem | Op::Greater | Op::GreaterEq | Op::Less | Op::LessEq
                ) {
                    x.comptime().expr_context.signed & y.comptime().expr_context.signed
                } else {
                    signed
                };

                let x_kind = x.comptime().r#type.kind.clone();
                let y_kind = y.comptime().r#type.kind.clone();
                let x = x.eval_value(context)?;
                let y = y.eval_value(context)?;
                if x_kind.is_float() || y_kind.is_float() {
                    let float_kind = if x_kind.is_float() { &x_kind } else { &y_kind };
                    let float_width = if matches!(float_kind, TypeKind::F32) {
                        32
                    } else {
                        64
                    };
                    let x = if !x_kind.is_float() {
                        convert_cast(x, &x_kind, float_kind, float_width)
                    } else {
                        x
                    };
                    let y = if !y_kind.is_float() {
                        convert_cast(y, &y_kind, float_kind, float_width)
                    } else {
                        y
                    };
                    op.eval_float_binary(&x, &y, float_kind)
                } else {
                    let ret = op.eval_value_binary(
                        &x,
                        &y,
                        context_width,
                        signed,
                        &mut context.mask_cache,
                    );
                    Some(ret)
                }
            }
            Expression::Ternary(x, y, z, _) => {
                let non_integral = y.comptime().r#type.kind.is_float()
                    || z.comptime().r#type.kind.is_float()
                    || y.comptime().r#type.is_string()
                    || z.comptime().r#type.is_string();
                let x = x.eval_value(context)?;
                if let Some(cond) = x.truth() {
                    let (taken, untaken) = if cond { (y, z) } else { (z, y) };

                    // Only the taken arm has to be evaluable: the other one may be
                    // what the condition guards against, e.g. `i <: N ? a[i] : 0`.
                    let ret = taken.eval_value(context)?;
                    // An unevaluable untaken arm still sizes the result by its type.
                    let untaken_width = untaken.eval_value(context).map_or_else(
                        || untaken.comptime().r#type.total_width().unwrap_or(0),
                        |x| x.width(),
                    );
                    let width = ret.width().max(untaken_width).max(context_width);
                    let mut ret = ret.expand(width, signed).into_owned();
                    ret.set_signed(signed);
                    return Some(ret);
                }
                let y = y.eval_value(context)?;
                let z = z.eval_value(context)?;
                if non_integral {
                    let width = y.width().max(z.width()).max(context_width);
                    let selected = if x.is_true() { y } else { z };
                    let mut ret = selected.expand(width, signed).into_owned();
                    ret.set_signed(signed);
                    Some(ret)
                } else {
                    Some(x.conditional(&y, &z, context_width, signed))
                }
            }
            Expression::Concatenation(x, _) => {
                let mut ret = Value::new(0, 0, false);
                for (exp, rep) in x.iter() {
                    let exp = exp.eval_value(context)?;

                    let rep = if let Some(rep) = rep {
                        let token = rep.token_range();
                        let rep = rep.eval_value(context)?;
                        let rep = rep.to_usize_saturating()?;
                        context.check_size(rep, token)?
                    } else {
                        1
                    };

                    let width = exp.width().checked_mul(rep)?.checked_add(ret.width())?;
                    context.check_size(width, self.token_range())?;
                    ret = ret.concat(&exp.repeat(rep));
                }
                Some(ret)
            }
            Expression::StructConstructor(r#type, exprs, _) => {
                let mut ret = Value::new(0u32.into(), 0, false);
                for (name, expr) in exprs {
                    let sub_type = r#type.get_member_type(*name)?;
                    let width = sub_type.total_width()?;
                    let mut value = expr.eval_value(context)?;
                    // Extend a narrow RHS (e.g. a 32-bit literal in a `logic<100>`
                    // field) to the member width; otherwise the field's slot
                    // shrinks and later fields land at the wrong packed offset.
                    value.trunc(width);
                    let value = value.expand(width, true).into_owned();
                    ret = ret.concat(&value);
                }
                Some(ret)
            }
            // Unpacked literals are evaluated with their destination shape.
            Expression::ArrayLiteral(_, _) => None,
        }
    }

    /// Whether it has a value of its own width whatever the context.
    pub fn is_self_determined(&self) -> bool {
        match self {
            Expression::Term(x) => !matches!(x.as_ref(), Factor::Unknown(_)),
            Expression::Concatenation(..) => true,
            Expression::Unary(op, ..) => op.unary_x_self_determined(),
            Expression::Binary(_, op, ..) => {
                *op == Op::As || op.binary_op_self_determined() || op.binary_x_self_determined()
            }
            _ => false,
        }
    }

    pub fn eval_comptime(
        &mut self,
        context: &mut Context,
        context_width: Option<usize>,
    ) -> &Comptime {
        self.eval_comptime_with(context, context_width, |_, _| true)
    }

    /// Inspect typed operands before folding. Return false to defer evaluation
    /// when the destination requires an aggregate instead of a scalar value.
    pub(crate) fn eval_comptime_with(
        &mut self,
        context: &mut Context,
        context_width: Option<usize>,
        before_fold: impl FnOnce(&mut Context, &mut Self) -> bool,
    ) -> &Comptime {
        // Record source legality before replacing the tree with a literal.
        // This is monotonic: later evaluation must not promote a runtime
        // expression to an elaboration constant.
        let elaboration_const = self.eval_elaboration_const(context);
        let evaluate = !self.comptime().evaluated;
        if evaluate {
            let mut expr_context = self.gather_context(context);
            expr_context.width = expr_context.width.max(context_width.unwrap_or(0));
            self.apply_context(context, expr_context);
        }
        if before_fold(context, self) && evaluate {
            let value = self.eval_value(context);
            let comptime = self.comptime_mut();
            if comptime.value.is_unknown()
                && let Some(x) = &value
            {
                comptime.value = ValueVariant::Numeric(x.clone());
            }

            // const optimization
            if !context.disalbe_const_opt
                && comptime.is_const
                && let Some(value) = value
                && !value.is_xz()
            {
                let is_global = comptime.is_global;
                let runtime_dependent = comptime.runtime_dependent;
                let r#type = comptime.r#type.clone();
                let expr_context = comptime.expr_context;
                let mut expr = Expression::create_value(value.clone(), self.token_range());

                let expr_comptime = expr.comptime_mut();
                expr_comptime.is_global = is_global;
                expr_comptime.runtime_dependent = runtime_dependent;
                expr_comptime.r#type = r#type;
                expr_comptime.expr_context = expr_context;
                expr_comptime.evaluated = true;

                *self = expr;
            }
        }

        self.comptime_mut().elaboration_const = Some(elaboration_const);
        self.comptime()
    }

    pub fn eval_assign(
        &self,
        context: &mut Context,
        assign_table: &mut AssignTable,
        assign_context: AssignContext,
    ) {
        match self {
            Expression::Term(x) => x.eval_assign(context, assign_table, assign_context),
            Expression::Unary(_, x, _) => x.eval_assign(context, assign_table, assign_context),
            Expression::Binary(x, _, y, _) => {
                x.eval_assign(context, assign_table, assign_context);
                y.eval_assign(context, assign_table, assign_context);
            }
            Expression::Ternary(x, y, z, _) => {
                x.eval_assign(context, assign_table, assign_context);
                y.eval_assign(context, assign_table, assign_context);
                z.eval_assign(context, assign_table, assign_context);
            }
            Expression::Concatenation(x, _) => {
                for (x, y) in x {
                    x.eval_assign(context, assign_table, assign_context);
                    if let Some(y) = y {
                        y.eval_assign(context, assign_table, assign_context);
                    }
                }
            }
            Expression::StructConstructor(_, exprs, _) => {
                for (_, expr) in exprs {
                    expr.eval_assign(context, assign_table, assign_context);
                }
            }
            Expression::ArrayLiteral(items, _) => {
                for expr in items.iter().flat_map(ArrayLiteralItem::expressions) {
                    expr.eval_assign(context, assign_table, assign_context);
                }
            }
        }
    }

    pub fn gather_ff(
        &self,
        context: &mut Context,
        table: &mut FfTable,
        decl: usize,
        assign_target: Option<&AssignTarget>,
        from_ff: bool,
    ) {
        match self {
            Expression::Term(x) => x.gather_ff(context, table, decl, assign_target, from_ff),
            Expression::Unary(_, x, _) => x.gather_ff(context, table, decl, assign_target, from_ff),
            Expression::Binary(x, _, y, _) => {
                x.gather_ff(context, table, decl, assign_target, from_ff);
                y.gather_ff(context, table, decl, assign_target, from_ff);
            }
            Expression::Ternary(x, y, z, _) => {
                x.gather_ff(context, table, decl, assign_target, from_ff);
                y.gather_ff(context, table, decl, assign_target, from_ff);
                z.gather_ff(context, table, decl, assign_target, from_ff);
            }
            Expression::Concatenation(x, _) => {
                for (x, y) in x {
                    x.gather_ff(context, table, decl, assign_target, from_ff);
                    if let Some(y) = y {
                        y.gather_ff(context, table, decl, assign_target, from_ff);
                    }
                }
            }
            Expression::StructConstructor(_, exprs, _) => {
                for (_, expr) in exprs {
                    expr.gather_ff(context, table, decl, assign_target, from_ff);
                }
            }
            Expression::ArrayLiteral(items, _) => {
                for expr in items.iter().flat_map(ArrayLiteralItem::expressions) {
                    expr.gather_ff(context, table, decl, assign_target, from_ff);
                }
            }
        }
    }

    pub fn set_instance(&mut self, instance: &InstanceIndex) {
        match self {
            Expression::Term(x) => x.set_instance(instance),
            Expression::Unary(_, x, _) => x.set_instance(instance),
            Expression::Binary(x, _, y, _) => {
                x.set_instance(instance);
                y.set_instance(instance);
            }
            Expression::Ternary(x, y, z, _) => {
                x.set_instance(instance);
                y.set_instance(instance);
                z.set_instance(instance);
            }
            Expression::Concatenation(x, _) => {
                for (x, y) in x {
                    x.set_instance(instance);
                    if let Some(y) = y {
                        y.set_instance(instance);
                    }
                }
            }
            Expression::StructConstructor(_, exprs, _) => {
                for (_, expr) in exprs {
                    expr.set_instance(instance);
                }
            }
            Expression::ArrayLiteral(items, _) => {
                for expr in items.iter_mut().flat_map(ArrayLiteralItem::expressions_mut) {
                    expr.set_instance(instance);
                }
            }
        }
    }

    pub fn comptime(&self) -> &Comptime {
        match self {
            Expression::Term(x) => x.comptime(),
            Expression::Unary(_, _, x) => x,
            Expression::Binary(_, _, _, x) => x,
            Expression::Ternary(_, _, _, x) => x,
            Expression::Concatenation(_, x) => x,
            Expression::ArrayLiteral(_, x) => x,
            Expression::StructConstructor(_, _, x) => x,
        }
    }

    pub fn comptime_mut(&mut self) -> &mut Comptime {
        let comptime = match self {
            Expression::Term(x) => x.comptime_mut(),
            Expression::Unary(_, _, x) => x,
            Expression::Binary(_, _, _, x) => x,
            Expression::Ternary(_, _, _, x) => x,
            Expression::Concatenation(_, x) => x,
            Expression::ArrayLiteral(_, x) => x,
            Expression::StructConstructor(_, _, x) => x,
        };
        comptime.elaboration_const = None;
        comptime
    }

    pub fn token_range(&self) -> TokenRange {
        match self {
            Expression::Term(x) => x.token_range(),
            Expression::Unary(_, _, x) => x.token,
            Expression::Binary(_, _, _, x) => x.token,
            Expression::Ternary(_, _, _, x) => x.token,
            Expression::Concatenation(_, x) => x.token,
            Expression::ArrayLiteral(_, x) => x.token,
            Expression::StructConstructor(_, _, x) => x.token,
        }
    }
}

#[derive(Clone, Debug)]
pub enum Factor {
    Variable(VarId, VarIndex, VarSelect, Comptime),
    /// Read-only reference to a variable inside a child module instance
    /// (e.g. `dut.u_core.pc` in a testbench initial block). Resolved to a
    /// concrete buffer offset by the simulator after elaboration.
    HierVariable(Box<HierVarRef>),
    Value(Comptime),
    SystemFunctionCall(SystemFunctionCall),
    FunctionCall(FunctionCall),
    Anonymous(Comptime),
    /// Reset value literal (`reset_active` / `reset_inactive`) with the polarity
    /// of its counterpart reset type. Its type is left unknown, and the value
    /// is resolved by each backend.
    ResetValue(ResetValueKind, ResetPolarity, Comptime),
    Unknown(Comptime),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResetValueKind {
    Active,
    Inactive,
}

impl fmt::Display for ResetValueKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ResetValueKind::Active => "reset_active".fmt(f),
            ResetValueKind::Inactive => "reset_inactive".fmt(f),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResetPolarity {
    High,
    Low,
    /// `reset` type which follows the configuration of each backend
    Default,
}

#[derive(Clone, Debug)]
pub struct HierVarRef {
    /// Instance names from the referencing module down to the target module.
    pub inst_path: Vec<StrId>,
    /// Variable path within the target module.
    pub var_path: VarPath,
    pub index: VarIndex,
    pub select: VarSelect,
    pub array: crate::ir::Shape,
    pub comptime: Comptime,
}

impl Factor {
    fn eval_elaboration_const(&mut self, context: &Context) -> bool {
        match self {
            Self::Variable(_, index, select, comptime) => {
                comptime.is_elaboration_const()
                    && index
                        .expressions_mut()
                        .all(|x| x.eval_elaboration_const(context))
                    && select.eval_elaboration_const(context)
            }
            Self::Value(x) | Self::ResetValue(_, _, x) | Self::Anonymous(x) => {
                x.is_elaboration_const()
            }
            Self::FunctionCall(x) => x.eval_elaboration_const(context),
            Self::SystemFunctionCall(x) => {
                !x.comptime.runtime_dependent && x.kind.eval_elaboration_const(context)
            }
            Self::HierVariable(_) | Self::Unknown(_) => false,
        }
    }

    pub fn create_value(value: Value, token: TokenRange) -> Self {
        let comptime = Comptime::create_value(value, token);
        Factor::Value(comptime)
    }

    pub fn from_component_symbol(symbol: &Symbol, token: TokenRange) -> Self {
        let sig = Arc::new(Signature::new(symbol.id));
        let kind = match &symbol.kind {
            SymbolKind::Module(_) | SymbolKind::AliasModule(_) => TypeKind::Module(sig.clone()),
            SymbolKind::Interface(_) | SymbolKind::AliasInterface(_) => {
                TypeKind::Interface(sig.clone())
            }
            SymbolKind::Package(_) | SymbolKind::AliasPackage(_) => TypeKind::Package(sig.clone()),
            _ => unreachable!(),
        };
        let r#type = Type::new(kind);

        let mut comptime = Comptime::from_type(r#type, ClockDomain::None, token);
        comptime.is_const = true;
        comptime.is_global = true;

        Factor::Value(comptime)
    }

    pub fn is_assignable(&self) -> bool {
        match self {
            // SystemVerilog member is interpreted as Factor::Value, but it may be assignable.
            Factor::Value(x) => x.r#type.is_systemverilog(),
            Factor::FunctionCall(_) | Factor::SystemFunctionCall(_) | Factor::ResetValue(..) => {
                false
            }
            _ => true,
        }
    }

    pub fn gather_context(&mut self, context: &mut Context) -> ExpressionContext {
        match self {
            Factor::Variable(_, index, select, comptime) => {
                // The result shape of the array selection is computed when
                // constructing the reference.

                if !comptime.evaluated {
                    let clock_reset = comptime.select_clock_reset();
                    let enum_elem = if comptime.part_select.is_none() {
                        comptime.r#type.selected_packed_enum(select)
                    } else {
                        None
                    };

                    // Struct/Union/Enum should be treated as flatten bit/logic when it is bit-selected
                    if !select.is_empty() {
                        comptime.r#type.flatten_struct_union_enum();
                    }

                    // Skip on empty select to preserve parametric `width_expr`.
                    if !select.is_empty()
                        && let Some(width) = select.eval_comptime(context, &comptime.r#type, false)
                    {
                        comptime.r#type.set_concrete_width(width);
                    }

                    // A part-select is unsigned (IEEE 1800-2023 11.8.1); a
                    // member read rebased to a select keeps the member's sign.
                    if !select.is_empty() {
                        comptime
                            .r#type
                            .restore_member(comptime.member_signed, clock_reset.as_ref());
                        comptime
                            .r#type
                            .restore_selected_enum(enum_elem, comptime.member_enum.as_deref());
                    }

                    // A select/index expression is a data-dependent read: an
                    // 'a-domain index into 'b-domain data is a real CDC, so
                    // check + merge each index/select domain into the factor.
                    let select_exprs = select
                        .0
                        .iter_mut()
                        .chain(select.1.as_mut().map(|(_, expr)| expr));
                    for expr in index.expressions_mut().chain(select_exprs) {
                        let x = expr.eval_comptime(context, None);
                        check_clock_domain(context, comptime, x, &comptime.token.beg);
                        comptime.clock_domain = comptime.clock_domain.merge(&x.clock_domain);
                    }
                }

                ExpressionContext {
                    width: comptime.r#type.total_width().unwrap_or(0),
                    signed: comptime.r#type.signed,
                    is_const: comptime.is_const,
                    is_global: comptime.is_global,
                }
            }
            // Select width is already applied to the comptime type at
            // construction (eval_factor_path); no CDC check because the
            // testbench observes across domains by design.
            Factor::HierVariable(x) => ExpressionContext {
                width: x.comptime.r#type.total_width().unwrap_or(0),
                signed: x.comptime.r#type.signed,
                is_const: false,
                is_global: false,
            },
            Factor::Value(x) => ExpressionContext {
                width: x.r#type.total_width().unwrap_or(0),
                signed: x.r#type.signed,
                is_const: x.is_const,
                is_global: x.is_global,
            },
            Factor::FunctionCall(x) => {
                x.eval_type(context);
                ExpressionContext {
                    width: x.comptime.r#type.total_width().unwrap_or(0),
                    signed: x.comptime.r#type.signed,
                    is_const: x.comptime.is_const,
                    is_global: x.comptime.is_global,
                }
            }
            Factor::SystemFunctionCall(x) => ExpressionContext {
                width: x.comptime.r#type.total_width().unwrap_or(0),
                signed: x.comptime.expr_context.signed,
                is_const: x.comptime.is_const,
                is_global: x.comptime.is_global,
            },
            Factor::ResetValue(_, _, x) => ExpressionContext {
                width: 1,
                signed: false,
                is_const: x.is_const,
                is_global: x.is_global,
            },
            Factor::Anonymous(_) | Factor::Unknown(_) => ExpressionContext::default(),
        }
    }

    pub fn apply_context(&mut self, expr_context: ExpressionContext) {
        match self {
            Factor::Variable(_, _, _, x) => {
                x.expr_context = expr_context;
                x.evaluated = true;
            }
            Factor::HierVariable(x) => {
                x.comptime.expr_context = expr_context;
                x.comptime.evaluated = true;
            }
            Factor::Value(x) => {
                x.expr_context = expr_context;
                x.evaluated = true;
            }
            Factor::SystemFunctionCall(x) => {
                // Preserve the signed flag set by $signed / $unsigned:
                // the outer-propagated expr_context must not clobber the
                // explicit cast intent.
                let preserve_signed = matches!(
                    x.kind,
                    SystemFunctionKind::Signed(_) | SystemFunctionKind::Unsigned(_)
                );
                let kept = x.comptime.expr_context.signed;
                x.comptime.expr_context = expr_context;
                if preserve_signed {
                    x.comptime.expr_context.signed = kept;
                }
                x.comptime.evaluated = true;
            }
            Factor::FunctionCall(x) => {
                x.comptime.expr_context = expr_context;
                x.comptime.evaluated = true;
            }
            Factor::Anonymous(x) => {
                x.expr_context = expr_context;
                x.evaluated = true
            }
            Factor::ResetValue(_, _, x) => {
                x.expr_context = expr_context;
                x.evaluated = true;
            }
            Factor::Unknown(x) => {
                x.expr_context = expr_context;
                x.evaluated = true;
            }
        }
    }

    /// Token range when this factor is an unbased unsized literal
    /// (`'0`/`'1`/`'x`/`'z`): a width-0 Numeric of Bit/Logic kind. The
    /// Bit/Logic guard excludes an empty string `""` (also width-0 Numeric,
    /// but `TypeKind::String`).
    pub fn unbased_unsized_literal_token(&self) -> Option<&TokenRange> {
        match self {
            Factor::Value(comptime) => match &comptime.value {
                ValueVariant::Numeric(v)
                    if v.width() == 0
                        && matches!(comptime.r#type.kind, TypeKind::Bit | TypeKind::Logic) =>
                {
                    Some(&comptime.token)
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// Detected by token text (digits/underscores only), since base-less-ness
    /// is not preserved on the folded type.
    pub fn baseless_literal_token(&self) -> Option<&TokenRange> {
        match self {
            Factor::Value(comptime) => match &comptime.value {
                ValueVariant::Numeric(v) if v.width() != 0 => {
                    let text = comptime.token.beg.to_string();
                    if !text.is_empty() && text.chars().all(|c| c.is_ascii_digit() || c == '_') {
                        Some(&comptime.token)
                    } else {
                        None
                    }
                }
                _ => None,
            },
            _ => None,
        }
    }

    pub fn eval_value(&self, context: &mut Context) -> Option<Value> {
        match self {
            Factor::Variable(id, index, select, comptime) => {
                let idx = index.eval_value(context)?;
                let (mut value, r#type) = if let Some(variable) = context.variables.get(id) {
                    (variable.get_value(&idx)?.clone(), variable.r#type.clone())
                } else if index.indices.is_empty() && select.is_empty() && comptime.is_const {
                    // Const/param scalar refs keep their folded value in comptime;
                    // use it when the Context has no variable table — synth's
                    // `try_constant` runs tableless, so `2 ** (AW - 2)` folds here
                    // instead of reaching synth as an unsupported Pow node.
                    return comptime.get_value().ok().cloned();
                } else {
                    return None;
                };

                if !select.is_empty() {
                    // The select indexes into the variable's own layout, not
                    // into `comptime.r#type`, whose width dimensions
                    // `gather_context` has already replaced by the selected
                    // width (mirrors `eval_assign` / `gather_ff`).
                    let mut evaluated = select.clone();
                    let mut unknown = false;
                    for expression in evaluated
                        .0
                        .iter_mut()
                        .chain(evaluated.1.iter_mut().map(|(_, end)| end))
                    {
                        let value = expression.eval_value(context)?;
                        unknown |= value.is_xz();
                        let is_const = expression.comptime().is_const;
                        *expression = Expression::create_value(value, expression.token_range());
                        expression.comptime_mut().is_const = is_const;
                    }
                    if unknown {
                        return Some(Value::new_x(
                            comptime.r#type.total_width()?,
                            comptime.r#type.signed,
                        ));
                    }
                    let (beg, end) = evaluated.eval_value(context, &r#type, false)?;
                    // Rebased dynamic members may extend past their static prefix
                    // into another field. Bound the data, without re-evaluating
                    // side-effecting coordinates to construct another guard.
                    if let Some(domain) = comptime.member_select_domain {
                        let width = value.width();
                        if domain.low > 0 && end < domain.low {
                            value.assign(Value::new_x(width, false), domain.low - 1, 0);
                        }
                        if domain.high < width.saturating_sub(1) && beg > domain.high {
                            value.assign(Value::new_x(width, false), width - 1, domain.high + 1);
                        }
                    }
                    let mut value = value.select(beg, end);
                    value.set_signed(comptime.r#type.signed);
                    Some(value)
                } else {
                    Some(value)
                }
            }
            Factor::HierVariable(_) => None,
            Factor::Value(x) => x.get_value().ok().cloned(),
            Factor::SystemFunctionCall(x) => x.eval_value(context),
            Factor::FunctionCall(x) => x.eval_value(context),
            Factor::Anonymous(_) => None,
            Factor::ResetValue(..) => None,
            Factor::Unknown(_) => None,
        }
    }

    pub fn eval_assign(
        &self,
        context: &mut Context,
        assign_table: &mut AssignTable,
        assign_context: AssignContext,
    ) {
        match self {
            Factor::Variable(id, index, select, comptime) => {
                // `insert_reference` bails out on arrays over `array_limit`;
                // short-circuit to avoid cloning the full Variable (value
                // vec scales with array size).
                let total_array = context
                    .variables
                    .get(id)
                    .map(|v| v.r#type.total_array().unwrap_or(0))
                    .unwrap_or(0);
                if total_array > assign_table.array_limit {
                    return;
                }
                if let Some(variable) = context.variables.get(id).cloned()
                    && let Some((beg, end)) = select.conservative_packed_range(
                        context,
                        &variable.r#type,
                        comptime.member_select_domain,
                    )
                {
                    let mask = ValueBigUint::gen_mask_range(beg, end);
                    if let Some(coordinates) = index.eval_value(context) {
                        assign_table.insert_reference(&variable, coordinates, mask);
                    } else if index.is_range()
                        && let Some((start, end)) =
                            index.read_range(context, &variable.r#type.array)
                    {
                        for i in start..=end {
                            let coordinates = VarIndex::from_index(i, &variable.r#type.array)
                                .eval_value(context)
                                .unwrap();
                            assign_table.insert_reference(&variable, coordinates, mask.clone());
                        }
                    }
                }
                for expression in index.expressions() {
                    expression.eval_assign(context, assign_table, assign_context);
                }
            }
            Factor::FunctionCall(x) => {
                x.eval_assign(context, assign_table, assign_context);
            }
            Factor::SystemFunctionCall(x) => {
                x.eval_assign(context, assign_table, assign_context);
            }
            _ => (),
        }
    }

    pub fn gather_ff(
        &self,
        context: &mut Context,
        table: &mut FfTable,
        decl: usize,
        assign_target: Option<&AssignTarget>,
        from_ff: bool,
    ) {
        match self {
            Factor::Variable(id, index, select, comptime) => {
                if let Some(variable) = context.get_variable_info(*id) {
                    let src_read_mask = select
                        .conservative_packed_range(
                            context,
                            &variable.r#type,
                            comptime.member_select_domain,
                        )
                        .map(|(beg, end)| ValueBigUint::gen_mask_range(beg, end))
                        .unwrap_or_default();
                    let range = if !index.is_range() {
                        index.eval_range(context, &variable.r#type.array)
                    } else {
                        None
                    }
                    .or_else(|| index.read_range(context, &variable.r#type.array));
                    if let Some((start, end)) = range {
                        if start == end {
                            table.insert_refered(
                                *id,
                                start,
                                decl,
                                assign_target.cloned(),
                                src_read_mask,
                                from_ff,
                            );
                        } else {
                            table.insert_refered_range(
                                *id,
                                start..end + 1,
                                decl,
                                assign_target.cloned(),
                                src_read_mask,
                                from_ff,
                            );
                        }
                    }
                }
                index.gather_ff(context, table, decl, assign_target, from_ff);
                select.gather_ff(context, table, decl, assign_target, from_ff);
            }
            Factor::HierVariable(x) => {
                x.index
                    .gather_ff(context, table, decl, assign_target, from_ff);
                x.select
                    .gather_ff(context, table, decl, assign_target, from_ff);
            }
            Factor::FunctionCall(x) => {
                x.gather_ff(context, table, decl, assign_target, from_ff);
            }
            Factor::SystemFunctionCall(x) => {
                x.gather_ff(context, table, decl, from_ff);
            }
            _ => (),
        }
    }

    pub fn set_instance(&mut self, instance: &InstanceIndex) {
        match self {
            Factor::Variable(id, i, select, _) => {
                for expression in i.expressions_mut() {
                    expression.set_instance(instance);
                }
                select.set_instance(instance);
                if !instance.shared.contains(id) {
                    i.add_prelude(&instance.index);
                }
            }
            Factor::FunctionCall(x) => {
                x.set_instance(instance);
            }
            Factor::SystemFunctionCall(x) => {
                x.set_instance(instance);
            }
            _ => (),
        }
    }

    pub fn comptime(&self) -> &Comptime {
        match self {
            Factor::Variable(_, _, _, x) => x,
            Factor::HierVariable(x) => &x.comptime,
            Factor::Value(x) => x,
            Factor::SystemFunctionCall(x) => &x.comptime,
            Factor::FunctionCall(x) => &x.comptime,
            Factor::Anonymous(x) => x,
            Factor::ResetValue(_, _, x) => x,
            Factor::Unknown(x) => x,
        }
    }

    pub fn comptime_mut(&mut self) -> &mut Comptime {
        let comptime = match self {
            Factor::Variable(_, _, _, x) => x,
            Factor::HierVariable(x) => &mut x.comptime,
            Factor::Value(x) => x,
            Factor::SystemFunctionCall(x) => &mut x.comptime,
            Factor::FunctionCall(x) => &mut x.comptime,
            Factor::Anonymous(x) => x,
            Factor::ResetValue(_, _, x) => x,
            Factor::Unknown(x) => x,
        };
        comptime.elaboration_const = None;
        comptime
    }

    pub fn token_range(&self) -> TokenRange {
        match self {
            Factor::Variable(_, _, _, x) => x.token,
            Factor::HierVariable(x) => x.comptime.token,
            Factor::Value(x) => x.token,
            Factor::SystemFunctionCall(x) => x.comptime.token,
            Factor::FunctionCall(x) => x.comptime.token,
            Factor::Anonymous(x) => x.token,
            Factor::ResetValue(_, _, x) => x.token,
            Factor::Unknown(x) => x.token,
        }
    }

    pub fn array_index(&self) -> Option<&VarIndex> {
        match self {
            Self::Variable(_, index, _, _) => Some(index),
            Self::HierVariable(reference) => Some(&reference.index),
            _ => None,
        }
    }

    pub fn array_index_mut(&mut self) -> Option<&mut VarIndex> {
        match self {
            Self::Variable(_, index, _, _) => Some(index),
            Self::HierVariable(reference) => Some(&mut reference.index),
            _ => None,
        }
    }

    /// Project an aggregate reference only when a consumer needs an element.
    /// Source coordinates remain separate until each dimension is bounds-checked.
    pub fn array_element(
        &self,
        context: &mut Context,
        shape: &crate::ir::ShapeRef,
        element: usize,
    ) -> Option<Expression> {
        let index =
            self.array_index()?
                .element_index(context, shape, element, self.comptime().token);
        let mut valid = None;
        for (position, size) in index.indices.iter().zip(shape.iter()) {
            let Some(size) = size else { continue };
            let width = position.comptime().expr_context.width.max(64);
            let mut check = Expression::Binary(
                Box::new(position.clone()),
                Op::Less,
                Box::new(Expression::create_value(
                    Value::new(*size as u64, width, false),
                    self.comptime().token,
                )),
                Box::new(Comptime::create_unknown(self.comptime().token)),
            );
            if position.comptime().r#type.signed {
                // The unsigned upper bound zero-extends a narrow negative
                // coordinate (e.g. 4'shF becomes 15). Check its sign in a
                // separate signed comparison before accepting that bound.
                let mut zero = Expression::create_value(
                    Value::new(0, position.comptime().expr_context.width, true),
                    self.comptime().token,
                );
                zero.comptime_mut().r#type.signed = true;
                let nonnegative = Expression::Binary(
                    Box::new(position.clone()),
                    Op::GreaterEq,
                    Box::new(zero),
                    Box::new(Comptime::create_unknown(self.comptime().token)),
                );
                check = Expression::Binary(
                    Box::new(nonnegative),
                    Op::LogicAnd,
                    Box::new(check),
                    Box::new(Comptime::create_unknown(self.comptime().token)),
                );
            }
            valid = Some(match valid {
                Some(previous) => Expression::Binary(
                    Box::new(previous),
                    Op::LogicAnd,
                    Box::new(check),
                    Box::new(Comptime::create_unknown(self.comptime().token)),
                ),
                None => check,
            });
        }
        let width = self.comptime().r#type.total_width().unwrap_or(1);
        let is_string = self.comptime().r#type.is_string();
        let invalid = if self.comptime().r#type.is_2state() {
            Value::new(0, width, self.comptime().r#type.signed)
        } else {
            Value::new_x(width, self.comptime().r#type.signed)
        };
        let mut invalid = Expression::create_value(invalid, self.comptime().token);
        if is_string {
            // Keep a string slice's bounds check typed as a string expression.
            invalid.comptime_mut().r#type.kind = TypeKind::String;
        } else if let TypeKind::Enum(x) = &self.comptime().r#type.kind {
            // Keep an enum slice's bounds check typed as the same enum.
            let invalid_type = &mut invalid.comptime_mut().r#type;
            invalid_type.kind = TypeKind::Enum(x.clone());
            invalid_type.set_concrete_width(self.comptime().r#type.width().clone());
        }
        if let Some(valid) = &mut valid {
            valid.eval_comptime(context, None);
            // Do not flatten invalid coordinates: a negative outer index could
            // overflow while computing its byte/element offset.
            if valid.comptime().is_const
                && valid
                    .eval_value(context)
                    .is_none_or(|v| v.to_usize_saturating() != Some(1))
            {
                return Some(invalid);
            }
        }
        let mut source = self.clone();
        *source.array_index_mut()? = index;
        let comptime = source.comptime_mut();
        comptime.r#type.array.clear();
        comptime.is_const = self.comptime().is_const;
        comptime.expr_context.is_const = comptime.is_const;
        comptime.token = self.comptime().token;
        let mut expression = Expression::Term(Box::new(source));
        expression.eval_comptime(context, None);
        if let Some(mut valid) = valid {
            valid.eval_comptime(context, None);
            if valid.comptime().is_const
                && valid
                    .eval_value(context)
                    .is_some_and(|x| x.to_usize_saturating() == Some(1))
            {
                return Some(expression);
            }
            let mut comptime = expression.comptime().clone();
            comptime.evaluated = false;
            let mut ret = Expression::Ternary(
                Box::new(valid),
                Box::new(expression),
                Box::new(invalid),
                Box::new(comptime),
            );
            ret.eval_comptime(context, None);
            Some(ret)
        } else {
            Some(expression)
        }
    }

    pub fn array_values(&self, context: &mut Context) -> Option<Vec<Value>> {
        let shape = match self {
            Self::Variable(id, _, _, _) => context.variables.get(id)?.r#type.array.clone(),
            Self::HierVariable(reference) => reference.array.clone(),
            _ => return None,
        };
        (0..self.comptime().r#type.total_array()?)
            .map(|i| self.array_element(context, &shape, i)?.eval_value(context))
            .collect()
    }
}

impl fmt::Display for Factor {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let ret = match self {
            Factor::Variable(id, index, select, _) => {
                format!("{id}{index}{select}")
            }
            Factor::HierVariable(x) => {
                let mut s = String::new();
                for seg in &x.inst_path {
                    s.push_str(&format!("{seg}."));
                }
                format!("{s}{}{}{}", x.var_path, x.index, x.select)
            }
            Factor::Value(x) => {
                if let Ok(x) = x.get_value() {
                    format!("{:x}", x)
                } else {
                    String::from("unknown")
                }
            }
            Factor::SystemFunctionCall(x) => x.to_string(),
            Factor::FunctionCall(x) => x.to_string(),
            Factor::Anonymous(_) => String::from("_"),
            Factor::ResetValue(x, _, _) => x.to_string(),
            Factor::Unknown(_) => String::from("unknown"),
        };

        ret.fmt(f)
    }
}

#[derive(Clone, Debug)]
pub enum ArrayLiteralItem {
    Value(Box<Expression>, Option<Box<Expression>>),
    Defaul(Box<Expression>),
}

impl ArrayLiteralItem {
    pub(super) fn expressions(&self) -> impl Iterator<Item = &Expression> {
        let (value, repeat) = match self {
            Self::Value(value, repeat) => (value, repeat.as_deref()),
            Self::Defaul(value) => (value, None),
        };
        std::iter::once(value.as_ref()).chain(repeat)
    }

    fn expressions_mut(&mut self) -> impl Iterator<Item = &mut Expression> {
        let (value, repeat) = match self {
            Self::Value(value, repeat) => (value, repeat.as_deref_mut()),
            Self::Defaul(value) => (value, None),
        };
        std::iter::once(value.as_mut()).chain(repeat)
    }

    pub fn token_range(&self) -> TokenRange {
        match self {
            ArrayLiteralItem::Value(x, y) => {
                let beg = x.token_range();
                let mut end = if let Some(y) = y {
                    y.token_range()
                } else {
                    beg
                };
                end.set_beg(beg);
                end
            }
            ArrayLiteralItem::Defaul(x) => x.token_range(),
        }
    }

    pub fn is_const(&self) -> bool {
        match self {
            ArrayLiteralItem::Value(x, y) => {
                let mut ret = x.comptime().is_const;
                if let Some(y) = y {
                    ret &= y.comptime().is_const;
                }
                ret
            }
            ArrayLiteralItem::Defaul(x) => x.comptime().is_const,
        }
    }

    pub fn is_global(&self) -> bool {
        match self {
            ArrayLiteralItem::Value(x, y) => {
                let mut ret = x.comptime().is_global;
                if let Some(y) = y {
                    ret &= y.comptime().is_global;
                }
                ret
            }
            ArrayLiteralItem::Defaul(x) => x.comptime().is_global,
        }
    }
}

impl fmt::Display for ArrayLiteralItem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let ret = match self {
            ArrayLiteralItem::Value(x, y) => {
                if let Some(y) = y {
                    format!("{} repeat {}", x, y)
                } else {
                    format!("{}", x)
                }
            }
            ArrayLiteralItem::Defaul(x) => {
                format!("default: {}", x)
            }
        };

        ret.fmt(f)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::conv::utils::parse_expression;
    use crate::conv::{Context, Conv};
    use crate::ir::{Shape, TypeKind};

    fn calc_expression(s: &str, context_width: Option<usize>) -> Value {
        let mut context = Context::default();
        let x = parse_expression(s);
        let mut x: Expression = Conv::conv(&mut context, &x).unwrap();
        x.eval_comptime(&mut context, context_width)
            .get_value()
            .unwrap()
            .clone()
    }

    #[test]
    fn reduction_operand_self_determined_repro() {
        let x0 = calc_expression("&(4'hf | ~4'hf)", None);
        let x1 = calc_expression("&(4'h0 | ~4'h0)", None);
        let x2 = calc_expression("&(4'hf | ~4'hf)", Some(32));
        assert_eq!(format!("{:x}", x0), "1'h1");
        assert_eq!(format!("{:x}", x1), "1'h1");
        assert_eq!(format!("{:x}", x2), "32'h00000001");
    }

    #[test]
    fn arithmetic() {
        let x00 = calc_expression("1 + 2", None);
        let x01 = calc_expression("5 - 1", None);
        let x02 = calc_expression("2 * 7", None);
        let x03 = calc_expression("8 / 3", None);
        let x04 = calc_expression("9 % 4", None);
        let x05 = calc_expression("2 ** 3", None);
        let x06 = calc_expression("+5", None);
        let x07 = calc_expression("-1", None);
        let x08 = calc_expression("1 << 2", None);
        let x09 = calc_expression("1 <<< 2", None);
        let x10 = calc_expression("-8 >> 2", None);
        let x11 = calc_expression("-8 >>> 2", None);

        assert_eq!(format!("{:x}", x00), "32'sh00000003");
        assert_eq!(format!("{:x}", x01), "32'sh00000004");
        assert_eq!(format!("{:x}", x02), "32'sh0000000e");
        assert_eq!(format!("{:x}", x03), "32'sh00000002");
        assert_eq!(format!("{:x}", x04), "32'sh00000001");
        assert_eq!(format!("{:x}", x05), "32'sh00000008");
        assert_eq!(format!("{:x}", x06), "32'sh00000005");
        assert_eq!(format!("{:x}", x07), "32'shffffffff");
        assert_eq!(format!("{:x}", x08), "32'h00000004");
        assert_eq!(format!("{:x}", x09), "32'sh00000004");
        assert_eq!(format!("{:x}", x10), "32'h3ffffffe");
        assert_eq!(format!("{:x}", x11), "32'shfffffffe");
    }

    #[test]
    fn relational() {
        let x0 = calc_expression("1 <: 2", None);
        let x1 = calc_expression("1 >: 2", None);
        let x2 = calc_expression("1 <= 2", None);
        let x3 = calc_expression("1 >= 2", None);
        let x4 = calc_expression("2 <: 2", None);
        let x5 = calc_expression("2 >: 2", None);
        let x6 = calc_expression("2 <= 2", None);
        let x7 = calc_expression("2 >= 2", None);

        assert_eq!(format!("{:x}", x0), "1'h1");
        assert_eq!(format!("{:x}", x1), "1'h0");
        assert_eq!(format!("{:x}", x2), "1'h1");
        assert_eq!(format!("{:x}", x3), "1'h0");
        assert_eq!(format!("{:x}", x4), "1'h0");
        assert_eq!(format!("{:x}", x5), "1'h0");
        assert_eq!(format!("{:x}", x6), "1'h1");
        assert_eq!(format!("{:x}", x7), "1'h1");
    }

    #[test]
    fn equality() {
        let x0 = calc_expression("1 == 2", None);
        let x1 = calc_expression("1 != 2", None);
        let x2 = calc_expression("2 == 2", None);
        let x3 = calc_expression("2 != 2", None);

        assert_eq!(format!("{:x}", x0), "1'h0");
        assert_eq!(format!("{:x}", x1), "1'h1");
        assert_eq!(format!("{:x}", x2), "1'h1");
        assert_eq!(format!("{:x}", x3), "1'h0");
    }

    #[test]
    fn wildcard_equality() {
        let x0 = calc_expression("4'b0000 ==? 4'b00xx", None);
        let x1 = calc_expression("4'b0011 ==? 4'b00xx", None);
        let x2 = calc_expression("4'b0100 ==? 4'b00xx", None);
        let x3 = calc_expression("4'b0111 ==? 4'b00xx", None);
        let x4 = calc_expression("4'b0000 !=? 4'b00xx", None);
        let x5 = calc_expression("4'b0011 !=? 4'b00xx", None);
        let x6 = calc_expression("4'b0100 !=? 4'b00xx", None);
        let x7 = calc_expression("4'b0111 !=? 4'b00xx", None);

        assert_eq!(format!("{:x}", x0), "1'h1");
        assert_eq!(format!("{:x}", x1), "1'h1");
        assert_eq!(format!("{:x}", x2), "1'h0");
        assert_eq!(format!("{:x}", x3), "1'h0");
        assert_eq!(format!("{:x}", x4), "1'h0");
        assert_eq!(format!("{:x}", x5), "1'h0");
        assert_eq!(format!("{:x}", x6), "1'h1");
        assert_eq!(format!("{:x}", x7), "1'h1");
    }

    #[test]
    fn logical() {
        let x0 = calc_expression("10 && 0", None);
        let x1 = calc_expression("10 || 0", None);
        let x2 = calc_expression("!0", None);
        let x3 = calc_expression("!10", None);

        assert_eq!(format!("{:x}", x0), "1'h0");
        assert_eq!(format!("{:x}", x1), "1'h1");
        assert_eq!(format!("{:x}", x2), "1'h1");
        assert_eq!(format!("{:x}", x3), "1'h0");
    }

    #[test]
    fn bitwise() {
        let x0 = calc_expression("4'b0001  & 4'b0101", None);
        let x1 = calc_expression("4'b0001  | 4'b0101", None);
        let x2 = calc_expression("4'b0001  ^ 4'b0101", None);
        let x3 = calc_expression("4'b0001 ~^ 4'b0101", None);
        let x4 = calc_expression("~4'b0101", None);

        assert_eq!(format!("{:x}", x0), "4'h1");
        assert_eq!(format!("{:x}", x1), "4'h5");
        assert_eq!(format!("{:x}", x2), "4'h4");
        assert_eq!(format!("{:x}", x3), "4'hb");
        assert_eq!(format!("{:x}", x4), "4'ha");
    }

    #[test]
    fn reduction() {
        let x00 = calc_expression(" &4'b0000", None);
        let x01 = calc_expression(" |4'b0000", None);
        let x02 = calc_expression(" ^4'b0000", None);
        let x03 = calc_expression("~&4'b0000", None);
        let x04 = calc_expression("~|4'b0000", None);
        let x05 = calc_expression("~^4'b0000", None);

        let x06 = calc_expression(" &4'b1111", None);
        let x07 = calc_expression(" |4'b1111", None);
        let x08 = calc_expression(" ^4'b1111", None);
        let x09 = calc_expression("~&4'b1111", None);
        let x10 = calc_expression("~|4'b1111", None);
        let x11 = calc_expression("~^4'b1111", None);

        let x12 = calc_expression(" &4'b0110", None);
        let x13 = calc_expression(" |4'b0110", None);
        let x14 = calc_expression(" ^4'b0110", None);
        let x15 = calc_expression("~&4'b0110", None);
        let x16 = calc_expression("~|4'b0110", None);
        let x17 = calc_expression("~^4'b0110", None);

        let x18 = calc_expression(" &4'b1000", None);
        let x19 = calc_expression(" |4'b1000", None);
        let x20 = calc_expression(" ^4'b1000", None);
        let x21 = calc_expression("~&4'b1000", None);
        let x22 = calc_expression("~|4'b1000", None);
        let x23 = calc_expression("~^4'b1000", None);

        assert_eq!(format!("{:x}", x00), "1'h0");
        assert_eq!(format!("{:x}", x01), "1'h0");
        assert_eq!(format!("{:x}", x02), "1'h0");
        assert_eq!(format!("{:x}", x03), "1'h1");
        assert_eq!(format!("{:x}", x04), "1'h1");
        assert_eq!(format!("{:x}", x05), "1'h1");

        assert_eq!(format!("{:x}", x06), "1'h1");
        assert_eq!(format!("{:x}", x07), "1'h1");
        assert_eq!(format!("{:x}", x08), "1'h0");
        assert_eq!(format!("{:x}", x09), "1'h0");
        assert_eq!(format!("{:x}", x10), "1'h0");
        assert_eq!(format!("{:x}", x11), "1'h1");

        assert_eq!(format!("{:x}", x12), "1'h0");
        assert_eq!(format!("{:x}", x13), "1'h1");
        assert_eq!(format!("{:x}", x14), "1'h0");
        assert_eq!(format!("{:x}", x15), "1'h1");
        assert_eq!(format!("{:x}", x16), "1'h0");
        assert_eq!(format!("{:x}", x17), "1'h1");

        assert_eq!(format!("{:x}", x18), "1'h0");
        assert_eq!(format!("{:x}", x19), "1'h1");
        assert_eq!(format!("{:x}", x20), "1'h1");
        assert_eq!(format!("{:x}", x21), "1'h1");
        assert_eq!(format!("{:x}", x22), "1'h0");
        assert_eq!(format!("{:x}", x23), "1'h0");
    }

    #[test]
    fn conditional() {
        let x0 = calc_expression("if 0 ? 1 : 2", None);
        let x1 = calc_expression("if 1 ? 1 : 2", None);

        assert_eq!(format!("{:x}", x0), "32'sh00000002");
        assert_eq!(format!("{:x}", x1), "32'sh00000001");
    }

    #[test]
    fn concatenation() {
        let x0 = calc_expression("{4'h1, 4'h3}", None);
        let x1 = calc_expression("{4'h1 repeat 3, 4'h3}", None);

        assert_eq!(format!("{:x}", x0), "8'h13");
        assert_eq!(format!("{:x}", x1), "16'h1113");
    }

    #[test]
    fn inside_outside() {
        let x0 = calc_expression("inside 1 {1, 2}", None);
        let x1 = calc_expression("inside 0 {1, 2}", None);
        let x2 = calc_expression("inside 5 {3, 2..=10}", None);
        let x3 = calc_expression("inside 1 {3, 2..=10}", None);
        let x4 = calc_expression("outside 1 {1, 2}", None);
        let x5 = calc_expression("outside 0 {1, 2}", None);
        let x6 = calc_expression("outside 5 {3, 2..=10}", None);
        let x7 = calc_expression("outside 1 {3, 2..=10}", None);

        assert_eq!(format!("{:x}", x0), "1'h1");
        assert_eq!(format!("{:x}", x1), "1'h0");
        assert_eq!(format!("{:x}", x2), "1'h1");
        assert_eq!(format!("{:x}", x3), "1'h0");
        assert_eq!(format!("{:x}", x4), "1'h0");
        assert_eq!(format!("{:x}", x5), "1'h1");
        assert_eq!(format!("{:x}", x6), "1'h0");
        assert_eq!(format!("{:x}", x7), "1'h1");
    }

    #[test]
    fn mixed_int_float_pow() {
        let x0 = calc_expression("2 ** (41 as f64)", None);
        let x1 = calc_expression("2 ** ((48 - 7) as f64)", None);

        let expected = 2.0_f64.powf(41.0).to_bits();
        assert_eq!(x0.to_u64(), Some(expected), "2 ** (41 as f64)");
        assert_eq!(x1.to_u64(), Some(expected), "2 ** ((48-7) as f64)");
    }

    #[test]
    fn context_width() {
        let x0 = calc_expression("(2'd0 - 2'd1) == 3'd7", None);

        assert_eq!(format!("{:x}", x0), "1'h1");
    }

    fn bit(width: usize) -> Box<Expression> {
        let mut t = Type::new(TypeKind::Bit);
        t.set_concrete_width(Shape::new(vec![Some(width)]));
        let ret = Comptime {
            value: ValueVariant::Unknown,
            r#type: t,
            ..Default::default()
        };
        Box::new(Expression::Term(Box::new(Factor::Value(ret))))
    }

    fn logic(width: usize) -> Box<Expression> {
        let mut t = Type::new(TypeKind::Logic);
        t.set_concrete_width(Shape::new(vec![Some(width)]));
        let ret = Comptime {
            value: ValueVariant::Unknown,
            r#type: t,
            ..Default::default()
        };
        Box::new(Expression::Term(Box::new(Factor::Value(ret))))
    }

    fn signed_bit(width: usize) -> Box<Expression> {
        let mut t = Type::new(TypeKind::Bit);
        t.set_concrete_width(Shape::new(vec![Some(width)]));
        t.signed = true;
        let ret = Comptime {
            value: ValueVariant::Unknown,
            r#type: t,
            ..Default::default()
        };
        Box::new(Expression::Term(Box::new(Factor::Value(ret))))
    }

    fn signed_logic(width: usize) -> Box<Expression> {
        let mut t = Type::new(TypeKind::Logic);
        t.set_concrete_width(Shape::new(vec![Some(width)]));
        t.signed = true;
        let ret = Comptime {
            value: ValueVariant::Unknown,
            r#type: t,
            ..Default::default()
        };
        Box::new(Expression::Term(Box::new(Factor::Value(ret))))
    }

    fn value(value: usize) -> Box<Expression> {
        let mut t = Type::new(TypeKind::Logic);
        t.set_concrete_width(Shape::new(vec![Some(32)]));
        let ret = Comptime {
            value: ValueVariant::Numeric(Value::new(value as u64, 32, false)),
            r#type: t,
            is_const: true,
            is_global: true,
            ..Default::default()
        };
        Box::new(Expression::Term(Box::new(Factor::Value(ret))))
    }

    fn eval_comptime_unary(context: &mut Context, op: Op, x: Box<Expression>) -> Comptime {
        let comptime = Box::new(Comptime::create_unknown(TokenRange::default()));
        let mut ret = Expression::Unary(op, x, comptime);
        ret.eval_comptime(context, None).clone()
    }

    fn eval_comptime_binary(
        context: &mut Context,
        x: Box<Expression>,
        op: Op,
        y: Box<Expression>,
    ) -> Comptime {
        let comptime = Box::new(Comptime::create_unknown(TokenRange::default()));
        let mut ret = Expression::Binary(x, op, y, comptime);
        ret.eval_comptime(context, None).clone()
    }

    fn eval_comptime_ternary(
        context: &mut Context,
        x: Box<Expression>,
        y: Box<Expression>,
        z: Box<Expression>,
    ) -> Comptime {
        let comptime = Box::new(Comptime::create_unknown(TokenRange::default()));
        let mut ret = Expression::Ternary(x, y, z, comptime);
        ret.eval_comptime(context, None).clone()
    }

    fn eval_comptime_concat(
        context: &mut Context,
        x: Vec<(Expression, Option<Expression>)>,
    ) -> Comptime {
        let comptime = Box::new(Comptime::create_unknown(TokenRange::default()));
        let mut ret = Expression::Concatenation(x, comptime);
        ret.eval_comptime(context, None).clone()
    }

    #[test]
    fn unary_type() {
        let mut context = Context::default();

        let x0 = eval_comptime_unary(&mut context, Op::BitAnd, bit(3));
        let x1 = eval_comptime_unary(&mut context, Op::BitAnd, logic(4));
        let x2 = eval_comptime_unary(&mut context, Op::BitNot, bit(3));
        let x3 = eval_comptime_unary(&mut context, Op::BitNot, logic(4));
        let x4 = eval_comptime_unary(&mut context, Op::LogicNot, bit(1));
        let x5 = eval_comptime_unary(&mut context, Op::LogicNot, logic(1));
        let x6 = eval_comptime_unary(&mut context, Op::Add, bit(3));
        let x7 = eval_comptime_unary(&mut context, Op::Add, logic(4));

        let errors = context.drain_errors();
        assert!(errors.is_empty());

        assert_eq!(format!("{}", x0.r#type), "bit<1>");
        assert_eq!(format!("{}", x1.r#type), "logic<1>");
        assert_eq!(format!("{}", x2.r#type), "bit<3>");
        assert_eq!(format!("{}", x3.r#type), "logic<4>");
        assert_eq!(format!("{}", x4.r#type), "bit<1>");
        assert_eq!(format!("{}", x5.r#type), "logic<1>");
        assert_eq!(format!("{}", x6.r#type), "bit<3>");
        assert_eq!(format!("{}", x7.r#type), "logic<4>");
    }

    #[test]
    fn binary_type() {
        let mut context = Context::default();

        let x00 = eval_comptime_binary(&mut context, bit(4), Op::Add, bit(3));
        let x01 = eval_comptime_binary(&mut context, bit(4), Op::Add, logic(3));
        let x02 = eval_comptime_binary(&mut context, logic(4), Op::Add, logic(3));
        let x03 = eval_comptime_binary(&mut context, bit(4), Op::Eq, bit(3));
        let x04 = eval_comptime_binary(&mut context, bit(4), Op::Eq, logic(3));
        let x05 = eval_comptime_binary(&mut context, logic(4), Op::Eq, logic(3));
        let x06 = eval_comptime_binary(&mut context, bit(1), Op::LogicAnd, bit(1));
        let x07 = eval_comptime_binary(&mut context, bit(1), Op::LogicAnd, logic(1));
        let x08 = eval_comptime_binary(&mut context, logic(1), Op::LogicAnd, logic(1));
        let x09 = eval_comptime_binary(&mut context, signed_bit(4), Op::ArithShiftL, bit(3));
        let x10 = eval_comptime_binary(&mut context, signed_bit(4), Op::ArithShiftL, logic(3));
        let x11 = eval_comptime_binary(&mut context, signed_logic(4), Op::ArithShiftL, logic(3));

        let errors = context.drain_errors();
        assert!(errors.is_empty());

        assert_eq!(format!("{}", x00.r#type), "bit<4>");
        assert_eq!(format!("{}", x01.r#type), "logic<4>");
        assert_eq!(format!("{}", x02.r#type), "logic<4>");
        assert_eq!(format!("{}", x03.r#type), "bit<1>");
        assert_eq!(format!("{}", x04.r#type), "logic<1>");
        assert_eq!(format!("{}", x05.r#type), "logic<1>");
        assert_eq!(format!("{}", x06.r#type), "bit<1>");
        assert_eq!(format!("{}", x07.r#type), "logic<1>");
        assert_eq!(format!("{}", x08.r#type), "logic<1>");
        assert_eq!(format!("{}", x09.r#type), "signed bit<4>");
        assert_eq!(format!("{}", x10.r#type), "signed bit<4>");
        assert_eq!(format!("{}", x11.r#type), "signed logic<4>");
    }

    #[test]
    fn ternary_type() {
        let mut context = Context::default();

        let x0 = eval_comptime_ternary(&mut context, bit(1), bit(4), bit(3));
        let x1 = eval_comptime_ternary(&mut context, bit(1), bit(4), logic(3));
        let x2 = eval_comptime_ternary(&mut context, bit(1), logic(4), bit(3));
        let x3 = eval_comptime_ternary(&mut context, bit(1), logic(4), logic(3));
        let x4 = eval_comptime_ternary(&mut context, logic(1), bit(4), bit(3));
        let x5 = eval_comptime_ternary(&mut context, logic(1), bit(4), logic(3));
        let x6 = eval_comptime_ternary(&mut context, logic(1), logic(4), bit(3));
        let x7 = eval_comptime_ternary(&mut context, logic(1), logic(4), logic(3));

        let errors = context.drain_errors();
        assert!(errors.is_empty());

        assert_eq!(format!("{}", x0.r#type), "bit<4>");
        assert_eq!(format!("{}", x1.r#type), "logic<4>");
        assert_eq!(format!("{}", x2.r#type), "logic<4>");
        assert_eq!(format!("{}", x3.r#type), "logic<4>");
        assert_eq!(format!("{}", x4.r#type), "bit<4>");
        assert_eq!(format!("{}", x5.r#type), "logic<4>");
        assert_eq!(format!("{}", x6.r#type), "logic<4>");
        assert_eq!(format!("{}", x7.r#type), "logic<4>");
    }

    #[test]
    fn concat_type() {
        let mut context = Context::default();

        let x0 = eval_comptime_concat(
            &mut context,
            vec![(*bit(1), None), (*bit(4), None), (*bit(3), None)],
        );
        let x1 = eval_comptime_concat(
            &mut context,
            vec![(*bit(1), None), (*logic(4), None), (*bit(3), None)],
        );
        let x2 = eval_comptime_concat(
            &mut context,
            vec![(*logic(1), None), (*logic(4), None), (*logic(3), None)],
        );
        let x3 = eval_comptime_concat(
            &mut context,
            vec![(*bit(1), Some(*value(2))), (*bit(4), None), (*bit(3), None)],
        );
        let x4 = eval_comptime_concat(
            &mut context,
            vec![
                (*bit(1), None),
                (*logic(4), Some(*value(2))),
                (*bit(3), None),
            ],
        );
        let x5 = eval_comptime_concat(
            &mut context,
            vec![
                (*logic(1), None),
                (*logic(4), None),
                (*logic(3), Some(*value(3))),
            ],
        );

        let errors = context.drain_errors();
        assert!(errors.is_empty());

        assert_eq!(format!("{}", x0.r#type), "bit<8>");
        assert_eq!(format!("{}", x1.r#type), "logic<8>");
        assert_eq!(format!("{}", x2.r#type), "logic<8>");
        assert_eq!(format!("{}", x3.r#type), "bit<9>");
        assert_eq!(format!("{}", x4.r#type), "logic<12>");
        assert_eq!(format!("{}", x5.r#type), "logic<14>");
    }
}
