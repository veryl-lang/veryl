use crate::AnalyzerError;
use crate::conv::Context;
use crate::ir::assign_table::{AssignContext, AssignTable};
use crate::ir::ff_table::AssignTarget;
use crate::ir::utils::{allow_missing_reset_statement, has_cond_type};
use crate::ir::{
    Comptime, Expression, FfTable, FunctionCall, InstanceIndex, Op, SystemFunctionCall,
    SystemFunctionInput, Type, VarId, VarIndex, VarPath, VarSelect,
};
use crate::symbol::Affiliation;
use crate::value::{Value, ValueBigUint};
use indent::indent_all_by;
use std::borrow::Cow;
use std::fmt;
use veryl_parser::resource_table::StrId;
use veryl_parser::token_range::TokenRange;

#[derive(Clone, Default)]
pub struct StatementBlock(pub Vec<Statement>);

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ControlFlow {
    Continue,
    Break,
}

#[derive(Clone)]
pub enum Statement {
    Assign(AssignStatement),
    If(IfStatement),
    IfReset(IfResetStatement),
    Case(CaseStatement),
    For(Box<ForStatement>),
    SystemFunctionCall(Box<SystemFunctionCall>),
    FunctionCall(Box<FunctionCall>),
    TbMethodCall(TbMethodCall),
    Break,
    Unsupported(TokenRange),
    Null,
}

#[derive(Clone)]
pub struct ForStatement {
    pub var_id: VarId,
    pub var_name: StrId,
    pub var_type: Type,
    pub range: ForRange,
    pub body: Vec<Statement>,
    pub token: TokenRange,
}

#[derive(Clone, Debug)]
pub enum ForBound {
    /// The signedness decides how the emitted `int` loop compares with it.
    Const(usize, bool),
    Expression(Box<Expression>),
}

impl ForBound {
    pub fn eval_value(&self, context: &mut Context) -> Option<usize> {
        match self {
            Self::Const(x, _) => Some(*x),
            Self::Expression(exp) => {
                let exp = exp.as_ref().clone();
                exp.eval_value(context)?.to_usize_saturating()
            }
        }
    }
}

impl fmt::Display for ForBound {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ForBound::Const(x, _) => x.fmt(f),
            ForBound::Expression(x) => write!(f, "{}", x.as_ref()),
        }
    }
}

/// Loop iteration range representation.
#[derive(Clone, Debug)]
pub enum ForRange {
    /// start..end with additive step (default step=1)
    Forward {
        start: ForBound,
        end: ForBound,
        inclusive: bool,
        step: usize,
    },
    /// (start..end).rev() with additive step (default step=1)
    Reverse {
        start: ForBound,
        end: ForBound,
        inclusive: bool,
        step: usize,
    },
    /// start..end with arbitrary step operator (e.g., step *= 2)
    Stepped {
        start: ForBound,
        end: ForBound,
        inclusive: bool,
        step: usize,
        op: Op,
    },
}

impl ForRange {
    pub fn bounds(&self) -> (&ForBound, &ForBound) {
        let (ForRange::Forward { start, end, .. }
        | ForRange::Reverse { start, end, .. }
        | ForRange::Stepped { start, end, .. }) = self;
        (start, end)
    }

    pub fn has_const_bounds(&self) -> bool {
        let (start, end) = self.bounds();
        [start, end].into_iter().all(|bound| match bound {
            ForBound::Const(..) => true,
            ForBound::Expression(x) => x.comptime().is_const,
        })
    }

    pub fn bounds_mut(&mut self) -> (&mut ForBound, &mut ForBound) {
        let (ForRange::Forward { start, end, .. }
        | ForRange::Reverse { start, end, .. }
        | ForRange::Stepped { start, end, .. }) = self;
        (start, end)
    }

    /// A runtime bound is read outside the loop body, so a register used only
    /// as a bound looks unread and loses its register: the loop then runs
    /// against the post-edge count.
    pub fn gather_ff(
        &self,
        context: &mut Context,
        table: &mut FfTable,
        decl: usize,
        from_ff: bool,
    ) {
        let (ForRange::Forward { start, end, .. }
        | ForRange::Reverse { start, end, .. }
        | ForRange::Stepped { start, end, .. }) = self;
        for bound in [start, end] {
            if let ForBound::Expression(expr) = bound {
                expr.gather_ff(context, table, decl, None, from_ff);
            }
        }
    }

    /// True when the range has const-evaluable bounds whose span exceeds
    /// evaluate_size_limit — i.e. eval_iter declines because of the limit,
    /// not because the bounds are runtime values.
    pub fn is_over_size_limit(&self, context: &mut Context) -> bool {
        let limit = context.config.evaluate_size_limit;
        let (ForRange::Forward {
            start,
            end,
            inclusive,
            ..
        }
        | ForRange::Reverse {
            start,
            end,
            inclusive,
            ..
        }
        | ForRange::Stepped {
            start,
            end,
            inclusive,
            ..
        }) = self;
        let (Some(start), Some(end)) = (start.eval_value(context), end.eval_value(context)) else {
            return false;
        };
        let end = if *inclusive {
            end.saturating_add(1)
        } else {
            end
        };
        end.saturating_sub(start) > limit
    }

    pub fn eval_iter(&self, context: &mut Context) -> Option<Vec<usize>> {
        let limit = context.config.evaluate_size_limit;
        match self {
            ForRange::Forward {
                start,
                end,
                inclusive,
                step,
            } => {
                let start = start.eval_value(context)?;
                let end = end.eval_value(context)?;
                let end = if *inclusive { end.checked_add(1)? } else { end };
                if end.saturating_sub(start) > limit {
                    return None;
                }
                if *step == 0 {
                    return None;
                }
                if *step == 1 {
                    Some((start..end).collect())
                } else {
                    let mut ret = vec![];
                    let mut i = start;
                    while i < end {
                        ret.push(i);
                        i = i.saturating_add(*step);
                    }
                    Some(ret)
                }
            }
            ForRange::Reverse {
                start,
                end,
                inclusive,
                step,
            } => {
                let start = start.eval_value(context)?;
                let end = end.eval_value(context)?;
                if end.saturating_sub(start) > limit {
                    return None;
                }
                if *step == 0 {
                    return None;
                }
                if *step <= 1 {
                    if *inclusive {
                        Some((start..=end).rev().collect())
                    } else {
                        Some((start..end).rev().collect())
                    }
                } else {
                    // Descend from the high bound by `step`, matching the
                    // emitted `for (i = hi; i >= lo; i -= step)`.
                    let hi = if *inclusive {
                        end
                    } else {
                        end.saturating_sub(1)
                    };
                    let mut ret = vec![];
                    let mut i = hi as i64;
                    let lo = start as i64;
                    let step = *step as i64;
                    while i >= lo {
                        ret.push(i as usize);
                        i -= step;
                    }
                    Some(ret)
                }
            }
            ForRange::Stepped {
                start,
                end,
                inclusive,
                step,
                op,
            } => {
                let start = start.eval_value(context)?;
                let end = end.eval_value(context)?;
                let end = if *inclusive { end.checked_add(1)? } else { end };
                let mut ret = vec![];
                let mut i = start;
                while i < end {
                    if ret.len() > limit {
                        return None;
                    }
                    ret.push(i);
                    // A stalled or faulting step can't be unrolled faithfully
                    // (the emitted SV loop would be infinite); decline so the
                    // loop stays a runtime statement.  build_for_range rejects
                    // the const-evaluable cases with a diagnostic before this.
                    match op.eval(i, *step) {
                        Some(new_i) if new_i > i => i = new_i,
                        _ => return None,
                    }
                }
                Some(ret)
            }
        }
    }
}

#[derive(Clone)]
pub struct TbMethodCall {
    pub inst: StrId,
    pub method: TbMethod,
    /// Assignment form (`x = inst.method(...)`): the destination receiving
    /// the method's return value. Only component methods return values.
    /// Boxed to keep the `Statement` enum small.
    pub ret: Option<Box<AssignDestination>>,
    /// True when `ret` is a synthetic hoist temporary: a return value
    /// wider than the temporary would be silently truncated, so the run
    /// fails instead.
    pub ret_strict: bool,
    /// Declared return width resolved against the instance's parameters;
    /// sizes the hoist temporary and is enforced against the value the
    /// component actually returns.
    pub ret_width: Option<u32>,
    /// Signedness of the returned value. Only `$tb::random::<iN>` and
    /// `$tb::queue` of a signed element return a signed value; component/file
    /// methods leave this `false`.
    pub ret_signed: bool,
    /// Whether the returned value is 4-state (`$tb::queue` of a 4-state
    /// element); sizes the hoist temporary as `logic` instead of `bit`.
    pub ret_4state: bool,
    /// Whether the returned value is a `string` (`$tb::runtime_args`
    /// `get_string`); sizes the hoist temporary as `string`.
    pub ret_string: bool,
}

#[derive(Clone)]
pub enum TbMethod {
    ClockNext {
        count: Option<Expression>,
        period: Option<Box<Expression>>,
    },
    /// `clk.start(N)`: lets the clock run free from here on; `max_cycles`
    /// is the optional number of its edges after which the test fails.
    ClockStart {
        max_cycles: Option<Expression>,
        period: Option<Box<Expression>>,
    },
    ResetAssert {
        clock: StrId,
        duration: Option<Expression>,
    },
    FileOpen {
        name: SystemFunctionInput,
        append: bool,
    },
    FileWrite {
        args: Vec<SystemFunctionInput>,
    },
    FileClose,
    FileFlush,
    /// Zero-time method call on a user-defined component. The method name
    /// and arguments are unchecked here; the component validates them at
    /// run time.
    Component {
        method: StrId,
        args: Vec<super::ComponentArg>,
    },
    /// `$tb::random::<T>` methods. `width`/`signed` describe the element type
    /// `T`, resolved through the generic pipeline at the call site.
    RandomSeed {
        value: Expression,
    },
    RandomGet {
        width: u32,
        signed: bool,
    },
    RandomGetRange {
        min: Expression,
        max: Expression,
        width: u32,
        signed: bool,
    },
    RandomGetSeed,
    /// `$tb::queue::<T, N>` methods. `width`/`signed`/`four_state` describe
    /// the element type `T`, and `capacity` is `N` (`0` for unbounded).
    /// `value` is the pushed value of `push_back`/`push_front`.
    Queue {
        op: QueueOp,
        value: Option<Expression>,
        width: u32,
        signed: bool,
        four_state: bool,
        capacity: u32,
    },
    /// `$tb::runtime_args` methods. `name` is a string expression; `op`
    /// carries the default value of `get_int`/`get_string`.
    RuntimeArg {
        name: Expression,
        op: RuntimeArgOp,
    },
}

#[derive(Clone)]
pub enum RuntimeArgOp {
    /// `exists(name)`
    Exists,
    /// `get_int(name, default)`
    GetInt { default: Expression },
    /// `get_string(name, default)`
    GetString { default: Expression },
}

impl RuntimeArgOp {
    pub fn method_name(&self) -> &'static str {
        match self {
            RuntimeArgOp::Exists => "exists",
            RuntimeArgOp::GetInt { .. } => "get_int",
            RuntimeArgOp::GetString { .. } => "get_string",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum QueueOp {
    PushBack,
    PushFront,
    PopFront,
    PopBack,
    DropFront,
    DropBack,
    Front,
    Back,
    Clear,
    Size,
    IsEmpty,
    IsFull,
}

impl QueueOp {
    pub fn from_method_name(name: &str) -> Option<Self> {
        let op = match name {
            "push_back" => QueueOp::PushBack,
            "push_front" => QueueOp::PushFront,
            "pop_front" => QueueOp::PopFront,
            "pop_back" => QueueOp::PopBack,
            "drop_front" => QueueOp::DropFront,
            "drop_back" => QueueOp::DropBack,
            "front" => QueueOp::Front,
            "back" => QueueOp::Back,
            "clear" => QueueOp::Clear,
            "size" => QueueOp::Size,
            "is_empty" => QueueOp::IsEmpty,
            "is_full" => QueueOp::IsFull,
            _ => return None,
        };
        Some(op)
    }

    pub fn has_return_value(&self) -> bool {
        matches!(
            self,
            QueueOp::PopFront
                | QueueOp::PopBack
                | QueueOp::Front
                | QueueOp::Back
                | QueueOp::Size
                | QueueOp::IsEmpty
                | QueueOp::IsFull
        )
    }

    /// Whether the returned value is the element type `T`.
    pub fn returns_element(&self) -> bool {
        matches!(
            self,
            QueueOp::PopFront | QueueOp::PopBack | QueueOp::Front | QueueOp::Back
        )
    }
}

impl fmt::Display for QueueOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let text = match self {
            QueueOp::PushBack => "push_back",
            QueueOp::PushFront => "push_front",
            QueueOp::PopFront => "pop_front",
            QueueOp::PopBack => "pop_back",
            QueueOp::DropFront => "drop_front",
            QueueOp::DropBack => "drop_back",
            QueueOp::Front => "front",
            QueueOp::Back => "back",
            QueueOp::Clear => "clear",
            QueueOp::Size => "size",
            QueueOp::IsEmpty => "is_empty",
            QueueOp::IsFull => "is_full",
        };
        text.fmt(f)
    }
}

impl TbMethod {
    /// Whether the method yields a value usable in assignment/expression
    /// position. The remaining builtin `$tb` methods are statements only.
    pub fn has_return_value(&self) -> bool {
        match self {
            TbMethod::Component { .. }
            | TbMethod::RandomGet { .. }
            | TbMethod::RandomGetRange { .. }
            | TbMethod::RandomGetSeed
            | TbMethod::RuntimeArg { .. } => true,
            TbMethod::Queue { op, .. } => op.has_return_value(),
            _ => false,
        }
    }
}

impl Statement {
    pub fn is_null(&self) -> bool {
        matches!(self, Statement::Null)
    }

    pub fn eval_value(&self, context: &mut Context) -> ControlFlow {
        // A `return` already ran in the function body being evaluated, so
        // everything after it is unreachable. `Break` also unwinds any
        // enclosing comptime `for`, which is what leaving a function does.
        if context.function_returned {
            return ControlFlow::Break;
        }
        match self {
            Statement::Assign(x) => {
                x.eval_value(context);
                ControlFlow::Continue
            }
            Statement::If(x) => x.eval_value(context),
            Statement::IfReset(_) => ControlFlow::Continue,
            Statement::Case(x) => x.eval_value(context),
            Statement::For(x) => {
                if let Some(iter) = x.range.eval_iter(context) {
                    'outer: for i in iter {
                        if let Some(var) = context.variable_mut(&x.var_id)
                            && let Some(total_width) = x.var_type.total_width()
                        {
                            let val = Value::new(i as u64, total_width, x.var_type.signed);
                            var.set_value(&[], val, None);
                        }
                        for s in &x.body {
                            if s.eval_value(context) == ControlFlow::Break {
                                break 'outer;
                            }
                        }
                    }
                } else if !x.range.is_over_size_limit(context) {
                    context.function_indeterminate = true;
                } else if context.comptime_for_overflow.is_none() {
                    // Over-limit range: skipping the body would fold the const
                    // to its pre-loop value. The eval path swallows errors, so
                    // record it here for analyzer.rs to surface.
                    context.comptime_for_overflow = Some(x.token);
                }
                ControlFlow::Continue
            }
            Statement::SystemFunctionCall(_) => ControlFlow::Continue,
            Statement::FunctionCall(x) => {
                // Output arguments are not written back, so their bindings
                // would keep their previous values.
                if !x.outputs.is_empty() {
                    context.function_indeterminate = true;
                }
                x.eval_value(context);
                ControlFlow::Continue
            }
            Statement::TbMethodCall(_) => ControlFlow::Continue,
            Statement::Break => ControlFlow::Break,
            Statement::Unsupported(_) => ControlFlow::Continue,
            Statement::Null => ControlFlow::Continue,
        }
    }

    pub fn eval_assign(
        &self,
        context: &mut Context,
        assign_table: &mut AssignTable,
        assign_context: AssignContext,
        base_tables: &[&AssignTable],
    ) {
        match self {
            Statement::Assign(x) => x.eval_assign(context, assign_table, assign_context),
            Statement::If(x) => x.eval_assign(context, assign_table, assign_context, base_tables),
            Statement::IfReset(x) => x.eval_assign(context, assign_table, base_tables),
            Statement::Case(x) => x.eval_assign(context, assign_table, assign_context, base_tables),
            Statement::SystemFunctionCall(x) => {
                x.eval_assign(context, assign_table, assign_context)
            }
            Statement::FunctionCall(x) => x.eval_assign(context, assign_table, assign_context),
            Statement::For(x) => {
                if !super::peel::has_own_break(&x.body)
                    && let Some(iterations) = x.range.eval_iter(context)
                {
                    for iteration in iterations {
                        let body = super::peel::specialize_iteration(context, x, iteration);
                        for s in body.as_deref().unwrap_or(&x.body) {
                            s.eval_assign(context, assign_table, assign_context, base_tables);
                        }
                    }
                } else {
                    for s in &x.body {
                        s.eval_assign(context, assign_table, assign_context, base_tables);
                    }
                }
            }
            Statement::TbMethodCall(x) => {
                // A component method's return value drives its destination
                // like an assignment; without this the destination variable
                // reads as never assigned.
                if let Some(ret) = &x.ret {
                    ret.eval_assign(context, assign_table, assign_context);
                }
                // A referenced variable the component drives is assigned
                // like a component output connection.
                if let TbMethod::Component { args, .. } = &x.method {
                    for arg in args {
                        let super::ComponentArg::Ref(r) = arg else {
                            continue;
                        };
                        for member in &r.members {
                            if let super::ComponentRefRole::Output(dst) = &member.role {
                                dst.eval_assign(
                                    context,
                                    assign_table,
                                    AssignContext::SystemVerilog,
                                );
                            }
                        }
                    }
                }
            }
            Statement::Break => (),
            Statement::Unsupported(_) => (),
            Statement::Null => (),
        }
    }

    pub fn gather_ff(&self, context: &mut Context, table: &mut FfTable, decl: usize) {
        match self {
            Statement::Assign(x) => x.gather_ff(context, table, decl),
            Statement::If(x) => x.gather_ff(context, table, decl),
            Statement::IfReset(x) => x.gather_ff(context, table, decl),
            Statement::Case(x) => x.gather_ff(context, table, decl),
            Statement::FunctionCall(x) => x.gather_ff(context, table, decl, None, true),
            Statement::SystemFunctionCall(x) => x.gather_ff(context, table, decl, true),
            Statement::For(x) => {
                x.range.gather_ff(context, table, decl, true);
                if !super::peel::has_own_break(&x.body)
                    && let Some(iterations) = x.range.eval_iter(context)
                {
                    for iteration in iterations {
                        let body = super::peel::specialize_iteration(context, x, iteration);
                        for s in body.as_deref().unwrap_or(&x.body) {
                            s.gather_ff(context, table, decl);
                        }
                    }
                } else {
                    for s in &x.body {
                        s.gather_ff(context, table, decl);
                    }
                }
            }
            Statement::TbMethodCall(_)
            | Statement::Break
            | Statement::Unsupported(_)
            | Statement::Null => (),
        }
    }

    pub fn gather_ff_comb_assign(&self, context: &mut Context, table: &mut FfTable, decl: usize) {
        match self {
            Statement::Assign(x) => x.gather_ff_comb_assign(context, table, decl),
            Statement::If(x) => {
                // Record the condition expression's reads so analyses
                // that distinguish comb vs ff context (e.g. comb-to-FF
                // hoist eligibility) see them.  `from_ff=false` keeps
                // these out of `is_ff` classification.
                x.cond.gather_ff(context, table, decl, None, false);
                for s in &x.true_side {
                    s.gather_ff_comb_assign(context, table, decl);
                }
                for s in &x.false_side {
                    s.gather_ff_comb_assign(context, table, decl);
                }
            }
            Statement::Case(x) => x.gather_ff_comb_assign(context, table, decl),
            Statement::IfReset(x) => {
                for s in &x.true_side {
                    s.gather_ff_comb_assign(context, table, decl);
                }
                for s in &x.false_side {
                    s.gather_ff_comb_assign(context, table, decl);
                }
            }
            Statement::FunctionCall(x) => x.gather_ff_comb_assign(context, table, decl),
            Statement::SystemFunctionCall(x) => x.gather_ff(context, table, decl, false),
            Statement::For(x) => {
                x.range.gather_ff(context, table, decl, false);
                for s in &x.body {
                    s.gather_ff_comb_assign(context, table, decl);
                }
            }
            _ => (),
        }
    }

    pub fn set_instance(&mut self, instance: &InstanceIndex) {
        match self {
            Statement::Assign(x) => x.set_instance(instance),
            Statement::If(x) => x.set_instance(instance),
            Statement::IfReset(x) => x.set_instance(instance),
            Statement::Case(x) => x.set_instance(instance),
            Statement::SystemFunctionCall(x) => x.set_instance(instance),
            Statement::FunctionCall(x) => x.set_instance(instance),
            Statement::For(x) => {
                for s in &mut x.body {
                    s.set_instance(instance);
                }
            }
            Statement::TbMethodCall(_) | Statement::Break => (),
            Statement::Unsupported(_) => (),
            Statement::Null => (),
        }
    }
}

impl fmt::Display for Statement {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Statement::Assign(x) => x.fmt(f),
            Statement::If(x) => x.fmt(f),
            Statement::IfReset(x) => x.fmt(f),
            Statement::Case(x) => x.fmt(f),
            Statement::SystemFunctionCall(x) => format!("{x};").fmt(f),
            Statement::FunctionCall(x) => format!("{x};").fmt(f),
            Statement::TbMethodCall(x) => match &x.method {
                TbMethod::ClockNext { count, .. } => {
                    if let Some(c) = count {
                        write!(f, "{}.next({c});", x.inst)
                    } else {
                        write!(f, "{}.next();", x.inst)
                    }
                }
                TbMethod::ClockStart { max_cycles, .. } => {
                    if let Some(c) = max_cycles {
                        write!(f, "{}.start({c});", x.inst)
                    } else {
                        write!(f, "{}.start();", x.inst)
                    }
                }
                TbMethod::ResetAssert { clock, duration } => {
                    if let Some(d) = duration {
                        write!(f, "{}.assert({clock}, {d});", x.inst)
                    } else {
                        write!(f, "{}.assert({clock});", x.inst)
                    }
                }
                TbMethod::FileOpen { name, append } => {
                    let method = if *append { "append" } else { "open" };
                    write!(f, "{}.{method}({name});", x.inst)
                }
                TbMethod::FileWrite { args } => {
                    let args_str: Vec<_> = args.iter().map(|a| format!("{a}")).collect();
                    write!(f, "{}.write({});", x.inst, args_str.join(", "))
                }
                TbMethod::FileClose => write!(f, "{}.close();", x.inst),
                TbMethod::FileFlush => write!(f, "{}.flush();", x.inst),
                TbMethod::Component { method, args } => {
                    let args_str: Vec<_> = args.iter().map(|a| format!("{a}")).collect();
                    write!(f, "{}.{method}({});", x.inst, args_str.join(", "))
                }
                TbMethod::RandomSeed { value } => write!(f, "{}.seed({value});", x.inst),
                TbMethod::RandomGet { .. } => write!(f, "{}.get();", x.inst),
                TbMethod::RandomGetRange { min, max, .. } => {
                    write!(f, "{}.get_range({min}, {max});", x.inst)
                }
                TbMethod::RandomGetSeed => write!(f, "{}.get_seed();", x.inst),
                TbMethod::Queue { op, value, .. } => {
                    if let Some(v) = value {
                        write!(f, "{}.{op}({v});", x.inst)
                    } else {
                        write!(f, "{}.{op}();", x.inst)
                    }
                }
                TbMethod::RuntimeArg { name, op } => {
                    let method = op.method_name();
                    match op {
                        RuntimeArgOp::Exists => write!(f, "{}.{method}({name});", x.inst),
                        RuntimeArgOp::GetInt { default } | RuntimeArgOp::GetString { default } => {
                            write!(f, "{}.{method}({name}, {default});", x.inst)
                        }
                    }
                }
            },
            Statement::For(x) => {
                let range_op = if let ForRange::Reverse { .. } = &x.range {
                    "rev "
                } else {
                    ""
                };
                let (start, end, inclusive, step_info) = match &x.range {
                    ForRange::Forward {
                        start,
                        end,
                        inclusive,
                        step,
                    } => (
                        start,
                        end,
                        *inclusive,
                        if *step == 1 {
                            None
                        } else {
                            Some(format!("+= {step}"))
                        },
                    ),
                    ForRange::Reverse {
                        start,
                        end,
                        inclusive,
                        ..
                    } => (start, end, *inclusive, None),
                    ForRange::Stepped {
                        start,
                        end,
                        inclusive,
                        step,
                        op,
                    } => (start, end, *inclusive, Some(format!("{op}= {step}"))),
                };
                let dots = if inclusive { "..=" } else { ".." };
                if let Some(step_str) = step_info {
                    writeln!(
                        f,
                        "for {} in {range_op}{start}{dots}{end} step {step_str} {{",
                        x.var_name
                    )?;
                } else {
                    writeln!(f, "for {} in {range_op}{start}{dots}{end} {{", x.var_name)?;
                }
                for s in &x.body {
                    writeln!(f, "  {s}")?;
                }
                write!(f, "}}")
            }
            Statement::Break => "break;".fmt(f),
            Statement::Unsupported(_) => "/* unsupported */".fmt(f),
            Statement::Null => "".fmt(f),
        }
    }
}

#[derive(Clone, Debug)]
pub struct AssignDestination {
    pub id: VarId,
    pub path: VarPath,
    pub index: VarIndex,
    pub select: VarSelect,
    pub comptime: Comptime,
    pub token: TokenRange,
}

impl AssignDestination {
    fn eval_range(&self, context: &mut Context) -> Option<(usize, usize)> {
        self.select
            .eval_value(context, &self.comptime.r#type, false)
    }

    pub fn total_width(&self, context: &mut Context) -> Option<usize> {
        if !self.select.is_const_with_range() {
            let mut r#type = Cow::Borrowed(&self.comptime.r#type);
            // A select into a struct or union addresses its bits, whatever
            // the packed dimensions above them.
            if r#type.is_struct_union() {
                r#type.to_mut().flatten_struct_union_enum();
            }
            let unit = if r#type.width().is_empty() {
                1
            } else {
                r#type.kind.width()?
            };
            return self
                .select
                .eval_comptime(context, &r#type, false)?
                .total()?
                .checked_mul(unit);
        }
        let (beg, end) = self
            .select
            .eval_value(context, &self.comptime.r#type, false)?;
        Some(beg - end + 1)
    }

    pub fn eval_assign(
        &self,
        context: &mut Context,
        assign_table: &mut AssignTable,
        assign_context: AssignContext,
    ) {
        if let Some(variable) = context.get_variable_info(self.id) {
            let is_index_const = self.index.is_const();

            let range = if !is_index_const {
                variable.r#type.array.calc_range(&[])
            } else {
                let Some(index) = self.index.eval_value(context) else {
                    return;
                };
                variable.r#type.array.calc_range(&index)
            };

            let Some((beg, end)) = self.select.conservative_packed_range(
                context,
                &variable.r#type,
                self.comptime.member_select_domain,
            ) else {
                return;
            };
            let mask = ValueBigUint::gen_mask_range(beg, end);

            let mut errors = vec![];
            if let Some((beg, end)) = range {
                // `insert_assign` / `check_refered` bail out on arrays over
                // `array_limit`; iterating beg..=end just to hit that guard
                // is wasted work for any whole-array assignment.
                let skip_large_array =
                    variable.r#type.total_array().unwrap_or(0) > assign_table.array_limit;

                if !skip_large_array {
                    for i in beg..=end {
                        let index = VarIndex::from_index(i, &variable.r#type.array);
                        if let Some(index) = index.eval_value(context) {
                            if assign_context.is_comb()
                                && assign_table.check_refered(&variable.id, &index, &mask)
                            {
                                let mut text = variable.path.to_string();
                                for i in &index {
                                    text.push_str(&format!("[{i}]"));
                                }
                                // ignore `#[allow(unassign_variable)]` attribute
                                errors.push(AnalyzerError::unassign_variable(&text, &self.token));
                            }

                            assign_table.insert_assign(&variable, index, mask.clone(), self.token);
                        }
                    }
                }
            }

            for e in errors {
                context.insert_error(e);
            }
        }
    }

    pub fn gather_ff(&self, context: &mut Context, table: &mut FfTable, decl: usize) {
        if let Some(variable) = context.get_variable_info(self.id) {
            // Let-bound variables use blocking assignment (BA) semantics
            // and must not be registered as FF in the table.
            if variable.kind == crate::ir::VarKind::Let {
                return;
            }
            // Vars declared inside an always_ff block are procedural locals
            // (BA semantics) and must not be registered as FF either.
            if variable.affiliation == Affiliation::AlwaysFf {
                return;
            }
            if let Some(index) = self.index.eval_value(context) {
                if index.is_empty() && variable.r#type.is_array() {
                    if let Some(total) = variable.r#type.total_array() {
                        table.insert_assigned_whole(self.id, total, decl);
                    }
                } else if let Some((start, end)) = variable.r#type.array.calc_range(&index) {
                    for index in start..=end {
                        table.insert_assigned(self.id, index, decl);
                    }
                }
            } else if let Some(total_array) = variable.r#type.total_array() {
                table.insert_assigned_whole(self.id, total_array, decl);
            }
        }
    }

    pub fn gather_ff_comb_assign(&self, context: &mut Context, table: &mut FfTable, decl: usize) {
        if let Some(variable) = context.get_variable_info(self.id) {
            if let Some(index) = self.index.eval_value(context) {
                if index.is_empty() && variable.r#type.is_array() {
                    if let Some(total) = variable.r#type.total_array() {
                        table.insert_assigned_comb_whole(self.id, total, decl);
                    }
                } else if let Some((start, end)) = variable.r#type.array.calc_range(&index) {
                    for index in start..=end {
                        table.insert_assigned_comb(self.id, index, decl);
                    }
                }
            } else if let Some(total_array) = variable.r#type.total_array() {
                table.insert_assigned_comb_whole(self.id, total_array, decl);
            }
        }
    }

    /// The index and select on the left-hand side are read, not written, and
    /// are not part of `expr`: see [`VarIndex::gather_ff`].
    pub fn gather_ff_selectors(
        &self,
        context: &mut Context,
        table: &mut FfTable,
        decl: usize,
        assign_target: Option<&AssignTarget>,
        from_ff: bool,
    ) {
        self.index
            .gather_ff(context, table, decl, assign_target, from_ff);
        self.select
            .gather_ff(context, table, decl, assign_target, from_ff);
    }

    pub fn set_instance(&mut self, instance: &InstanceIndex) {
        for expression in self.index.expressions_mut() {
            expression.set_instance(instance);
        }
        self.select.set_instance(instance);
        if !instance.shared.contains(&self.id) {
            self.index.add_prelude(&instance.index);
        }
    }
}

impl fmt::Display for AssignDestination {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let ret = format!("{}{}{}", self.id, self.index, self.select);
        ret.fmt(f)
    }
}

fn compute_assign_target(
    dst: Option<&AssignDestination>,
    context: &mut Context,
) -> Option<AssignTarget> {
    let dst = dst?;
    let var_info = context.get_variable_info(dst.id)?;
    // A non-const index/select folds (via `eval_value`) to element 0, which
    // would make a same-block self-read look comb-safe and let `ff_opt` demote
    // a real register. Keep it dynamic instead.
    let target_const = dst.index.is_const() && dst.select.is_const();
    let arr_idx = if target_const {
        dst.index
            .eval_value(context)
            .and_then(|v| var_info.r#type.array.calc_index(&v))
    } else {
        None
    };
    let mask = dst
        .select
        .conservative_packed_range(context, &var_info.r#type, dst.comptime.member_select_domain)
        .map(|(beg, end)| ValueBigUint::gen_mask_range(beg, end))
        .unwrap_or_default();
    Some((dst.id, arr_idx, mask))
}

/// A write into a variable of a child module instance (`dut.u_core.mem[0]`),
/// which only a testbench block may do. The target is not in the writing
/// module's scope, so it stays a path here and the simulator resolves it to a
/// buffer offset once the instance tree is elaborated — the write-side mirror
/// of [`crate::ir::HierVarRef`].
#[derive(Clone, Debug)]
pub struct HierAssignDestination {
    /// Instance names from the referencing module down to the target module.
    pub inst_path: Vec<StrId>,
    /// Variable path within the target module.
    pub var_path: VarPath,
    pub index: VarIndex,
    pub select: VarSelect,
    pub comptime: Comptime,
    pub token: TokenRange,
}

#[derive(Clone)]
pub struct AssignStatement {
    pub dst: Vec<AssignDestination>,
    /// Set instead of `dst` for a testbench write into a child instance.
    /// `dst` is then empty, so every consumer that walks local destinations
    /// (assign coverage, FF gathering, loop detection) correctly sees this
    /// statement as writing nothing in THIS module.
    pub hier_dst: Option<Box<HierAssignDestination>>,
    pub width: Option<usize>,
    pub expr: Expression,
    pub token: TokenRange,
}

impl AssignStatement {
    pub fn eval_value(&self, context: &mut Context) {
        for dst in &self.dst {
            if let Some(variable) = context.variables.get(&dst.id)
                && let Some(count) = variable.r#type.total_array()
                && count > 1
                && count <= context.config.evaluate_array_limit
                && variable.value.len() == 1
            {
                // Declarations retain one template; constant execution needs element storage.
                let template = variable.value[0].clone();
                context
                    .variable_mut(&dst.id)
                    .unwrap()
                    .value
                    .resize(count, template);
            }
        }
        if let Some(dst) = self.dst.first()
            && self.expr.comptime().r#type.is_array()
            && let Some(count) = self.expr.comptime().r#type.total_array()
            && let Some(values) = super::function::array_arg_values(context, &self.expr, count)
            && let Some(prefix) = dst.index.eval_value(context)
            && let Some(variable) = context.variables.get(&dst.id)
            && let Some((start, end)) = variable.r#type.array.calc_range(&prefix)
            && end - start + 1 == values.len()
        {
            let shape = variable.r#type.array.clone();
            let r#type = variable.r#type.clone();
            let range = dst.select.eval_value(context, &r#type, false);
            for (offset, value) in values.into_iter().enumerate() {
                let index = VarIndex::from_index(start + offset, &shape)
                    .eval_value(context)
                    .unwrap();
                if let Some(variable) = context.variable_mut(&dst.id) {
                    variable.set_value(&index, value, range);
                }
            }
        } else {
            // A skipped write leaves the destination at its previous value.
            if self.write_value(context).is_none() {
                context.function_indeterminate = true;
            }
        }
        // `return expr;` lowers to an assignment to the function's return
        // variable, and it is the only thing that writes it.
        if let Some(dst) = self.dst.first()
            && context.function_ret_var == Some(dst.id)
        {
            context.function_returned = true;
        }
    }

    fn write_value(&self, context: &mut Context) -> Option<()> {
        let value = self.expr.eval_value(context)?;
        let mut width = 0;
        for dst in &self.dst {
            let (beg, end) = dst.eval_range(context)?;
            width += beg - end + 1;
        }
        let value = if self.dst.len() > 1 {
            value.expand(width, true).into_owned()
        } else {
            value
        };

        // The first destination of a concatenation takes the highest bits. An
        // index of a later one sees what was written before it.
        for dst in &self.dst {
            let index = dst.index.eval_value(context)?;
            let (beg, end) = dst.eval_range(context)?;
            let value = if self.dst.len() > 1 {
                let high = width.checked_sub(1)?;
                width = width.checked_sub(beg - end + 1)?;
                value.select(high, width)
            } else {
                value.clone()
            };
            let variable = context.variable_mut(&dst.id)?;
            // Only a write outside the array has no effect.
            let in_array = variable.r#type.array.calc_index(&index).is_some();
            if !variable.set_value(&index, value, Some((beg, end))) && in_array {
                return None;
            }
        }
        Some(())
    }

    pub fn eval_assign(
        &self,
        context: &mut Context,
        assign_table: &mut AssignTable,
        assign_context: AssignContext,
    ) {
        self.expr.eval_assign(context, assign_table, assign_context);
        for dst in &self.dst {
            dst.eval_assign(context, assign_table, assign_context);
        }
    }

    pub fn gather_ff(&self, context: &mut Context, table: &mut FfTable, decl: usize) {
        let assign_target = compute_assign_target(self.dst.first(), context);
        self.expr
            .gather_ff(context, table, decl, assign_target.as_ref(), true);
        for dst in &self.dst {
            dst.gather_ff_selectors(context, table, decl, assign_target.as_ref(), true);
            dst.gather_ff(context, table, decl);
        }
    }

    pub fn gather_ff_comb_assign(&self, context: &mut Context, table: &mut FfTable, decl: usize) {
        let assign_target = compute_assign_target(self.dst.first(), context);
        self.expr
            .gather_ff(context, table, decl, assign_target.as_ref(), false);
        for dst in &self.dst {
            dst.gather_ff_selectors(context, table, decl, assign_target.as_ref(), false);
            dst.gather_ff_comb_assign(context, table, decl);
        }
    }

    pub fn set_instance(&mut self, instance: &InstanceIndex) {
        for dst in &mut self.dst {
            dst.set_instance(instance);
        }
        self.expr.set_instance(instance);
    }
}

impl fmt::Display for AssignStatement {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut ret = String::new();

        if self.dst.len() == 1 {
            ret.push_str(&format!("{} = {};", self.dst[0], self.expr));
        } else {
            ret.push_str(&format!("{{{}", self.dst[0]));
            for d in &self.dst[1..] {
                ret.push_str(&format!(", {}", d));
            }
            ret.push_str(&format!("}} = {};", self.expr));
        }
        ret.fmt(f)
    }
}

#[derive(Clone)]
pub struct IfStatement {
    pub cond: Expression,
    pub true_side: Vec<Statement>,
    pub false_side: Vec<Statement>,
    pub token: TokenRange,
}

impl IfStatement {
    pub fn eval_value(&self, context: &mut Context) -> ControlFlow {
        if let Some(cond) = self.cond.eval_value(context) {
            if cond.is_true() {
                for stmt in &self.true_side {
                    if stmt.eval_value(context) == ControlFlow::Break {
                        return ControlFlow::Break;
                    }
                }
            } else {
                for stmt in &self.false_side {
                    if stmt.eval_value(context) == ControlFlow::Break {
                        return ControlFlow::Break;
                    }
                }
            }
        } else {
            context.function_indeterminate = true;
        }
        ControlFlow::Continue
    }

    pub fn insert_leaf_false(&mut self, false_side: Vec<Statement>) {
        if self.false_side.is_empty() {
            self.false_side = false_side;
        } else if let Statement::If(x) = &mut self.false_side[0] {
            x.insert_leaf_false(false_side);
        }
    }

    pub fn eval_assign(
        &self,
        context: &mut Context,
        assign_table: &mut AssignTable,
        assign_context: AssignContext,
        base_tables: &[&AssignTable],
    ) {
        if self.cond.comptime().is_const
            && let Some(value) = self.cond.eval_value(context)
        {
            let side = if value.is_true() {
                &self.true_side
            } else {
                &self.false_side
            };
            for statement in side {
                statement.eval_assign(context, assign_table, assign_context, base_tables);
            }
            return;
        }
        let mut true_table = AssignTable::new(context);
        let mut false_table = AssignTable::new(context);

        std::mem::swap(&mut true_table.refernced, &mut assign_table.refernced);

        let base_tables = if assign_table.table.is_empty() {
            Cow::Borrowed(base_tables)
        } else {
            let mut base_tables = base_tables.to_vec();
            base_tables.push(assign_table);
            Cow::Owned(base_tables)
        };

        for x in &self.true_side {
            x.eval_assign(context, &mut true_table, assign_context, &base_tables);
        }

        std::mem::swap(&mut false_table.refernced, &mut true_table.refernced);
        for x in &self.false_side {
            x.eval_assign(context, &mut false_table, assign_context, &base_tables);
        }

        if assign_context.is_comb() && !has_cond_type(&self.token) {
            true_table.check_uncoverd(context, &false_table, &base_tables);
        }

        true_table.merge_by_or(&mut false_table);
        assign_table.merge_by_or(&mut true_table);
        std::mem::swap(&mut assign_table.refernced, &mut false_table.refernced);
    }

    pub fn gather_ff(&self, context: &mut Context, table: &mut FfTable, decl: usize) {
        self.cond.gather_ff(context, table, decl, None, true);
        for x in &self.true_side {
            x.gather_ff(context, table, decl);
        }
        for x in &self.false_side {
            x.gather_ff(context, table, decl);
        }
    }

    pub fn set_instance(&mut self, instance: &InstanceIndex) {
        self.cond.set_instance(instance);
        for x in &mut self.true_side {
            x.set_instance(instance);
        }
        for x in &mut self.false_side {
            x.set_instance(instance);
        }
    }
}

impl fmt::Display for IfStatement {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut ret = format!("if {} {{\n", self.cond);
        for x in &self.true_side {
            let text = format!("{}\n", x);
            ret.push_str(&indent_all_by(2, text));
        }
        ret.push('}');
        if !self.false_side.is_empty() {
            ret.push_str(" else {\n");
            for x in &self.false_side {
                let text = format!("{}\n", x);
                ret.push_str(&indent_all_by(2, text));
            }
            ret.push('}');
        }
        ret.fmt(f)
    }
}

#[derive(Clone)]
pub struct IfResetStatement {
    pub true_side: Vec<Statement>,
    pub false_side: Vec<Statement>,
    pub token: TokenRange,
}

impl IfResetStatement {
    pub fn eval_assign(
        &self,
        context: &mut Context,
        assign_table: &mut AssignTable,
        base_tables: &[&AssignTable],
    ) {
        let mut true_table = AssignTable::new(context);
        let mut false_table = AssignTable::new(context);

        std::mem::swap(&mut true_table.refernced, &mut assign_table.refernced);

        let mut base_tables = base_tables.to_vec();
        base_tables.push(assign_table);

        for x in &self.true_side {
            x.eval_assign(context, &mut true_table, AssignContext::Ff, &base_tables);
        }

        std::mem::swap(&mut false_table.refernced, &mut true_table.refernced);
        for x in &self.false_side {
            x.eval_assign(context, &mut false_table, AssignContext::Ff, &base_tables);
        }

        if !allow_missing_reset_statement(&self.token) {
            true_table.check_missing_reset(context, &false_table);
        }

        true_table.merge_by_or(&mut false_table);
        assign_table.merge_by_or(&mut true_table);
        std::mem::swap(&mut assign_table.refernced, &mut false_table.refernced);
    }

    pub fn gather_ff(&self, context: &mut Context, table: &mut FfTable, decl: usize) {
        for x in &self.true_side {
            x.gather_ff(context, table, decl);
        }
        for x in &self.false_side {
            x.gather_ff(context, table, decl);
        }
    }

    pub fn set_instance(&mut self, instance: &InstanceIndex) {
        for x in &mut self.true_side {
            x.set_instance(instance);
        }
        for x in &mut self.false_side {
            x.set_instance(instance);
        }
    }
}

impl fmt::Display for IfResetStatement {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut ret = "if_reset {\n".to_string();
        for x in &self.true_side {
            let text = format!("{}\n", x);
            ret.push_str(&indent_all_by(2, text));
        }
        ret.push('}');
        if !self.false_side.is_empty() {
            ret.push_str(" else {\n");
            for x in &self.false_side {
                let text = format!("{}\n", x);
                ret.push_str(&indent_all_by(2, text));
            }
            ret.push('}');
        }
        ret.fmt(f)
    }
}

/// `case <expr> { ... }` as a flat list of arms.  Multiple patterns
/// within an arm are OR-ed.  `switch { ... }` and hand-written nested
/// `if-else` stay as `Statement::If`.
#[derive(Clone)]
pub struct CaseStatement {
    pub arms: Vec<CaseArm>,
    pub default: Vec<Statement>,
    pub case_target: Box<Expression>,
    pub token: TokenRange,
}

#[derive(Clone)]
pub struct CaseArm {
    pub patterns: Vec<CasePattern>,
    pub body: Vec<Statement>,
    pub token: TokenRange,
}

#[derive(Clone)]
pub enum CasePattern {
    /// `case_target === value` (case-equality).
    Eq(Box<Expression>),
    /// `lo <= case_target` and `case_target < hi` (or `<= hi` when `inclusive`).
    Range {
        lo: Box<Expression>,
        hi: Box<Expression>,
        inclusive: bool,
    },
}

impl CasePattern {
    /// `None` when either side is non-const. Compares as `lower_to_cond`
    /// does.
    /// `value` is `target` evaluated on its own.
    pub(crate) fn matches(
        &self,
        target: &Expression,
        value: &Value,
        context: &mut Context,
    ) -> Option<bool> {
        fn test(
            context: &mut Context,
            op: Op,
            target: &Expression,
            value: &Value,
            operand: &Expression,
            target_first: bool,
        ) -> Option<bool> {
            let y = operand.eval_value(context)?;
            // A target whose value depends on its context is evaluated again
            // in the one the operand was given against it.
            let pair = operand.comptime().expr_context;
            let own = target.comptime().expr_context;
            let x = if (pair.width != own.width || pair.signed != own.signed)
                && !target.is_self_determined()
            {
                let mut target = target.clone();
                target.apply_context(context, pair);
                target.eval_value(context)?
            } else {
                value.clone()
            };
            let (x, y) = if target_first { (&x, &y) } else { (&y, &x) };
            let signed = x.signed() && y.signed();
            let ret = op.eval_value_binary(x, y, 1, signed, &mut context.mask_cache);
            ret.truth()
        }
        match self {
            CasePattern::Eq(e) => test(context, Op::EqWildcard, target, value, e, true),
            CasePattern::Range { lo, hi, inclusive } => {
                let hi_op = if *inclusive { Op::LessEq } else { Op::Less };
                Some(
                    test(context, Op::LessEq, target, value, lo, false)?
                        && test(context, hi_op, target, value, hi, true)?,
                )
            }
        }
    }

    fn lower_to_cond(&self, target: &Expression) -> Expression {
        let comptime = Box::new(Comptime::create_unknown(self.token_range()));
        match self {
            CasePattern::Eq(val) => Expression::Binary(
                Box::new(target.clone()),
                Op::EqWildcard,
                val.clone(),
                comptime,
            ),
            CasePattern::Range { lo, hi, inclusive } => {
                let lo_cond = Expression::Binary(
                    lo.clone(),
                    Op::LessEq,
                    Box::new(target.clone()),
                    comptime.clone(),
                );
                let hi_op = if *inclusive { Op::LessEq } else { Op::Less };
                let hi_cond = Expression::Binary(
                    Box::new(target.clone()),
                    hi_op,
                    hi.clone(),
                    comptime.clone(),
                );
                Expression::Binary(Box::new(lo_cond), Op::LogicAnd, Box::new(hi_cond), comptime)
            }
        }
    }

    fn token_range(&self) -> TokenRange {
        match self {
            CasePattern::Eq(e) => e.token_range(),
            CasePattern::Range { lo, .. } => lo.token_range(),
        }
    }

    fn for_each_expr(&self, mut f: impl FnMut(&Expression)) {
        match self {
            CasePattern::Eq(e) => f(e),
            CasePattern::Range { lo, hi, .. } => {
                f(lo);
                f(hi);
            }
        }
    }

    fn for_each_expr_mut(&mut self, mut f: impl FnMut(&mut Expression)) {
        match self {
            CasePattern::Eq(e) => f(e),
            CasePattern::Range { lo, hi, .. } => {
                f(lo);
                f(hi);
            }
        }
    }
}

impl CaseStatement {
    pub fn eval_value(&self, context: &mut Context) -> ControlFlow {
        let Some(tgt) = self.case_target.eval_value(context) else {
            context.function_indeterminate = true;
            return ControlFlow::Continue;
        };
        for arm in &self.arms {
            let mut matched = false;
            let mut undecided = false;
            for pat in &arm.patterns {
                match pat.matches(&self.case_target, &tgt, context) {
                    Some(true) => {
                        matched = true;
                        break;
                    }
                    Some(false) => {}
                    None => undecided = true,
                }
            }
            if matched {
                for stmt in &arm.body {
                    if stmt.eval_value(context) == ControlFlow::Break {
                        return ControlFlow::Break;
                    }
                }
                return ControlFlow::Continue;
            }
            if undecided {
                context.function_indeterminate = true;
                return ControlFlow::Continue;
            }
        }
        for stmt in &self.default {
            if stmt.eval_value(context) == ControlFlow::Break {
                return ControlFlow::Break;
            }
        }
        ControlFlow::Continue
    }

    pub fn eval_assign(
        &self,
        context: &mut Context,
        assign_table: &mut AssignTable,
        assign_context: AssignContext,
        base_tables: &[&AssignTable],
    ) {
        // Detach `refernced` before borrowing `assign_table` for base_tables.
        let mut prev_referenced = std::mem::take(&mut assign_table.refernced);

        let base_tables = if assign_table.table.is_empty() {
            Cow::Borrowed(base_tables)
        } else {
            let mut bt = base_tables.to_vec();
            bt.push(assign_table);
            Cow::Owned(bt)
        };

        // `refernced` is rotated through branches so reads accumulate
        // across the whole case, not just within one arm.
        let n_branches = self.arms.len() + 1;
        let mut branch_tables: Vec<AssignTable> = Vec::with_capacity(n_branches);
        for arm in &self.arms {
            let mut t = AssignTable::new(context);
            t.refernced = prev_referenced;
            for s in &arm.body {
                s.eval_assign(context, &mut t, assign_context, &base_tables);
            }
            prev_referenced = std::mem::take(&mut t.refernced);
            branch_tables.push(t);
        }
        let mut default_table = AssignTable::new(context);
        default_table.refernced = prev_referenced;
        for s in &self.default {
            s.eval_assign(context, &mut default_table, assign_context, &base_tables);
        }
        let final_referenced = std::mem::take(&mut default_table.refernced);
        branch_tables.push(default_table);

        if assign_context.is_comb() && !has_cond_type(&self.token) {
            let refs: Vec<&AssignTable> = branch_tables.iter().collect();
            AssignTable::check_uncoverd_n_way(context, &refs, &base_tables);
        }

        let mut acc = branch_tables.pop().expect("default_table");
        for mut t in branch_tables.into_iter().rev() {
            t.merge_by_or(&mut acc);
            acc = t;
        }
        assign_table.merge_by_or(&mut acc);
        assign_table.refernced = final_referenced;
    }

    pub fn gather_ff(&self, context: &mut Context, table: &mut FfTable, decl: usize) {
        self.case_target.gather_ff(context, table, decl, None, true);
        for arm in &self.arms {
            for p in &arm.patterns {
                p.for_each_expr(|e| e.gather_ff(context, table, decl, None, true));
            }
            for s in &arm.body {
                s.gather_ff(context, table, decl);
            }
        }
        for s in &self.default {
            s.gather_ff(context, table, decl);
        }
    }

    pub fn gather_ff_comb_assign(&self, context: &mut Context, table: &mut FfTable, decl: usize) {
        // `from_ff=false` so the scrutinee/pattern reads stay out of FF
        // classification while remaining visible to comb-vs-ff analyses.
        self.case_target
            .gather_ff(context, table, decl, None, false);
        for arm in &self.arms {
            for p in &arm.patterns {
                p.for_each_expr(|e| e.gather_ff(context, table, decl, None, false));
            }
            for s in &arm.body {
                s.gather_ff_comb_assign(context, table, decl);
            }
        }
        for s in &self.default {
            s.gather_ff_comb_assign(context, table, decl);
        }
    }

    pub fn set_instance(&mut self, instance: &InstanceIndex) {
        self.case_target.set_instance(instance);
        for arm in &mut self.arms {
            for p in &mut arm.patterns {
                p.for_each_expr_mut(|e| e.set_instance(instance));
            }
            for s in &mut arm.body {
                s.set_instance(instance);
            }
        }
        for s in &mut self.default {
            s.set_instance(instance);
        }
    }

    /// Expand back to a nested `if/else` chain for consumers that only
    /// understand `Statement::If`.
    pub fn lower_to_nested_if(&self) -> Vec<Statement> {
        let mut tail: Vec<Statement> = self.default.clone();
        for arm in self.arms.iter().rev() {
            let cond = arm_cond(&self.case_target, &arm.patterns);
            let if_stmt = IfStatement {
                cond,
                true_side: arm.body.clone(),
                false_side: std::mem::take(&mut tail),
                token: arm.token,
            };
            tail = vec![Statement::If(if_stmt)];
        }
        tail
    }

    /// One condition per arm (its patterns OR-combined against the case target),
    /// parallel to `self.arms` — for consumers that keep the arms flat.
    pub fn arm_conditions(&self) -> Vec<Expression> {
        self.arms
            .iter()
            .map(|arm| arm_cond(&self.case_target, &arm.patterns))
            .collect()
    }
}

/// OR-combine an arm's patterns into a single boolean expression.
fn arm_cond(target: &Expression, patterns: &[CasePattern]) -> Expression {
    let mut iter = patterns.iter();
    let first = iter
        .next()
        .expect("CaseArm must have at least one pattern")
        .lower_to_cond(target);
    iter.fold(first, |acc, p| {
        let next = p.lower_to_cond(target);
        let comptime = Box::new(Comptime::create_unknown(next.token_range()));
        Expression::Binary(Box::new(acc), Op::LogicOr, Box::new(next), comptime)
    })
}

impl fmt::Display for CaseStatement {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut ret = format!("case {} {{\n", self.case_target);
        for arm in &self.arms {
            let header = arm
                .patterns
                .iter()
                .map(|p| p.to_string())
                .collect::<Vec<_>>()
                .join(", ");
            let mut body = format!("{header}: {{\n");
            for s in &arm.body {
                let text = format!("{}\n", s);
                body.push_str(&indent_all_by(2, text));
            }
            body.push_str("}\n");
            ret.push_str(&indent_all_by(2, body));
        }
        if !self.default.is_empty() {
            let mut def = "default: {\n".to_string();
            for s in &self.default {
                let text = format!("{}\n", s);
                def.push_str(&indent_all_by(2, text));
            }
            def.push_str("}\n");
            ret.push_str(&indent_all_by(2, def));
        }
        ret.push('}');
        ret.fmt(f)
    }
}

impl fmt::Display for CasePattern {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CasePattern::Eq(e) => e.fmt(f),
            CasePattern::Range { lo, hi, inclusive } => {
                let op = if *inclusive { "..=" } else { ".." };
                write!(f, "{lo}{op}{hi}")
            }
        }
    }
}
