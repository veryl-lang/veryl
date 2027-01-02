use crate::analyzer_error::UnevaluableValueKind;
use crate::conv::Context;
use crate::ir::assign_table::{AssignContext, AssignTable};
use crate::ir::ff_table::FfTable;
use crate::ir::{
    AssignDestination, Comptime, Expression, Factor, HierVarRef, InstanceIndex, IrResult, Shape,
    Type, TypeKind, ValueVariant, VarPathSelect,
};
use crate::symbol::Affiliation;
use crate::value::Value;
use crate::{AnalyzerError, BigUint, ir_error};
use std::fmt;
use veryl_parser::resource_table::StrId;
use veryl_parser::token_range::TokenRange;

#[derive(Clone, Debug)]
pub struct Input(pub Expression);

impl fmt::Display for Input {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

#[derive(Clone, Debug)]
pub enum Output {
    /// Destinations in the calling scope.
    Local(Vec<AssignDestination>),
    /// A whole variable inside an instance (`$readmemh(path, u_dut.mem)`),
    /// resolved by the IR conversion once the instance tree exists.
    Hier(Box<HierVarRef>),
}

impl Output {
    pub fn local(&self) -> &[AssignDestination] {
        match self {
            Output::Local(x) => x,
            Output::Hier(_) => &[],
        }
    }
}

impl fmt::Display for Output {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let dst = match self {
            Output::Local(x) => x,
            Output::Hier(x) => {
                let path: Vec<String> = x.inst_path.iter().map(|x| x.to_string()).collect();
                return format!("{}.{}", path.join("."), x.var_path).fmt(f);
            }
        };
        let mut ret = String::new();

        if dst.len() == 1 {
            ret.push_str(&format!("{}", dst[0]));
        } else if !dst.is_empty() {
            ret.push_str(&format!("{{{}", dst[0]));
            for d in &dst[1..] {
                ret.push_str(&format!(", {}", d));
            }
            ret.push_str("}}");
        }

        ret.fmt(f)
    }
}

#[derive(Clone, Debug)]
pub struct SystemFunctionCall {
    pub kind: SystemFunctionKind,
    pub comptime: Comptime,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum AssertKind {
    Fatal,
    Continue,
}

impl AssertKind {
    pub fn as_str(&self) -> &'static str {
        match self {
            AssertKind::Fatal => "$assert",
            AssertKind::Continue => "$assert_continue",
        }
    }
}

#[derive(Clone, Debug)]
pub enum SystemFunctionKind {
    Bits(Input),
    /// `$size(x)` or `$size(x, dimension)`.
    Size(Input, Option<Input>),
    Clog2(Input),
    Onehot(Input),
    IsUnknown(Input),
    Readmemh(Input, Output),
    Display(Vec<Input>),
    Write(Vec<Input>),
    /// `$sformatf(format, args...)`: the formatted text as a `string`.
    Sformatf(Vec<Input>),
    /// `$sformat(output, format, args...)`: writes the formatted text to
    /// `output`.
    Sformat(Output, Vec<Input>),
    Assert {
        kind: AssertKind,
        cond: Input,
        args: Vec<Input>,
    },
    Finish,
    Signed(Input),
    Unsigned(Input),
}

impl SystemFunctionKind {
    pub fn eval_elaboration_const(&mut self, context: &Context) -> bool {
        match self {
            // IEEE 1800-2023 20.6.2/20.7: fixed-size type queries do not
            // evaluate their first argument. The optional dimension does.
            Self::Bits(_) => true,
            Self::Size(_, dimension) => dimension
                .as_mut()
                .is_none_or(|x| x.0.eval_elaboration_const(context)),
            Self::Clog2(x)
            | Self::Onehot(x)
            | Self::IsUnknown(x)
            | Self::Signed(x)
            | Self::Unsigned(x) => x.0.eval_elaboration_const(context),
            Self::Readmemh(..)
            | Self::Display(_)
            | Self::Write(_)
            | Self::Sformatf(_)
            | Self::Sformat(..)
            | Self::Assert { .. }
            | Self::Finish => false,
        }
    }

    fn return_type(&self) -> Type {
        match self {
            Self::Bits(_) | Self::Size(..) | Self::Clog2(_) => {
                // IEEE 1800-2023 20.6.2/20.7/20.8.1 return signed integers.
                // Use Bit like integer literals so known results remain
                // compatible with Veryl's u32/i32 types.
                let mut ret = Type::new(TypeKind::Bit);
                ret.set_concrete_width(Shape::new(vec![Some(32)]));
                ret.signed = true;
                ret
            }
            Self::Onehot(_) | Self::IsUnknown(_) => Type::new(TypeKind::Bit),
            Self::Signed(x) | Self::Unsigned(x) => {
                // Sign casts preserve the operand's width and state type.
                let mut ret = x.0.comptime().r#type.clone();
                ret.signed = matches!(self, Self::Signed(_));
                ret
            }
            Self::Sformatf(_) => Type::new(TypeKind::String),
            Self::Readmemh(..)
            | Self::Display(_)
            | Self::Write(_)
            | Self::Sformat(..)
            | Self::Assert { .. }
            | Self::Finish => Type::new(TypeKind::Void),
        }
    }
}

fn create_input(
    context: &mut Context,
    name: StrId,
    r#type: Option<Type>,
    arg: (Expression, Vec<VarPathSelect>, TokenRange),
) -> Input {
    let (mut expr, _, token) = arg;

    // eval_comptime is required for width propagation, not just the type check.
    let comptime = expr.eval_comptime(context, None);
    if let Some(r#type) = r#type
        && !r#type.compatible(comptime, context.in_generic)
    {
        context.insert_error(AnalyzerError::mismatch_function_arg(
            &name.to_string(),
            &comptime.r#type.to_string(),
            &token,
        ));
    }

    Input(expr)
}

/// The argument of a sign cast is self-determined, where an unbased unsized
/// literal is one bit. The cast's consumer must extend that bit, not refill.
fn create_sign_cast_input(context: &mut Context, mut expr: Expression) -> Input {
    expr.eval_comptime(context, Some(1));
    let comptime = expr.comptime_mut();
    if matches!(comptime.r#type.kind, TypeKind::Bit | TypeKind::Logic) {
        if comptime.r#type.total_width() == Some(0) {
            comptime
                .r#type
                .set_concrete_width(Shape::new(vec![Some(1)]));
        }
        if let ValueVariant::Numeric(value) = &mut comptime.value
            && value.width() == 0
        {
            *value = value.expand(1, false).into_owned();
        }
    }
    Input(expr)
}

fn create_output(
    context: &mut Context,
    name: StrId,
    r#type: Option<Type>,
    arg: (Expression, Vec<VarPathSelect>, TokenRange),
) -> Output {
    let (mut expr, dst, token) = arg;

    let dst: Vec<AssignDestination> = dst
        .into_iter()
        .filter_map(|x| x.to_assign_destination(context, false))
        .collect();

    if let Some(r#type) = r#type {
        let comptime = expr.eval_comptime(context, None);
        if !r#type.compatible(comptime, context.in_generic) {
            context.insert_error(AnalyzerError::mismatch_function_arg(
                &name.to_string(),
                &comptime.r#type.to_string(),
                &token,
            ));
        }
    }

    // `find_path` only sees the calling scope, so a hierarchical target has no
    // local destination; the expression form of the argument carries the
    // resolved instance path instead.  A part of the variable is not a target.
    if dst.is_empty()
        && let Expression::Term(factor) = &expr
        && let Factor::HierVariable(hier) = factor.as_ref()
        && hier.index.indices.is_empty()
        && hier.select.is_empty()
    {
        return Output::Hier(hier.clone());
    }

    Output::Local(dst)
}

impl SystemFunctionCall {
    pub fn new(
        context: &mut Context,
        name: StrId,
        mut args: Vec<(Expression, Vec<VarPathSelect>, TokenRange)>,
        token: TokenRange,
    ) -> IrResult<Self> {
        let mut comptime = Comptime::create_unknown(token);
        let function = name.to_string();

        let kind = match function.as_str() {
            "$bits" => {
                if args.len() != 1 {
                    context.insert_error(AnalyzerError::mismatch_function_arity(
                        "$bits",
                        1,
                        args.len(),
                        &token,
                    ));
                    return Err(ir_error!(token));
                }
                let arg0 = create_input(context, name, None, args.remove(0));
                comptime.is_const = true;
                SystemFunctionKind::Bits(arg0)
            }
            "$size" => {
                if args.is_empty() || args.len() > 2 {
                    context.insert_error(AnalyzerError::mismatch_function_arity(
                        "$size",
                        if args.is_empty() { 1 } else { 2 },
                        args.len(),
                        &token,
                    ));
                    return Err(ir_error!(token));
                }
                let arg1 =
                    (args.len() == 2).then(|| create_input(context, name, None, args.remove(1)));
                let arg0 = create_input(context, name, None, args.remove(0));
                comptime.is_const = true;
                SystemFunctionKind::Size(arg0, arg1)
            }
            "$clog2" => {
                if args.len() != 1 {
                    context.insert_error(AnalyzerError::mismatch_function_arity(
                        "$clog2",
                        1,
                        args.len(),
                        &token,
                    ));
                    return Err(ir_error!(token));
                }
                let arg0_type = {
                    let mut t = Type::new(TypeKind::Logic);
                    t.set_concrete_width(Shape::new(vec![Some(32)]));
                    t
                };
                let arg0 = create_input(context, name, Some(arg0_type), args.remove(0));
                // Function bodies are templates; const-ness is resolved per call.
                if !arg0.0.comptime().is_const && !context.is_affiliated(Affiliation::Function) {
                    context.insert_error(AnalyzerError::unevaluable_value(
                        UnevaluableValueKind::SystemFunctionArg("$clog2"),
                        &arg0.0.token_range(),
                    ));
                    return Err(ir_error!(token));
                }
                comptime.is_const = true;
                SystemFunctionKind::Clog2(arg0)
            }
            "$onehot" => {
                if args.len() != 1 {
                    context.insert_error(AnalyzerError::mismatch_function_arity(
                        "$onehot",
                        1,
                        args.len(),
                        &token,
                    ));
                    return Err(ir_error!(token));
                }
                let arg0_type = {
                    let mut t = Type::new(TypeKind::Logic);
                    t.set_concrete_width(Shape::new(vec![Some(32)]));
                    t
                };
                let arg0 = create_input(context, name, Some(arg0_type), args.remove(0));
                if !arg0.0.comptime().is_const && !context.is_affiliated(Affiliation::Function) {
                    context.insert_error(AnalyzerError::unevaluable_value(
                        UnevaluableValueKind::SystemFunctionArg("$onehot"),
                        &arg0.0.token_range(),
                    ));
                    return Err(ir_error!(token));
                }
                comptime.is_const = true;
                SystemFunctionKind::Onehot(arg0)
            }
            "$isunknown" => {
                if args.len() != 1 {
                    context.insert_error(AnalyzerError::mismatch_function_arity(
                        "$isunknown",
                        1,
                        args.len(),
                        &token,
                    ));
                    return Err(ir_error!(token));
                }
                // Not folded here: whether an x/z literal survives depends on
                // the 2-state or 4-state simulation that evaluates it.
                let arg0 = create_input(context, name, None, args.remove(0));
                SystemFunctionKind::IsUnknown(arg0)
            }
            "$readmemh" => {
                if args.len() != 2 {
                    context.insert_error(AnalyzerError::mismatch_function_arity(
                        "$readmemh",
                        2,
                        args.len(),
                        &token,
                    ));
                    return Err(ir_error!(token));
                }
                let arg0 = create_input(context, name, None, args.remove(0));
                let arg1 = create_output(context, name, None, args.remove(0));
                SystemFunctionKind::Readmemh(arg0, arg1)
            }
            "$display" => {
                let inputs: Vec<Input> = args
                    .into_iter()
                    .map(|arg| create_input(context, name, None, arg))
                    .collect();
                SystemFunctionKind::Display(inputs)
            }
            "$write" => {
                let inputs: Vec<Input> = args
                    .into_iter()
                    .map(|arg| create_input(context, name, None, arg))
                    .collect();
                SystemFunctionKind::Write(inputs)
            }
            "$sformatf" => {
                if args.is_empty() {
                    context.insert_error(AnalyzerError::mismatch_function_arity(
                        "$sformatf",
                        1,
                        0,
                        &token,
                    ));
                    return Err(ir_error!(token));
                }
                let inputs: Vec<Input> = args
                    .into_iter()
                    .map(|arg| create_input(context, name, None, arg))
                    .collect();
                SystemFunctionKind::Sformatf(inputs)
            }
            "$sformat" => {
                if args.len() < 2 {
                    context.insert_error(AnalyzerError::mismatch_function_arity(
                        "$sformat",
                        2,
                        args.len(),
                        &token,
                    ));
                    return Err(ir_error!(token));
                }
                let output = create_output(context, name, None, args.remove(0));
                let inputs: Vec<Input> = args
                    .into_iter()
                    .map(|arg| create_input(context, name, None, arg))
                    .collect();
                SystemFunctionKind::Sformat(output, inputs)
            }
            "$assert" | "$assert_continue" => {
                if args.is_empty() {
                    context.insert_error(AnalyzerError::mismatch_function_arity(
                        &name.to_string(),
                        1,
                        0,
                        &token,
                    ));
                    return Err(ir_error!(token));
                }
                let kind = if name.to_string() == "$assert_continue" {
                    AssertKind::Continue
                } else {
                    AssertKind::Fatal
                };
                let cond = create_input(context, name, None, args.remove(0));
                let args: Vec<Input> = args
                    .into_iter()
                    .map(|arg| create_input(context, name, None, arg))
                    .collect();
                SystemFunctionKind::Assert { kind, cond, args }
            }
            "$finish" => {
                if !args.is_empty() {
                    return Err(ir_error!(token));
                }
                comptime.is_const = true;
                SystemFunctionKind::Finish
            }
            "$signed" => {
                if args.len() != 1 {
                    return Err(ir_error!(token));
                }

                let arg0 = create_sign_cast_input(context, args.remove(0).0);
                comptime.is_const = arg0.0.comptime().is_const;
                comptime.clock_domain = arg0.0.comptime().clock_domain;
                SystemFunctionKind::Signed(arg0)
            }
            "$unsigned" => {
                if args.len() != 1 {
                    return Err(ir_error!(token));
                }

                let arg0 = create_sign_cast_input(context, args.remove(0).0);
                comptime.is_const = arg0.0.comptime().is_const;
                comptime.clock_domain = arg0.0.comptime().clock_domain;
                SystemFunctionKind::Unsigned(arg0)
            }
            _ => return Err(ir_error!(token)),
        };

        // Establish the return type before if-expression folding can replace
        // an unselected call with a constant of its type.
        comptime.r#type = kind.return_type();
        comptime.expr_context.signed = comptime.r#type.signed;
        Ok(SystemFunctionCall { kind, comptime })
    }

    pub fn eval_value(&self, context: &mut Context) -> Option<Value> {
        match &self.kind {
            // Both take the operand's TYPE, whatever its value variant is: an
            // unpacked-array variable has no single numeric value but its type
            // is fully sized.
            SystemFunctionKind::Bits(x) => {
                let mut expr = x.0.clone();
                let comptime = expr.eval_comptime(context, None);
                let value = match &comptime.value {
                    ValueVariant::Type(x) => x.total_bits(),
                    _ => comptime.r#type.total_bits(),
                };
                value.map(|x| Value::new(x as u64, 32, true))
            }
            SystemFunctionKind::Size(x, dimension) => {
                let dimension = match dimension {
                    Some(dimension) => {
                        let value = dimension.0.eval_value(context)?;
                        if value.is_xz() {
                            return None;
                        }
                        usize::try_from(value.payload().as_ref()).ok()?
                    }
                    None => 1,
                };
                let mut expr = x.0.clone();
                let comptime = expr.eval_comptime(context, None);
                let value = match &comptime.value {
                    ValueVariant::Type(x) => x.dimension(dimension),
                    _ => comptime.r#type.dimension(dimension),
                };
                value.map(|x| Value::new(x as u64, 32, true))
            }
            SystemFunctionKind::Clog2(x) => {
                let value = x.0.eval_value(context)?;
                if value.is_xz() {
                    return Some(Value::new_x(32, true));
                }
                let value = value.payload();
                let ret = if value.as_ref() == &BigUint::from(0u32) {
                    BigUint::from(0u32)
                } else {
                    value.as_ref() - BigUint::from(1u32)
                };
                Some(Value::new(ret.bits(), 32, true))
            }
            SystemFunctionKind::Onehot(x) => {
                let value = x.0.eval_value(context)?;
                if value.is_xz() {
                    return Some(Value::new_x(1, false));
                }
                let ret = value.payload().count_ones() == 1;
                Some(Value::new(ret.into(), 1, false))
            }
            SystemFunctionKind::IsUnknown(x) => {
                let value = x.0.eval_value(context)?;
                Some(Value::new(value.is_xz().into(), 1, false))
            }
            SystemFunctionKind::Readmemh(_, _) => None,
            SystemFunctionKind::Display(_) => None,
            SystemFunctionKind::Write(_) => None,
            SystemFunctionKind::Sformatf(_) => None,
            SystemFunctionKind::Sformat(..) => None,
            SystemFunctionKind::Assert { .. } => None,
            SystemFunctionKind::Finish => None,
            SystemFunctionKind::Signed(x) | SystemFunctionKind::Unsigned(x) => {
                let mut ret = x.0.eval_value(context)?;
                ret.set_signed(self.comptime.r#type.signed);
                Some(ret)
            }
        }
    }

    pub fn eval_comptime(&self, context: &mut Context) -> Comptime {
        let value = self.eval_value(context);
        match &self.kind {
            SystemFunctionKind::Bits(_)
            | SystemFunctionKind::Size(..)
            | SystemFunctionKind::Clog2(_)
            | SystemFunctionKind::Onehot(_)
            | SystemFunctionKind::IsUnknown(_) => {
                let mut ret = self.comptime.clone();
                if let Some(x) = value {
                    ret.value = ValueVariant::Numeric(x);
                }
                ret
            }
            SystemFunctionKind::Readmemh(_, _) => self.comptime.clone(),
            SystemFunctionKind::Display(_) => self.comptime.clone(),
            SystemFunctionKind::Write(_) => self.comptime.clone(),
            SystemFunctionKind::Sformatf(_) => self.comptime.clone(),
            SystemFunctionKind::Sformat(..) => self.comptime.clone(),
            SystemFunctionKind::Assert { .. } => self.comptime.clone(),
            SystemFunctionKind::Finish => self.comptime.clone(),
            SystemFunctionKind::Signed(_) | SystemFunctionKind::Unsigned(_) => {
                let mut ret = self.comptime.clone();
                if let Some(x) = value {
                    ret.value = ValueVariant::Numeric(x);
                }
                ret
            }
        }
    }

    pub fn eval_assign(
        &self,
        context: &mut Context,
        assign_table: &mut AssignTable,
        assign_context: AssignContext,
    ) {
        if let SystemFunctionKind::Readmemh(_, x) | SystemFunctionKind::Sformat(x, _) = &self.kind {
            for x in x.local() {
                x.eval_assign(context, assign_table, assign_context);
            }
        }
    }
}

impl fmt::Display for SystemFunctionCall {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.kind {
            SystemFunctionKind::Bits(x) => format!("$bits({x})").fmt(f),
            SystemFunctionKind::Size(x, None) => format!("$size({x})").fmt(f),
            SystemFunctionKind::Size(x, Some(y)) => format!("$size({x}, {y})").fmt(f),
            SystemFunctionKind::Clog2(x) => format!("$clog2({x})").fmt(f),
            SystemFunctionKind::Onehot(x) => format!("$onehot({x})").fmt(f),
            SystemFunctionKind::IsUnknown(x) => format!("$isunknown({x})").fmt(f),
            SystemFunctionKind::Readmemh(x, y) => format!("$readmemh({x}, {y})").fmt(f),
            SystemFunctionKind::Display(args) => {
                let args_str: Vec<_> = args.iter().map(|a| format!("{a}")).collect();
                format!("$display({})", args_str.join(", ")).fmt(f)
            }
            SystemFunctionKind::Write(args) => {
                let args_str: Vec<_> = args.iter().map(|a| format!("{a}")).collect();
                format!("$write({})", args_str.join(", ")).fmt(f)
            }
            SystemFunctionKind::Sformatf(args) => {
                let args_str: Vec<_> = args.iter().map(|a| format!("{a}")).collect();
                format!("$sformatf({})", args_str.join(", ")).fmt(f)
            }
            SystemFunctionKind::Sformat(output, args) => {
                let args_str: Vec<_> = args.iter().map(|a| format!("{a}")).collect();
                format!("$sformat({output}, {})", args_str.join(", ")).fmt(f)
            }
            SystemFunctionKind::Assert { kind, cond, args } => {
                let name = kind.as_str();
                if args.is_empty() {
                    format!("{name}({cond})").fmt(f)
                } else {
                    let args_str: Vec<_> = args.iter().map(|a| format!("{a}")).collect();
                    format!("{name}({cond}, {})", args_str.join(", ")).fmt(f)
                }
            }
            SystemFunctionKind::Finish => "$finish()".fmt(f),
            SystemFunctionKind::Signed(x) => format!("$signed({x})").fmt(f),
            SystemFunctionKind::Unsigned(x) => format!("$unsigned({x})").fmt(f),
        }
    }
}

impl SystemFunctionCall {
    pub fn set_instance(&mut self, instance: &InstanceIndex) {
        match &mut self.kind {
            SystemFunctionKind::Bits(x)
            | SystemFunctionKind::Clog2(x)
            | SystemFunctionKind::Onehot(x)
            | SystemFunctionKind::IsUnknown(x)
            | SystemFunctionKind::Signed(x)
            | SystemFunctionKind::Unsigned(x) => x.0.set_instance(instance),
            SystemFunctionKind::Size(x, dimension) => {
                x.0.set_instance(instance);
                if let Some(dimension) = dimension {
                    dimension.0.set_instance(instance);
                }
            }
            SystemFunctionKind::Readmemh(x, output) => {
                x.0.set_instance(instance);
                if let Output::Local(destinations) = output {
                    for destination in destinations {
                        destination.set_instance(instance);
                    }
                }
            }
            SystemFunctionKind::Display(args)
            | SystemFunctionKind::Write(args)
            | SystemFunctionKind::Sformatf(args) => {
                for arg in args {
                    arg.0.set_instance(instance);
                }
            }
            SystemFunctionKind::Sformat(output, args) => {
                if let Output::Local(destinations) = output {
                    for destination in destinations {
                        destination.set_instance(instance);
                    }
                }
                for arg in args {
                    arg.0.set_instance(instance);
                }
            }
            SystemFunctionKind::Assert { cond, args, .. } => {
                cond.0.set_instance(instance);
                for arg in args {
                    arg.0.set_instance(instance);
                }
            }
            SystemFunctionKind::Finish => {}
        }
    }

    pub fn gather_ff(
        &self,
        context: &mut Context,
        table: &mut FfTable,
        decl: usize,
        from_ff: bool,
    ) {
        let process_input = |input: &Input, context: &mut Context, table: &mut FfTable| {
            input.0.gather_ff(context, table, decl, None, from_ff);
        };
        match &self.kind {
            SystemFunctionKind::Bits(x)
            | SystemFunctionKind::Size(x, _)
            | SystemFunctionKind::Clog2(x)
            | SystemFunctionKind::Onehot(x)
            | SystemFunctionKind::IsUnknown(x)
            | SystemFunctionKind::Signed(x)
            | SystemFunctionKind::Unsigned(x) => {
                process_input(x, context, table);
            }
            SystemFunctionKind::Readmemh(_, _) => {
                // First arg is filename literal, second is output array
                // (written to, so handled via assignment, not reference).
            }
            SystemFunctionKind::Display(args)
            | SystemFunctionKind::Write(args)
            | SystemFunctionKind::Sformatf(args)
            | SystemFunctionKind::Sformat(_, args) => {
                for arg in args {
                    process_input(arg, context, table);
                }
            }
            SystemFunctionKind::Assert { cond, args, .. } => {
                process_input(cond, context, table);
                for arg in args {
                    process_input(arg, context, table);
                }
            }
            SystemFunctionKind::Finish => {}
        }
    }
}
