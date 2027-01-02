use crate::HashMap;
use crate::HashSet;
use crate::backend::ChunkArtifact;
use crate::ir::big_array::BigArrayFold;
use crate::ir::context::{Context, Conv};
use crate::ir::expression::{
    DynamicBitSelect, ExpressionContext, ProtoDynamicBitSelect, build_dynamic_write_select,
    build_linear_index_expr, inline_function_call,
};
use crate::ir::module::BitRange;
use crate::ir::partial_index::partial_index_base;
use crate::ir::string_type_utils::{self, ProtoText, Text};
use crate::ir::variable::{
    VarOffset, clip_select_to_width, native_bytes as calc_native_bytes, read_native_value,
    write_native_value,
};
use crate::ir::write_log::{
    event_write_log_push_static, event_write_log_push_wide_range, log_window_for_span,
    static_field_byte_span,
};
use crate::ir::{Expression, ProtoExpression, Value};
use crate::output_buffer;
use crate::sim_status::SimStatus;
use crate::simulator_error::SimulatorError;
use num_bigint::BigUint;
use std::collections::BTreeMap;
use std::sync::Arc;
use veryl_analyzer::conv::utils::eval_array_literal;
use veryl_analyzer::ir as air;
use veryl_analyzer::ir::{
    AssertKind, SystemFunctionInput, SystemFunctionKind, TypeKind, ValueVariant,
};
use veryl_analyzer::ir::{ControlFlow, FunctionCall, QueueOp, VarId};
use veryl_analyzer::value::{MaskCache, Value as AnalyzerValue, byte_value_to_string_lossy};
use veryl_parser::resource_table::StrId;
use veryl_parser::token_range::TokenRange;

/// Per-statement dependency: (input offsets, output offsets).
pub type StmtDep = (Vec<VarOffset>, Vec<VarOffset>);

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
) -> Result<Option<Vec<ProtoExpression>>, SimulatorError> {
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
            expressions.push(ProtoExpression::conv_for(context, &expr, target)?);
        }
        return Ok(Some(expressions));
    }

    let expr_context = (&comptime.expr_context).into();
    let expressions = values
        .iter()
        .map(|value| ProtoExpression::Value {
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
) -> Result<Option<Vec<ProtoExpression>>, SimulatorError> {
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
        if let Some(values) =
            super::expression::array_slice_elements(context, &array_expr.expr, Some(r#type))?
        {
            out.extend(values);
        } else {
            out.push(ProtoExpression::conv_for(
                context,
                &array_expr.expr,
                r#type,
            )?);
        }
    }
    Ok((out.len() == elements).then_some(out))
}

#[derive(Clone)]
pub enum ProtoStatementBlock {
    Interpreted(Vec<ProtoStatement>),
    Compiled(Arc<ChunkArtifact>),
}

#[derive(Clone)]
pub struct ProtoStatements(pub Vec<ProtoStatementBlock>);

impl ProtoStatements {
    pub(crate) fn to_statements(
        &self,
        ff_ptr: *mut u8,
        ff_len: usize,
        comb_ptr: *mut u8,
        comb_len: usize,
        use_4state: bool,
    ) -> Vec<Statement> {
        blocks_to_statements(&self.0, ff_ptr, ff_len, comb_ptr, comb_len, use_4state)
    }
}

/// Lower a run of blocks, so a caller that cuts an event at gate boundaries
/// can lower the pieces apart.
pub(crate) fn blocks_to_statements(
    blocks: &[ProtoStatementBlock],
    ff_ptr: *mut u8,
    ff_len: usize,
    comb_ptr: *mut u8,
    comb_len: usize,
    use_4state: bool,
) -> Vec<Statement> {
    let mut result = Vec::new();
    for block in blocks {
        match block {
            ProtoStatementBlock::Interpreted(proto) => {
                for s in proto {
                    result.push(unsafe {
                        s.apply_values_ptr(ff_ptr, ff_len, comb_ptr, comb_len, use_4state)
                    });
                }
            }
            ProtoStatementBlock::Compiled(artifact) => {
                // log_buf populated by `Ir::install_write_log_ptr` after
                // WriteLogBuffer allocation; null until then.
                result.push(Statement::Compiled(CompiledStmt {
                    artifact: Arc::clone(artifact),
                    ff: ff_ptr as *const u8,
                    comb: comb_ptr as *const u8,
                    log_buf: std::ptr::null_mut(),
                    ff_delta: 0,
                    outputs: None,
                }));
            }
        }
    }
    result
}

#[derive(Clone, Debug, Hash)]
pub struct ReadmemhElement {
    pub current: VarOffset,
    pub next_offset: Option<isize>,
}

/// A `@` directive in a `$readmemh` file moves the load position.
enum HexItem {
    Address(u64),
    Word(AnalyzerValue),
}

/// (current, next, native_bytes, use_4state) for one `$readmemh` word.
type ReadmemhSlot = (*mut u8, Option<*mut u8>, usize, bool);

#[derive(Clone)]
pub enum SystemFunctionCall {
    Display {
        format_str: String,
        args: Vec<Expression>,
    },
    Write {
        format_str: String,
        args: Vec<Expression>,
    },
    Readmemh {
        filename: Text,
        /// Shared because building the testbench program clones the statement.
        elements: Arc<[ReadmemhSlot]>,
        width: usize,
    },
    Assert {
        kind: AssertKind,
        condition: Expression,
        format_str: String,
        args: Vec<Expression>,
    },
    Finish,
}

#[derive(Clone)]
pub struct AssignDynamicStatement {
    pub dst_base_ptr: *mut u8,
    pub dst_stride: isize,
    pub dst_num_elements: usize,
    pub dst_index_expr: Expression,
    pub dst_width: usize,
    pub dst_native_bytes: usize,
    pub dst_use_4state: bool,
    pub select: Option<(usize, usize)>,
    pub dynamic_select: Option<DynamicBitSelect>,
    pub rhs_select: Option<(usize, usize)>,
    pub expr: Expression,
    /// Write-log push uses (`ff_log_base_current_offset` + `idx *
    /// dst_stride`) at runtime.  `ff_log_base_current_offset` is
    /// `dst_base.raw() - value_size` for the element-0 current slot.
    /// `None` outside the FF-2state-narrow emit gate (see
    /// `apply_values_ptr`).
    pub ff_log_base_current_offset: Option<u32>,
    /// `dst_base` is the FF current slot (packed, single-slot array). eval_step
    /// then skips the in-place write so another block's same-edge read stays
    /// read-OLD (NBA), not read-NEW; the write-log commit delivers the value.
    /// Unpacked (dst_base = next slot) keeps the store for multi-RMW forwarding.
    /// Mirrors AssignStatement::ff_is_packed.
    pub ff_is_packed: bool,
    /// Sign-extend the RHS to dst_width before the store (see
    /// ProtoExpression::store_sign_extend_from).
    pub rhs_sign_extend: bool,
}

#[derive(Clone, Debug, Hash)]
pub enum ProtoTbMethodKind {
    ClockNext {
        count: Option<ProtoExpression>,
        period: Option<ProtoExpression>,
    },
    ClockStart {
        max_cycles: Option<ProtoExpression>,
        period: Option<ProtoExpression>,
    },
    ResetAssert {
        clock: StrId,
        duration: Option<ProtoExpression>,
    },
    FileOpen {
        path: ProtoText,
        append: bool,
    },
    FileWrite {
        format_str: String,
        args: Vec<ProtoExpression>,
    },
    FileClose,
    FileFlush,
    Component {
        method: StrId,
        args: Vec<ProtoComponentArg>,
        /// Assignment form: destination variable for the return value.
        ret: Option<(VarId, RetWidthCheck)>,
    },
    RandomSeed {
        value: ProtoExpression,
    },
    RandomGet {
        width: u32,
        signed: bool,
        ret: Option<(VarId, RetWidthCheck)>,
    },
    RandomGetRange {
        min: ProtoExpression,
        max: ProtoExpression,
        width: u32,
        signed: bool,
        ret: Option<(VarId, RetWidthCheck)>,
    },
    RandomGetSeed {
        ret: Option<(VarId, RetWidthCheck)>,
    },
    /// `$tb::queue::<T, N>` methods. `width`/`signed`/`four_state` describe
    /// the element type, `capacity` is `N` (`0` for unbounded).
    Queue {
        op: QueueOp,
        value: Option<ProtoExpression>,
        width: u32,
        signed: bool,
        four_state: bool,
        capacity: u32,
        ret: Option<(VarId, RetWidthCheck)>,
    },
    /// `$tb::runtime_args` methods.
    RuntimeArg {
        name: ProtoText,
        op: ProtoRuntimeArgOp,
        ret: Option<(VarId, RetWidthCheck)>,
    },
}

impl ProtoTbMethodKind {
    /// The expressions the call evaluates.
    pub fn exprs(&self) -> Vec<&ProtoExpression> {
        match self {
            ProtoTbMethodKind::FileWrite { args, .. } => args.iter().collect(),
            ProtoTbMethodKind::ClockNext { count, period }
            | ProtoTbMethodKind::ClockStart {
                max_cycles: count,
                period,
            } => count.iter().chain(period).collect(),
            ProtoTbMethodKind::ResetAssert { duration, .. } => duration.iter().collect(),
            ProtoTbMethodKind::Component { args, .. } => {
                args.iter().flat_map(|a| a.exprs()).collect()
            }
            ProtoTbMethodKind::RandomSeed { value } => vec![value],
            ProtoTbMethodKind::Queue { value, .. } => value.iter().collect(),
            ProtoTbMethodKind::RandomGetRange { min, max, .. } => vec![min, max],
            ProtoTbMethodKind::FileOpen { path, .. } => vec![&path.0],
            ProtoTbMethodKind::RuntimeArg { name, op, .. } => {
                std::iter::once(&name.0).chain(op.default_expr()).collect()
            }
            ProtoTbMethodKind::FileClose
            | ProtoTbMethodKind::FileFlush
            | ProtoTbMethodKind::RandomGet { .. }
            | ProtoTbMethodKind::RandomGetSeed { .. } => vec![],
        }
    }
}

#[derive(Clone, Debug, Hash)]
pub enum ProtoRuntimeArgOp {
    Exists,
    GetInt(ProtoExpression),
    GetString(ProtoText),
}

/// Pointer-bound form of [`ProtoRuntimeArgOp`].
#[derive(Clone)]
pub enum RuntimeArgOp {
    Exists,
    GetInt(Expression),
    GetString(Text),
}

impl ProtoRuntimeArgOp {
    /// The expression of the default value, if any.
    pub fn default_expr(&self) -> Option<&ProtoExpression> {
        match self {
            ProtoRuntimeArgOp::Exists => None,
            ProtoRuntimeArgOp::GetInt(x) | ProtoRuntimeArgOp::GetString(ProtoText(x)) => Some(x),
        }
    }

    pub fn default_expr_mut(&mut self) -> Option<&mut ProtoExpression> {
        match self {
            ProtoRuntimeArgOp::Exists => None,
            ProtoRuntimeArgOp::GetInt(x) | ProtoRuntimeArgOp::GetString(ProtoText(x)) => Some(x),
        }
    }
}

/// How a component method's returned width is validated before it lands
/// in the destination variable.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RetWidthCheck {
    /// Direct assignment to a user variable: truncated to its width.
    Dst,
    /// Undeclared width into a hoist temporary: at most 64 bits.
    Max64,
    /// Declared width: the returned value must match exactly.
    Exact(u32),
}

/// Argument of a user-defined component method call: a string (a constant
/// or a runtime `string`) is passed as its text, anything else as its value.
#[derive(Clone, Debug, Hash)]
pub enum ProtoComponentArg {
    Text(ProtoText),
    Expr(ProtoExpression),
    Ref(Box<ProtoComponentRef>),
}

/// A reference argument of a component method call. It is lowered with the
/// variables it names, which `bind_component_refs` then turns into deferred
/// connections of the component, so they are remapped, protected and checked
/// like port connections.
#[derive(Clone, Debug, Hash)]
pub enum ProtoComponentRef {
    Unbound {
        /// `VRL_REF_*` kind.
        kind: u32,
        members: Vec<ProtoComponentRefMember>,
        token: TokenRange,
    },
    Bound {
        kind: u32,
        /// Indices into the component's connections, one per member.
        connects: Vec<u32>,
    },
}

/// One referenced variable of a [`ProtoComponentRef`].
#[derive(Clone, Debug, Hash)]
pub struct ProtoComponentRefMember {
    pub expr: ProtoExpression,
    /// The clock or reset variable, and its element, whose events fire the
    /// component.
    pub event_var: Option<(VarId, u32)>,
    pub desc: veryl_component_sys::PortDesc,
}

impl ProtoComponentArg {
    /// The expressions the argument reads.
    pub fn exprs(&self) -> Vec<&ProtoExpression> {
        match self {
            ProtoComponentArg::Text(ProtoText(e)) | ProtoComponentArg::Expr(e) => vec![e],
            ProtoComponentArg::Ref(r) => match r.as_ref() {
                ProtoComponentRef::Unbound { members, .. } => {
                    members.iter().map(|m| &m.expr).collect()
                }
                ProtoComponentRef::Bound { .. } => vec![],
            },
        }
    }

    pub fn exprs_mut(&mut self) -> Vec<&mut ProtoExpression> {
        match self {
            ProtoComponentArg::Text(ProtoText(e)) | ProtoComponentArg::Expr(e) => vec![e],
            ProtoComponentArg::Ref(r) => match r.as_mut() {
                ProtoComponentRef::Unbound { members, .. } => {
                    members.iter_mut().map(|m| &mut m.expr).collect()
                }
                ProtoComponentRef::Bound { .. } => vec![],
            },
        }
    }
}

#[derive(Clone)]
pub enum TbMethodKind {
    ClockNext {
        count: Option<Expression>,
        period: Option<Expression>,
    },
    ClockStart {
        max_cycles: Option<Expression>,
        period: Option<Expression>,
    },
    ResetAssert {
        clock: StrId,
        duration: Option<Expression>,
    },
    FileOpen {
        path: Text,
        append: bool,
    },
    FileWrite {
        format_str: String,
        args: Vec<Expression>,
    },
    FileClose,
    FileFlush,
    Component {
        method: StrId,
        args: Vec<ComponentArg>,
        ret: Option<(VarId, RetWidthCheck)>,
    },
    RandomSeed {
        value: Expression,
    },
    RandomGet {
        width: u32,
        signed: bool,
        ret: Option<(VarId, RetWidthCheck)>,
    },
    RandomGetRange {
        min: Expression,
        max: Expression,
        width: u32,
        signed: bool,
        ret: Option<(VarId, RetWidthCheck)>,
    },
    RandomGetSeed {
        ret: Option<(VarId, RetWidthCheck)>,
    },
    Queue {
        op: QueueOp,
        value: Option<Expression>,
        width: u32,
        signed: bool,
        four_state: bool,
        capacity: u32,
        ret: Option<(VarId, RetWidthCheck)>,
    },
    RuntimeArg {
        name: Text,
        op: RuntimeArgOp,
        ret: Option<(VarId, RetWidthCheck)>,
    },
}

/// Pointer-bound form of [`ProtoComponentArg`].
#[derive(Clone)]
pub enum ComponentArg {
    Text(Text),
    Expr(Expression),
    /// A bound [`ProtoComponentRef`].
    Ref {
        kind: u32,
        connects: Vec<u32>,
    },
}

#[derive(Clone)]
pub enum RuntimeForBound {
    Const(u64, bool),
    Dynamic(Box<Expression>, (usize, bool)),
}

// SAFETY: Same as Expression — raw pointers are used for memory access.
unsafe impl Send for RuntimeForBound {}

impl RuntimeForBound {
    /// The bound extended to 64 bits, and its `(width, signed)`.
    pub fn eval(&self, mask_cache: &mut MaskCache) -> (i64, (usize, bool)) {
        match self {
            RuntimeForBound::Const(v, signed) => (*v as i64, (64, *signed)),
            RuntimeForBound::Dynamic(expr, (width, signed)) => {
                let val = expr.eval(mask_cache);
                let raw = val.to_u64().unwrap_or(0);
                (extend_to_i64(raw, *width, *signed), (*width, *signed))
            }
        }
    }
}

#[derive(Clone)]
pub struct RuntimeForRange {
    pub start: RuntimeForBound,
    pub end: RuntimeForBound,
    pub inclusive: bool,
    pub step: u64,
    pub op: Option<air::Op>,
    pub reverse: bool,
}

#[derive(Clone)]
pub struct ForStatement {
    pub var_ptr: *mut u8,
    pub var_native_bytes: usize,
    pub var_use_4state: bool,
    pub var_width: usize,
    pub var_signed: bool,
    pub range: RuntimeForRange,
    pub body: Vec<Statement>,
    pub token: TokenRange,
}

#[derive(Clone)]
pub enum Statement {
    Assign(AssignStatement),
    AssignDynamic(AssignDynamicStatement),
    If(IfStatement),
    Case(CaseStatement),
    For(ForStatement),
    Break,
    /// `(artifact.func)(ff, comb, log_buf)` — `log_buf` filled in by
    /// `Ir::install_write_log_ptr`.
    Compiled(CompiledStmt),
    /// Consecutive `Compiled` chunks sharing the same `artifact`.
    CompiledBatch(CompiledBatchStmt),
    /// One class of a hierarchy template instance, run through its cells.
    HierClass(Box<crate::ir::hier_cells::HierClassRun>),
    SequentialBlock(Vec<Statement>),
    SystemFunctionCall(SystemFunctionCall),
    TbMethodCall {
        inst: StrId,
        method: TbMethodKind,
    },
}

#[derive(Clone)]
pub struct CompiledStmt {
    pub artifact: Arc<ChunkArtifact>,
    pub ff: *const u8,
    pub comb: *const u8,
    pub log_buf: *mut u8,
    /// FF byte delta passed to the chunk (4th `FuncPtr` arg) so it records
    /// absolute write-log offsets. 0 unless this is a relocated cache reuse.
    pub ff_delta: isize,
    /// Destination offsets the chunk writes, when the builder recorded them
    /// (testbench-body chunks).  `tb_dirty` classifies the chunk as
    /// comb-clean from these; `None` means unknown (conservatively dirty).
    pub outputs: Option<Arc<Vec<VarOffset>>>,
}

#[derive(Clone)]
pub struct CompiledBatchStmt {
    pub artifact: Arc<ChunkArtifact>,
    pub log_buf: *mut u8,
    /// `(ff, comb, ff_delta)` per batched instance.
    pub args: Vec<(*const u8, *const u8, isize)>,
}

// SAFETY: Raw pointers point into the owning Ir's exclusively-owned buffers.
// No cross-thread aliasing when each thread operates on a distinct Ir.
unsafe impl Send for Statement {}

/// Fill the `log_buf` slot in every nested `Compiled` / `CompiledBatch`.
/// Called once at end of `Ir::from_module` so emitted code can perform
/// inline log pushes via the 3rd `FuncPtr` argument.
pub fn patch_stmt_log_buf(s: &mut Statement, log_buf: *mut u8) {
    match s {
        Statement::Compiled(c) => {
            c.log_buf = log_buf;
        }
        Statement::CompiledBatch(c) => {
            c.log_buf = log_buf;
        }
        Statement::HierClass(c) => {
            c.log_buf = log_buf;
        }
        Statement::If(if_stmt) => {
            for s in &mut if_stmt.true_side {
                patch_stmt_log_buf(s, log_buf);
            }
            for s in &mut if_stmt.false_side {
                patch_stmt_log_buf(s, log_buf);
            }
        }
        Statement::Case(case_stmt) => {
            for arm in &mut case_stmt.arms {
                for s in &mut arm.body {
                    patch_stmt_log_buf(s, log_buf);
                }
            }
            for s in &mut case_stmt.default {
                patch_stmt_log_buf(s, log_buf);
            }
        }
        Statement::For(for_stmt) => {
            for s in &mut for_stmt.body {
                patch_stmt_log_buf(s, log_buf);
            }
        }
        Statement::SequentialBlock(body) => {
            for s in body {
                patch_stmt_log_buf(s, log_buf);
            }
        }
        Statement::Assign(_)
        | Statement::AssignDynamic(_)
        | Statement::Break
        | Statement::SystemFunctionCall(_)
        | Statement::TbMethodCall { .. } => {}
    }
}
unsafe impl Send for AssignStatement {}
unsafe impl Send for AssignDynamicStatement {}
unsafe impl Send for IfStatement {}
unsafe impl Send for ForStatement {}
unsafe impl Send for SystemFunctionCall {}

impl Statement {
    pub fn is_compiled(&self) -> bool {
        matches!(self, Statement::Compiled(_) | Statement::CompiledBatch(_))
    }

    pub fn eval_step(&self, mask_cache: &mut MaskCache, status: &mut SimStatus) -> ControlFlow {
        match self {
            Statement::Assign(x) => {
                x.eval_step(mask_cache);
                ControlFlow::Continue
            }
            Statement::AssignDynamic(x) => {
                x.eval_step(mask_cache);
                ControlFlow::Continue
            }
            Statement::If(x) => x.eval_step(mask_cache, status),
            Statement::Case(x) => x.eval_step(mask_cache, status),
            Statement::For(x) => {
                let r = &x.range;
                let (start, start_shape) = r.start.eval(mask_cache);
                let (end, end_shape) = r.end.eval(mask_cache);
                // The counter wraps as the emitted `int` does.
                let wrap = |v: i64| extend_to_i64(v as u64, x.var_width, x.var_signed);
                let reached = |i: i64, bound: i64, shape, ge: bool, inclusive: bool| {
                    for_bound_reached(i, x.var_width, x.var_signed, bound, shape, ge, inclusive)
                };
                let mut step_body = |i: i64| -> ControlFlow {
                    let val = Value::new(i as u64, x.var_width, x.var_signed);
                    unsafe {
                        write_native_value(x.var_ptr, x.var_native_bytes, x.var_use_4state, &val);
                    }
                    for s in &x.body {
                        if s.eval_step(mask_cache, status) == ControlFlow::Break {
                            return ControlFlow::Break;
                        }
                    }
                    ControlFlow::Continue
                };
                if r.reverse {
                    // Mirror the emitted SV `for (int i = hi - 1; i >= lo;
                    // i -= step)` (`hi` itself when inclusive).
                    let mut i = wrap(if r.inclusive {
                        end
                    } else {
                        end.wrapping_sub(1)
                    });
                    let step = r.step as i64;
                    while !reached(i, start, start_shape, true, false) {
                        if step_body(i) == ControlFlow::Break {
                            break;
                        }
                        i = wrap(i.wrapping_sub(step));
                    }
                } else if let Some(op) = &r.op {
                    let mut i = wrap(start);
                    while !reached(i, end, end_shape, false, r.inclusive) {
                        if step_body(i) == ControlFlow::Break {
                            break;
                        }
                        // Break out rather than hang, but report it: the emitted
                        // SystemVerilog loops here, so exiting quietly would let
                        // a broken design pass. Const bounds are caught earlier.
                        let next = op
                            .eval(i as u64 as usize, r.step as usize)
                            .map(|n| wrap(n as i64));
                        match next {
                            Some(n)
                                if !reached(i, n, (x.var_width, x.var_signed), false, false) =>
                            {
                                i = n
                            }
                            _ => {
                                status.record_fatal(format!(
                                    "for-loop step does not advance the loop variable (stuck at {i}) at {}:{}:{}",
                                    x.token.beg.source, x.token.beg.line, x.token.beg.column
                                ));
                                break;
                            }
                        }
                    }
                } else {
                    let mut i = wrap(start);
                    while !reached(i, end, end_shape, false, r.inclusive) {
                        if step_body(i) == ControlFlow::Break {
                            break;
                        }
                        i = wrap(i.wrapping_add(r.step as i64));
                    }
                }
                ControlFlow::Continue
            }
            Statement::Break => ControlFlow::Break,
            Statement::Compiled(c) => unsafe {
                (c.artifact.func)(c.ff, c.comb, c.log_buf, c.ff_delta);
                ControlFlow::Continue
            },
            Statement::CompiledBatch(c) => unsafe {
                let f = c.artifact.func;
                for &(ff, comb, ff_delta) in &c.args {
                    f(ff, comb, c.log_buf, ff_delta);
                }
                ControlFlow::Continue
            },
            Statement::HierClass(c) => unsafe {
                c.run();
                ControlFlow::Continue
            },
            Statement::SequentialBlock(body) => {
                for s in body {
                    if s.eval_step(mask_cache, status) == ControlFlow::Break {
                        return ControlFlow::Break;
                    }
                }
                ControlFlow::Continue
            }
            Statement::SystemFunctionCall(x) => {
                x.eval_step(mask_cache, status);
                ControlFlow::Continue
            }
            Statement::TbMethodCall { .. } => ControlFlow::Continue,
        }
    }

    pub fn gather_variable(&self, inputs: &mut Vec<*const u8>, outputs: &mut Vec<*const u8>) {
        match self {
            Statement::Assign(x) => x.gather_variable(inputs, outputs),
            Statement::AssignDynamic(x) => x.gather_variable(inputs, outputs),
            Statement::If(x) => x.gather_variable(inputs, outputs),
            Statement::Case(x) => x.gather_variable(inputs, outputs),
            Statement::For(x) => {
                for s in &x.body {
                    s.gather_variable(inputs, outputs);
                }
            }
            Statement::Compiled(_)
            | Statement::CompiledBatch(_)
            | Statement::HierClass(_)
            | Statement::Break => {}
            Statement::SequentialBlock(body) => {
                for s in body {
                    s.gather_variable(inputs, outputs);
                }
            }
            Statement::SystemFunctionCall(x) => x.gather_variable(inputs),
            Statement::TbMethodCall { .. } => (),
        }
    }
}

/// Turn every FF store in `stmts` into a plain store into the addressed slot.
///
/// An RTL store defers to the cycle write log: it pushes the value and lets
/// `ff_commit_from_log` deposit it once the event ends, which is what gives an
/// `always_ff` its next-value semantics.  A testbench store is a blocking
/// assignment made between events, where no log is installed and nothing would
/// apply one, so it writes the slot itself — the same way `$readmemh` preloads
/// memory.  Applied to `Event::Initial` / `Event::Final` only, where every FF
/// store comes from a testbench block.
pub(crate) fn make_ff_stores_direct(stmts: &mut [Statement]) {
    for stmt in stmts {
        match stmt {
            Statement::Assign(x) => {
                x.ff_log_offset = None;
                x.ff_is_packed = false;
            }
            Statement::AssignDynamic(x) => {
                x.ff_log_base_current_offset = None;
                x.ff_is_packed = false;
            }
            Statement::If(x) => {
                make_ff_stores_direct(&mut x.true_side);
                make_ff_stores_direct(&mut x.false_side);
            }
            Statement::Case(x) => {
                for arm in &mut x.arms {
                    make_ff_stores_direct(&mut arm.body);
                }
                make_ff_stores_direct(&mut x.default);
            }
            Statement::For(x) => make_ff_stores_direct(&mut x.body),
            Statement::SequentialBlock(body) => make_ff_stores_direct(body),
            // Compiled chunks carry the log convention in their emitted code;
            // `writes_ff` keeps a testbench event that stores into an FF off
            // the JIT path, so none reach here.
            Statement::Compiled(_)
            | Statement::CompiledBatch(_)
            | Statement::HierClass(_)
            | Statement::SystemFunctionCall(_)
            | Statement::Break
            | Statement::TbMethodCall { .. } => {}
        }
    }
}

pub fn format_assert_message(
    format_str: &str,
    args: &[Expression],
    mask_cache: &mut MaskCache,
) -> String {
    if format_str.is_empty() && args.is_empty() {
        return "assertion failed".to_string();
    }
    if format_str.is_empty() {
        let values: Vec<_> = args.iter().map(|e| e.eval(mask_cache)).collect();
        let parts: Vec<String> = values.iter().map(|v| v.format_hex()).collect();
        return parts.join(" ");
    }
    if args.is_empty() {
        return format_str.to_string();
    }
    let values: Vec<_> = args.iter().map(|e| e.eval(mask_cache)).collect();
    format_display_string(format_str, &values)
}

/// Ceiling on a `$display` field width: the digits come from a source
/// literal, so without one the padding is an allocation the user sizes by
/// typing.  The argument is still consumed, so later conversions keep theirs.
const MAX_FIELD_WIDTH: usize = 1 << 16;

/// Minimal form of a padded conversion: `%0h` drops the leading zeros the
/// default width pads with.  One digit always survives.
fn trim_leading_zeros(s: &str) -> String {
    let trimmed = s.trim_start_matches('0');
    if trimmed.is_empty() {
        "0".to_string()
    } else {
        trimmed.to_string()
    }
}

/// One `%[-][0][width]<conv>` conversion of a `$display` format string.
pub(crate) struct FormatSpec {
    pub left_justify: bool,
    /// A leading `0` is C's pad-with-zeros flag; `%0d` is its degenerate
    /// case, which Verilog reads as the minimal form.
    pub zero_pad: bool,
    pub width: Option<usize>,
    /// Index of the conversion character; `None` when the string ends
    /// before it.
    pub conv: Option<usize>,
}

/// Parses the conversion starting at the `%` at `chars[start]`. The width
/// belongs to the spec and has to be consumed with it: left in place, `%0d`
/// prints literally AND leaves its argument to the next conversion, sliding
/// every later one along.
pub(crate) fn parse_format_spec(chars: &[char], start: usize) -> FormatSpec {
    let mut j = start + 1;
    let left_justify = chars.get(j) == Some(&'-');
    if left_justify {
        j += 1;
    }
    let digits_start = j;
    while chars.get(j).is_some_and(|c| c.is_ascii_digit()) {
        j += 1;
    }
    let zero_pad = chars.get(digits_start) == Some(&'0');
    let width: Option<usize> = (j > digits_start).then(|| {
        chars[digits_start..j].iter().fold(0usize, |acc, c| {
            acc.saturating_mul(10)
                .saturating_add(c.to_digit(10).unwrap() as usize)
                .min(MAX_FIELD_WIDTH)
        })
    });
    FormatSpec {
        left_justify,
        zero_pad,
        width,
        conv: (j < chars.len()).then_some(j),
    }
}

/// Whether a conversion character consumes an argument.
pub(crate) fn format_conv_takes_arg(conv: char) -> bool {
    matches!(
        conv,
        'h' | 'H'
            | 'x'
            | 'X'
            | 'd'
            | 'D'
            | 'o'
            | 'O'
            | 'b'
            | 'B'
            | 'c'
            | 'C'
            | 's'
            | 'S'
            | crate::string_pool::HANDLE_SPEC
    )
}

pub(crate) fn format_display_string(format_str: &str, values: &[AnalyzerValue]) -> String {
    let chars: Vec<char> = format_str.chars().collect();
    let mut result = String::new();
    let mut arg_idx = 0;
    let mut i = 0;

    while i < chars.len() {
        if chars[i] != '%' {
            result.push(chars[i]);
            i += 1;
            continue;
        }
        let start = i;
        let FormatSpec {
            left_justify,
            zero_pad,
            width,
            conv,
        } = parse_format_spec(&chars, start);
        let Some(j) = conv else {
            result.extend(&chars[start..]);
            break;
        };
        let spec = chars[j];
        i = j + 1;

        let mut take = |f: &dyn Fn(&AnalyzerValue) -> String| -> String {
            let s = values.get(arg_idx).map(f).unwrap_or_default();
            arg_idx += 1;
            s
        };
        // No width at all keeps whatever each conversion pads to on its own.
        let minimal = width == Some(0);
        let mut body = match spec {
            '%' => {
                result.push('%');
                continue;
            }
            'h' | 'H' | 'x' | 'X' => take(&|v| v.format_hex()),
            'd' | 'D' => take(&|v| v.format_dec()),
            'o' | 'O' => take(&|v| v.format_oct()),
            'b' | 'B' => take(&|v| v.format_bin()),
            'c' | 'C' => take(&|v| ((v.payload_u64() & 0xFF) as u8 as char).to_string()),
            's' | 'S' => take(&byte_value_to_string_lossy),
            crate::string_pool::HANDLE_SPEC => take(&|v| crate::string_pool::text(v.payload_u64())),
            'm' | 'M' => "<hierarchy>".to_string(),
            't' | 'T' => "0".to_string(),
            _ => {
                result.extend(&chars[start..=j]);
                continue;
            }
        };
        if minimal && matches!(spec, 'h' | 'H' | 'x' | 'X' | 'o' | 'O' | 'b' | 'B') {
            body = trim_leading_zeros(&body);
        }
        if let Some(width) = width {
            let len = body.chars().count();
            if len < width {
                let count = width - len;
                let numeric = matches!(
                    spec,
                    'd' | 'D' | 'h' | 'H' | 'x' | 'X' | 'o' | 'O' | 'b' | 'B'
                );
                if left_justify {
                    body.push_str(&" ".repeat(count));
                } else if zero_pad && numeric {
                    // Behind the sign, as C pads: `%05d` of -7 is `-0007`.
                    let at = usize::from(body.starts_with('-'));
                    body.insert_str(at, &"0".repeat(count));
                } else {
                    body.insert_str(0, &" ".repeat(count));
                }
            }
        }
        result.push_str(&body);
    }
    result
}

/// Format a `$display`/`$write`-style argument list, shared with the
/// `$tb::file` write path so its output matches `$display`.
pub fn format_output(format_str: &str, values: &[AnalyzerValue]) -> String {
    if format_str.is_empty() {
        values
            .iter()
            .map(|v| v.format_hex())
            .collect::<Vec<_>>()
            .join(" ")
    } else if values.is_empty() {
        format_str.to_string()
    } else {
        format_display_string(format_str, values)
    }
}

/// The `newline` code of [`veryl_aot_sysfn_print`] that stands for `$finish`.
pub(crate) const AOT_SYSFN_FINISH: u32 = 2;

thread_local! {
    /// A `$finish` an AOT-C event ran, for the simulator to record once the
    /// event returns: the compiled code has no `SimStatus` to set.
    static AOT_FINISH: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Whether an AOT-C event ran `$finish` since the last call.
pub(crate) fn take_aot_finish() -> bool {
    AOT_FINISH.with(|f| f.replace(false))
}

/// Callback invoked by AOT-C event `.so` code for `$display` / `$write`.
/// Mirrors `SystemFunctionCall::{Display,Write}::eval_step` so emitted output is
/// byte-identical and flows through the same thread-local `output_buffer` (which
/// prevents interleaving across parallel tests).  `fmt`/`fmt_len` carry the Veryl
/// format-string bytes; `widths` carries `n` packed argument widths and `vals`
/// their payloads, `ceil(width / 64)` words per argument, least significant
/// first; `newline` is 1 for `$display`,
/// 0 for `$write`, and [`AOT_SYSFN_FINISH`] for an event's `$finish`, which
/// takes no format.  The pointer is handed to the `.so` via `veryl_set_sysfn_cb`
/// in `compile_source`.
///
/// # Safety
/// `fmt` must point to `fmt_len` readable bytes (or be null with `fmt_len` 0),
/// `widths` to `n` readable elements and `vals` to the words they describe (or
/// both null with `n` 0).  Emitted code always satisfies this.
pub unsafe extern "C" fn veryl_aot_sysfn_print(
    fmt: *const u8,
    fmt_len: usize,
    vals: *const u64,
    widths: *const u32,
    n: usize,
    newline: u32,
) {
    if newline == AOT_SYSFN_FINISH {
        if !output_buffer::muted() {
            AOT_FINISH.with(|f| f.set(true));
        }
        return;
    }
    let fmt = if fmt.is_null() || fmt_len == 0 {
        ""
    } else {
        let bytes = unsafe { std::slice::from_raw_parts(fmt, fmt_len) };
        std::str::from_utf8(bytes).unwrap_or("")
    };
    let values: Vec<AnalyzerValue> = if n == 0 || vals.is_null() || widths.is_null() {
        Vec::new()
    } else {
        let mut at = 0usize;
        (0..n)
            .map(|i| {
                // `widths[i]` packs the bit width (low 16 bits) with the
                // signedness flag (bit 16); see `emit_event_print`.  Signedness
                // changes %d/%s output, so it must match the interpreter's
                // eval() value.
                let packed = unsafe { *widths.add(i) } as usize;
                let width = packed & 0xffff;
                let signed = (packed >> 16) & 1 != 0;
                let nw = width.div_ceil(64).max(1);
                let words = unsafe { std::slice::from_raw_parts(vals.add(at), nw) };
                at += nw;
                if width <= 64 {
                    AnalyzerValue::new(words[0], width, signed)
                } else {
                    let digits: Vec<u32> = words
                        .iter()
                        .flat_map(|w| [*w as u32, (*w >> 32) as u32])
                        .collect();
                    AnalyzerValue::new_biguint(BigUint::new(digits), width, signed)
                }
            })
            .collect()
    };
    // Mirror eval_step's Display/Write formatting precisely.
    let output = if fmt.is_empty() {
        values
            .iter()
            .map(|v| v.format_hex())
            .collect::<Vec<_>>()
            .join(" ")
    } else if values.is_empty() {
        fmt.to_string()
    } else {
        format_display_string(fmt, &values)
    };
    if newline != 0 {
        output_buffer::println(&output);
    } else {
        output_buffer::print(&output);
    }
}

impl SystemFunctionCall {
    pub fn eval_step(&self, mask_cache: &mut MaskCache, status: &mut SimStatus) {
        if output_buffer::muted() {
            return;
        }
        match self {
            SystemFunctionCall::Display { format_str, args } => {
                let values: Vec<_> = args.iter().map(|e| e.eval(mask_cache)).collect();
                if format_str.is_empty() {
                    let parts: Vec<String> = values.iter().map(|v| v.format_hex()).collect();
                    output_buffer::println(&parts.join(" "));
                } else if values.is_empty() {
                    output_buffer::println(format_str);
                } else {
                    let output = format_display_string(format_str, &values);
                    output_buffer::println(&output);
                }
            }
            SystemFunctionCall::Write { format_str, args } => {
                let values: Vec<_> = args.iter().map(|e| e.eval(mask_cache)).collect();
                if format_str.is_empty() {
                    let parts: Vec<String> = values.iter().map(|v| v.format_hex()).collect();
                    output_buffer::print(&parts.join(" "));
                } else if values.is_empty() {
                    output_buffer::print(format_str);
                } else {
                    let output = format_display_string(format_str, &values);
                    output_buffer::print(&output);
                }
            }
            SystemFunctionCall::Readmemh {
                filename,
                elements,
                width,
            } => {
                let content = read_hex_file(&filename.eval(mask_cache));
                let mut i = 0usize;
                for_each_hex_item(&content, *width, |item| {
                    let value = match item {
                        HexItem::Address(a) => {
                            // An address too large for the host is past the end
                            // of any memory, so let the next word stop the load.
                            i = usize::try_from(a).unwrap_or(usize::MAX);
                            return true;
                        }
                        HexItem::Word(v) => v,
                    };
                    let Some(&(current, next, nb, use_4state)) = elements.get(i) else {
                        return false;
                    };
                    unsafe { write_native_value(current, nb, use_4state, &value) };
                    if let Some(next) = next {
                        unsafe { write_native_value(next, nb, use_4state, &value) };
                    }
                    i += 1;
                    true
                });
                // A waveform's gate hears about writes only through the log.
                crate::wave_dumper::note_direct_write();
            }
            SystemFunctionCall::Assert {
                kind,
                condition,
                format_str,
                args,
            } => {
                if !condition.eval(mask_cache).is_true() {
                    let msg = format_assert_message(format_str, args, mask_cache);
                    match kind {
                        AssertKind::Fatal => status.record_fatal(msg),
                        AssertKind::Continue => status.record_continue(msg),
                    }
                }
            }
            // `$finish` in an `initial` block is a testbench statement; here
            // it is in the design, and ends the run at the end of the cycle.
            SystemFunctionCall::Finish => status.record_finish(),
        }
    }

    pub fn gather_variable(&self, inputs: &mut Vec<*const u8>) {
        match self {
            SystemFunctionCall::Display { args, .. } | SystemFunctionCall::Write { args, .. } => {
                for e in args {
                    let mut dummy_outputs = vec![];
                    e.gather_variable(inputs, &mut dummy_outputs);
                }
            }
            SystemFunctionCall::Readmemh { filename, .. } => {
                let mut dummy_outputs = vec![];
                filename.0.gather_variable(inputs, &mut dummy_outputs);
            }
            SystemFunctionCall::Assert { condition, .. } => {
                let mut dummy_outputs = vec![];
                condition.gather_variable(inputs, &mut dummy_outputs);
            }
            SystemFunctionCall::Finish => {}
        }
    }
}

#[derive(Clone, Debug, Hash)]
pub enum ProtoSystemFunctionCall {
    Display {
        format_str: String,
        args: Vec<ProtoExpression>,
    },
    Write {
        format_str: String,
        args: Vec<ProtoExpression>,
    },
    Readmemh {
        filename: ProtoText,
        elements: Vec<ReadmemhElement>,
        width: usize,
        /// A target inside an instance.  Its offsets exist only once the
        /// instance tree is assembled, so `elements` and `width` stay empty
        /// until `resolve_hier_refs` fills them and clears this.
        hier: Option<Box<ProtoReadmemhHier>>,
    },
    Assert {
        kind: AssertKind,
        condition: ProtoExpression,
        format_str: String,
        args: Vec<ProtoExpression>,
    },
    Finish,
}

pub fn readmemh_elements(meta: &crate::ir::variable::VariableMeta) -> Vec<ReadmemhElement> {
    meta.elements
        .iter()
        .map(|elem| ReadmemhElement {
            current: elem.current,
            next_offset: if elem.is_ff() {
                Some(elem.next_offset)
            } else {
                None
            },
        })
        .collect()
}

/// `$readmemh(path, u_dut.mem)` before `resolve_hier_refs` finds the target.
#[derive(Clone, Debug)]
pub struct ProtoReadmemhHier {
    /// Instance names from the testbench down to the target's module.
    pub inst_path: Vec<StrId>,
    pub var_path: air::VarPath,
    pub token: TokenRange,
}

// `token` is a per-test source position, excluded as in `ProtoHierVariable`.
impl std::hash::Hash for ProtoReadmemhHier {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        let ProtoReadmemhHier {
            inst_path,
            var_path,
            token: _,
        } = self;
        inst_path.hash(state);
        var_path.hash(state);
    }
}

#[derive(Clone, Debug)]
pub struct ProtoAssignDynamicStatement {
    pub dst_base: VarOffset,
    pub dst_stride: isize,
    pub dst_num_elements: usize,
    pub dst_index_expr: ProtoExpression,
    pub dst_width: usize,
    pub select: Option<(usize, usize)>,
    pub dynamic_select: Option<Box<ProtoDynamicBitSelect>>,
    pub rhs_select: Option<(usize, usize)>,
    pub expr: ProtoExpression,
    /// Canonical (current) base byte offset for FF variables.
    pub dst_ff_current_base_offset: isize,
    /// See `ProtoAssignStatement::comb_direct`.  Reached here through
    /// `force_ff`, which puts every element of a runtime-indexed array in FF
    /// storage so the stride is uniform, comb-driven elements included.
    pub comb_direct: bool,
}

impl std::hash::Hash for ProtoAssignDynamicStatement {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        let ProtoAssignDynamicStatement {
            dst_base,
            dst_stride,
            dst_num_elements,
            dst_index_expr,
            dst_width,
            select,
            dynamic_select,
            rhs_select,
            expr,
            dst_ff_current_base_offset,
            comb_direct,
        } = self;
        dst_base.hash(state);
        dst_stride.hash(state);
        dst_num_elements.hash(state);
        dst_index_expr.hash(state);
        dst_width.hash(state);
        select.hash(state);
        dynamic_select.hash(state);
        rhs_select.hash(state);
        expr.hash(state);
        // See `ProtoAssignStatement`'s hash.
        if dst_base.is_ff() {
            dst_ff_current_base_offset.hash(state);
        }
        comb_direct.hash(state);
    }
}

/// Reused compiled block from a cached module instance.  Byte deltas
/// let the same compiled code run with adjusted ff/comb base pointers.
#[derive(Clone)]
pub struct CompiledBlockStatement {
    pub artifact: Arc<ChunkArtifact>,
    pub ff_delta_bytes: isize,
    pub comb_delta_bytes: isize,
    pub input_offsets: Vec<VarOffset>,
    pub output_offsets: Vec<VarOffset>,
    /// Canonical offsets for FF variables written by this block.
    pub ff_canonical_offsets: Vec<isize>,
    /// Per-statement (inputs, outputs) from the pre-JIT originals.
    /// `analyze_dependency` uses this for fine-grained DAG analysis to
    /// avoid false combinational loops from coarse lumping.  Shared for the
    /// same reason as `original_stmts`: it is one entry per original statement.
    pub stmt_deps: Arc<Vec<StmtDep>>,
    /// Pre-JIT originals, expanded by `analyze_dependency` when a
    /// CompiledBlock causes a false cycle.  Shared: a cached subtree that
    /// relocates by a zero delta hands the same list to every test rather than
    /// deep-cloning the whole tree per test (`backend::inst::relocate_entry`).
    pub original_stmts: Arc<Vec<ProtoStatement>>,
    /// Code shared by every instance of a hierarchy template: the block is
    /// never expanded back into its originals.
    pub shared: bool,
    /// Runs as the dirty-tracked cells of one template class instead of
    /// `artifact` (see `ir::hier_cells`).
    pub hier: Option<HierRef>,
}

#[derive(Clone)]
pub struct HierRef {
    pub(crate) cells: Arc<crate::ir::hier_cells::HierCells>,
    pub(crate) class: u32,
    /// The instance's partition in the dataflow cell layout; numbered once
    /// the comb list is final.
    pub(crate) partition: u32,
    /// This class block's index among the class runs of its module, which
    /// compiled code passes to name it.
    pub(crate) run: u32,
    /// The class's reads and writes, standing in for walking `original_stmts`.
    pub(crate) summary: Arc<crate::ir::hier::HierSummary>,
    /// The template's comb bytes in the reference instance's offsets.
    pub(crate) region: (isize, isize),
    /// The class's template statements at the template's own offsets, shared
    /// by every instance; `original_stmts` stays empty, since one shifted copy
    /// per instance would hold the template many times over.
    pub(crate) class_stmts: Arc<Vec<ProtoStatement>>,
}

impl CompiledBlockStatement {
    /// The statements this block executes, at this instance's offsets.
    pub fn originals(&self) -> std::borrow::Cow<'_, [ProtoStatement]> {
        match &self.hier {
            Some(h) => std::borrow::Cow::Owned(
                h.class_stmts
                    .iter()
                    .map(|s| {
                        let mut s = s.clone();
                        s.adjust_offsets(self.ff_delta_bytes, self.comb_delta_bytes);
                        s
                    })
                    .collect(),
            ),
            None => std::borrow::Cow::Borrowed(&self.original_stmts),
        }
    }

    /// The `i`th of `originals()`, made alone.
    pub fn original_at(&self, i: usize) -> ProtoStatement {
        match &self.hier {
            Some(h) => {
                let mut s = h.class_stmts[i].clone();
                s.adjust_offsets(self.ff_delta_bytes, self.comb_delta_bytes);
                s
            }
            None => self.original_stmts[i].clone(),
        }
    }

    pub fn has_originals(&self) -> bool {
        self.hier.is_some() || !self.original_stmts.is_empty()
    }

    /// `originals()` before they are moved to this instance, with the
    /// `(ff, comb)` delta that moves an offset they name: a walk that only
    /// collects offsets moves those instead of a copy of a whole class.
    pub fn unshifted_originals(&self) -> (&[ProtoStatement], isize, isize) {
        match &self.hier {
            Some(h) => (&h.class_stmts, self.ff_delta_bytes, self.comb_delta_bytes),
            None => (&self.original_stmts, 0, 0),
        }
    }
}

// `stmt_deps` and `original_stmts` are excluded from `Debug` and `Hash`: both are
// derived deterministically from the compiled statements, and `artifact`'s
// `content_fp` (a fingerprint of exactly those statements — see
// `try_compile_chunk`) already identifies them. Excluding them keeps the
// `Hash`-derived chunk / comb-list fingerprints from redundantly deep-walking
// the pre-JIT originals nested in every block, which dominated the per-test key
// cost. Sound because a matching `content_fp` implies matching `original_stmts`.
// The exhaustive destructure in each impl makes adding a codegen-affecting field
// a compile error here.
impl std::fmt::Debug for CompiledBlockStatement {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let CompiledBlockStatement {
            artifact,
            ff_delta_bytes,
            comb_delta_bytes,
            input_offsets,
            output_offsets,
            ff_canonical_offsets,
            stmt_deps: _,
            original_stmts: _,
            shared,
            hier,
        } = self;
        f.debug_struct("CompiledBlockStatement")
            .field("shared", shared)
            .field(
                "hier",
                &hier
                    .as_ref()
                    .map(|h| (h.cells.fingerprint, h.class, h.partition, h.run)),
            )
            .field("artifact", &hier.is_none().then_some(artifact))
            .field("ff_delta_bytes", ff_delta_bytes)
            .field("comb_delta_bytes", comb_delta_bytes)
            .field("input_offsets", input_offsets)
            .field("output_offsets", output_offsets)
            .field("ff_canonical_offsets", ff_canonical_offsets)
            .finish_non_exhaustive()
    }
}

impl std::hash::Hash for CompiledBlockStatement {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        let CompiledBlockStatement {
            artifact,
            ff_delta_bytes,
            comb_delta_bytes,
            input_offsets,
            output_offsets,
            ff_canonical_offsets,
            stmt_deps: _,
            original_stmts: _,
            shared,
            hier,
        } = self;
        shared.hash(state);
        hier.as_ref()
            .map(|h| (h.cells.fingerprint, h.class, h.partition, h.run))
            .hash(state);
        // A template class runs through its cells; its artifact's address
        // would only make the hash differ between runs.
        if hier.is_none() {
            artifact.hash(state);
        }
        ff_delta_bytes.hash(state);
        comb_delta_bytes.hash(state);
        input_offsets.hash(state);
        output_offsets.hash(state);
        ff_canonical_offsets.hash(state);
    }
}

#[derive(Clone, Debug, Hash)]
pub enum ProtoForBound {
    Const(u64, bool),
    Dynamic(ProtoExpression),
}

impl ProtoForBound {
    /// `(width, signed)` of the bound as the loop compares it.
    pub(crate) fn shape(&self) -> (usize, bool) {
        match self {
            ProtoForBound::Const(_, signed) => (64, *signed),
            ProtoForBound::Dynamic(e) => (e.width(), e.expr_context().signed),
        }
    }
}

/// The emitted SV compares `int i` with a bound of the bound's own type:
/// signed only when both are, otherwise as unsigned values of their widths.
pub(crate) fn for_bound_reached(
    i: i64,
    var_width: usize,
    var_signed: bool,
    bound: i64,
    (bound_width, bound_signed): (usize, bool),
    ge: bool,
    inclusive: bool,
) -> bool {
    use std::cmp::Ordering;
    let ord = if var_signed && bound_signed {
        i.cmp(&bound)
    } else {
        let mask = |w: usize| if w >= 64 { u64::MAX } else { (1u64 << w) - 1 };
        (i as u64 & mask(var_width)).cmp(&(bound as u64 & mask(bound_width)))
    };
    match (ge, inclusive) {
        (false, false) => ord != Ordering::Less,
        (false, true) => ord == Ordering::Greater,
        (true, _) => ord == Ordering::Less,
    }
}

pub(crate) fn extend_to_i64(v: u64, width: usize, signed: bool) -> i64 {
    if width == 0 || width >= 64 {
        v as i64
    } else if signed {
        let sh = 64 - width;
        ((v << sh) as i64) >> sh
    } else {
        (v & ((1u64 << width) - 1)) as i64
    }
}

#[derive(Clone, Debug, Hash)]
pub enum ProtoForRange {
    Forward {
        start: ProtoForBound,
        end: ProtoForBound,
        inclusive: bool,
        step: u64,
    },
    Reverse {
        start: ProtoForBound,
        end: ProtoForBound,
        inclusive: bool,
        step: u64,
    },
    Stepped {
        start: ProtoForBound,
        end: ProtoForBound,
        inclusive: bool,
        step: u64,
        op: air::Op,
    },
}

impl ProtoForRange {
    /// The dynamic (runtime) start/end bound expressions, if any; the
    /// variables they read are inputs of the enclosing statement.
    pub(crate) fn dynamic_bounds(&self) -> impl Iterator<Item = &ProtoExpression> {
        let (s, e) = match self {
            ProtoForRange::Forward { start, end, .. }
            | ProtoForRange::Reverse { start, end, .. }
            | ProtoForRange::Stepped { start, end, .. } => (start, end),
        };
        [s, e].into_iter().filter_map(|b| match b {
            ProtoForBound::Dynamic(e) => Some(e),
            ProtoForBound::Const(..) => None,
        })
    }
}

impl ProtoForBound {
    pub fn as_const(&self) -> Option<u64> {
        match self {
            ProtoForBound::Const(v, _) => Some(*v),
            ProtoForBound::Dynamic(_) => None,
        }
    }
}

#[derive(Clone)]
pub struct ProtoForStatement {
    pub var_offset: VarOffset,
    pub var_width: usize,
    pub var_native_bytes: usize,
    pub var_signed: bool,
    pub range: ProtoForRange,
    pub body: Vec<ProtoStatement>,
    pub token: TokenRange,
}

// `token` is excluded from `Debug` and `Hash` as in `ProtoAssignStatement`.
impl std::fmt::Debug for ProtoForStatement {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let ProtoForStatement {
            var_offset,
            var_width,
            var_native_bytes,
            var_signed,
            range,
            body,
            token: _,
        } = self;
        f.debug_struct("ProtoForStatement")
            .field("var_offset", var_offset)
            .field("var_width", var_width)
            .field("var_native_bytes", var_native_bytes)
            .field("var_signed", var_signed)
            .field("range", range)
            .field("body", body)
            .finish()
    }
}

impl std::hash::Hash for ProtoForStatement {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        let ProtoForStatement {
            var_offset,
            var_width,
            var_native_bytes,
            var_signed,
            range,
            body,
            token: _,
        } = self;
        var_offset.hash(state);
        var_width.hash(state);
        var_native_bytes.hash(state);
        var_signed.hash(state);
        range.hash(state);
        body.hash(state);
    }
}

/// The variants few statements use are boxed to keep the common ones small.
#[derive(Clone, Debug, Hash)]
pub enum ProtoStatement {
    Assign(ProtoAssignStatement),
    AssignDynamic(Box<ProtoAssignDynamicStatement>),
    If(ProtoIfStatement),
    Case(ProtoCaseStatement),
    For(Box<ProtoForStatement>),
    Break,
    SystemFunctionCall(ProtoSystemFunctionCall),
    CompiledBlock(CompiledBlockStatement),
    /// Sequential statement group (always_comb / inlined function body).
    /// Dependency analysis sees only external I/O; internal variables are hidden.
    SequentialBlock(Vec<ProtoStatement>),
    TbMethodCall {
        inst: StrId,
        method: ProtoTbMethodKind,
    },
    /// Testbench write into a child instance (`dut.u_core.mem[0] = x`), still
    /// naming its target by path. `resolve_hier_refs` rewrites it into a plain
    /// `Assign` once the instance tree gives the path an offset, so no later
    /// stage ever sees this — the write-side twin of
    /// `ProtoExpression::HierVariable`.
    HierAssign(Box<ProtoHierAssign>),
    /// One template instance's statements of one clock or reset event, kept
    /// whole from its conversion until `expand_hier_events` lays them out.
    HierEvents(Box<ProtoHierEvents>),
}

#[derive(Clone, Debug, Hash)]
pub struct ProtoHierEvents {
    /// The template's statements in the reference instance's coordinates,
    /// shared by every instance.
    pub(crate) stmts: Arc<Vec<ProtoStatement>>,
    pub(crate) ff_delta: isize,
    pub(crate) comb_delta: isize,
    /// Port storage the instance reads from its parent instead, in the
    /// instance's coordinates (see `clock_reset_inputs`).
    pub(crate) inputs: Vec<(VarOffset, VarOffset)>,
    /// `inputs` already name its template's boundary: an enclosing template
    /// only redirects them (see `hier::read_from_parent`).
    pub(crate) at_boundary: bool,
}

impl ProtoHierEvents {
    pub(crate) fn expand(&self) -> Vec<ProtoStatement> {
        let map: HashMap<VarOffset, VarOffset> = self.inputs.iter().copied().collect();
        self.stmts
            .iter()
            .map(|s| {
                let mut s = s.clone();
                s.adjust_offsets(self.ff_delta, self.comb_delta);
                if !map.is_empty() {
                    s.remap_offsets(&map);
                }
                s
            })
            .collect()
    }
}

/// `stmts` with every template node laid out, for a pass that only reads
/// them; borrowed when there is none.
pub(crate) fn flat_stmts(stmts: &[ProtoStatement]) -> std::borrow::Cow<'_, [ProtoStatement]> {
    if !stmts
        .iter()
        .any(|s| matches!(s, ProtoStatement::HierEvents(_)))
    {
        return std::borrow::Cow::Borrowed(stmts);
    }
    let mut flat = Vec::with_capacity(stmts.len());
    for s in stmts {
        match s {
            ProtoStatement::HierEvents(h) => flat.extend(h.expand()),
            other => flat.push(other.clone()),
        }
    }
    std::borrow::Cow::Owned(flat)
}

/// `events` with every template node laid out, for a pass that only reads
/// them; borrowed when there is none.
pub(crate) fn flat_events(
    events: &HashMap<crate::ir::Event, Vec<ProtoStatement>>,
) -> std::borrow::Cow<'_, HashMap<crate::ir::Event, Vec<ProtoStatement>>> {
    let any = events
        .values()
        .flatten()
        .any(|s| matches!(s, ProtoStatement::HierEvents(_)));
    if !any {
        return std::borrow::Cow::Borrowed(events);
    }
    let mut flat = events.clone();
    expand_hier_events(&mut flat);
    std::borrow::Cow::Owned(flat)
}

/// Lay one event's template nodes out in place, moving each gate's range of
/// top-level statements with the statements it covers.  A gate never splits
/// a node, so its ends map exactly.
pub(crate) fn expand_gated(
    stmts: &mut Vec<ProtoStatement>,
    gates: &mut [crate::ir::opt::event_gate::EventGate],
) {
    if !stmts
        .iter()
        .any(|s| matches!(s, ProtoStatement::HierEvents(_)))
    {
        return;
    }
    let taken = std::mem::take(stmts);
    let mut at = Vec::with_capacity(taken.len() + 1);
    for s in taken {
        at.push(stmts.len());
        match s {
            ProtoStatement::HierEvents(h) => stmts.extend(h.expand()),
            other => stmts.push(other),
        }
    }
    at.push(stmts.len());
    for g in gates {
        g.lo = at[g.lo];
        g.hi = at[g.hi];
    }
}

/// Lay every template instance's event statements out in place.
pub(crate) fn expand_hier_events(events: &mut HashMap<crate::ir::Event, Vec<ProtoStatement>>) {
    for stmts in events.values_mut() {
        if !stmts
            .iter()
            .any(|s| matches!(s, ProtoStatement::HierEvents(_)))
        {
            continue;
        }
        let taken = std::mem::take(stmts);
        for s in taken {
            match s {
                ProtoStatement::HierEvents(h) => stmts.extend(h.expand()),
                other => stmts.push(other),
            }
        }
    }
}

#[derive(Clone, Debug)]
pub struct ProtoHierAssign {
    /// Instance names from the referencing module down to the target module.
    pub inst_path: Vec<StrId>,
    /// Variable path within the target module.
    pub var_path: air::VarPath,
    pub index: air::VarIndex,
    pub select: air::VarSelect,
    pub expr: ProtoExpression,
    pub token: TokenRange,
}

// `VarIndex` / `VarSelect` are not `Hash`, and this node never reaches the
// hashed artifacts anyway: `resolve_hier_refs` replaces it with an `Assign`
// before any chunk is fingerprinted. Hash what identifies the target so the
// impl stays honest if that ever changes.
impl std::hash::Hash for ProtoHierAssign {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        let ProtoHierAssign {
            inst_path,
            var_path,
            index: _,
            select: _,
            expr,
            token: _,
        } = self;
        inst_path.hash(state);
        var_path.hash(state);
        expr.hash(state);
    }
}

impl ProtoStatement {
    /// Statements in this tree, itself included.
    pub(crate) fn statement_mass(&self) -> usize {
        let kids: usize = match self {
            ProtoStatement::If(x) => x
                .true_side
                .iter()
                .chain(x.false_side.iter())
                .map(ProtoStatement::statement_mass)
                .sum(),
            ProtoStatement::Case(c) => c
                .arms
                .iter()
                .flat_map(|a| a.body.iter())
                .chain(c.default.iter())
                .map(ProtoStatement::statement_mass)
                .sum(),
            ProtoStatement::For(f) => f.body.iter().map(ProtoStatement::statement_mass).sum(),
            ProtoStatement::SequentialBlock(b) => {
                b.iter().map(ProtoStatement::statement_mass).sum()
            }
            ProtoStatement::CompiledBlock(cb) => match &cb.hier {
                Some(h) => h.summary.mass,
                None => cb
                    .original_stmts
                    .iter()
                    .map(ProtoStatement::statement_mass)
                    .sum(),
            },
            ProtoStatement::HierEvents(h) => {
                h.stmts.iter().map(ProtoStatement::statement_mass).sum()
            }
            _ => 0,
        };
        1 + kids
    }

    /// True when the statement stores into FF storage.
    ///
    /// The JIT path skips a testbench event on this: its FF stores are
    /// direct (see [`make_ff_stores_direct`]), which a compiled chunk cannot
    /// express — its emitted code pushes into the cycle write log.
    pub(crate) fn writes_ff(&self) -> bool {
        match self {
            ProtoStatement::Assign(x) => x.dst.is_ff(),
            ProtoStatement::AssignDynamic(x) => x.dst_base.is_ff(),
            ProtoStatement::If(x) => x
                .true_side
                .iter()
                .chain(x.false_side.iter())
                .any(Self::writes_ff),
            ProtoStatement::Case(x) => x
                .arms
                .iter()
                .flat_map(|arm| arm.body.iter())
                .chain(x.default.iter())
                .any(Self::writes_ff),
            ProtoStatement::For(x) => x.body.iter().any(Self::writes_ff),
            ProtoStatement::SequentialBlock(body) => body.iter().any(Self::writes_ff),
            ProtoStatement::CompiledBlock(x) => x.output_offsets.iter().any(|o| o.is_ff()),
            // `$readmemh` stores into the FF slots directly already.
            ProtoStatement::SystemFunctionCall(_)
            | ProtoStatement::Break
            | ProtoStatement::TbMethodCall { .. } => false,
            ProtoStatement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            ProtoStatement::HierEvents(_) => {
                unreachable!("template events are expanded by expand_hier_events")
            }
        }
    }

    /// Adjust all embedded byte offsets by the given deltas.
    /// FF offsets are shifted by `ff_delta`, comb offsets by `comb_delta`.
    pub fn adjust_offsets(&mut self, ff_delta: isize, comb_delta: isize) {
        match self {
            ProtoStatement::Assign(x) => {
                x.dst = x.dst.adjust(ff_delta, comb_delta);
                if x.dst.is_ff() {
                    x.dst_ff_current_offset += ff_delta;
                }
                x.expr.adjust_offsets(ff_delta, comb_delta);
                if let Some(dyn_sel) = &mut x.dynamic_select {
                    dyn_sel.index_expr.adjust_offsets(ff_delta, comb_delta);
                }
            }
            ProtoStatement::AssignDynamic(x) => {
                x.dst_base = x.dst_base.adjust(ff_delta, comb_delta);
                if x.dst_base.is_ff() {
                    x.dst_ff_current_base_offset += ff_delta;
                }
                x.dst_index_expr.adjust_offsets(ff_delta, comb_delta);
                x.expr.adjust_offsets(ff_delta, comb_delta);
                if let Some(dyn_sel) = &mut x.dynamic_select {
                    dyn_sel.index_expr.adjust_offsets(ff_delta, comb_delta);
                }
            }
            ProtoStatement::If(x) => {
                if let Some(cond) = &mut x.cond {
                    cond.adjust_offsets(ff_delta, comb_delta);
                }
                for s in &mut x.true_side {
                    s.adjust_offsets(ff_delta, comb_delta);
                }
                for s in &mut x.false_side {
                    s.adjust_offsets(ff_delta, comb_delta);
                }
            }
            ProtoStatement::Case(x) => {
                for arm in &mut x.arms {
                    arm.cond.adjust_offsets(ff_delta, comb_delta);
                    for s in &mut arm.body {
                        s.adjust_offsets(ff_delta, comb_delta);
                    }
                }
                for s in &mut x.default {
                    s.adjust_offsets(ff_delta, comb_delta);
                }
            }
            ProtoStatement::SystemFunctionCall(x) => match x {
                ProtoSystemFunctionCall::Display { args, .. }
                | ProtoSystemFunctionCall::Write { args, .. } => {
                    for arg in args {
                        arg.adjust_offsets(ff_delta, comb_delta);
                    }
                }
                ProtoSystemFunctionCall::Readmemh {
                    filename, elements, ..
                } => {
                    filename.0.adjust_offsets(ff_delta, comb_delta);
                    for elem in elements {
                        elem.current = elem.current.adjust(ff_delta, comb_delta);
                        if let Some(next) = &mut elem.next_offset {
                            *next += if elem.current.is_ff() {
                                ff_delta
                            } else {
                                comb_delta
                            };
                        }
                    }
                }
                ProtoSystemFunctionCall::Assert {
                    condition, args, ..
                } => {
                    condition.adjust_offsets(ff_delta, comb_delta);
                    for arg in args {
                        arg.adjust_offsets(ff_delta, comb_delta);
                    }
                }
                ProtoSystemFunctionCall::Finish => {}
            },
            ProtoStatement::CompiledBlock(_) => {
                // CompiledBlocks use ff_delta_bytes/comb_delta_bytes at runtime.
                // Their original_stmts should be adjusted separately if needed.
            }
            ProtoStatement::For(x) => {
                x.var_offset = x.var_offset.adjust(ff_delta, comb_delta);
                let adjust_bound = |b: &mut ProtoForBound| {
                    if let ProtoForBound::Dynamic(expr) = b {
                        expr.adjust_offsets(ff_delta, comb_delta);
                    }
                };
                match &mut x.range {
                    ProtoForRange::Forward { start, end, .. }
                    | ProtoForRange::Reverse { start, end, .. }
                    | ProtoForRange::Stepped { start, end, .. } => {
                        adjust_bound(start);
                        adjust_bound(end);
                    }
                }
                for s in &mut x.body {
                    s.adjust_offsets(ff_delta, comb_delta);
                }
            }
            ProtoStatement::SequentialBlock(body) => {
                for s in body {
                    s.adjust_offsets(ff_delta, comb_delta);
                }
            }
            ProtoStatement::TbMethodCall { method, .. } => match method {
                ProtoTbMethodKind::ClockNext { count, period }
                | ProtoTbMethodKind::ClockStart {
                    max_cycles: count,
                    period,
                } => {
                    if let Some(c) = count {
                        c.adjust_offsets(ff_delta, comb_delta);
                    }
                    if let Some(p) = period {
                        p.adjust_offsets(ff_delta, comb_delta);
                    }
                }
                ProtoTbMethodKind::ResetAssert { duration, .. } => {
                    if let Some(d) = duration {
                        d.adjust_offsets(ff_delta, comb_delta);
                    }
                }
                ProtoTbMethodKind::FileWrite { args, .. } => {
                    for a in args {
                        a.adjust_offsets(ff_delta, comb_delta);
                    }
                }
                ProtoTbMethodKind::Component { args, .. } => {
                    for a in args {
                        for e in a.exprs_mut() {
                            e.adjust_offsets(ff_delta, comb_delta);
                        }
                    }
                }
                ProtoTbMethodKind::RandomSeed { value } => {
                    value.adjust_offsets(ff_delta, comb_delta);
                }
                ProtoTbMethodKind::Queue { value, .. } => {
                    if let Some(v) = value {
                        v.adjust_offsets(ff_delta, comb_delta);
                    }
                }
                ProtoTbMethodKind::RandomGetRange { min, max, .. } => {
                    min.adjust_offsets(ff_delta, comb_delta);
                    max.adjust_offsets(ff_delta, comb_delta);
                }
                ProtoTbMethodKind::FileOpen { path, .. } => {
                    path.0.adjust_offsets(ff_delta, comb_delta);
                }
                ProtoTbMethodKind::RuntimeArg { name, op, .. } => {
                    name.0.adjust_offsets(ff_delta, comb_delta);
                    if let Some(e) = op.default_expr_mut() {
                        e.adjust_offsets(ff_delta, comb_delta);
                    }
                }
                ProtoTbMethodKind::FileClose
                | ProtoTbMethodKind::FileFlush
                | ProtoTbMethodKind::RandomGet { .. }
                | ProtoTbMethodKind::RandomGetSeed { .. } => {}
            },
            ProtoStatement::Break => {}
            &mut ProtoStatement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            ProtoStatement::HierEvents(h) => {
                h.ff_delta += ff_delta;
                h.comb_delta += comb_delta;
                for (from, to) in &mut h.inputs {
                    *from = from.adjust(ff_delta, comb_delta);
                    *to = to.adjust(ff_delta, comb_delta);
                }
            }
        }
    }

    /// Byte offsets this statement WRITES, recursing into `If`/`For`/block
    /// bodies. Read-only references are intentionally excluded — see the
    /// per-call-site relocation in expression.rs for why.
    pub fn collect_written_offsets(&self, out: &mut Vec<VarOffset>) {
        match self {
            ProtoStatement::Assign(x) => out.push(x.dst),
            ProtoStatement::AssignDynamic(x) => out.push(x.dst_base),
            ProtoStatement::If(x) => {
                for s in &x.true_side {
                    s.collect_written_offsets(out);
                }
                for s in &x.false_side {
                    s.collect_written_offsets(out);
                }
            }
            ProtoStatement::Case(x) => {
                for arm in &x.arms {
                    for s in &arm.body {
                        s.collect_written_offsets(out);
                    }
                }
                for s in &x.default {
                    s.collect_written_offsets(out);
                }
            }
            ProtoStatement::SystemFunctionCall(x) => {
                if let ProtoSystemFunctionCall::Readmemh { elements, .. } = x {
                    for elem in elements {
                        out.push(elem.current);
                    }
                }
            }
            ProtoStatement::CompiledBlock(_) => {}
            ProtoStatement::For(x) => {
                // The loop counter is written by the loop driver each iteration.
                out.push(x.var_offset);
                for s in &x.body {
                    s.collect_written_offsets(out);
                }
            }
            ProtoStatement::SequentialBlock(body) => {
                for s in body {
                    s.collect_written_offsets(out);
                }
            }
            ProtoStatement::TbMethodCall { .. } => {}
            ProtoStatement::Break => {}
            &ProtoStatement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            &ProtoStatement::HierEvents(_) => {
                unreachable!("template events are expanded by expand_hier_events")
            }
        }
    }

    /// Replace embedded byte offsets present in `map`. Mirrors `adjust_offsets`'s
    /// walk; `map` holds only comb offsets, so FF offsets are never affected.
    pub fn remap_offsets(&mut self, map: &HashMap<VarOffset, VarOffset>) {
        self.remap_offsets_with(&|off| map.get(&off).copied().unwrap_or(off));
    }

    /// `remap_offsets` generalised over an arbitrary offset translation.
    /// `CompiledBlock` stays a no-op here — its artifact bakes absolute
    /// offsets, so only a uniform delta is expressible (see
    /// `comb_layout::apply_to_stmts` for the rigid-shift handling).
    pub fn remap_offsets_with(&mut self, f: &dyn Fn(VarOffset) -> VarOffset) {
        match self {
            ProtoStatement::Assign(x) => {
                x.dst = f(x.dst);
                x.expr.remap_offsets_with(f);
                if let Some(dyn_sel) = &mut x.dynamic_select {
                    dyn_sel.index_expr.remap_offsets_with(f);
                }
            }
            ProtoStatement::AssignDynamic(x) => {
                x.dst_base = f(x.dst_base);
                x.dst_index_expr.remap_offsets_with(f);
                x.expr.remap_offsets_with(f);
                if let Some(dyn_sel) = &mut x.dynamic_select {
                    dyn_sel.index_expr.remap_offsets_with(f);
                }
            }
            ProtoStatement::If(x) => {
                if let Some(cond) = &mut x.cond {
                    cond.remap_offsets_with(f);
                }
                for s in &mut x.true_side {
                    s.remap_offsets_with(f);
                }
                for s in &mut x.false_side {
                    s.remap_offsets_with(f);
                }
            }
            ProtoStatement::Case(x) => {
                for arm in &mut x.arms {
                    arm.cond.remap_offsets_with(f);
                    for s in &mut arm.body {
                        s.remap_offsets_with(f);
                    }
                }
                for s in &mut x.default {
                    s.remap_offsets_with(f);
                }
            }
            ProtoStatement::SystemFunctionCall(x) => match x {
                ProtoSystemFunctionCall::Display { args, .. }
                | ProtoSystemFunctionCall::Write { args, .. } => {
                    for arg in args {
                        arg.remap_offsets_with(f);
                    }
                }
                ProtoSystemFunctionCall::Readmemh {
                    filename, elements, ..
                } => {
                    filename.0.remap_offsets_with(f);
                    for elem in elements {
                        elem.current = f(elem.current);
                    }
                }
                ProtoSystemFunctionCall::Assert {
                    condition, args, ..
                } => {
                    condition.remap_offsets_with(f);
                    for arg in args {
                        arg.remap_offsets_with(f);
                    }
                }
                ProtoSystemFunctionCall::Finish => {}
            },
            ProtoStatement::CompiledBlock(_) => {}
            ProtoStatement::For(x) => {
                x.var_offset = f(x.var_offset);
                let remap_bound = |b: &mut ProtoForBound| {
                    if let ProtoForBound::Dynamic(expr) = b {
                        expr.remap_offsets_with(f);
                    }
                };
                match &mut x.range {
                    ProtoForRange::Forward { start, end, .. }
                    | ProtoForRange::Reverse { start, end, .. }
                    | ProtoForRange::Stepped { start, end, .. } => {
                        remap_bound(start);
                        remap_bound(end);
                    }
                }
                for s in &mut x.body {
                    s.remap_offsets_with(f);
                }
            }
            ProtoStatement::SequentialBlock(body) => {
                for s in body {
                    s.remap_offsets_with(f);
                }
            }
            ProtoStatement::TbMethodCall { method, .. } => match method {
                ProtoTbMethodKind::ClockNext { count, period }
                | ProtoTbMethodKind::ClockStart {
                    max_cycles: count,
                    period,
                } => {
                    if let Some(c) = count {
                        c.remap_offsets_with(f);
                    }
                    if let Some(p) = period {
                        p.remap_offsets_with(f);
                    }
                }
                ProtoTbMethodKind::ResetAssert { duration, .. } => {
                    if let Some(d) = duration {
                        d.remap_offsets_with(f);
                    }
                }
                ProtoTbMethodKind::FileWrite { args, .. } => {
                    for a in args {
                        a.remap_offsets_with(f);
                    }
                }
                ProtoTbMethodKind::Component { args, .. } => {
                    for a in args {
                        for e in a.exprs_mut() {
                            e.remap_offsets_with(f);
                        }
                    }
                }
                ProtoTbMethodKind::RandomSeed { value } => {
                    value.remap_offsets_with(f);
                }
                ProtoTbMethodKind::Queue { value, .. } => {
                    if let Some(v) = value {
                        v.remap_offsets_with(f);
                    }
                }
                ProtoTbMethodKind::RandomGetRange { min, max, .. } => {
                    min.remap_offsets_with(f);
                    max.remap_offsets_with(f);
                }
                ProtoTbMethodKind::FileOpen { path, .. } => {
                    path.0.remap_offsets_with(f);
                }
                ProtoTbMethodKind::RuntimeArg { name, op, .. } => {
                    name.0.remap_offsets_with(f);
                    if let Some(e) = op.default_expr_mut() {
                        e.remap_offsets_with(f);
                    }
                }
                ProtoTbMethodKind::FileClose
                | ProtoTbMethodKind::FileFlush
                | ProtoTbMethodKind::RandomGet { .. }
                | ProtoTbMethodKind::RandomGetSeed { .. } => {}
            },
            ProtoStatement::Break => {}
            &mut ProtoStatement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            &mut ProtoStatement::HierEvents(_) => {
                unreachable!("template events are expanded by expand_hier_events")
            }
        }
    }

    pub fn token(&self) -> Option<TokenRange> {
        match self {
            ProtoStatement::Assign(x) => Some(x.token),
            _ => None,
        }
    }

    /// Split a ProtoStatement::If with no condition (i.e. if_reset) into its two sides.
    pub fn split_if_reset(self) -> Option<(Vec<ProtoStatement>, Vec<ProtoStatement>)> {
        if let ProtoStatement::If(x) = self {
            if x.cond.is_some() {
                return None;
            }
            Some((x.true_side, x.false_side))
        } else {
            None
        }
    }

    pub fn gather_variable_offsets(
        &self,
        inputs: &mut Vec<VarOffset>,
        outputs: &mut Vec<VarOffset>,
    ) {
        match self {
            ProtoStatement::Assign(x) => {
                x.expr.gather_variable_offsets(inputs);
                if let Some(dyn_sel) = &x.dynamic_select {
                    dyn_sel.index_expr.gather_variable_offsets(inputs);
                }
                outputs.push(x.dst);
            }
            ProtoStatement::AssignDynamic(x) => {
                x.dst_index_expr.gather_variable_offsets(inputs);
                x.expr.gather_variable_offsets(inputs);
                if let Some(dyn_sel) = &x.dynamic_select {
                    dyn_sel.index_expr.gather_variable_offsets(inputs);
                }
                // Emit only base + last offset to represent the entire array as
                // a single dependency unit.  Per-element expansion caused O(N²)
                // blowup in analyze_dependency for large arrays.
                outputs.push(x.dst_base);
                if x.dst_num_elements > 1 {
                    let last_offset = VarOffset::new(
                        x.dst_base.is_ff(),
                        x.dst_base.raw() + x.dst_stride * (x.dst_num_elements as isize - 1),
                    );
                    outputs.push(last_offset);
                }
            }
            ProtoStatement::If(x) => {
                if let Some(cond) = &x.cond {
                    cond.gather_variable_offsets(inputs);
                }
                for s in &x.true_side {
                    s.gather_variable_offsets(inputs, outputs);
                }
                for s in &x.false_side {
                    s.gather_variable_offsets(inputs, outputs);
                }
            }
            ProtoStatement::Case(x) => {
                for arm in &x.arms {
                    arm.cond.gather_variable_offsets(inputs);
                    for s in &arm.body {
                        s.gather_variable_offsets(inputs, outputs);
                    }
                }
                for s in &x.default {
                    s.gather_variable_offsets(inputs, outputs);
                }
            }
            ProtoStatement::SystemFunctionCall(x) => match x {
                ProtoSystemFunctionCall::Display { args, .. }
                | ProtoSystemFunctionCall::Write { args, .. } => {
                    for arg in args {
                        arg.gather_variable_offsets(inputs);
                    }
                }
                ProtoSystemFunctionCall::Readmemh { filename, .. } => {
                    filename.0.gather_variable_offsets(inputs);
                }
                ProtoSystemFunctionCall::Assert {
                    condition, args, ..
                } => {
                    condition.gather_variable_offsets(inputs);
                    for arg in args {
                        arg.gather_variable_offsets(inputs);
                    }
                }
                ProtoSystemFunctionCall::Finish => {}
            },
            ProtoStatement::CompiledBlock(x) => {
                // Only include comb (non-FF) offsets for dependency analysis.
                // FF reads/writes go through the current/next buffer swap and
                // don't participate in combinational dependency chains.
                // Including FF offsets creates false CombinationalLoop errors
                // in analyze_dependency (e.g., hazard_unit stall → pipeline FF
                // → hazard_unit input appears as a comb cycle).
                if !x.stmt_deps.is_empty() {
                    // Use fine-grained per-statement deps if available
                    for (ins, outs) in x.stmt_deps.iter() {
                        for &off in ins {
                            if !off.is_ff() {
                                inputs.push(VarOffset::Comb(off.raw()));
                            }
                        }
                        for &off in outs {
                            if !off.is_ff() {
                                outputs.push(VarOffset::Comb(off.raw()));
                            }
                        }
                    }
                } else {
                    for &off in &x.input_offsets {
                        if !off.is_ff() {
                            inputs.push(VarOffset::Comb(off.raw()));
                        }
                    }
                    for &off in &x.output_offsets {
                        if !off.is_ff() {
                            outputs.push(VarOffset::Comb(off.raw()));
                        }
                    }
                }
            }
            ProtoStatement::For(x) => {
                // Dynamic loop bounds are reads of the enclosing statement.
                for e in x.range.dynamic_bounds() {
                    e.gather_variable_offsets(inputs);
                }
                outputs.push(x.var_offset);
                for s in &x.body {
                    s.gather_variable_offsets(inputs, outputs);
                }
            }
            ProtoStatement::SequentialBlock(body) => {
                let mut all_ins = vec![];
                let mut all_outs = vec![];
                for s in body {
                    s.gather_variable_offsets(&mut all_ins, &mut all_outs);
                }
                let output_set: HashSet<VarOffset> = all_outs.iter().cloned().collect();
                let shared: HashSet<VarOffset> = all_ins
                    .iter()
                    .filter(|off| output_set.contains(off))
                    .copied()
                    .collect();
                let mut external: HashSet<VarOffset> = HashSet::default();
                if !shared.is_empty() {
                    let writes = BlockWrites::of(body);
                    let mut reads = vec![];
                    for s in body {
                        s.gather_reads_with_ranges(&mut reads);
                    }
                    external.extend(
                        reads
                            .iter()
                            .filter(|(off, range)| {
                                shared.contains(off) && !writes.covers(*off, *range)
                            })
                            .map(|(off, _)| *off),
                    );
                }
                for off in all_ins {
                    if !output_set.contains(&off) || external.contains(&off) {
                        inputs.push(off);
                    }
                }
                outputs.extend(all_outs);
            }
            ProtoStatement::TbMethodCall { method, .. } => {
                for e in method.exprs() {
                    e.gather_variable_offsets(inputs);
                }
            }
            ProtoStatement::Break => {}
            &ProtoStatement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            &ProtoStatement::HierEvents(_) => {
                unreachable!("template events are expanded by expand_hier_events")
            }
        }
    }

    /// Read-side counterpart of `gather_bit_aware_outputs`: every read
    /// carries its static bit range when known (`None` = full width /
    /// runtime-determined).  Mirrors `gather_variable_offsets`' walk,
    /// including the SequentialBlock internal-read filtering and the
    /// CompiledBlock comb-only encoding.
    pub fn gather_reads_with_ranges(&self, out: &mut Vec<(VarOffset, Option<(usize, usize)>)>) {
        match self {
            ProtoStatement::Assign(x) => {
                gather_assign_rhs_reads(&x.expr, x.rhs_select, out);
                if let Some(dyn_sel) = &x.dynamic_select {
                    dyn_sel.index_expr.gather_reads_with_ranges(out);
                }
            }
            ProtoStatement::AssignDynamic(x) => {
                x.dst_index_expr.gather_reads_with_ranges(out);
                gather_assign_rhs_reads(&x.expr, x.rhs_select, out);
                if let Some(dyn_sel) = &x.dynamic_select {
                    dyn_sel.index_expr.gather_reads_with_ranges(out);
                }
            }
            ProtoStatement::If(x) => {
                if let Some(cond) = &x.cond {
                    cond.gather_reads_with_ranges(out);
                }
                for s in &x.true_side {
                    s.gather_reads_with_ranges(out);
                }
                for s in &x.false_side {
                    s.gather_reads_with_ranges(out);
                }
            }
            ProtoStatement::Case(x) => {
                for arm in &x.arms {
                    arm.cond.gather_reads_with_ranges(out);
                    for s in &arm.body {
                        s.gather_reads_with_ranges(out);
                    }
                }
                for s in &x.default {
                    s.gather_reads_with_ranges(out);
                }
            }
            ProtoStatement::SystemFunctionCall(x) => match x {
                ProtoSystemFunctionCall::Display { args, .. }
                | ProtoSystemFunctionCall::Write { args, .. } => {
                    for arg in args {
                        arg.gather_reads_with_ranges(out);
                    }
                }
                ProtoSystemFunctionCall::Readmemh { filename, .. } => {
                    filename.0.gather_reads_with_ranges(out);
                }
                ProtoSystemFunctionCall::Assert {
                    condition, args, ..
                } => {
                    condition.gather_reads_with_ranges(out);
                    for arg in args {
                        arg.gather_reads_with_ranges(out);
                    }
                }
                ProtoSystemFunctionCall::Finish => {}
            },
            ProtoStatement::CompiledBlock(x) => {
                if !x.stmt_deps.is_empty() {
                    for (ins, _) in x.stmt_deps.iter() {
                        for &off in ins {
                            if !off.is_ff() {
                                out.push((VarOffset::Comb(off.raw()), None));
                            }
                        }
                    }
                } else {
                    for &off in &x.input_offsets {
                        if !off.is_ff() {
                            out.push((VarOffset::Comb(off.raw()), None));
                        }
                    }
                }
            }
            ProtoStatement::For(x) => {
                for e in x.range.dynamic_bounds() {
                    e.gather_reads_with_ranges(out);
                }
                for s in &x.body {
                    s.gather_reads_with_ranges(out);
                }
            }
            ProtoStatement::SequentialBlock(body) => {
                let mut all_reads = vec![];
                for s in body {
                    s.gather_reads_with_ranges(&mut all_reads);
                }
                let writes = BlockWrites::of(body);
                for (off, range) in all_reads {
                    if !writes.covers(off, range) {
                        out.push((off, range));
                    }
                }
            }
            ProtoStatement::TbMethodCall { method, .. } => {
                for e in method.exprs() {
                    e.gather_reads_with_ranges(out);
                }
            }
            ProtoStatement::Break => {}
            &ProtoStatement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            &ProtoStatement::HierEvents(_) => {
                unreachable!("template events are expanded by expand_hier_events")
            }
        }
    }

    /// The element spans this statement writes through a runtime index, as
    /// `(base, stride, num_elements)`.
    ///
    /// `gather_variable_offsets` reports such a write as its FIRST and LAST
    /// element only, to keep `analyze_dependency` off an O(N²) expansion. The
    /// elements between them are written just as surely, so an ordering pass
    /// that binds readers to writers by exact offset needs the span as well:
    /// without it a read of a middle element sees no writer and is free to
    /// run before the loop that fills it.
    pub fn gather_dynamic_write_spans(&self, out: &mut Vec<(VarOffset, isize, usize)>) {
        match self {
            ProtoStatement::AssignDynamic(x) if x.dst_num_elements > 2 => {
                out.push((x.dst_base, x.dst_stride, x.dst_num_elements));
            }
            ProtoStatement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            ProtoStatement::HierEvents(_) => {
                unreachable!("template events are expanded by expand_hier_events")
            }
            ProtoStatement::AssignDynamic(_)
            | ProtoStatement::Assign(_)
            | ProtoStatement::SystemFunctionCall(_)
            | ProtoStatement::TbMethodCall { .. }
            | ProtoStatement::Break => {}
            ProtoStatement::If(x) => {
                for s in x.true_side.iter().chain(&x.false_side) {
                    s.gather_dynamic_write_spans(out);
                }
            }
            ProtoStatement::Case(x) => {
                for s in x.arms.iter().flat_map(|a| &a.body).chain(&x.default) {
                    s.gather_dynamic_write_spans(out);
                }
            }
            ProtoStatement::For(x) => {
                for s in &x.body {
                    s.gather_dynamic_write_spans(out);
                }
            }
            ProtoStatement::SequentialBlock(body) => {
                for s in body {
                    s.gather_dynamic_write_spans(out);
                }
            }
            ProtoStatement::CompiledBlock(x) => match &x.hier {
                Some(h) => h.summary.dynamic_writes(x, out),
                None => {
                    for s in x.original_stmts.iter() {
                        s.gather_dynamic_write_spans(out);
                    }
                }
            },
        }
    }

    /// Same as `gather_variable_offsets` but fully expands dynamic reads
    /// and writes to every element offset. Used by dead-store elimination
    /// (`dup_assign_dce`) so a runtime-indexed read keeps every element it
    /// could touch alive. `analyze_dependency` keeps using the base+last
    /// encoding.
    pub fn gather_variable_offsets_expanded(
        &self,
        fold: &BigArrayFold,
        inputs: &mut Vec<VarOffset>,
        outputs: &mut Vec<VarOffset>,
    ) {
        match self {
            ProtoStatement::Assign(x) => {
                x.expr.gather_variable_offsets_expanded(fold, inputs);
                if let Some(dyn_sel) = &x.dynamic_select {
                    dyn_sel
                        .index_expr
                        .gather_variable_offsets_expanded(fold, inputs);
                }
                outputs.push(fold.canon(x.dst));
            }
            ProtoStatement::AssignDynamic(x) => {
                x.dst_index_expr
                    .gather_variable_offsets_expanded(fold, inputs);
                x.expr.gather_variable_offsets_expanded(fold, inputs);
                if let Some(dyn_sel) = &x.dynamic_select {
                    dyn_sel
                        .index_expr
                        .gather_variable_offsets_expanded(fold, inputs);
                }
                if fold.covers(x.dst_base) {
                    outputs.push(x.dst_base);
                    return;
                }
                for i in 0..x.dst_num_elements {
                    let off = VarOffset::new(
                        x.dst_base.is_ff(),
                        x.dst_base.raw() + x.dst_stride * (i as isize),
                    );
                    outputs.push(off);
                }
            }
            ProtoStatement::If(x) => {
                if let Some(cond) = &x.cond {
                    cond.gather_variable_offsets_expanded(fold, inputs);
                }
                for s in &x.true_side {
                    s.gather_variable_offsets_expanded(fold, inputs, outputs);
                }
                for s in &x.false_side {
                    s.gather_variable_offsets_expanded(fold, inputs, outputs);
                }
            }
            ProtoStatement::Case(x) => {
                for arm in &x.arms {
                    arm.cond.gather_variable_offsets_expanded(fold, inputs);
                    for s in &arm.body {
                        s.gather_variable_offsets_expanded(fold, inputs, outputs);
                    }
                }
                for s in &x.default {
                    s.gather_variable_offsets_expanded(fold, inputs, outputs);
                }
            }
            ProtoStatement::SystemFunctionCall(x) => match x {
                ProtoSystemFunctionCall::Display { args, .. }
                | ProtoSystemFunctionCall::Write { args, .. } => {
                    for arg in args {
                        arg.gather_variable_offsets_expanded(fold, inputs);
                    }
                }
                ProtoSystemFunctionCall::Readmemh { filename, .. } => {
                    filename.0.gather_variable_offsets_expanded(fold, inputs);
                }
                ProtoSystemFunctionCall::Assert {
                    condition, args, ..
                } => {
                    condition.gather_variable_offsets_expanded(fold, inputs);
                    // Assert message args are also reads (mirror the
                    // non-expanded variant).
                    for arg in args {
                        arg.gather_variable_offsets_expanded(fold, inputs);
                    }
                }
                ProtoSystemFunctionCall::Finish => {}
            },
            ProtoStatement::CompiledBlock(x) => {
                // Prefer walking the original statements so AssignDynamic /
                // DynamicVariable expansions are applied; fall back to the
                // cached base+last input_offsets / output_offsets if the
                // originals weren't retained.
                if let Some(h) = &x.hier {
                    h.summary.gather_expanded(x, fold, inputs, outputs);
                } else if !x.original_stmts.is_empty() {
                    for s in x.original_stmts.iter() {
                        s.gather_variable_offsets_expanded(fold, inputs, outputs);
                    }
                } else if !x.stmt_deps.is_empty() {
                    for (ins, outs) in x.stmt_deps.iter() {
                        for &off in ins {
                            inputs.push(fold.canon(off));
                        }
                        for &off in outs {
                            outputs.push(fold.canon(off));
                        }
                    }
                } else {
                    for &off in &x.input_offsets {
                        inputs.push(fold.canon(off));
                    }
                    for &off in &x.output_offsets {
                        outputs.push(fold.canon(off));
                    }
                }
            }
            ProtoStatement::For(x) => {
                for e in x.range.dynamic_bounds() {
                    e.gather_variable_offsets_expanded(fold, inputs);
                }
                outputs.push(fold.canon(x.var_offset));
                for s in &x.body {
                    s.gather_variable_offsets_expanded(fold, inputs, outputs);
                }
            }
            ProtoStatement::SequentialBlock(body) => {
                // No "internal" filter here: a `SequentialBlock` that writes
                // to an array it also reads would silently drop its outside
                // read dependency under the intersection filter, hiding a
                // genuine read.  Extra local-temp entries are harmless (they
                // just have no external readers), so we keep the full
                // input/output sets.
                for s in body {
                    s.gather_variable_offsets_expanded(fold, inputs, outputs);
                }
            }
            ProtoStatement::TbMethodCall { method, .. } => {
                for e in method.exprs() {
                    e.gather_variable_offsets_expanded(fold, inputs);
                }
            }
            ProtoStatement::Break => {}
            &ProtoStatement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            &ProtoStatement::HierEvents(_) => {
                unreachable!("template events are expanded by expand_hier_events")
            }
        }
    }

    /// Record every dynamically-indexed array this statement reaches, so
    /// [`BigArrayFold`] can decide which are large enough to fold.
    pub fn collect_big_arrays(&self, fold: &mut BigArrayFold) {
        match self {
            ProtoStatement::Assign(x) => {
                x.expr.collect_big_arrays(fold);
                if let Some(dyn_sel) = &x.dynamic_select {
                    dyn_sel.index_expr.collect_big_arrays(fold);
                }
            }
            ProtoStatement::AssignDynamic(x) => {
                x.dst_index_expr.collect_big_arrays(fold);
                x.expr.collect_big_arrays(fold);
                if let Some(dyn_sel) = &x.dynamic_select {
                    dyn_sel.index_expr.collect_big_arrays(fold);
                }
                fold.record(x.dst_base, x.dst_stride, x.dst_num_elements);
            }
            ProtoStatement::If(x) => {
                if let Some(cond) = &x.cond {
                    cond.collect_big_arrays(fold);
                }
                for s in x.true_side.iter().chain(&x.false_side) {
                    s.collect_big_arrays(fold);
                }
            }
            ProtoStatement::Case(x) => {
                for arm in &x.arms {
                    arm.cond.collect_big_arrays(fold);
                    for s in &arm.body {
                        s.collect_big_arrays(fold);
                    }
                }
                for s in &x.default {
                    s.collect_big_arrays(fold);
                }
            }
            ProtoStatement::SystemFunctionCall(x) => match x {
                ProtoSystemFunctionCall::Display { args, .. }
                | ProtoSystemFunctionCall::Write { args, .. } => {
                    for arg in args {
                        arg.collect_big_arrays(fold);
                    }
                }
                ProtoSystemFunctionCall::Assert {
                    condition, args, ..
                } => {
                    condition.collect_big_arrays(fold);
                    for arg in args {
                        arg.collect_big_arrays(fold);
                    }
                }
                ProtoSystemFunctionCall::Readmemh { filename, .. } => {
                    filename.0.collect_big_arrays(fold);
                }
                ProtoSystemFunctionCall::Finish => {}
            },
            ProtoStatement::CompiledBlock(x) => {
                // The cached offset lists carry no array shape, so only the
                // retained originals can name a foldable array.  A block
                // reduced to its cache keeps its arrays expanded — safe,
                // since the gather reads the same lists.
                if let Some(h) = &x.hier {
                    h.summary.collect_big_arrays(x, fold);
                } else {
                    for s in x.original_stmts.iter() {
                        s.collect_big_arrays(fold);
                    }
                }
            }
            ProtoStatement::For(x) => {
                for e in x.range.dynamic_bounds() {
                    e.collect_big_arrays(fold);
                }
                for s in &x.body {
                    s.collect_big_arrays(fold);
                }
            }
            ProtoStatement::SequentialBlock(body) => {
                for s in body {
                    s.collect_big_arrays(fold);
                }
            }
            ProtoStatement::TbMethodCall { method, .. } => {
                for e in method.exprs() {
                    e.collect_big_arrays(fold);
                }
            }
            ProtoStatement::Break => {}
            ProtoStatement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            ProtoStatement::HierEvents(_) => {
                unreachable!("template events are expanded by expand_hier_events")
            }
        }
    }

    /// Read-side `DynamicVariable` accesses recorded as ranges (see the
    /// `ProtoExpression` method).  Used by DCE to commit pending writes a
    /// dynamic read may touch without expanding to every element.  Walks only
    /// the read positions; write dsts are handled by the base+last `outs` set.
    pub fn gather_dynamic_read_ranges(&self, ranges: &mut Vec<(bool, isize, isize, usize)>) {
        match self {
            ProtoStatement::Assign(x) => {
                x.expr.gather_dynamic_read_ranges(ranges);
                if let Some(dyn_sel) = &x.dynamic_select {
                    dyn_sel.index_expr.gather_dynamic_read_ranges(ranges);
                }
            }
            ProtoStatement::AssignDynamic(x) => {
                x.dst_index_expr.gather_dynamic_read_ranges(ranges);
                x.expr.gather_dynamic_read_ranges(ranges);
                if let Some(dyn_sel) = &x.dynamic_select {
                    dyn_sel.index_expr.gather_dynamic_read_ranges(ranges);
                }
            }
            ProtoStatement::If(x) => {
                if let Some(cond) = &x.cond {
                    cond.gather_dynamic_read_ranges(ranges);
                }
                for s in &x.true_side {
                    s.gather_dynamic_read_ranges(ranges);
                }
                for s in &x.false_side {
                    s.gather_dynamic_read_ranges(ranges);
                }
            }
            ProtoStatement::Case(x) => {
                for arm in &x.arms {
                    arm.cond.gather_dynamic_read_ranges(ranges);
                    for s in &arm.body {
                        s.gather_dynamic_read_ranges(ranges);
                    }
                }
                for s in &x.default {
                    s.gather_dynamic_read_ranges(ranges);
                }
            }
            ProtoStatement::SystemFunctionCall(x) => match x {
                ProtoSystemFunctionCall::Display { args, .. }
                | ProtoSystemFunctionCall::Write { args, .. } => {
                    for arg in args {
                        arg.gather_dynamic_read_ranges(ranges);
                    }
                }
                ProtoSystemFunctionCall::Readmemh { filename, .. } => {
                    filename.0.gather_dynamic_read_ranges(ranges);
                }
                ProtoSystemFunctionCall::Assert {
                    condition, args, ..
                } => {
                    condition.gather_dynamic_read_ranges(ranges);
                    for arg in args {
                        arg.gather_dynamic_read_ranges(ranges);
                    }
                }
                ProtoSystemFunctionCall::Finish => {}
            },
            ProtoStatement::CompiledBlock(x) => {
                // Prefer the originals so their DynamicVariable reads register
                // as ranges; without them only cached base+last point offsets
                // exist (covered by the non-expanded read set), so nothing to
                // add here.
                if let Some(h) = &x.hier {
                    h.summary.dynamic_reads(x, ranges);
                } else if !x.original_stmts.is_empty() {
                    for s in x.original_stmts.iter() {
                        s.gather_dynamic_read_ranges(ranges);
                    }
                }
            }
            ProtoStatement::For(x) => {
                for e in x.range.dynamic_bounds() {
                    e.gather_dynamic_read_ranges(ranges);
                }
                for s in &x.body {
                    s.gather_dynamic_read_ranges(ranges);
                }
            }
            ProtoStatement::SequentialBlock(body) => {
                for s in body {
                    s.gather_dynamic_read_ranges(ranges);
                }
            }
            ProtoStatement::TbMethodCall { method, .. } => {
                for e in method.exprs() {
                    e.gather_dynamic_read_ranges(ranges);
                }
            }
            ProtoStatement::Break => {}
            &ProtoStatement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            &ProtoStatement::HierEvents(_) => {
                unreachable!("template events are expanded by expand_hier_events")
            }
        }
    }

    /// Returns the set of canonical (current) FF byte offsets written by this statement.
    pub fn gather_ff_canonical_offsets(&self) -> HashSet<isize> {
        let mut result = HashSet::default();
        match self {
            ProtoStatement::Assign(x) => {
                if x.dst.is_ff() {
                    result.insert(x.dst_ff_current_offset);
                }
            }
            ProtoStatement::AssignDynamic(x) => {
                if x.dst_base.is_ff() {
                    // Emit only base + last canonical offset to represent the
                    // array.  Per-element expansion caused O(N) blowup for
                    // large arrays.
                    result.insert(x.dst_ff_current_base_offset);
                    if x.dst_num_elements > 1 {
                        let last = x.dst_ff_current_base_offset
                            + x.dst_stride * (x.dst_num_elements as isize - 1);
                        result.insert(last);
                    }
                }
            }
            ProtoStatement::If(x) => {
                for s in &x.true_side {
                    result.extend(s.gather_ff_canonical_offsets());
                }
                for s in &x.false_side {
                    result.extend(s.gather_ff_canonical_offsets());
                }
            }
            ProtoStatement::Case(x) => {
                for arm in &x.arms {
                    for s in &arm.body {
                        result.extend(s.gather_ff_canonical_offsets());
                    }
                }
                for s in &x.default {
                    result.extend(s.gather_ff_canonical_offsets());
                }
            }
            ProtoStatement::For(x) => {
                for s in &x.body {
                    result.extend(s.gather_ff_canonical_offsets());
                }
            }
            ProtoStatement::SystemFunctionCall(_) => {}
            ProtoStatement::CompiledBlock(x) => {
                for off in &x.ff_canonical_offsets {
                    result.insert(*off);
                }
            }
            ProtoStatement::SequentialBlock(body) => {
                for s in body {
                    result.extend(s.gather_ff_canonical_offsets());
                }
            }
            ProtoStatement::TbMethodCall { .. } => {}
            ProtoStatement::Break => {}
            &ProtoStatement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            &ProtoStatement::HierEvents(_) => {
                unreachable!("template events are expanded by expand_hier_events")
            }
        }
        result
    }

    /// # Safety
    /// `ff_values_ptr` and `comb_values_ptr` must point to valid buffers.
    pub unsafe fn apply_values_ptr(
        &self,
        ff_values_ptr: *mut u8,
        ff_len: usize,
        comb_values_ptr: *mut u8,
        comb_len: usize,
        use_4state: bool,
    ) -> Statement {
        unsafe {
            match self {
                ProtoStatement::Assign(x) => Statement::Assign(x.apply_values_ptr(
                    ff_values_ptr,
                    ff_len,
                    comb_values_ptr,
                    comb_len,
                    use_4state,
                )),
                ProtoStatement::AssignDynamic(x) => {
                    let nb = calc_native_bytes(x.dst_width);
                    let dst_base_ptr = if x.dst_base.is_ff() {
                        ff_values_ptr.offset(x.dst_base.raw())
                    } else {
                        comb_values_ptr.offset(x.dst_base.raw())
                    };
                    // Element-0 current offset used as the base for
                    // runtime index math in eval_step.  Same gate as
                    // AssignStatement.  For packed arrays `dst_base`
                    // points at `Ff(current)`, so naive `dst_base.raw()
                    // - nb` would land OOB; the canonical current base
                    // in `dst_ff_current_base_offset` is correct in both
                    // packed and unpacked layouts.
                    let _ = nb;
                    // No width cap: `eval_step` logs via `emit_ff_log`, which
                    // splits wide elements into wide entries.  (Was gated
                    // `<= 64` when the push was hand-rolled narrow-only and
                    // silently dropped wider writes.)
                    let ff_log_base_current_offset = if x.dst_base.is_ff() && !x.comb_direct {
                        Some(x.dst_ff_current_base_offset as u32)
                    } else {
                        None
                    };
                    // is_ff() so a comb-target dynamic write keeps its in-place
                    // store, and `comb_direct` so does one that happens to land
                    // in ff_values (see `ProtoAssignStatement::comb_direct`).
                    let ff_is_packed = x.dst_base.is_ff()
                        && !x.comb_direct
                        && (x.dst_base.raw() == x.dst_ff_current_base_offset);
                    let dst_index_expr = x.dst_index_expr.apply_values_ptr(
                        ff_values_ptr,
                        ff_len,
                        comb_values_ptr,
                        comb_len,
                        use_4state,
                    );
                    let expr = x.expr.apply_values_ptr(
                        ff_values_ptr,
                        ff_len,
                        comb_values_ptr,
                        comb_len,
                        use_4state,
                    );
                    let dynamic_select =
                        x.dynamic_select.as_ref().map(|dyn_sel| DynamicBitSelect {
                            low_adjust: dyn_sel.low_adjust,
                            row_elements: dyn_sel.row_elements,
                            index_expr: Box::new(dyn_sel.index_expr.apply_values_ptr(
                                ff_values_ptr,
                                ff_len,
                                comb_values_ptr,
                                comb_len,
                                use_4state,
                            )),
                            elem_width: dyn_sel.elem_width,
                            window: dyn_sel.window,
                            num_elements: dyn_sel.num_elements,
                            limit: dyn_sel.limit,
                        });
                    Statement::AssignDynamic(AssignDynamicStatement {
                        dst_base_ptr,
                        dst_stride: x.dst_stride,
                        dst_num_elements: x.dst_num_elements,
                        dst_index_expr,
                        dst_width: x.dst_width,
                        dst_native_bytes: nb,
                        dst_use_4state: use_4state,
                        select: x.select,
                        dynamic_select,
                        rhs_select: x.rhs_select,
                        expr,
                        ff_log_base_current_offset,
                        ff_is_packed,
                        rhs_sign_extend: x.rhs_select.is_none()
                            && x.expr.store_sign_extend_from(x.dst_width).is_some(),
                    })
                }
                ProtoStatement::If(x) => Statement::If(x.apply_values_ptr(
                    ff_values_ptr,
                    ff_len,
                    comb_values_ptr,
                    comb_len,
                    use_4state,
                )),
                ProtoStatement::Case(x) => Statement::Case(x.apply_values_ptr(
                    ff_values_ptr,
                    ff_len,
                    comb_values_ptr,
                    comb_len,
                    use_4state,
                )),
                ProtoStatement::SystemFunctionCall(x) => match x {
                    ProtoSystemFunctionCall::Display { format_str, args } => {
                        let args = args
                            .iter()
                            .map(|a| {
                                a.apply_values_ptr(
                                    ff_values_ptr,
                                    ff_len,
                                    comb_values_ptr,
                                    comb_len,
                                    use_4state,
                                )
                            })
                            .collect();
                        Statement::SystemFunctionCall(SystemFunctionCall::Display {
                            format_str: format_str.clone(),
                            args,
                        })
                    }
                    ProtoSystemFunctionCall::Readmemh {
                        filename,
                        elements,
                        width,
                        hier,
                    } => {
                        debug_assert!(
                            hier.is_none(),
                            "a hierarchical $readmemh target was never resolved"
                        );
                        let nb = calc_native_bytes(*width);
                        let resolved: Arc<[_]> = elements
                            .iter()
                            .map(|elem| {
                                let current = if elem.current.is_ff() {
                                    ff_values_ptr.offset(elem.current.raw())
                                } else {
                                    comb_values_ptr.offset(elem.current.raw())
                                };
                                let next = elem.next_offset.map(|off| ff_values_ptr.offset(off));
                                (current, next, nb, use_4state)
                            })
                            .collect();
                        Statement::SystemFunctionCall(SystemFunctionCall::Readmemh {
                            filename: filename.apply_values_ptr(
                                ff_values_ptr,
                                ff_len,
                                comb_values_ptr,
                                comb_len,
                                use_4state,
                            ),
                            elements: resolved,
                            width: *width,
                        })
                    }
                    ProtoSystemFunctionCall::Assert {
                        kind,
                        condition,
                        format_str,
                        args,
                    } => {
                        let condition = condition.apply_values_ptr(
                            ff_values_ptr,
                            ff_len,
                            comb_values_ptr,
                            comb_len,
                            use_4state,
                        );
                        let args: Vec<_> = args
                            .iter()
                            .map(|e| {
                                e.apply_values_ptr(
                                    ff_values_ptr,
                                    ff_len,
                                    comb_values_ptr,
                                    comb_len,
                                    use_4state,
                                )
                            })
                            .collect();
                        Statement::SystemFunctionCall(SystemFunctionCall::Assert {
                            kind: *kind,
                            condition,
                            format_str: format_str.clone(),
                            args,
                        })
                    }
                    ProtoSystemFunctionCall::Write { format_str, args } => {
                        let args = args
                            .iter()
                            .map(|a| {
                                a.apply_values_ptr(
                                    ff_values_ptr,
                                    ff_len,
                                    comb_values_ptr,
                                    comb_len,
                                    use_4state,
                                )
                            })
                            .collect();
                        Statement::SystemFunctionCall(SystemFunctionCall::Write {
                            format_str: format_str.clone(),
                            args,
                        })
                    }
                    ProtoSystemFunctionCall::Finish => {
                        Statement::SystemFunctionCall(SystemFunctionCall::Finish)
                    }
                },
                ProtoStatement::CompiledBlock(x) if x.hier.is_some() => {
                    let h = x.hier.as_ref().unwrap();
                    Statement::HierClass(Box::new(crate::ir::hier_cells::HierClassRun {
                        cells: Arc::clone(&h.cells),
                        class: h.class,
                        run: h.run,
                        pre_ran: std::cell::Cell::new(false),
                        partition: h.partition,
                        ff: (ff_values_ptr as *const u8).wrapping_offset(x.ff_delta_bytes),
                        comb: (comb_values_ptr as *const u8).wrapping_offset(x.comb_delta_bytes),
                        bits: std::ptr::null_mut(),
                        log_buf: std::ptr::null_mut(),
                        ff_delta: x.ff_delta_bytes,
                        compare_inputs: true,
                        primed: std::cell::Cell::new(false),
                    }))
                }
                ProtoStatement::CompiledBlock(x) => {
                    // Use wrapping_offset because the adjusted pointer may temporarily
                    // go before the buffer start when ff_delta_bytes is negative.
                    // This is safe because the JIT code's actual memory accesses always
                    // land within the buffer (adjusted_ptr + original_offset is in bounds).
                    let adjusted_ff =
                        (ff_values_ptr as *const u8).wrapping_offset(x.ff_delta_bytes);
                    let adjusted_comb =
                        (comb_values_ptr as *const u8).wrapping_offset(x.comb_delta_bytes);
                    // The offsets are only valid clean-classification anchors
                    // for an unrelocated block (deltas shift the storage the
                    // offsets name).
                    let outputs = (x.ff_delta_bytes == 0 && x.comb_delta_bytes == 0)
                        .then(|| Arc::new(x.output_offsets.clone()));
                    Statement::Compiled(CompiledStmt {
                        artifact: Arc::clone(&x.artifact),
                        ff: adjusted_ff,
                        comb: adjusted_comb,
                        log_buf: std::ptr::null_mut(),
                        ff_delta: x.ff_delta_bytes,
                        outputs,
                    })
                }
                ProtoStatement::For(x) => {
                    let var_ptr = if x.var_offset.is_ff() {
                        ff_values_ptr.offset(x.var_offset.raw())
                    } else {
                        comb_values_ptr.offset(x.var_offset.raw())
                    };
                    let body = x
                        .body
                        .iter()
                        .map(|s| {
                            s.apply_values_ptr(
                                ff_values_ptr,
                                ff_len,
                                comb_values_ptr,
                                comb_len,
                                use_4state,
                            )
                        })
                        .collect();
                    let convert_bound = |b: &ProtoForBound| -> RuntimeForBound {
                        match b {
                            ProtoForBound::Const(v, signed) => RuntimeForBound::Const(*v, *signed),
                            ProtoForBound::Dynamic(proto_expr) => RuntimeForBound::Dynamic(
                                Box::new(proto_expr.apply_values_ptr(
                                    ff_values_ptr,
                                    ff_len,
                                    comb_values_ptr,
                                    comb_len,
                                    use_4state,
                                )),
                                b.shape(),
                            ),
                        }
                    };
                    let range = match &x.range {
                        ProtoForRange::Forward {
                            start,
                            end,
                            inclusive,
                            step,
                        } => RuntimeForRange {
                            start: convert_bound(start),
                            end: convert_bound(end),
                            inclusive: *inclusive,
                            step: *step,
                            op: None,
                            reverse: false,
                        },
                        ProtoForRange::Reverse {
                            start,
                            end,
                            inclusive,
                            step,
                        } => RuntimeForRange {
                            start: convert_bound(start),
                            end: convert_bound(end),
                            inclusive: *inclusive,
                            step: *step,
                            op: None,
                            reverse: true,
                        },
                        ProtoForRange::Stepped {
                            start,
                            end,
                            inclusive,
                            step,
                            op,
                        } => RuntimeForRange {
                            start: convert_bound(start),
                            end: convert_bound(end),
                            inclusive: *inclusive,
                            step: *step,
                            op: Some(*op),
                            reverse: false,
                        },
                    };
                    Statement::For(ForStatement {
                        var_ptr,
                        var_native_bytes: x.var_native_bytes,
                        var_use_4state: use_4state,
                        var_width: x.var_width,
                        var_signed: x.var_signed,
                        range,
                        body,
                        token: x.token,
                    })
                }
                ProtoStatement::SequentialBlock(body) => {
                    let stmts = body
                        .iter()
                        .map(|s| {
                            s.apply_values_ptr(
                                ff_values_ptr,
                                ff_len,
                                comb_values_ptr,
                                comb_len,
                                use_4state,
                            )
                        })
                        .collect();
                    Statement::SequentialBlock(stmts)
                }
                ProtoStatement::Break => Statement::Break,
                ProtoStatement::TbMethodCall { inst, method } => {
                    let method = match method {
                        ProtoTbMethodKind::ClockNext { count, period }
                        | ProtoTbMethodKind::ClockStart {
                            max_cycles: count,
                            period,
                        } => {
                            let count = count.as_ref().map(|e| {
                                e.apply_values_ptr(
                                    ff_values_ptr,
                                    ff_len,
                                    comb_values_ptr,
                                    comb_len,
                                    use_4state,
                                )
                            });
                            let period = period.as_ref().map(|e| {
                                e.apply_values_ptr(
                                    ff_values_ptr,
                                    ff_len,
                                    comb_values_ptr,
                                    comb_len,
                                    use_4state,
                                )
                            });
                            if matches!(method, ProtoTbMethodKind::ClockNext { .. }) {
                                TbMethodKind::ClockNext { count, period }
                            } else {
                                TbMethodKind::ClockStart {
                                    max_cycles: count,
                                    period,
                                }
                            }
                        }
                        ProtoTbMethodKind::ResetAssert { clock, duration } => {
                            let duration = duration.as_ref().map(|e| {
                                e.apply_values_ptr(
                                    ff_values_ptr,
                                    ff_len,
                                    comb_values_ptr,
                                    comb_len,
                                    use_4state,
                                )
                            });
                            TbMethodKind::ResetAssert {
                                clock: *clock,
                                duration,
                            }
                        }
                        ProtoTbMethodKind::FileOpen { path, append } => TbMethodKind::FileOpen {
                            path: path.apply_values_ptr(
                                ff_values_ptr,
                                ff_len,
                                comb_values_ptr,
                                comb_len,
                                use_4state,
                            ),
                            append: *append,
                        },
                        ProtoTbMethodKind::RuntimeArg { name, op, ret } => {
                            let bind = |x: &ProtoExpression| {
                                x.apply_values_ptr(
                                    ff_values_ptr,
                                    ff_len,
                                    comb_values_ptr,
                                    comb_len,
                                    use_4state,
                                )
                            };
                            TbMethodKind::RuntimeArg {
                                name: Text(bind(&name.0)),
                                op: match op {
                                    ProtoRuntimeArgOp::Exists => RuntimeArgOp::Exists,
                                    ProtoRuntimeArgOp::GetInt(x) => RuntimeArgOp::GetInt(bind(x)),
                                    ProtoRuntimeArgOp::GetString(x) => {
                                        RuntimeArgOp::GetString(Text(bind(&x.0)))
                                    }
                                },
                                ret: *ret,
                            }
                        }
                        ProtoTbMethodKind::FileWrite { format_str, args } => {
                            let args = args
                                .iter()
                                .map(|e| {
                                    e.apply_values_ptr(
                                        ff_values_ptr,
                                        ff_len,
                                        comb_values_ptr,
                                        comb_len,
                                        use_4state,
                                    )
                                })
                                .collect();
                            TbMethodKind::FileWrite {
                                format_str: format_str.clone(),
                                args,
                            }
                        }
                        ProtoTbMethodKind::FileClose => TbMethodKind::FileClose,
                        ProtoTbMethodKind::FileFlush => TbMethodKind::FileFlush,
                        ProtoTbMethodKind::Component { method, args, ret } => {
                            let args = args
                                .iter()
                                .map(|a| match a {
                                    ProtoComponentArg::Text(x) => {
                                        ComponentArg::Text(x.apply_values_ptr(
                                            ff_values_ptr,
                                            ff_len,
                                            comb_values_ptr,
                                            comb_len,
                                            use_4state,
                                        ))
                                    }
                                    ProtoComponentArg::Expr(e) => {
                                        ComponentArg::Expr(e.apply_values_ptr(
                                            ff_values_ptr,
                                            ff_len,
                                            comb_values_ptr,
                                            comb_len,
                                            use_4state,
                                        ))
                                    }
                                    ProtoComponentArg::Ref(r) => match r.as_ref() {
                                        ProtoComponentRef::Bound { kind, connects } => {
                                            ComponentArg::Ref {
                                                kind: *kind,
                                                connects: connects.clone(),
                                            }
                                        }
                                        ProtoComponentRef::Unbound { .. } => unreachable!(
                                            "component references are bound during IR assembly"
                                        ),
                                    },
                                })
                                .collect();
                            TbMethodKind::Component {
                                method: *method,
                                args,
                                ret: *ret,
                            }
                        }
                        ProtoTbMethodKind::RandomSeed { value } => TbMethodKind::RandomSeed {
                            value: value.apply_values_ptr(
                                ff_values_ptr,
                                ff_len,
                                comb_values_ptr,
                                comb_len,
                                use_4state,
                            ),
                        },
                        ProtoTbMethodKind::RandomGet { width, signed, ret } => {
                            TbMethodKind::RandomGet {
                                width: *width,
                                signed: *signed,
                                ret: *ret,
                            }
                        }
                        ProtoTbMethodKind::RandomGetRange {
                            min,
                            max,
                            width,
                            signed,
                            ret,
                        } => TbMethodKind::RandomGetRange {
                            min: min.apply_values_ptr(
                                ff_values_ptr,
                                ff_len,
                                comb_values_ptr,
                                comb_len,
                                use_4state,
                            ),
                            max: max.apply_values_ptr(
                                ff_values_ptr,
                                ff_len,
                                comb_values_ptr,
                                comb_len,
                                use_4state,
                            ),
                            width: *width,
                            signed: *signed,
                            ret: *ret,
                        },
                        ProtoTbMethodKind::RandomGetSeed { ret } => {
                            TbMethodKind::RandomGetSeed { ret: *ret }
                        }
                        ProtoTbMethodKind::Queue {
                            op,
                            value,
                            width,
                            signed,
                            four_state,
                            capacity,
                            ret,
                        } => TbMethodKind::Queue {
                            op: *op,
                            value: value.as_ref().map(|v| {
                                v.apply_values_ptr(
                                    ff_values_ptr,
                                    ff_len,
                                    comb_values_ptr,
                                    comb_len,
                                    use_4state,
                                )
                            }),
                            width: *width,
                            signed: *signed,
                            four_state: *four_state,
                            capacity: *capacity,
                            ret: *ret,
                        },
                    };
                    Statement::TbMethodCall {
                        inst: *inst,
                        method,
                    }
                }
                &ProtoStatement::HierAssign(_) => {
                    unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
                }
                &ProtoStatement::HierEvents(_) => {
                    unreachable!("template events are expanded by expand_hier_events")
                }
            }
        }
    }
}

#[derive(Clone)]
pub struct AssignStatement {
    pub dst: *mut u8,
    pub dst_width: usize,
    pub dst_native_bytes: usize,
    pub dst_use_4state: bool,
    pub select: Option<(usize, usize)>,
    pub dynamic_select: Option<DynamicBitSelect>,
    pub rhs_select: Option<(usize, usize)>,
    pub expr: Expression,
    /// FF current byte offset for the write-log push helper.
    /// Populated by `apply_values_ptr` only when the destination is a
    /// 2-state FF with width ≤ 64.  `None` for wide/4-state paths;
    /// those continue to use only the direct store.
    pub ff_log_offset: Option<u32>,
    /// True when `dst` points to the FF current slot (packed layout).
    /// In packed mode the eval_step skips the write_native_value call —
    /// the FF current slot is owned by `ff_commit_from_log` replay at
    /// cycle end.  False for dual-slot multi-RMW FFs (dst points to
    /// next slot, direct write is the intermediate state for cache
    /// forwarding).
    pub ff_is_packed: bool,
    /// Sign-extend the RHS to dst_width before the store (see
    /// ProtoExpression::store_sign_extend_from).
    pub rhs_sign_extend: bool,
}

impl AssignStatement {
    pub fn eval_step(&self, mask_cache: &mut MaskCache) {
        let value = self.expr.eval(mask_cache);
        let value = if let Some((beg, end)) = self.rhs_select {
            let value = value.expand(value.width().max(beg + 1), false);
            value.select(beg, end)
        } else {
            value
        };
        let value = if self.rhs_sign_extend && value.width() < self.dst_width {
            value.expand(self.dst_width, true).into_owned()
        } else {
            value
        };
        if let Some(dyn_sel) = &self.dynamic_select {
            let Some(idx) = dyn_sel.index_expr.eval(mask_cache).to_usize() else {
                return;
            };
            let Some((beg, end, skip)) = dyn_sel.write_bounds(idx, self.dst_width) else {
                return;
            };
            let value = if skip == 0 {
                value
            } else {
                value
                    .expand(dyn_sel.window, false)
                    .select(dyn_sel.window - 1, skip)
            };
            let mut current = unsafe {
                read_native_value(
                    self.dst,
                    self.dst_native_bytes,
                    self.dst_use_4state,
                    self.dst_width as u32,
                    false,
                )
            };
            current.assign(value, beg, end);
            if !self.ff_is_packed {
                unsafe {
                    write_native_value(
                        self.dst,
                        self.dst_native_bytes,
                        self.dst_use_4state,
                        &current,
                    );
                }
            }
            // dynamic_select RMW log push.  Offset is static (dyn_sel
            // only selects bit ranges within a packed-bitfield FF dst).
            // Wide FFs split into per-word entries; see `emit_ff_log`.
            if let Some(offset) = self.ff_log_offset {
                emit_ff_log(
                    &current,
                    offset,
                    self.dst_native_bytes,
                    self.dst_use_4state,
                    None,
                );
            }
        } else if let Some((beg, end)) = self.select {
            let mut current = unsafe {
                read_native_value(
                    self.dst,
                    self.dst_native_bytes,
                    self.dst_use_4state,
                    self.dst_width as u32,
                    false,
                )
            };
            current.assign(value, beg, end);
            if !self.ff_is_packed {
                unsafe {
                    write_native_value(
                        self.dst,
                        self.dst_native_bytes,
                        self.dst_use_4state,
                        &current,
                    );
                }
            }
            // select RMW log push.  `current` after assign holds the
            // final merged value the direct store deposited.  A wide FF
            // narrows to the select's byte span; see `emit_ff_log`.
            if let Some(offset) = self.ff_log_offset {
                emit_ff_log(
                    &current,
                    offset,
                    self.dst_native_bytes,
                    self.dst_use_4state,
                    self.select,
                );
            }
        } else {
            let mut value = value;
            value.trunc(self.dst_width);
            if !self.ff_is_packed {
                unsafe {
                    write_native_value(
                        self.dst,
                        self.dst_native_bytes,
                        self.dst_use_4state,
                        &value,
                    );
                }
            }
            // Interpret-path log push.  Mirrors the JIT-side emit at
            // build_binary so both paths produce matching WriteLogEntry
            // sequences.  Narrow FFs (dst_width ≤ 64) emit one payload
            // entry plus an optional 4-state mask entry at `offset + nb`.
            // Wide FFs (dst_width > 64) emit one entry per 8-byte word,
            // with parallel mask entries when use_4state is set.
            if let Some(offset) = self.ff_log_offset {
                emit_ff_log(
                    &value,
                    offset,
                    self.dst_native_bytes,
                    self.dst_use_4state,
                    None,
                );
            }
        }
    }

    pub fn gather_variable(&self, inputs: &mut Vec<*const u8>, outputs: &mut Vec<*const u8>) {
        self.expr.gather_variable(inputs, outputs);
        if let Some(dyn_sel) = &self.dynamic_select {
            dyn_sel.index_expr.gather_variable(inputs, &mut vec![]);
        }
        outputs.push(self.dst);
    }
}

impl AssignDynamicStatement {
    pub fn eval_step(&self, mask_cache: &mut MaskCache) {
        let idx_val = self.dst_index_expr.eval(mask_cache);
        let Some(idx) = idx_val.to_usize_saturating() else {
            return;
        };
        // IEEE 1800-2023 11.5.1: a write through an out-of-range index has
        // no effect.  Clamping, which is what this did, overwrites the last
        // element with a value the design meant for nobody.
        if idx >= self.dst_num_elements {
            return;
        }
        let dst = unsafe { self.dst_base_ptr.offset(self.dst_stride * idx as isize) };

        let value = self.expr.eval(mask_cache);
        let value = if let Some((beg, end)) = self.rhs_select {
            let value = value.expand(value.width().max(beg + 1), false);
            value.select(beg, end)
        } else {
            value
        };
        let value = if self.rhs_sign_extend && value.width() < self.dst_width {
            value.expand(self.dst_width, true).into_owned()
        } else {
            value
        };
        // Runtime offset for write-log push:
        //   ff_log_base_current_offset + idx * dst_stride.
        // Compute once here; emit after the matching write.  4-state
        // FFs additionally push a mask_xz entry at `offset + nb`.
        let log_offset = self.ff_log_base_current_offset.map(|base| {
            let runtime = base as isize + self.dst_stride * idx as isize;
            runtime as u32
        });
        let use_4state = self.dst_use_4state;
        // `emit_ff_log` covers wide elements; the prior hand-rolled push tagged
        // the narrow entry `width_class = nb`, which `ff_commit_from_log` drops
        // for nb ∉ {1,2,4,8} — losing every wide dynamic-index FF write.
        let push_log = |current: &Value| {
            if let Some(offset) = log_offset {
                emit_ff_log(current, offset, self.dst_native_bytes, use_4state, None);
            }
        };
        if let Some(dyn_sel) = &self.dynamic_select {
            let Some(dyn_idx) = dyn_sel.index_expr.eval(mask_cache).to_usize() else {
                return;
            };
            let Some((beg, end, skip)) = dyn_sel.write_bounds(dyn_idx, self.dst_width) else {
                return;
            };
            let value = if skip == 0 {
                value
            } else {
                value
                    .expand(dyn_sel.window, false)
                    .select(dyn_sel.window - 1, skip)
            };
            let mut current = unsafe {
                read_native_value(
                    dst,
                    self.dst_native_bytes,
                    self.dst_use_4state,
                    self.dst_width as u32,
                    false,
                )
            };
            current.assign(value, beg, end);
            if !self.ff_is_packed {
                unsafe {
                    write_native_value(dst, self.dst_native_bytes, self.dst_use_4state, &current)
                };
            }
            push_log(&current);
        } else if let Some((beg, end)) = self.select {
            let mut current = unsafe {
                read_native_value(
                    dst,
                    self.dst_native_bytes,
                    self.dst_use_4state,
                    self.dst_width as u32,
                    false,
                )
            };
            current.assign(value, beg, end);
            if !self.ff_is_packed {
                unsafe {
                    write_native_value(dst, self.dst_native_bytes, self.dst_use_4state, &current)
                };
            }
            push_log(&current);
        } else {
            let mut value = value;
            value.trunc(self.dst_width);
            if !self.ff_is_packed {
                unsafe {
                    write_native_value(dst, self.dst_native_bytes, self.dst_use_4state, &value)
                };
            }
            push_log(&value);
        }
    }

    pub fn gather_variable(&self, inputs: &mut Vec<*const u8>, outputs: &mut Vec<*const u8>) {
        self.dst_index_expr.gather_variable(inputs, &mut vec![]);
        self.expr.gather_variable(inputs, &mut vec![]);
        if let Some(dyn_sel) = &self.dynamic_select {
            dyn_sel.index_expr.gather_variable(inputs, &mut vec![]);
        }
        for i in 0..self.dst_num_elements {
            let ptr =
                unsafe { self.dst_base_ptr.offset(self.dst_stride * i as isize) as *const u8 };
            outputs.push(ptr);
        }
    }
}

#[derive(Clone)]
pub struct ProtoAssignStatement {
    pub dst: VarOffset,
    pub dst_width: usize,
    pub select: Option<(usize, usize)>,
    pub dynamic_select: Option<Box<ProtoDynamicBitSelect>>,
    pub rhs_select: Option<(usize, usize)>,
    pub expr: ProtoExpression,
    /// Canonical (current) byte offset for FF variables.
    /// Used by append_ff_next_copies to compute the next offset and
    /// by gather_ff_canonical_offsets for dependency analysis.
    pub dst_ff_current_offset: isize,
    /// A COMBINATIONAL write that lands in FF storage: store it directly
    /// into the current slot and push no write-log entry.
    ///
    /// `dst.is_ff()` says where a write lands, not that it is a flop write,
    /// and the two part company when a packed word is half comb-driven and
    /// half `always_ff`-driven (one word carries one drive kind), or when a
    /// runtime-indexed array forces every element FF for a uniform stride.
    /// Without this the write would be logged and committed at the next
    /// clock edge, arriving one edge late.
    pub comb_direct: bool,
    /// Source location from the original assign statement.
    pub token: TokenRange,
}

// `token` is a per-test source position (differs even between otherwise
// identical assigns), so it is excluded from both `Debug` and `Hash`. That makes
// the `Hash`-derived chunk / comb-list fingerprints token-agnostic: two
// structurally identical assigns from different source locations hash the same,
// which is sound because `token` never affects codegen (it feeds diagnostics
// only). The exhaustive destructure in each impl makes adding a field a compile
// error here, so a new codegen-affecting field can never be silently dropped
// from the fingerprint.
impl std::fmt::Debug for ProtoAssignStatement {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let ProtoAssignStatement {
            dst,
            dst_width,
            select,
            dynamic_select,
            rhs_select,
            expr,
            dst_ff_current_offset,
            comb_direct,
            token: _,
        } = self;
        f.debug_struct("ProtoAssignStatement")
            .field("dst", dst)
            .field("dst_width", dst_width)
            .field("select", select)
            .field("dynamic_select", dynamic_select)
            .field("rhs_select", rhs_select)
            .field("expr", expr)
            .field("dst_ff_current_offset", dst_ff_current_offset)
            .field("comb_direct", comb_direct)
            .finish()
    }
}

impl std::hash::Hash for ProtoAssignStatement {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        let ProtoAssignStatement {
            dst,
            dst_width,
            select,
            dynamic_select,
            rhs_select,
            expr,
            dst_ff_current_offset,
            comb_direct,
            token: _,
        } = self;
        comb_direct.hash(state);
        dst.hash(state);
        dst_width.hash(state);
        select.hash(state);
        dynamic_select.hash(state);
        rhs_select.hash(state);
        expr.hash(state);
        // Only an FF destination has a current slot; a comb one keeps a stale
        // value through relocation.
        if dst.is_ff() {
            dst_ff_current_offset.hash(state);
        }
    }
}

impl ProtoAssignStatement {
    /// The RHS width a store's sign extension must actually reach, or `None`
    /// when it cannot be observed: `Value::assign` clips to `[end..beg]`, so a
    /// static field no wider than the RHS discards every extended bit.
    /// Runtime-indexed destinations are reported as visible regardless.
    pub fn visible_store_sign_extend(&self) -> Option<usize> {
        if self.rhs_select.is_some() {
            return None;
        }
        let from_width = self.expr.store_sign_extend_from(self.dst_width)?;
        let landed = match self.select {
            Some((beg, end)) if self.dynamic_select.is_none() => beg.saturating_sub(end) + 1,
            _ => self.dst_width,
        };
        (landed > from_width).then_some(from_width)
    }

    /// # Safety
    /// `ff_values_ptr` and `comb_values_ptr` must point to valid buffers.
    pub unsafe fn apply_values_ptr(
        &self,
        ff_values_ptr: *mut u8,
        ff_len: usize,
        comb_values_ptr: *mut u8,
        comb_len: usize,
        use_4state: bool,
    ) -> AssignStatement {
        unsafe {
            let nb = calc_native_bytes(self.dst_width);
            let _vs = if use_4state { nb * 2 } else { nb };
            let dst = if self.dst.is_ff() {
                #[cfg(debug_assertions)]
                debug_assert!(
                    (self.dst.raw() as usize) + _vs <= ff_len,
                    "apply_values_ptr Assign: ff dst {} + vs {} > ff_len {} (width={})",
                    self.dst.raw(),
                    _vs,
                    ff_len,
                    self.dst_width,
                );
                ff_values_ptr.add(self.dst.raw() as usize)
            } else {
                #[cfg(debug_assertions)]
                debug_assert!(
                    (self.dst.raw() as usize) + _vs <= comb_len,
                    "apply_values_ptr Assign: comb dst {} + vs {} > comb_len {} (width={})",
                    self.dst.raw(),
                    _vs,
                    comb_len,
                    self.dst_width,
                );
                comb_values_ptr.add(self.dst.raw() as usize)
            };

            let expr = self.expr.apply_values_ptr(
                ff_values_ptr,
                ff_len,
                comb_values_ptr,
                comb_len,
                use_4state,
            );

            let dynamic_select = self
                .dynamic_select
                .as_ref()
                .map(|dyn_sel| DynamicBitSelect {
                    low_adjust: dyn_sel.low_adjust,
                    row_elements: dyn_sel.row_elements,
                    index_expr: Box::new(dyn_sel.index_expr.apply_values_ptr(
                        ff_values_ptr,
                        ff_len,
                        comb_values_ptr,
                        comb_len,
                        use_4state,
                    )),
                    elem_width: dyn_sel.elem_width,
                    window: dyn_sel.window,
                    num_elements: dyn_sel.num_elements,
                    limit: dyn_sel.limit,
                });

            // FF write log offset = canonical current byte offset.
            // Packed FFs have dst == Ff(current), dual-slot FFs have
            // dst == Ff(next); the canonical offset is always
            // `dst_ff_current_offset`.
            // 4-state FFs emit a second log entry for the mask_xz portion
            // at `dst_ff_current_offset + nb` (see eval_step).
            // Wide FFs (>64 bits) emit one log entry per 8-byte word; the
            // ff_log_offset records the canonical base and eval_step / JIT
            // codegen splits per word.
            // `comb_direct` separates "lands in ff_values" from "is a flop
            // write": a combinational write into an FF word stores directly
            // and logs nothing, or the log would deliver it one edge late.
            let emit_log = self.dst.is_ff() && !self.comb_direct;
            let ff_log_offset = if emit_log {
                Some(self.dst_ff_current_offset as u32)
            } else {
                None
            };
            let ff_is_packed = emit_log && (self.dst.raw() == self.dst_ff_current_offset);

            AssignStatement {
                dst,
                dst_width: self.dst_width,
                dst_native_bytes: nb,
                dst_use_4state: use_4state,
                select: self.select,
                dynamic_select,
                rhs_select: self.rhs_select,
                expr,
                ff_log_offset,
                ff_is_packed,
                rhs_sign_extend: self.rhs_select.is_none()
                    && self.expr.store_sign_extend_from(self.dst_width).is_some(),
            }
        }
    }
}

#[derive(Clone)]
pub struct IfStatement {
    pub cond: Option<Expression>,
    pub true_side: Vec<Statement>,
    pub false_side: Vec<Statement>,
}

impl IfStatement {
    pub fn eval_step(&self, mask_cache: &mut MaskCache, status: &mut SimStatus) -> ControlFlow {
        let cond = self
            .cond
            .as_ref()
            .is_some_and(|x| value_is_true(&x.eval(mask_cache)));

        if cond {
            for x in &self.true_side {
                if x.eval_step(mask_cache, status) == ControlFlow::Break {
                    return ControlFlow::Break;
                }
            }
        } else {
            for x in &self.false_side {
                if x.eval_step(mask_cache, status) == ControlFlow::Break {
                    return ControlFlow::Break;
                }
            }
        }
        ControlFlow::Continue
    }

    pub fn gather_variable(&self, inputs: &mut Vec<*const u8>, outputs: &mut Vec<*const u8>) {
        if let Some(x) = &self.cond {
            x.gather_variable(inputs, outputs);
        }

        for x in &self.true_side {
            x.gather_variable(inputs, outputs);
        }
        for x in &self.false_side {
            x.gather_variable(inputs, outputs);
        }
    }
}

/// A branch/arm condition is taken when its value has any set bit that is not
/// masked X/Z (matches Verilog's "non-zero, non-X" truth test).
fn value_is_true(v: &Value) -> bool {
    match v {
        Value::U64(x) => (x.payload & !x.mask_xz) != 0,
        Value::BigUint(x) => {
            let mut masks = x.mask_xz.iter_u64_digits();
            x.payload
                .iter_u64_digits()
                .any(|digit| digit & !masks.next().unwrap_or(0) != 0)
        }
    }
}

/// Multiway branch, kept flat (not a nested `If` chain) so a large `case`
/// doesn't build a statement tree deep enough to overflow the recursive
/// conv/eval/emit passes.
#[derive(Clone)]
pub struct CaseStatement {
    pub arms: Vec<CaseArm>,
    pub default: Vec<Statement>,
}

#[derive(Clone)]
pub struct CaseArm {
    pub cond: Expression,
    pub body: Vec<Statement>,
}

impl CaseStatement {
    pub fn eval_step(&self, mask_cache: &mut MaskCache, status: &mut SimStatus) -> ControlFlow {
        for arm in &self.arms {
            if value_is_true(&arm.cond.eval(mask_cache)) {
                for x in &arm.body {
                    if x.eval_step(mask_cache, status) == ControlFlow::Break {
                        return ControlFlow::Break;
                    }
                }
                return ControlFlow::Continue;
            }
        }
        for x in &self.default {
            if x.eval_step(mask_cache, status) == ControlFlow::Break {
                return ControlFlow::Break;
            }
        }
        ControlFlow::Continue
    }

    pub fn gather_variable(&self, inputs: &mut Vec<*const u8>, outputs: &mut Vec<*const u8>) {
        for arm in &self.arms {
            arm.cond.gather_variable(inputs, outputs);
            for x in &arm.body {
                x.gather_variable(inputs, outputs);
            }
        }
        for x in &self.default {
            x.gather_variable(inputs, outputs);
        }
    }
}

#[derive(Clone, Debug, Hash)]
pub struct ProtoIfStatement {
    pub cond: Option<ProtoExpression>,
    pub true_side: Vec<ProtoStatement>,
    pub false_side: Vec<ProtoStatement>,
}

impl ProtoIfStatement {
    /// # Safety
    /// `ff_values_ptr` and `comb_values_ptr` must point to valid buffers.
    pub unsafe fn apply_values_ptr(
        &self,
        ff_values_ptr: *mut u8,
        ff_len: usize,
        comb_values_ptr: *mut u8,
        comb_len: usize,
        use_4state: bool,
    ) -> IfStatement {
        unsafe {
            let cond = self.cond.as_ref().map(|x| {
                x.apply_values_ptr(ff_values_ptr, ff_len, comb_values_ptr, comb_len, use_4state)
            });
            let true_side: Vec<_> = self
                .true_side
                .iter()
                .map(|x| {
                    x.apply_values_ptr(ff_values_ptr, ff_len, comb_values_ptr, comb_len, use_4state)
                })
                .collect();
            let false_side: Vec<_> = self
                .false_side
                .iter()
                .map(|x| {
                    x.apply_values_ptr(ff_values_ptr, ff_len, comb_values_ptr, comb_len, use_4state)
                })
                .collect();

            IfStatement {
                cond,
                true_side,
                false_side,
            }
        }
    }
}

#[derive(Clone, Debug, Hash)]
pub struct ProtoCaseStatement {
    pub arms: Vec<ProtoCaseArm>,
    pub default: Vec<ProtoStatement>,
}

#[derive(Clone, Debug, Hash)]
pub struct ProtoCaseArm {
    pub cond: ProtoExpression,
    pub body: Vec<ProtoStatement>,
}

impl ProtoCaseStatement {
    /// # Safety
    /// `ff_values_ptr` and `comb_values_ptr` must point to valid buffers.
    pub unsafe fn apply_values_ptr(
        &self,
        ff_values_ptr: *mut u8,
        ff_len: usize,
        comb_values_ptr: *mut u8,
        comb_len: usize,
        use_4state: bool,
    ) -> CaseStatement {
        unsafe {
            let arms = self
                .arms
                .iter()
                .map(|arm| {
                    let cond = arm.cond.apply_values_ptr(
                        ff_values_ptr,
                        ff_len,
                        comb_values_ptr,
                        comb_len,
                        use_4state,
                    );
                    let body = arm
                        .body
                        .iter()
                        .map(|x| {
                            x.apply_values_ptr(
                                ff_values_ptr,
                                ff_len,
                                comb_values_ptr,
                                comb_len,
                                use_4state,
                            )
                        })
                        .collect();
                    CaseArm { cond, body }
                })
                .collect();
            let default = self
                .default
                .iter()
                .map(|x| {
                    x.apply_values_ptr(ff_values_ptr, ff_len, comb_values_ptr, comb_len, use_4state)
                })
                .collect();

            CaseStatement { arms, default }
        }
    }
}

fn extract_display_args(
    context: &mut Context,
    inputs: &[SystemFunctionInput],
) -> Result<(String, Vec<ProtoExpression>), SimulatorError> {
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
) -> Result<(String, Vec<ProtoExpression>), SimulatorError> {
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
) -> Result<(String, Vec<ProtoExpression>), SimulatorError> {
    let specs = string_type_utils::format_arg_specs(&format_str, args.len());
    let mut exprs = Vec::new();
    // Whether each argument is a handle (printed by its text).
    let mut handle_args = Vec::new();
    for (input, spec) in args.iter().zip(&specs) {
        // A `string` constant has no simulator variable behind it, so its
        // bytes are taken here. A runtime `string` printed by `%s` passes its
        // handle; under any other conversion it prints the bytes of its text.
        let (proto, is_handle) = if let Some(x) = string_arg_expression(&input.0) {
            (x, false)
        } else if string_type_utils::is_expr(&input.0) && matches!(spec, Some('s' | 'S')) {
            let r#type = input.0.comptime().r#type.clone();
            (ProtoExpression::conv_for(context, &input.0, &r#type)?, true)
        } else {
            (Conv::conv(context, &input.0)?, false)
        };
        exprs.push(proto);
        handle_args.push(is_handle);
    }

    if handle_args.iter().any(|x| *x) {
        format_str = string_type_utils::mark_handle_specs(&format_str, &handle_args);
    }

    Ok((format_str, exprs))
}

/// A constant `string` argument, as the byte value `%s` renders.
fn string_arg_expression(expr: &air::Expression) -> Option<ProtoExpression> {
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
    Some(ProtoExpression::Value {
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

impl Conv<&air::Statement> for Vec<ProtoStatement> {
    fn conv(context: &mut Context, src: &air::Statement) -> Result<Self, SimulatorError> {
        let mut result = match src {
            air::Statement::Assign(x) => Conv::conv(context, x)?,
            air::Statement::FunctionCall(x) => Conv::conv(context, x.as_ref())?,
            air::Statement::If(x) => {
                let x: ProtoIfStatement = Conv::conv(context, x)?;
                vec![ProtoStatement::If(x)]
            }
            air::Statement::Case(c) => {
                // Isolate the `pending_statements` each arm condition produces (an
                // inlined function in the case target or a pattern) — whether any
                // arm has such pending decides flat vs. nested lowering below.
                let mut converted: Vec<(
                    ProtoExpression,
                    Vec<ProtoStatement>,
                    Vec<ProtoStatement>,
                )> = Vec::new();
                let mut any_cond_pending = false;
                for (arm, mut cond_expr) in c.arms.iter().zip(c.arm_conditions()) {
                    // An arm condition is built unevaluated, and evaluating
                    // it sizes each comparison as in an `if`.
                    cond_expr.eval_comptime(&mut context.scope().analyzer_context, None);
                    let cond: ProtoExpression = Conv::conv(context, &cond_expr)?;
                    let cond_pending = std::mem::take(&mut context.pending_statements);
                    any_cond_pending |= !cond_pending.is_empty();
                    let mut body: Vec<ProtoStatement> = Vec::new();
                    for s in &arm.body {
                        let v: Vec<ProtoStatement> = Conv::conv(context, s)?;
                        body.extend(v);
                    }
                    converted.push((cond, cond_pending, body));
                }
                let mut default: Vec<ProtoStatement> = Vec::new();
                for s in &c.default {
                    let v: Vec<ProtoStatement> = Conv::conv(context, s)?;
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
                        let if_stmt = ProtoIfStatement {
                            cond: Some(cond),
                            true_side: body,
                            false_side: std::mem::take(&mut tail),
                        };
                        cond_pending.push(ProtoStatement::If(if_stmt));
                        tail = cond_pending;
                    }
                    tail
                } else {
                    // Pure conditions: keep the arms flat (the whole point — a
                    // deep nested tree is what overflows on a big `case`).
                    let arms = converted
                        .into_iter()
                        .map(|(cond, _pending, body)| ProtoCaseArm { cond, body })
                        .collect();
                    vec![ProtoStatement::Case(ProtoCaseStatement { arms, default })]
                }
            }
            air::Statement::IfReset(x) => {
                let x: ProtoIfStatement = Conv::conv(context, x)?;
                vec![ProtoStatement::If(x)]
            }
            air::Statement::SystemFunctionCall(x) => match &x.kind {
                SystemFunctionKind::Display(inputs) => {
                    let (format_str, exprs) = extract_display_args(context, inputs)?;
                    vec![ProtoStatement::SystemFunctionCall(
                        ProtoSystemFunctionCall::Display {
                            format_str,
                            args: exprs,
                        },
                    )]
                }
                SystemFunctionKind::Write(inputs) => {
                    let (format_str, exprs) = extract_display_args(context, inputs)?;
                    vec![ProtoStatement::SystemFunctionCall(
                        ProtoSystemFunctionCall::Write {
                            format_str,
                            args: exprs,
                        },
                    )]
                }
                SystemFunctionKind::Readmemh(input, output) => {
                    let filename =
                        string_type_utils::conv_text(context, &input.0)?.ok_or_else(|| {
                            SimulatorError::unsupported_description(&x.comptime.token)
                        })?;
                    let call = match output {
                        // Left for `resolve_hier_refs` (see the `hier` field).
                        air::SystemFunctionOutput::Hier(hier) => {
                            ProtoSystemFunctionCall::Readmemh {
                                filename,
                                elements: Vec::new(),
                                width: 0,
                                hier: Some(Box::new(ProtoReadmemhHier {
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
                            ProtoSystemFunctionCall::Readmemh {
                                filename,
                                elements: readmemh_elements(meta),
                                width: meta.width,
                                hier: None,
                            }
                        }
                    };
                    vec![ProtoStatement::SystemFunctionCall(call)]
                }
                SystemFunctionKind::Assert { kind, cond, args } => {
                    let condition: ProtoExpression = Conv::conv(context, &cond.0)?;
                    let (format_str, exprs) = extract_display_args(context, args)?;
                    vec![ProtoStatement::SystemFunctionCall(
                        ProtoSystemFunctionCall::Assert {
                            kind: *kind,
                            condition,
                            format_str,
                            args: exprs,
                        },
                    )]
                }
                SystemFunctionKind::Finish => {
                    vec![ProtoStatement::SystemFunctionCall(
                        ProtoSystemFunctionCall::Finish,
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
                let tb_ret: Option<(VarId, RetWidthCheck)> = match &x.ret {
                    None => None,
                    Some(dst) => {
                        if dst.index.indices.is_empty()
                            && dst.select.0.is_empty()
                            && dst.select.1.is_none()
                        {
                            let check = if let Some(w) = x.ret_width {
                                RetWidthCheck::Exact(w)
                            } else if x.ret_strict {
                                RetWidthCheck::Max64
                            } else {
                                RetWidthCheck::Dst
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
                            ProtoTbMethodKind::ClockNext { count, period }
                        } else {
                            ProtoTbMethodKind::ClockStart {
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
                        ProtoTbMethodKind::ResetAssert {
                            clock: *clock,
                            duration,
                        }
                    }
                    air::TbMethod::FileOpen { name, append } => {
                        let path =
                            string_type_utils::conv_text(context, &name.0)?.ok_or_else(|| {
                                SimulatorError::unsupported_description(&name.0.token_range())
                            })?;
                        ProtoTbMethodKind::FileOpen {
                            path,
                            append: *append,
                        }
                    }
                    air::TbMethod::FileWrite { args } => {
                        let (format_str, exprs) = extract_display_args(context, args)?;
                        ProtoTbMethodKind::FileWrite {
                            format_str,
                            args: exprs,
                        }
                    }
                    air::TbMethod::FileClose => ProtoTbMethodKind::FileClose,
                    air::TbMethod::FileFlush => ProtoTbMethodKind::FileFlush,
                    air::TbMethod::Component { method, args } => {
                        let args = args
                            .iter()
                            .map(|a| match a {
                                air::ComponentArg::Ref(r) => Ok(ProtoComponentArg::Ref(Box::new(
                                    conv_component_ref(context, r)?,
                                ))),
                                air::ComponentArg::Value(a) => {
                                    if let Some(text) = string_type_utils::conv_text(context, &a.0)?
                                    {
                                        Ok(ProtoComponentArg::Text(text))
                                    } else {
                                        let expr: ProtoExpression = Conv::conv(context, &a.0)?;
                                        Ok(ProtoComponentArg::Expr(expr))
                                    }
                                }
                            })
                            .collect::<Result<Vec<_>, SimulatorError>>()?;
                        ProtoTbMethodKind::Component {
                            method: *method,
                            args,
                            ret: tb_ret,
                        }
                    }
                    air::TbMethod::RandomSeed { value } => {
                        let value: ProtoExpression = Conv::conv(context, value)?;
                        ProtoTbMethodKind::RandomSeed { value }
                    }
                    air::TbMethod::RandomGet { width, signed } => ProtoTbMethodKind::RandomGet {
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
                        let min: ProtoExpression = Conv::conv(context, min)?;
                        let max: ProtoExpression = Conv::conv(context, max)?;
                        ProtoTbMethodKind::RandomGetRange {
                            min,
                            max,
                            width: *width,
                            signed: *signed,
                            ret: tb_ret,
                        }
                    }
                    air::TbMethod::RandomGetSeed => {
                        ProtoTbMethodKind::RandomGetSeed { ret: tb_ret }
                    }
                    air::TbMethod::Queue {
                        op,
                        value,
                        width,
                        signed,
                        four_state,
                        capacity,
                    } => {
                        let value: Option<ProtoExpression> = match value {
                            Some(v) => Some(Conv::conv(context, v)?),
                            None => None,
                        };
                        ProtoTbMethodKind::Queue {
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
                            string_type_utils::conv_text(context, x)?.ok_or_else(|| {
                                SimulatorError::unsupported_description(&x.token_range())
                            })
                        };
                        let name = text(context, name)?;
                        let op = match op {
                            air::RuntimeArgOp::Exists => ProtoRuntimeArgOp::Exists,
                            air::RuntimeArgOp::GetInt { default } => {
                                ProtoRuntimeArgOp::GetInt(Conv::conv(context, default)?)
                            }
                            air::RuntimeArgOp::GetString { default } => {
                                // The text, whose length is known only at run
                                // time, lands in a `string` as its handle;
                                // bits of it would need that length.
                                if let Some(dst) = &x.ret
                                    && !string_type_utils::is_var(context, &dst.id)
                                {
                                    return Err(SimulatorError::unsupported_string_operation(
                                        "a bit operation",
                                        &dst.token,
                                    ));
                                }
                                ProtoRuntimeArgOp::GetString(text(context, default)?)
                            }
                        };
                        ProtoTbMethodKind::RuntimeArg {
                            name,
                            op,
                            ret: tb_ret,
                        }
                    }
                };
                vec![ProtoStatement::TbMethodCall {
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
                    let stmts: Vec<ProtoStatement> = Conv::conv(context, stmt)?;
                    body.extend(stmts);
                }

                let token = x.token;
                let resolve_bound = |b: &air::ForBound,
                                     ctx: &mut Context|
                 -> Result<ProtoForBound, SimulatorError> {
                    match b {
                        air::ForBound::Const(v, signed) => {
                            Ok(ProtoForBound::Const(*v as u64, *signed))
                        }
                        air::ForBound::Expression(expr) => {
                            // Must not fold via eval_value: the analyzer's
                            // Context holds the last-tracked value of any
                            // mutable variable in `expr`, not its value at
                            // each runtime iteration of an enclosing loop.
                            let proto_expr: ProtoExpression = Conv::conv(ctx, expr.as_ref())
                                .map_err(|_| SimulatorError::unsupported_description(&token))?;
                            Ok(ProtoForBound::Dynamic(proto_expr))
                        }
                    }
                };
                let range = match &x.range {
                    air::ForRange::Forward {
                        start,
                        end,
                        inclusive,
                        step,
                    } => ProtoForRange::Forward {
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
                    } => ProtoForRange::Reverse {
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
                    } => ProtoForRange::Stepped {
                        start: resolve_bound(start, context)?,
                        end: resolve_bound(end, context)?,
                        inclusive: *inclusive,
                        step: *step as u64,
                        op: *op,
                    },
                };

                vec![ProtoStatement::For(Box::new(ProtoForStatement {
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
            air::Statement::Break => vec![ProtoStatement::Break],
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

impl Conv<&air::AssignStatement> for Vec<ProtoStatement> {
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
fn sample_overwritten_reads(context: &mut Context, stores: &mut [ProtoStatement]) {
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
            ProtoStatement::Assign(x) => {
                let select = x.select.filter(|_| x.dynamic_select.is_none());
                let next_slot = x.dst.is_ff() && !x.comb_direct;
                (&mut x.expr, x.rhs_select, (x.dst, x.dst), select, next_slot)
            }
            ProtoStatement::AssignDynamic(x) => {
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
                stored.get(var).is_some_and(|x| {
                    x.iter()
                        .any(|x| crate::ir::module::ranges_overlap(*x, *range))
                }) || stored_spans.iter().any(|(a, b)| a <= var && var <= b)
            }) || read_ranges.iter().any(|&(is_ff, base, stride, num)| {
                let (first, last) = span(VarOffset::new(is_ff, base), stride, num);
                stored.range(first..=last).next().is_some()
                    || stored_spans.iter().any(|(a, b)| *a <= last && first <= *b)
            });
            if overwritten {
                *expr = super::expression::snapshot_expression(context, expr.clone());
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
) -> Result<Vec<ProtoStatement>, SimulatorError> {
    let [dst] = src.dst.as_slice() else {
        return conv_assign_statements_inner(context, src);
    };
    if !string_type_utils::is_var(context, &dst.id) {
        // A non-string destination reads a string as bits.
        return conv_assign_statements_inner(context, src);
    }

    // A runtime `string` destination stores the handle of the string it is
    // given (the analyzer rejects anything else).
    string_type_utils::check_dst(
        &dst.comptime.r#type,
        &dst.select,
        "a bit operation",
        &dst.token,
    )?;
    if remaining_array_shape(context, &dst.id, &dst.index).is_none() {
        let expr = ProtoExpression::conv_for(context, &src.expr, &dst.comptime.r#type)?;
        return Ok(vec![ProtoStatement::conv_local_assignment(
            context,
            src,
            dst,
            Some(expr),
        )?]);
    }
    // A whole array of `string`s, copied element by element.
    let mut x = src.clone();
    x.expr = string_type_utils::to_handle_expr(context, &src.expr)?;
    x.width = Some(crate::string_pool::HANDLE_WIDTH);
    conv_assign_statements_inner(context, &x)
}

fn conv_assign_statements_inner(
    context: &mut Context,
    src: &air::AssignStatement,
) -> Result<Vec<ProtoStatement>, SimulatorError> {
    {
        let in_initial = context.in_initial;
        let in_comb = context.in_comb;

        // Array-shaped assignment (`assign out = arr;`, `s[0] = arr;`), which
        // the single-stmt conv path below can't address.
        if src.dst.len() == 1 {
            let dst0 = &src.dst[0];
            if let Some(dst_shape) = remaining_array_shape(context, &dst0.id, &dst0.index) {
                let total: usize = dst_shape.iter().map(|d| d.unwrap_or(1)).product();
                if let Some(elements) =
                    super::expression::array_slice_elements(context, &src.expr, None)?
                {
                    if elements.len() != total {
                        return Err(SimulatorError::unsupported_description(&src.token));
                    }
                    let mut result = Vec::with_capacity(total);
                    let elements = elements
                        .into_iter()
                        .map(|expr| super::expression::snapshot_expression(context, expr))
                        .collect::<Vec<_>>();
                    let mut sampled_dst = dst0.clone();
                    super::expression::snapshot_selectors(context, &mut sampled_dst.index.indices)?;
                    super::expression::snapshot_selectors(context, &mut sampled_dst.select.0)?;
                    for (i, expr) in elements.into_iter().enumerate() {
                        let mut dst = sampled_dst.clone();
                        dst.index.append(&air::VarIndex::from_index(i, &dst_shape));
                        dst.comptime.r#type.array.clear();
                        let assign =
                            ProtoStatement::conv_local_assignment(context, src, &dst, Some(expr))?;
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
                        let proto: ProtoAssignStatement = Conv::conv(context, &element_assign)?;
                        result.push(ProtoStatement::Assign(proto));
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
                        let proto: ProtoAssignStatement = Conv::conv(context, &element_assign)?;
                        result.push(ProtoStatement::Assign(proto));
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
                        let proto: ProtoAssignStatement = Conv::conv(context, &element_assign)?;
                        result.push(ProtoStatement::Assign(proto));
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
                    let expr_context: ExpressionContext = (&call.comptime.expr_context).into();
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
                        result.push(ProtoStatement::Assign(ProtoAssignStatement {
                            dst,
                            dst_width,
                            select: None,
                            dynamic_select: None,
                            rhs_select: None,
                            expr: ProtoExpression::Variable {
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
                let proto: ProtoAssignStatement = Conv::conv(context, &element_assign)?;
                result.push(ProtoStatement::Assign(proto));
            }
            return Ok(result);
        }

        if src.dst.len() <= 1 {
            let stmt: ProtoStatement = Conv::conv(context, src)?;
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

        let mut expr: ProtoExpression = Conv::conv(context, &src.expr)?;
        // Size before the windows slice the RHS: a width-0 sentinel would
        // slice as zero, and an unsized signed literal would leave the high
        // windows reading zero instead of sign bits.
        let width = src.width.unwrap();
        size_literal_rhs(&mut expr, None, None, width);
        // The store of a window extends no further than that window.
        if expr.store_sign_extend_from(width).is_some() {
            expr = ProtoExpression::Resize {
                x: Box::new(expr),
                width,
                sign_extend: true,
                expr_context: ExpressionContext {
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

                let need_dynamic = crate::ir::expression::packed_select_needs_dynamic(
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

                result.push(ProtoStatement::Assign(ProtoAssignStatement {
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

                let index_proto = build_linear_index_expr(context, &array_shape, &dst.index)?;

                result.push(ProtoStatement::AssignDynamic(Box::new(
                    ProtoAssignDynamicStatement {
                        dst_base,
                        dst_stride: stride,
                        dst_num_elements: num_elements,
                        dst_index_expr: index_proto,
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

/// Push FF write-log entries for `value` at canonical `base_offset`.
/// The payload goes at `base_offset` and, in 4-state, the mask at
/// `base_offset + nb`.
///
/// SAFETY: requires an `EVENT_WRITE_LOG` buffer to be installed; no-op
/// otherwise.
/// `span` is the `(high, low)` BIT range when the write is a statically
/// bounded slice of an FF wider than 8 bytes: only those bytes changed, so
/// the push is narrowed to them.  None (runtime index, or a genuine
/// whole-element store) logs the whole element.
fn emit_ff_log(
    value: &Value,
    base_offset: u32,
    nb: usize,
    use_4state: bool,
    span: Option<(usize, usize)>,
) {
    let nb_u16 = nb as u16;
    let nb_u32 = nb as u32;
    if nb <= 8 {
        let payload = value.payload_u64();
        unsafe {
            event_write_log_push_static(base_offset, payload, nb_u16);
            if use_4state {
                let mask = value.mask_xz_u128() as u64;
                event_write_log_push_static(base_offset + nb_u32, mask, nb_u16);
            }
        }
        return;
    }
    // Up to 16 bytes goes to the narrow pool, as the compiled paths log it:
    // one commit can hold interpreted and compiled writes, and it applies the
    // narrow pool before the wide one.
    if nb <= 16 {
        let payload = value.payload_u128();
        let mask = use_4state.then(|| value.mask_xz_u128());
        let window = span.and_then(|(hi, lo)| log_window_for_span(lo / 8, hi / 8, nb));
        let pieces = match window {
            Some((start, w)) => vec![(start, w)],
            None => (0..nb).step_by(8).map(|i| (i, 8)).collect(),
        };
        for (start, w) in pieces {
            let shift = start * 8;
            unsafe {
                event_write_log_push_static(
                    base_offset + start as u32,
                    (payload >> shift) as u64,
                    w as u16,
                );
                if let Some(m) = mask {
                    event_write_log_push_static(
                        base_offset + nb_u32 + start as u32,
                        (m >> shift) as u64,
                        w as u16,
                    );
                }
            }
        }
        return;
    }
    // Wide: one contiguous byte buffer per side.
    let n_words = nb / 8;
    let payload_digits: Vec<u64> = match value {
        Value::U64(v) => vec![v.payload],
        Value::BigUint(v) => v.payload.to_u64_digits(),
    };
    let mut payload_bytes: Vec<u8> = Vec::with_capacity(n_words * 8);
    for i in 0..n_words {
        let p = payload_digits.get(i).copied().unwrap_or(0);
        payload_bytes.extend_from_slice(&p.to_le_bytes());
    }
    let (skip, span_len) = match span.and_then(|(hi, lo)| static_field_byte_span(hi, lo, nb)) {
        Some((blo, blen)) if blo + blen <= payload_bytes.len() => (blo, blen),
        _ => (0, nb),
    };
    unsafe {
        event_write_log_push_wide_range(
            base_offset + skip as u32,
            payload_bytes.as_ptr().add(skip),
            span_len,
        );
    }
    if use_4state {
        let mask_digits: Vec<u64> = match value {
            Value::U64(v) => vec![v.mask_xz],
            Value::BigUint(v) => v.mask_xz.to_u64_digits(),
        };
        let mut mask_bytes: Vec<u8> = Vec::with_capacity(n_words * 8);
        for i in 0..n_words {
            let m = mask_digits.get(i).copied().unwrap_or(0);
            mask_bytes.extend_from_slice(&m.to_le_bytes());
        }
        let (mskip, mlen) = if skip + span_len <= mask_bytes.len() {
            (skip, span_len)
        } else {
            (0, nb)
        };
        unsafe {
            event_write_log_push_wide_range(
                base_offset + nb_u32 + mskip as u32,
                mask_bytes.as_ptr().add(mskip),
                mlen,
            );
        }
    }
}

/// Initial writes mirror to a distinct next slot only when the layout has one.
fn append_ff_next_copies(
    scope: &mut super::context::ScopeContext,
    stmts: &mut Vec<ProtoStatement>,
) {
    let mut extras = Vec::new();
    for s in stmts.iter() {
        match s {
            ProtoStatement::Assign(a) if a.dst.is_ff() => {
                if let Some(offset) = scope.ff_shadow_offset(a.dst_ff_current_offset) {
                    extras.push(ProtoStatement::Assign(ProtoAssignStatement {
                        dst: VarOffset::Ff(offset),
                        ..a.clone()
                    }));
                }
            }
            ProtoStatement::AssignDynamic(a) if a.dst_base.is_ff() => {
                if let Some(offset) = scope.ff_shadow_offset(a.dst_ff_current_base_offset) {
                    extras.push(ProtoStatement::AssignDynamic(Box::new(
                        ProtoAssignDynamicStatement {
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

/// Size a literal assignment RHS to the width its context evaluates it at.
///
/// The analyzer leaves an all-bit fill (`'0`/`'1`/`'x`/`'z`) unsized
/// (`width` 0) and lets the assignment context resolve it; the interpret
/// path fills it lazily at `assign`/`trunc` time.  The JIT backends
/// (Cranelift / AOT-C) materialize the value eagerly, so an unsized
/// sentinel would be filled to width 0 — all zeros — silently dropping the
/// value (e.g. `f.a = '1` reads back 0).
///
/// A signed literal is sized but still sign-extends at the store
/// (`ProtoExpression::store_sign_extend_from` keys on the expression's
/// `width`, not on the constant the analyzer evaluated).  Sizing it here
/// leaves the store nothing to do: a store path that cannot sign-extend
/// falls back to the interpreter, taking its enclosing statement with it.
pub(crate) fn size_literal_rhs(
    expr: &mut ProtoExpression,
    select: Option<(usize, usize)>,
    dyn_window: Option<usize>,
    dst_width: usize,
) {
    let ProtoExpression::Value {
        value,
        width,
        expr_context,
    } = expr
    else {
        return;
    };
    // Target is the number of bits actually written: the dynamic-select
    // window or the static bit-select width for a partial write, else the
    // full destination width.
    let target = dyn_window
        .or_else(|| select.map(|(beg, end)| beg - end + 1))
        .unwrap_or(dst_width);
    if target == 0 {
        return;
    }
    // A fill sentinel is the only literal without a width of its own.  For a
    // signed one the analyzer's evaluated constant can be wider than `width`;
    // requiring the payload between the two makes `expand` start from the
    // same sign bit the store would have.  A partial write is left alone: its
    // store extends to `dst_width`, not to the written window.
    let sentinel = value.width() == 0;
    let sign_extend = value.signed()
        && *width < target
        && (*width..=target).contains(&value.width())
        && target == dst_width;
    if !sentinel && !sign_extend {
        return;
    }
    *value = value.expand(target, sign_extend).into_owned();
    *width = target;
    expr_context.width = target;
}

/// The reads of an assignment's right-hand side, narrowed to the destination
/// window: a concat destructure may keep the whole source and slice it with
/// `rhs_select`, so the unnarrowed read would span every field.
pub(crate) fn gather_assign_rhs_reads(
    expr: &ProtoExpression,
    rhs_select: Option<(usize, usize)>,
    out: &mut Vec<(VarOffset, Option<(usize, usize)>)>,
) {
    if let Some((hi, lo)) = rhs_select
        && expr.gather_reads_in_window(hi, lo, out)
    {
        return;
    }
    expr.gather_reads_with_ranges(out);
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
    expr: &ProtoExpression,
    (hi, lo): (usize, usize),
) -> Option<(ProtoExpression, Option<(usize, usize)>)> {
    let ProtoExpression::Concatenation {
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
            && let ProtoExpression::Variable {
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
                ProtoExpression::Variable {
                    var_offset: *var_offset,
                    select: Some((sel_lo + rel_hi, sel_lo + rel_lo)),
                    dynamic_select: None,
                    width: w,
                    var_full_width: *var_full_width,
                    expr_context: ExpressionContext {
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
        ProtoExpression::Concatenation {
            elements: part.to_vec(),
            width,
            expr_context: ExpressionContext {
                width,
                signed: false,
            },
        },
        Some((rel_hi, rel_lo)),
    ))
}

impl Conv<&air::AssignStatement> for ProtoStatement {
    fn conv(context: &mut Context, src: &air::AssignStatement) -> Result<Self, SimulatorError> {
        // A child-instance destination has no offset yet — the instance tree is
        // not assembled at conv time — so it travels as a path.
        if let Some(hier) = &src.hier_dst {
            string_type_utils::check_dst(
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
            let expr = ProtoExpression::conv_for(context, &src.expr, &hier.comptime.r#type)?;
            return Ok(ProtoStatement::HierAssign(Box::new(ProtoHierAssign {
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

impl ProtoStatement {
    /// Aggregate lowering supplies an already sampled RHS for each projected
    /// destination. Keep address handling and FF mirroring on the scalar path.
    fn conv_local_assignment(
        context: &mut Context,
        src: &air::AssignStatement,
        dst: &air::AssignDestination,
        rhs: Option<ProtoExpression>,
    ) -> Result<Self, SimulatorError> {
        let id = dst.id;
        let in_initial = context.in_initial;
        let in_comb = context.in_comb;

        if !in_initial
            && src.dst.len() == 1
            && let Some(row_type) =
                crate::ir::expression::packed_range_row_type(context, id, &dst.select)
        {
            let mut expr = match rhs {
                Some(expr) => expr,
                None => Conv::conv(context, &src.expr)?,
            };
            let width = src.width.unwrap_or(expr.width());
            size_literal_rhs(&mut expr, None, Some(width), width);
            let expr = crate::ir::expression::snapshot_expression(context, expr);
            let meta = context.scope().variable_meta.get(&id).unwrap().clone();
            let dynamic_select = crate::ir::expression::build_packed_range_select(
                context,
                &dst.select,
                meta.r#type.width(),
                &row_type,
            )?;
            let element = &meta.elements[0];
            let comb_direct = element.is_ff() && in_comb && !in_initial;
            let offset = if element.is_ff() && !in_initial && !comb_direct {
                VarOffset::Ff(element.next_offset)
            } else {
                element.current
            };
            return Ok(ProtoStatement::Assign(ProtoAssignStatement {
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
            let need_dynamic = crate::ir::expression::packed_select_needs_dynamic(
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
                    return Ok(ProtoStatement::SequentialBlock(Vec::new()));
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
                    .push(ProtoStatement::Assign(ProtoAssignStatement {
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

            Ok(ProtoStatement::Assign(ProtoAssignStatement {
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

            let index_proto = build_linear_index_expr(context, &array_shape, &dst.index)?;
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

            Ok(ProtoStatement::AssignDynamic(Box::new(
                ProtoAssignDynamicStatement {
                    dst_base,
                    dst_stride: stride,
                    dst_num_elements: num_elements,
                    dst_index_expr: index_proto,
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

impl Conv<&air::AssignStatement> for ProtoAssignStatement {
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

            let need_dynamic = crate::ir::expression::packed_select_needs_dynamic(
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

        let mut expr: ProtoExpression = Conv::conv(context, &src.expr)?;
        size_literal_rhs(
            &mut expr,
            select,
            dynamic_select.as_ref().map(|d| d.window),
            dst_width,
        );

        Ok(ProtoAssignStatement {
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

impl Conv<&air::IfStatement> for ProtoIfStatement {
    fn conv(context: &mut Context, src: &air::IfStatement) -> Result<Self, SimulatorError> {
        let cond: ProtoExpression = Conv::conv(context, &src.cond)?;

        // A function call in the condition inlined its body into
        // `pending_statements` (these compute the condition). Capture it so the
        // per-statement drain below can't pull it into a branch, past the
        // condition read — `if f(x) {…}` would then read an uninitialised return
        // slot and never take. Restored before the `if`.
        let cond_pending = std::mem::take(&mut context.pending_statements);

        let mut true_side = vec![];
        for x in &src.true_side {
            let stmts: Vec<ProtoStatement> = Conv::conv(context, x)?;
            true_side.extend(stmts);
        }

        let mut false_side = vec![];
        for x in &src.false_side {
            let stmts: Vec<ProtoStatement> = Conv::conv(context, x)?;
            false_side.extend(stmts);
        }

        // Branch conversions drain their own per-statement pending, so anything
        // left now belongs after the condition's: keep condition-pending first.
        let mut pending = cond_pending;
        pending.append(&mut context.pending_statements);
        context.pending_statements = pending;

        Ok(ProtoIfStatement {
            cond: Some(cond),
            true_side,
            false_side,
        })
    }
}

impl Conv<&air::IfResetStatement> for ProtoIfStatement {
    fn conv(context: &mut Context, src: &air::IfResetStatement) -> Result<Self, SimulatorError> {
        let mut true_side = vec![];
        for x in &src.true_side {
            let stmts: Vec<ProtoStatement> = Conv::conv(context, x)?;
            true_side.extend(stmts);
        }

        let mut false_side = vec![];
        for x in &src.false_side {
            let stmts: Vec<ProtoStatement> = Conv::conv(context, x)?;
            false_side.extend(stmts);
        }

        Ok(ProtoIfStatement {
            cond: None,
            true_side,
            false_side,
        })
    }
}

impl Conv<&FunctionCall> for Vec<ProtoStatement> {
    fn conv(context: &mut Context, src: &FunctionCall) -> Result<Self, SimulatorError> {
        let mut result = Vec::new();

        // Clone to avoid borrow conflict with context
        let unsupported = || SimulatorError::unsupported_description(&src.comptime.token);
        let func = context
            .scope()
            .analyzer_context
            .functions
            .get(&src.id)
            .ok_or_else(unsupported)?
            .clone();
        let body = func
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
                    let mut proto_expr: ProtoExpression = Conv::conv(context, &array_expr.expr)?;
                    size_literal_rhs(&mut proto_expr, select, None, arg_meta.width);
                    let arg_element = &arg_meta.elements[arg_index];
                    result.push(ProtoStatement::Assign(ProtoAssignStatement {
                        dst: arg_element.current,
                        dst_width: arg_meta.width,
                        select,
                        dynamic_select: None,
                        rhs_select: None,
                        expr: proto_expr,
                        dst_ff_current_offset: 0,
                        comb_direct: false,
                        token: TokenRange::default(),
                    }));
                }
                continue;
            }

            if let Some(arg_meta) = arg_meta_clone.as_ref()
                && let Some(elements) =
                    super::expression::array_slice_elements(context, expr, None)?
            {
                if elements.len() != arg_meta.elements.len() {
                    return Err(SimulatorError::unsupported_description(&src.comptime.token));
                }
                result.append(&mut context.pending_statements);
                for (element, mut expr) in arg_meta.elements.iter().zip(elements) {
                    size_literal_rhs(&mut expr, None, None, arg_meta.width);
                    result.push(ProtoStatement::Assign(ProtoAssignStatement {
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
                    result.push(ProtoStatement::Assign(ProtoAssignStatement {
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
                            let parent_expr = ProtoExpression::Variable {
                                var_offset: parent_element.current,
                                select: None,
                                dynamic_select: None,
                                width: arg_meta.width,
                                var_full_width: arg_meta.width,
                                expr_context: ExpressionContext {
                                    width: arg_meta.width,
                                    signed: false,
                                },
                            };
                            result.push(ProtoStatement::Assign(ProtoAssignStatement {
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
            let mut proto_expr: ProtoExpression = match &arg_meta_clone {
                Some(meta) => ProtoExpression::conv_for(context, expr, &meta.r#type)?,
                None => Conv::conv(context, expr)?,
            };
            let scope = context.scope();
            let meta = scope.variable_meta.get(arg_var_id).unwrap();
            let element = &meta.elements[0];
            // No assignment statement here to size the literal.
            size_literal_rhs(&mut proto_expr, None, None, meta.width);
            result.push(ProtoStatement::Assign(ProtoAssignStatement {
                dst: element.current,
                dst_width: meta.width,
                select: None,
                dynamic_select: None,
                rhs_select: None,
                expr: proto_expr,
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
            let stmts: Vec<ProtoStatement> = Conv::conv(context, stmt)?;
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
                string_type_utils::check_dst(
                    &dst_meta.r#type,
                    &dst.select,
                    "a bit operation",
                    &dst.token,
                )?;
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
                    let arg_expr = ProtoExpression::Variable {
                        var_offset: arg_element.current,
                        select: None,
                        dynamic_select: None,
                        width: arg_meta.width,
                        var_full_width: arg_meta.width,
                        expr_context: ExpressionContext {
                            width: arg_meta.width,
                            signed: false,
                        },
                    };
                    // A `string` argument's handle moves into a `string`; a
                    // non-string reads it as the bytes of its text, at the
                    // width of the function's longest text for it.
                    let arg_expr = if arg_meta.r#type.is_string() {
                        string_type_utils::cast(
                            arg_expr,
                            arg_meta.string_width,
                            dst_is_string,
                            "a bit operation",
                            &dst.token,
                            // No context of its own: the bytes' width.
                            ExpressionContext {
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

                    result.push(ProtoStatement::Assign(ProtoAssignStatement {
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
                        result.push(ProtoStatement::Assign(ProtoAssignStatement {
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

fn read_hex_file(filename: &str) -> Vec<u8> {
    let content = std::fs::read(filename).unwrap_or_else(|e| {
        log::warn!("$readmemh: failed to read '{filename}': {e}");
        Vec::new()
    });
    // Otherwise every word drops and the image loads empty in silence.
    if std::str::from_utf8(&content).is_err() {
        log::warn!("$readmemh: '{filename}' is not text");
    }
    content
}

pub fn parse_hex_content(content: &str, width: usize) -> Vec<AnalyzerValue> {
    let bytes = content.as_bytes();
    let mut result: Vec<AnalyzerValue> = Vec::with_capacity(bytes.len() / 4 + 1);
    for_each_hex_item(bytes, width, |item| {
        if let HexItem::Word(v) = item {
            result.push(v);
        }
        true
    });
    result
}

/// `sink` returns false to stop early.  A token carrying a character outside
/// `[0-9a-fA-F_]` is dropped, and so is one whose value does not fit the
/// accumulator: 64 bits, or the element's own width where that is wider.
fn for_each_hex_item(bytes: &[u8], width: usize, mut sink: impl FnMut(HexItem) -> bool) {
    let len = bytes.len();
    let mut i = 0usize;
    // An element wider than a `u64` needs a wider accumulator, and only then:
    // a hex image is read word by word, so the narrow path carries every
    // ordinary load.
    let cap_bits = width.max(64);

    while i < len {
        let c = bytes[i];
        if c == b' ' || c == b'\t' || c == b'\n' || c == b'\r' {
            i += 1;
            continue;
        }
        if c == b'/' && i + 1 < len {
            let n = bytes[i + 1];
            if n == b'/' {
                i += 2;
                while i < len && bytes[i] != b'\n' {
                    i += 1;
                }
                continue;
            }
            if n == b'*' {
                i += 2;
                while i + 1 < len && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                    i += 1;
                }
                if i + 1 < len {
                    i += 2;
                }
                continue;
            }
        }
        let is_address = bytes[i] == b'@';
        if is_address {
            i += 1;
        }
        let mut acc = 0u64;
        let mut wide: Option<BigUint> = None;
        let mut digits = 0usize;
        let mut ok = true;
        while i < len {
            let c = bytes[i];
            let d = match c {
                b'0'..=b'9' => c - b'0',
                b'a'..=b'f' => c - b'a' + 10,
                b'A'..=b'F' => c - b'A' + 10,
                b' ' | b'\t' | b'\n' | b'\r' => break,
                b'/' if i + 1 < len && (bytes[i + 1] == b'/' || bytes[i + 1] == b'*') => break,
                b'_' => {
                    i += 1;
                    continue;
                }
                _ => {
                    ok = false;
                    i += 1;
                    continue;
                }
            };
            // The word has outgrown the fast accumulator and the element can
            // hold more: carry what is read so far into the wide one, which
            // then applies the same "room for one more digit" rule.
            if wide.is_none() && acc >> 60 != 0 && cap_bits > 64 && !is_address {
                wide = Some(BigUint::from(acc));
            }
            if let Some(w) = &mut wide {
                ok &= w.bits() as usize + 4 <= cap_bits;
                *w = (std::mem::take(w) << 4u32) | BigUint::from(d);
            } else {
                ok &= acc >> 60 == 0;
                acc = (acc << 4) | d as u64;
            }
            digits += 1;
            i += 1;
        }
        if ok && digits > 0 {
            let item = if is_address {
                HexItem::Address(acc)
            } else if let Some(w) = wide {
                HexItem::Word(AnalyzerValue::new_biguint(w, width, false))
            } else {
                HexItem::Word(AnalyzerValue::new(acc, width, false))
            };
            if !sink(item) {
                return;
            }
        }
    }
}

/// The bits a sequential block writes, per offset.  A read of bits the block
/// writes itself stays internal; a read of any bit only other statements
/// write makes the variable an input, so the block is ordered after them.
/// Coverage ignores order within the block.
///
/// Per offset: `None` when some write covers the whole variable, otherwise
/// the written bits as sorted, merged, disjoint `(lo, hi)` spans.
struct BlockWrites(crate::HashMap<VarOffset, Option<Vec<(usize, usize)>>>);

impl BlockWrites {
    fn of(body: &[ProtoStatement]) -> Self {
        let mut outs = vec![];
        for s in body {
            crate::ir::module::gather_bit_aware_outputs(s, &mut outs);
        }
        let mut map: crate::HashMap<VarOffset, Option<Vec<(usize, usize)>>> =
            crate::HashMap::default();
        for (off, range) in outs {
            let e = map.entry(off).or_insert_with(|| Some(Vec::new()));
            match (e.as_mut(), range) {
                (Some(v), Some((h, l))) => v.push((l, h)),
                _ => *e = None,
            }
        }
        for spans in map.values_mut().flatten() {
            spans.sort_unstable();
            let mut merged: Vec<(usize, usize)> = Vec::with_capacity(spans.len());
            for &(l, h) in spans.iter() {
                match merged.last_mut() {
                    Some(last) if l <= last.1.saturating_add(1) => last.1 = last.1.max(h),
                    _ => merged.push((l, h)),
                }
            }
            *spans = merged;
        }
        BlockWrites(map)
    }

    fn covers(&self, off: VarOffset, read: BitRange) -> bool {
        let Some(writes) = self.0.get(&off) else {
            return false;
        };
        let Some(spans) = writes else {
            return true;
        };
        let Some((hi, lo)) = read else {
            return false;
        };
        let i = spans.partition_point(|&(l, _)| l <= lo);
        i > 0 && spans[i - 1].1 >= hi
    }
}

#[cfg(test)]
mod emit_ff_log_tests {
    use super::emit_ff_log;
    use crate::ir::write_log::{WriteLogBuffer, clear_event_write_log, set_event_write_log};
    use veryl_analyzer::value::{Value, ValueU64};

    fn wide_value() -> Value {
        Value::U64(ValueU64 {
            payload: 0x0807_0605_0403_0201,
            mask_xz: 0,
            width: 128,
            signed: false,
        })
    }

    /// Without a span the whole 24-byte element is logged; with one, only the
    /// bytes the field touches.  A passing simulation suite does NOT prove
    /// this fires -- the narrowed and unnarrowed forms commit identical bytes,
    /// so only the entry's own offset/length distinguishes them.
    #[test]
    fn interpreter_wide_ff_log_narrows_to_the_field() {
        // Whole element: 16 bytes at the base offset.
        let mut whole = WriteLogBuffer::with_capacity(0, 4);
        unsafe {
            set_event_write_log(&mut whole);
            emit_ff_log(&wide_value(), 0x100, 24, false, None);
            clear_event_write_log();
        }
        assert_eq!(whole.wide_count, 1);
        let e = &whole.wide_entries_slice()[0];
        assert_eq!((e.offset, e.native_bytes), (0x100, 24));

        // Bits [17:16] live in byte 2 alone.
        let mut field = WriteLogBuffer::with_capacity(0, 4);
        unsafe {
            set_event_write_log(&mut field);
            emit_ff_log(&wide_value(), 0x100, 24, false, Some((17, 16)));
            clear_event_write_log();
        }
        assert_eq!(field.wide_count, 1);
        let e = &field.wide_entries_slice()[0];
        assert_eq!(
            (e.offset, e.native_bytes),
            (0x102, 1),
            "the span did not narrow the interpreter's push"
        );
        assert_eq!(e.payload[0], 0x03, "narrowed push carried the wrong byte");
    }

    /// A field straddling a byte boundary must carry both bytes, and one that
    /// spans the whole element must not be narrowed at all.
    #[test]
    fn interpreter_wide_ff_log_span_edges() {
        for (hi, lo, off, nb) in [(23u32, 8u32, 0x101u32, 2u8), (191, 0, 0x100, 24)] {
            let mut buf = WriteLogBuffer::with_capacity(0, 4);
            unsafe {
                set_event_write_log(&mut buf);
                emit_ff_log(
                    &wide_value(),
                    0x100,
                    24,
                    false,
                    Some((hi as usize, lo as usize)),
                );
                clear_event_write_log();
            }
            let e = &buf.wide_entries_slice()[0];
            assert_eq!((e.offset, e.native_bytes), (off, nb), "span [{hi}:{lo}]");
        }
    }

    /// A 16-byte element is logged to the narrow pool: as two words whole,
    /// as the field's aligned window with a span.
    #[test]
    fn interpreter_sixteen_byte_ff_log_is_narrow() {
        for (span, want) in [
            (None, vec![(0x100, 8, 0x0807_0605_0403_0201), (0x108, 8, 0)]),
            (Some((17, 16)), vec![(0x102, 1, 0x03)]),
        ] {
            let mut buf = WriteLogBuffer::with_capacity(4, 4);
            unsafe {
                set_event_write_log(&mut buf);
                emit_ff_log(&wide_value(), 0x100, 16, false, span);
                clear_event_write_log();
            }
            assert_eq!(buf.wide_count, 0, "span {span:?}");
            let got: Vec<_> = buf.narrow_entries_slice()[..buf.narrow_count() as usize]
                .iter()
                .map(|e| {
                    let keep = u64::MAX >> (64 - 8 * e.width_class as u32);
                    (e.offset, e.width_class, e.payload & keep)
                })
                .collect();
            assert_eq!(got, want, "span {span:?}");
        }
    }
}

#[cfg(test)]
mod narrow_destructure_rhs_tests {
    use super::narrow_destructure_rhs;
    use crate::ir::{ExpressionContext, ProtoExpression, VarOffset};

    fn ctx(width: usize) -> ExpressionContext {
        ExpressionContext {
            width,
            signed: false,
        }
    }

    fn var(off: isize, width: usize) -> ProtoExpression {
        ProtoExpression::Variable {
            var_offset: VarOffset::Comb(off),
            select: None,
            dynamic_select: None,
            width,
            var_full_width: width,
            expr_context: ctx(width),
        }
    }

    /// `{a, b, c}` with a, b, c 40 bits each: c holds bits [39:0].
    fn concat3() -> ProtoExpression {
        ProtoExpression::Concatenation {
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
        let ProtoExpression::Variable {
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
        let ProtoExpression::Concatenation {
            elements, width, ..
        } = e
        else {
            panic!("expected a concatenation, got {e:?}");
        };
        assert_eq!(width, 80);
        let offsets: Vec<_> = elements
            .iter()
            .map(|(x, _, _)| match x.as_ref() {
                ProtoExpression::Variable { var_offset, .. } => *var_offset,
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

#[cfg(test)]
mod display_format_tests {
    use super::*;

    fn v(payload: u64, width: usize) -> AnalyzerValue {
        AnalyzerValue::new(payload, width, false)
    }

    fn signed(payload: u64, width: usize) -> AnalyzerValue {
        AnalyzerValue::new(payload, width, true)
    }

    #[test]
    fn field_width_is_part_of_the_spec() {
        // Regression: `%0d` printed literally and slid every later
        // conversion along by one argument.
        assert_eq!(
            format_display_string("%0d %d %h %0h", &[v(10, 8), v(11, 8), v(12, 32), v(12, 32)]),
            "10 11 0000000c c",
        );
        assert_eq!(
            format_display_string("[%5d][%-5d]", &[v(7, 8), v(7, 8)]),
            "[    7][7    ]",
        );
        // A default rendering already past the field width is not truncated.
        assert_eq!(format_display_string("%2h", &[v(9, 32)]), "00000009");
        // Unknown specs and an unterminated one stay text.
        assert_eq!(format_display_string("%% %q", &[v(1, 8)]), "% %q");
        assert_eq!(format_display_string("ends with %5", &[]), "ends with %5");
    }

    #[test]
    fn a_leading_zero_pads_with_zeros() {
        // The flag the emitted SystemVerilog is read with.
        assert_eq!(format_display_string("%05d", &[v(7, 8)]), "00007");
        assert_eq!(format_display_string("%04h", &[v(0xc, 8)]), "000c");
        assert_eq!(format_display_string("%0d", &[v(7, 8)]), "7");
        // Behind the sign, and `-` wins over it as in C.
        assert_eq!(format_display_string("%05d", &[signed(0xf9, 8)]), "-0007");
        assert_eq!(format_display_string("%-05d", &[v(7, 8)]), "7    ");
        // A non-numeric conversion has no digits to pad.
        assert_eq!(format_display_string("[%05c]", &[v(0x41, 8)]), "[    A]");
    }

    #[test]
    fn an_absurd_field_width_is_capped() {
        // Clamped rather than allocated, and the conversion after it still
        // gets its own argument.
        let out = format_display_string("%99999999999999999999d|%d", &[v(7, 8), v(9, 8)]);
        assert_eq!(out.chars().count(), MAX_FIELD_WIDTH + 2);
        assert!(out.ends_with("7|9"), "{:?}", &out[out.len() - 8..]);
    }
}

/// Lowers a reference argument, describing each member for `port_desc`.
fn conv_component_ref(
    context: &mut Context,
    r: &air::ComponentRef,
) -> Result<ProtoComponentRef, SimulatorError> {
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
        let expr: ProtoExpression = Conv::conv(context, &m.expr)?;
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
                ProtoExpression::Variable {
                    select: None,
                    dynamic_select: None,
                    ..
                }
            )
        {
            return Err(SimulatorError::unsupported_description(&m.token));
        }
        members.push(ProtoComponentRefMember {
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
    Ok(ProtoComponentRef::Unbound {
        kind,
        members,
        token,
    })
}
