use super::{DynamicBitSelect, Expression, Text};
use crate::backend::CompiledEvent;
use crate::ir::Value;
use crate::ir::sir;
use crate::ir::variable::{VarOffset, read_native_value, write_native_value};
use crate::output_buffer;
use crate::sim_status::SimStatus;
use crate::write_log::{
    event_write_log_push_static, event_write_log_push_wide_range, log_window_for_span,
    static_field_byte_span,
};
use num_bigint::BigUint;
use std::sync::Arc;
use veryl_analyzer::ir as air;
use veryl_analyzer::ir::{AssertKind, ControlFlow, QueueOp, VarId};
use veryl_analyzer::value::{MaskCache, Value as AnalyzerValue};
use veryl_parser::resource_table::StrId;
use veryl_parser::token_range::TokenRange;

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
    /// `bind`).
    pub ff_log_base_current_offset: Option<u32>,
    /// `dst_base` is the FF current slot (packed, single-slot array). eval_step
    /// then skips the in-place write so another block's same-edge read stays
    /// read-OLD (NBA), not read-NEW; the write-log commit delivers the value.
    /// Unpacked (dst_base = next slot) keeps the store for multi-RMW forwarding.
    /// Mirrors AssignStatement::ff_is_packed.
    pub ff_is_packed: bool,
    /// Sign-extend the RHS to dst_width before the store (see
    /// sir::Expression::store_sign_extend_from).
    pub rhs_sign_extend: bool,
}

/// Pointer-bound form of [`sir::RuntimeArgOp`].
#[derive(Clone)]
pub enum RuntimeArgOp {
    Exists,
    GetInt(Expression),
    GetString(Text),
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
        ret: Option<(VarId, sir::RetWidthCheck)>,
    },
    RandomSeed {
        value: Expression,
    },
    RandomGet {
        width: u32,
        signed: bool,
        ret: Option<(VarId, sir::RetWidthCheck)>,
    },
    RandomGetRange {
        min: Expression,
        max: Expression,
        width: u32,
        signed: bool,
        ret: Option<(VarId, sir::RetWidthCheck)>,
    },
    RandomGetSeed {
        ret: Option<(VarId, sir::RetWidthCheck)>,
    },
    Queue {
        op: QueueOp,
        value: Option<Expression>,
        width: u32,
        signed: bool,
        four_state: bool,
        capacity: u32,
        ret: Option<(VarId, sir::RetWidthCheck)>,
    },
    RuntimeArg {
        name: Text,
        op: RuntimeArgOp,
        ret: Option<(VarId, sir::RetWidthCheck)>,
    },
}

/// Pointer-bound form of [`sir::ComponentArg`].
#[derive(Clone)]
pub enum ComponentArg {
    Text(Text),
    Expr(Expression),
    /// A bound [`sir::ComponentRef`].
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
    /// A run of an event's statements, or all of them, as native code.
    Event(EventStmt),
    /// One class of a hierarchy template instance, run through its cells.
    HierClass(Box<crate::ir::run::hier::HierClassRun>),
    SequentialBlock(Vec<Statement>),
    SystemFunctionCall(SystemFunctionCall),
    TbMethodCall {
        inst: StrId,
        method: TbMethodKind,
    },
}

#[derive(Clone)]
pub struct EventStmt {
    pub code: Arc<dyn CompiledEvent>,
    pub ff: *const u8,
    pub comb: *mut u8,
    pub log_buf: *mut u8,
    /// What it writes, where that was asked for.
    pub writes: Option<Arc<Vec<VarOffset>>>,
}

impl EventStmt {
    pub fn run(&self, status: &mut SimStatus) {
        self.code.run(self.ff, self.comb, self.log_buf);
        if take_finish() {
            status.record_finish();
        }
    }
}

// SAFETY: Raw pointers point into the owning Ir's exclusively-owned buffers.
// No cross-thread aliasing when each thread operates on a distinct Ir.
unsafe impl Send for Statement {}

/// Fill the `log_buf` slot in every nested compiled statement.
/// Called once at end of `Ir::from_module` so emitted code can perform
/// inline log pushes via the 3rd `FuncPtr` argument.
pub fn patch_stmt_log_buf(s: &mut Statement, log_buf: *mut u8) {
    match s {
        Statement::Event(c) => {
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
        matches!(self, Statement::Event(_))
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
            Statement::Event(c) => {
                c.run(status);
                ControlFlow::Continue
            }
            Statement::HierClass(c) => unsafe {
                c.run(status);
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
            Statement::Event(_) | Statement::HierClass(_) | Statement::Break => {}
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

impl Statement {
    /// The statement lists of a control statement: those of an `if` true side
    /// first, of a `case` in the order of its arms and then the default.
    pub(crate) fn bodies_mut(&mut self) -> Vec<&mut Vec<Statement>> {
        match self {
            Statement::If(x) => vec![&mut x.true_side, &mut x.false_side],
            Statement::Case(x) => {
                let arms = x.arms.iter_mut().map(|a| &mut a.body);
                arms.chain([&mut x.default]).collect()
            }
            Statement::For(x) => vec![&mut x.body],
            Statement::SequentialBlock(body) => vec![body],
            _ => Vec::new(),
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
            // Compiled code carries the log convention; what is compiled of a
            // testbench stores into no FF, so none reach here.
            Statement::Event(_)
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
    crate::format::format_display_string(format_str, &values)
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
        crate::format::format_display_string(format_str, values)
    }
}

/// The `newline` code of [`event_print`] that stands for `$finish`.
pub(crate) const PRINT_FINISH: u32 = 2;

thread_local! {
    /// A `$finish` compiled event code ran, for the simulator to record once the
    /// event returns: the compiled code has no `SimStatus` to set.
    static FINISH: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Whether event code ran `$finish` since the last call.
fn take_finish() -> bool {
    FINISH.with(|f| f.replace(false))
}

crate::helper::helper_fn! {
/// Callback event code makes for `$display` / `$write`.
/// Mirrors `SystemFunctionCall::{Display,Write}::eval_step` so emitted output is
/// byte-identical and flows through the same thread-local `output_buffer` (which
/// prevents interleaving across parallel tests).  `fmt`/`fmt_len` carry the Veryl
/// format-string bytes; `widths` carries `n` packed argument widths and `vals`
/// their payloads, `ceil(width / 64)` words per argument, least significant
/// first; `newline` is 1 for `$display`,
/// 0 for `$write`, and [`PRINT_FINISH`] for an event's `$finish`, which
/// takes no format.
///
/// # Safety
/// `fmt` must point to `fmt_len` readable bytes (or be null with `fmt_len` 0),
/// `widths` to `n` readable elements and `vals` to the words they describe (or
/// both null with `n` 0).  Emitted code always satisfies this.
pub unsafe fn event_print(
    fmt: *const u8,
    fmt_len: usize,
    vals: *const u64,
    widths: *const u32,
    n: usize,
    newline: u32,
) {
    if newline == PRINT_FINISH {
        if !output_buffer::muted() {
            FINISH.with(|f| f.set(true));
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
                // signedness flag (bit 16); see `lir::event`.  Signedness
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
        crate::format::format_display_string(fmt, &values)
    };
    if newline != 0 {
        output_buffer::println(&output);
    } else {
        output_buffer::print(&output);
    }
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
                    let output = crate::format::format_display_string(format_str, &values);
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
                    let output = crate::format::format_display_string(format_str, &values);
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
    /// Populated by `bind` only when the destination is a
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
    /// sir::Expression::store_sign_extend_from).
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
            let Some(idx) = dyn_sel.index_expr.eval(mask_cache).to_usize_saturating() else {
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
            // Interpret-path log push.  Mirrors what compiled code
            // does so both paths produce matching WriteLogEntry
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
            let Some(dyn_idx) = dyn_sel.index_expr.eval(mask_cache).to_usize_saturating() else {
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
            .is_some_and(|x| x.eval(mask_cache).is_true());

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
            if arm.cond.eval(mask_cache).is_true() {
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

#[cfg(test)]
mod emit_ff_log_tests {
    use super::emit_ff_log;
    use crate::write_log::{WriteLogBuffer, clear_event_write_log, set_event_write_log};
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
            crate::format::format_display_string(
                "%0d %d %h %0h",
                &[v(10, 8), v(11, 8), v(12, 32), v(12, 32)]
            ),
            "10 11 0000000c c",
        );
        assert_eq!(
            crate::format::format_display_string("[%5d][%-5d]", &[v(7, 8), v(7, 8)]),
            "[    7][7    ]",
        );
        // A default rendering already past the field width is not truncated.
        assert_eq!(
            crate::format::format_display_string("%2h", &[v(9, 32)]),
            "00000009"
        );
        // Unknown specs and an unterminated one stay text.
        assert_eq!(
            crate::format::format_display_string("%% %q", &[v(1, 8)]),
            "% %q"
        );
        assert_eq!(
            crate::format::format_display_string("ends with %5", &[]),
            "ends with %5"
        );
    }

    #[test]
    fn a_leading_zero_pads_with_zeros() {
        // The flag the emitted SystemVerilog is read with.
        assert_eq!(
            crate::format::format_display_string("%05d", &[v(7, 8)]),
            "00007"
        );
        assert_eq!(
            crate::format::format_display_string("%04h", &[v(0xc, 8)]),
            "000c"
        );
        assert_eq!(crate::format::format_display_string("%0d", &[v(7, 8)]), "7");
        // Behind the sign, and `-` wins over it as in C.
        assert_eq!(
            crate::format::format_display_string("%05d", &[signed(0xf9, 8)]),
            "-0007"
        );
        assert_eq!(
            crate::format::format_display_string("%-05d", &[v(7, 8)]),
            "7    "
        );
        // A non-numeric conversion has no digits to pad.
        assert_eq!(
            crate::format::format_display_string("[%05c]", &[v(0x41, 8)]),
            "[    A]"
        );
    }

    #[test]
    fn an_absurd_field_width_is_capped() {
        // Clamped rather than allocated, and the conversion after it still
        // gets its own argument.
        let out =
            crate::format::format_display_string("%99999999999999999999d|%d", &[v(7, 8), v(9, 8)]);
        assert_eq!(out.chars().count(), crate::format::MAX_FIELD_WIDTH + 2);
        assert!(out.ends_with("7|9"), "{:?}", &out[out.len() - 8..]);
    }
}
