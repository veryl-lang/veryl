use super::DynamicBitSelect;
use super::Expression;
use super::Text;
use crate::HashMap;
use crate::ir::variable::VarOffset;
use std::sync::Arc;
use veryl_analyzer::ir as air;
use veryl_analyzer::ir::AssertKind;
use veryl_analyzer::ir::QueueOp;
use veryl_analyzer::ir::VarId;
use veryl_parser::resource_table::StrId;
use veryl_parser::token_range::TokenRange;

#[derive(Clone, Debug, Hash, serde::Serialize, serde::Deserialize)]
pub struct ReadmemhElement {
    pub current: VarOffset,
    pub next_offset: Option<isize>,
}

#[derive(Clone, Debug, Hash, serde::Serialize, serde::Deserialize)]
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
        /// Assignment form: destination variable for the return value.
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
    /// `$tb::queue::<T, N>` methods. `width`/`signed`/`four_state` describe
    /// the element type, `capacity` is `N` (`0` for unbounded).
    Queue {
        op: QueueOp,
        value: Option<Expression>,
        width: u32,
        signed: bool,
        four_state: bool,
        capacity: u32,
        ret: Option<(VarId, RetWidthCheck)>,
    },
    /// `$tb::runtime_args` methods.
    RuntimeArg {
        name: Text,
        op: RuntimeArgOp,
        ret: Option<(VarId, RetWidthCheck)>,
    },
}

impl TbMethodKind {
    /// The expressions the call evaluates.
    pub fn exprs(&self) -> Vec<&Expression> {
        match self {
            TbMethodKind::FileWrite { args, .. } => args.iter().collect(),
            TbMethodKind::ClockNext { count, period }
            | TbMethodKind::ClockStart {
                max_cycles: count,
                period,
            } => count.iter().chain(period).collect(),
            TbMethodKind::ResetAssert { duration, .. } => duration.iter().collect(),
            TbMethodKind::Component { args, .. } => args.iter().flat_map(|a| a.exprs()).collect(),
            TbMethodKind::RandomSeed { value } => vec![value],
            TbMethodKind::Queue { value, .. } => value.iter().collect(),
            TbMethodKind::RandomGetRange { min, max, .. } => vec![min, max],
            TbMethodKind::FileOpen { path, .. } => vec![&path.0],
            TbMethodKind::RuntimeArg { name, op, .. } => {
                std::iter::once(&name.0).chain(op.default_expr()).collect()
            }
            TbMethodKind::FileClose
            | TbMethodKind::FileFlush
            | TbMethodKind::RandomGet { .. }
            | TbMethodKind::RandomGetSeed { .. } => vec![],
        }
    }
}

#[derive(Clone, Debug, Hash, serde::Serialize, serde::Deserialize)]
pub enum RuntimeArgOp {
    Exists,
    GetInt(Expression),
    GetString(Text),
}

impl RuntimeArgOp {
    /// The expression of the default value, if any.
    pub fn default_expr(&self) -> Option<&Expression> {
        match self {
            RuntimeArgOp::Exists => None,
            RuntimeArgOp::GetInt(x) | RuntimeArgOp::GetString(Text(x)) => Some(x),
        }
    }

    pub fn default_expr_mut(&mut self) -> Option<&mut Expression> {
        match self {
            RuntimeArgOp::Exists => None,
            RuntimeArgOp::GetInt(x) | RuntimeArgOp::GetString(Text(x)) => Some(x),
        }
    }
}

/// How a component method's returned width is validated before it lands
/// in the destination variable.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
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
#[derive(Clone, Debug, Hash, serde::Serialize, serde::Deserialize)]
pub enum ComponentArg {
    Text(Text),
    Expr(Expression),
    Ref(Box<ComponentRef>),
}

/// A reference argument of a component method call. It is lowered with the
/// variables it names, which `bind_component_refs` then turns into deferred
/// connections of the component, so they are remapped, protected and checked
/// like port connections.
#[derive(Clone, Debug, Hash, serde::Serialize, serde::Deserialize)]
pub enum ComponentRef {
    Bound {
        kind: u32,
        /// Indices into the component's connections, one per member.
        connects: Vec<u32>,
    },
    #[serde(skip)]
    Unbound {
        /// `VRL_REF_*` kind.
        kind: u32,
        members: Vec<ComponentRefMember>,
        token: TokenRange,
    },
}

/// One referenced variable of a [`ComponentRef`].
#[derive(Clone, Debug, Hash)]
pub struct ComponentRefMember {
    pub expr: Expression,
    /// The clock or reset variable, and its element, whose events fire the
    /// component.
    pub event_var: Option<(VarId, u32)>,
    pub desc: veryl_component_sys::PortDesc,
}

impl ComponentArg {
    /// The expressions the argument reads.
    pub fn exprs(&self) -> Vec<&Expression> {
        match self {
            ComponentArg::Text(Text(e)) | ComponentArg::Expr(e) => vec![e],
            ComponentArg::Ref(r) => match r.as_ref() {
                ComponentRef::Unbound { members, .. } => members.iter().map(|m| &m.expr).collect(),
                ComponentRef::Bound { .. } => vec![],
            },
        }
    }

    pub fn exprs_mut(&mut self) -> Vec<&mut Expression> {
        match self {
            ComponentArg::Text(Text(e)) | ComponentArg::Expr(e) => vec![e],
            ComponentArg::Ref(r) => match r.as_mut() {
                ComponentRef::Unbound { members, .. } => {
                    members.iter_mut().map(|m| &mut m.expr).collect()
                }
                ComponentRef::Bound { .. } => vec![],
            },
        }
    }
}

#[derive(Clone, Debug, Hash, serde::Serialize, serde::Deserialize)]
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
        #[serde(with = "crate::ir::keep::encode::runs")]
        elements: Vec<ReadmemhElement>,
        width: usize,
        /// A target inside an instance.  Its offsets exist only once the
        /// instance tree is assembled, so `elements` and `width` stay empty
        /// until `resolve_hier_refs` fills them and clears this.
        #[serde(skip)]
        hier: Option<Box<ReadmemhHier>>,
    },
    Assert {
        kind: AssertKind,
        condition: Expression,
        format_str: String,
        args: Vec<Expression>,
    },
    Finish,
}

impl SystemFunctionCall {
    /// The expressions the call evaluates.
    pub fn exprs(&self) -> Vec<&Expression> {
        match self {
            SystemFunctionCall::Display { args, .. } | SystemFunctionCall::Write { args, .. } => {
                args.iter().collect()
            }
            SystemFunctionCall::Readmemh { filename, .. } => vec![&filename.0],
            SystemFunctionCall::Assert {
                condition, args, ..
            } => std::iter::once(condition).chain(args).collect(),
            SystemFunctionCall::Finish => vec![],
        }
    }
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
pub struct ReadmemhHier {
    /// Instance names from the testbench down to the target's module.
    pub inst_path: Vec<StrId>,
    pub var_path: air::VarPath,
    pub token: TokenRange,
}

// `token` is a per-test source position, excluded as in `HierVariable`.
impl std::hash::Hash for ReadmemhHier {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        let ReadmemhHier {
            inst_path,
            var_path,
            token: _,
        } = self;
        inst_path.hash(state);
        var_path.hash(state);
    }
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct AssignDynamicStatement {
    pub dst_base: VarOffset,
    pub dst_stride: isize,
    pub dst_num_elements: usize,
    pub dst_index_expr: Expression,
    pub dst_width: usize,
    pub select: Option<(usize, usize)>,
    pub dynamic_select: Option<Box<DynamicBitSelect>>,
    pub rhs_select: Option<(usize, usize)>,
    pub expr: Expression,
    /// Canonical (current) base byte offset for FF variables.
    pub dst_ff_current_base_offset: isize,
    /// See `AssignStatement::comb_direct`.  Reached here through
    /// `force_ff`, which puts every element of a runtime-indexed array in FF
    /// storage so the stride is uniform, comb-driven elements included.
    pub comb_direct: bool,
}

impl std::hash::Hash for AssignDynamicStatement {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        let AssignDynamicStatement {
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
        // See `AssignStatement`'s hash.
        if dst_base.is_ff() {
            dst_ff_current_base_offset.hash(state);
        }
        comb_direct.hash(state);
    }
}

/// One class of a hierarchy template instance, at the instance's place.  It is
/// never expanded back into its statements.
#[derive(Clone)]
pub struct TemplateCall {
    pub ff_delta_bytes: isize,
    pub comb_delta_bytes: isize,
    pub input_offsets: Vec<VarOffset>,
    pub output_offsets: Vec<VarOffset>,
    /// The dirty-tracked cells it runs (see `ir::hier::cells`).
    pub hier: HierRef,
}

#[derive(Clone)]
pub struct HierRef {
    pub(crate) cells: Arc<crate::ir::hier::cells::HierCells>,
    pub(crate) class: u32,
    /// The instance's partition in the dataflow cell layout; numbered once
    /// the comb list is final.
    pub(crate) partition: u32,
    /// This class block's index among the class runs of its module, which
    /// compiled code passes to name it.
    pub(crate) run: u32,
    /// The class's reads and writes, standing in for walking its statements.
    pub(crate) summary: Arc<crate::ir::hier::HierSummary>,
    /// The template's comb bytes in the reference instance's offsets.
    pub(crate) region: (isize, isize),
    /// The class's template statements at the template's own offsets, shared
    /// by every instance, since one shifted copy per instance would hold the template many times over.
    pub(crate) class_stmts: Arc<Vec<Statement>>,
}

impl TemplateCall {
    /// The statements this block executes, at this instance's offsets.
    pub fn originals(&self) -> Vec<Statement> {
        let all = 0..self.hier.class_stmts.len();
        all.map(|i| self.original_at(i)).collect()
    }

    /// The `i`th of `originals()`, made alone.
    pub fn original_at(&self, i: usize) -> Statement {
        let mut s = self.hier.class_stmts[i].clone();
        s.adjust_offsets(self.ff_delta_bytes, self.comb_delta_bytes);
        s
    }

    /// `originals()` before they are moved to this instance, with the
    /// `(ff, comb)` delta that moves an offset they name: a walk that only
    /// collects offsets moves those instead of a copy of a whole class.
    pub fn unshifted_originals(&self) -> (&[Statement], isize, isize) {
        let stmts = &self.hier.class_stmts;
        (stmts, self.ff_delta_bytes, self.comb_delta_bytes)
    }
}

impl HierRef {
    fn identity(&self) -> (u64, u32, u32, u32) {
        (self.cells.fingerprint, self.class, self.partition, self.run)
    }
}

// The cells' fingerprint covers the statements of the class.  The exhaustive
// destructure in each impl makes adding a codegen-affecting field a compile
// error here.
impl std::fmt::Debug for TemplateCall {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let TemplateCall {
            ff_delta_bytes,
            comb_delta_bytes,
            input_offsets,
            output_offsets,
            hier,
        } = self;
        f.debug_struct("TemplateCall")
            .field("hier", &hier.identity())
            .field("ff_delta_bytes", ff_delta_bytes)
            .field("comb_delta_bytes", comb_delta_bytes)
            .field("input_offsets", input_offsets)
            .field("output_offsets", output_offsets)
            .finish()
    }
}

impl std::hash::Hash for TemplateCall {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        let TemplateCall {
            ff_delta_bytes,
            comb_delta_bytes,
            input_offsets,
            output_offsets,
            hier,
        } = self;
        hier.identity().hash(state);
        ff_delta_bytes.hash(state);
        comb_delta_bytes.hash(state);
        input_offsets.hash(state);
        output_offsets.hash(state);
    }
}

#[derive(Clone, Debug, Hash, serde::Serialize, serde::Deserialize)]
pub enum ForBound {
    Const(u64, bool),
    Dynamic(Expression),
}

impl ForBound {
    /// `(width, signed)` of the bound as the loop compares it.
    pub(crate) fn shape(&self) -> (usize, bool) {
        match self {
            ForBound::Const(_, signed) => (64, *signed),
            ForBound::Dynamic(e) => (e.width(), e.expr_context().signed),
        }
    }
}

#[derive(Clone, Debug, Hash, serde::Serialize, serde::Deserialize)]
pub enum ForRange {
    Forward {
        start: ForBound,
        end: ForBound,
        inclusive: bool,
        step: u64,
    },
    Reverse {
        start: ForBound,
        end: ForBound,
        inclusive: bool,
        step: u64,
    },
    Stepped {
        start: ForBound,
        end: ForBound,
        inclusive: bool,
        step: u64,
        op: air::Op,
    },
}

impl ForRange {
    /// The dynamic (runtime) start/end bound expressions, if any; the
    /// variables they read are inputs of the enclosing statement.
    pub(crate) fn dynamic_bounds(&self) -> impl Iterator<Item = &Expression> {
        let (s, e) = match self {
            ForRange::Forward { start, end, .. }
            | ForRange::Reverse { start, end, .. }
            | ForRange::Stepped { start, end, .. } => (start, end),
        };
        [s, e].into_iter().filter_map(|b| match b {
            ForBound::Dynamic(e) => Some(e),
            ForBound::Const(..) => None,
        })
    }
}

impl ForBound {
    pub fn as_const(&self) -> Option<u64> {
        match self {
            ForBound::Const(v, _) => Some(*v),
            ForBound::Dynamic(_) => None,
        }
    }
}

#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub struct ForStatement {
    pub var_offset: VarOffset,
    pub var_width: usize,
    pub var_native_bytes: usize,
    pub var_signed: bool,
    pub range: ForRange,
    pub body: Vec<Statement>,
    #[serde(with = "crate::ir::keep::encode::token")]
    pub token: TokenRange,
}

// `token` is excluded from `Debug` and `Hash` as in `AssignStatement`.
impl std::fmt::Debug for ForStatement {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let ForStatement {
            var_offset,
            var_width,
            var_native_bytes,
            var_signed,
            range,
            body,
            token: _,
        } = self;
        f.debug_struct("ForStatement")
            .field("var_offset", var_offset)
            .field("var_width", var_width)
            .field("var_native_bytes", var_native_bytes)
            .field("var_signed", var_signed)
            .field("range", range)
            .field("body", body)
            .finish()
    }
}

impl std::hash::Hash for ForStatement {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        let ForStatement {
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
#[derive(Clone, Debug, Hash, serde::Serialize, serde::Deserialize)]
pub enum Statement {
    Assign(AssignStatement),
    AssignDynamic(Box<AssignDynamicStatement>),
    If(IfStatement),
    Case(CaseStatement),
    For(Box<ForStatement>),
    Break,
    SystemFunctionCall(SystemFunctionCall),
    /// Sequential statement group (always_comb / inlined function body).
    /// Dependency analysis sees only external I/O; internal variables are hidden.
    SequentialBlock(Vec<Statement>),
    TbMethodCall {
        inst: StrId,
        method: TbMethodKind,
    },
    TemplateCall(TemplateCall),
    /// One template instance's statements of one clock or reset event, kept
    /// whole from its conversion until `expand_hier_events` lays them out.
    HierEvents(Box<HierEvents>),
    /// Statements an event skips while nothing opens their gate; see
    /// `statement_gate`.
    Gated(GateMark, Vec<Statement>),
    // Never in a kept plan, so these go last: a variant is numbered by its
    // place among all of them.
    /// Testbench write into a child instance (`dut.u_core.mem[0] = x`), still
    /// naming its target by path. `resolve_hier_refs` rewrites it into a plain
    /// `Assign` once the instance tree gives the path an offset, so no later
    /// stage ever sees this — the write-side twin of
    /// `Expression::HierVariable`.
    #[serde(skip)]
    HierAssign(Box<HierAssign>),
}

#[derive(Clone, Debug, Hash, serde::Serialize, serde::Deserialize)]
pub struct GateMark {
    /// The gate they are behind, if any.  In a template's statements the
    /// numbers count from the first of the instance.
    pub id: Option<u32>,
    /// The gates that running them opens.
    pub opens: Vec<u32>,
}

#[derive(Clone, Debug, Hash, serde::Serialize, serde::Deserialize)]
pub struct HierEvents {
    /// The template's statements in the reference instance's coordinates,
    /// shared by every instance.
    #[serde(with = "crate::ir::keep::encode::shared")]
    pub(crate) stmts: Arc<Vec<Statement>>,
    pub(crate) ff_delta: isize,
    pub(crate) comb_delta: isize,
    /// Port storage the instance reads from its parent instead, in the
    /// instance's coordinates (see `clock_reset_inputs`).
    pub(crate) inputs: Vec<(VarOffset, VarOffset)>,
    /// `inputs` already name its template's boundary: an enclosing template
    /// only redirects them (see `hier::read_from_parent`).
    pub(crate) at_boundary: bool,
    /// The number of its first gate.
    pub(crate) first_gate: u32,
}

impl HierEvents {
    /// What tells the statements with their inputs from others: the inputs
    /// in the template's own storage, with the buffer each comes from.
    pub(crate) fn shape(&self) -> (usize, Vec<(VarOffset, bool)>) {
        let inputs = self.inputs.iter().map(|(own, from)| {
            let own = own.adjust(-self.ff_delta, -self.comb_delta);
            (own, from.is_ff())
        });
        (Arc::as_ptr(&self.stmts) as usize, inputs.collect())
    }

    pub(crate) fn expand(&self) -> Vec<Statement> {
        let map: HashMap<VarOffset, VarOffset> = self.inputs.iter().copied().collect();
        self.stmts
            .iter()
            .map(|s| {
                let mut s = s.clone();
                s.adjust_offsets(self.ff_delta, self.comb_delta);
                if !map.is_empty() {
                    s.remap_offsets(&map);
                }
                s.shift_gates(self.first_gate);
                s
            })
            .collect()
    }
}

/// `stmts` with every template node laid out, for a pass that only reads
/// them; borrowed when there is none.
pub(crate) fn flat_stmts(stmts: &[Statement]) -> std::borrow::Cow<'_, [Statement]> {
    if !stmts.iter().any(|s| matches!(s, Statement::HierEvents(_))) {
        return std::borrow::Cow::Borrowed(stmts);
    }
    let mut flat = Vec::with_capacity(stmts.len());
    for s in stmts {
        match s {
            Statement::HierEvents(h) => flat.extend(h.expand()),
            other => flat.push(other.clone()),
        }
    }
    std::borrow::Cow::Owned(flat)
}

/// `events` with every template node laid out, for a pass that only reads
/// them; borrowed when there is none.
pub(crate) fn flat_events(
    events: &HashMap<crate::ir::Event, Vec<Statement>>,
) -> std::borrow::Cow<'_, HashMap<crate::ir::Event, Vec<Statement>>> {
    let any = events
        .values()
        .flatten()
        .any(|s| matches!(s, Statement::HierEvents(_)));
    if !any {
        return std::borrow::Cow::Borrowed(events);
    }
    let mut flat = events.clone();
    expand_hier_events(&mut flat);
    std::borrow::Cow::Owned(flat)
}

/// Lay every template instance's event statements out in place.
pub(crate) fn expand_hier_events(events: &mut HashMap<crate::ir::Event, Vec<Statement>>) {
    for stmts in events.values_mut() {
        if !stmts.iter().any(|s| matches!(s, Statement::HierEvents(_))) {
            continue;
        }
        let taken = std::mem::take(stmts);
        for s in taken {
            match s {
                Statement::HierEvents(h) => stmts.extend(h.expand()),
                other => stmts.push(other),
            }
        }
    }
}

#[derive(Clone, Debug)]
pub struct HierAssign {
    /// Instance names from the referencing module down to the target module.
    pub inst_path: Vec<StrId>,
    /// Variable path within the target module.
    pub var_path: air::VarPath,
    pub index: air::VarIndex,
    pub select: air::VarSelect,
    pub expr: Expression,
    pub token: TokenRange,
}

// `VarIndex` / `VarSelect` are not `Hash`, and this node never reaches the
// hashed artifacts anyway: `resolve_hier_refs` replaces it with an `Assign`
// before any statement is fingerprinted. Hash what identifies the target so the
// impl stays honest if that ever changes.
impl std::hash::Hash for HierAssign {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        let HierAssign {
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

impl Statement {
    /// The statement lists of a control statement, in the order of
    /// `interp::Statement::bodies_mut`.
    pub(crate) fn bodies_mut(&mut self) -> Vec<&mut Vec<Statement>> {
        match self {
            Statement::If(x) => vec![&mut x.true_side, &mut x.false_side],
            Statement::Case(x) => {
                let arms = x.arms.iter_mut().map(|a| &mut a.body);
                arms.chain([&mut x.default]).collect()
            }
            Statement::For(x) => vec![&mut x.body],
            Statement::SequentialBlock(body) | Statement::Gated(_, body) => vec![body],
            _ => Vec::new(),
        }
    }

    /// Statements in this tree, itself included.
    pub(crate) fn statement_mass(&self) -> usize {
        let kids: usize = match self {
            Statement::If(x) => x
                .true_side
                .iter()
                .chain(x.false_side.iter())
                .map(Statement::statement_mass)
                .sum(),
            Statement::Case(c) => c
                .arms
                .iter()
                .flat_map(|a| a.body.iter())
                .chain(c.default.iter())
                .map(Statement::statement_mass)
                .sum(),
            Statement::For(f) => f.body.iter().map(Statement::statement_mass).sum(),
            Statement::SequentialBlock(b) | Statement::Gated(_, b) => {
                b.iter().map(Statement::statement_mass).sum()
            }
            Statement::TemplateCall(cb) => cb.hier.summary.mass,
            Statement::HierEvents(h) => h.stmts.iter().map(Statement::statement_mass).sum(),
            _ => 0,
        };
        1 + kids
    }

    /// Counts the gates from `first` on.
    pub(crate) fn shift_gates(&mut self, first: u32) {
        let all = |b: &mut Vec<Statement>| b.iter_mut().for_each(|s| s.shift_gates(first));
        match self {
            Statement::Gated(mark, body) => {
                mark.id.iter_mut().for_each(|g| *g += first);
                mark.opens.iter_mut().for_each(|g| *g += first);
                all(body);
            }
            Statement::SequentialBlock(body) => all(body),
            Statement::If(x) => {
                all(&mut x.true_side);
                all(&mut x.false_side);
            }
            Statement::Case(x) => {
                x.arms.iter_mut().for_each(|a| all(&mut a.body));
                all(&mut x.default);
            }
            _ => {}
        }
    }

    /// True when the statement stores into FF storage.
    ///
    /// A testbench event that does is not compiled: its FF stores are direct
    /// (see [`interp::make_ff_stores_direct`]), and compiled code pushes into the
    /// cycle write log.
    pub(crate) fn writes_ff(&self) -> bool {
        match self {
            Statement::Assign(x) => x.dst.is_ff(),
            Statement::AssignDynamic(x) => x.dst_base.is_ff(),
            Statement::If(x) => x
                .true_side
                .iter()
                .chain(x.false_side.iter())
                .any(Self::writes_ff),
            Statement::Case(x) => x
                .arms
                .iter()
                .flat_map(|arm| arm.body.iter())
                .chain(x.default.iter())
                .any(Self::writes_ff),
            Statement::For(x) => x.body.iter().any(Self::writes_ff),
            Statement::SequentialBlock(body) | Statement::Gated(_, body) => {
                body.iter().any(Self::writes_ff)
            }
            Statement::TemplateCall(x) => x.output_offsets.iter().any(|o| o.is_ff()),
            // `$readmemh` stores into the FF slots directly already.
            Statement::SystemFunctionCall(_)
            | Statement::Break
            | Statement::TbMethodCall { .. } => false,
            Statement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            Statement::HierEvents(_) => {
                unreachable!("template events are expanded by expand_hier_events")
            }
        }
    }

    /// Adjust all embedded byte offsets by the given deltas.
    /// FF offsets are shifted by `ff_delta`, comb offsets by `comb_delta`.
    pub fn adjust_offsets(&mut self, ff_delta: isize, comb_delta: isize) {
        match self {
            Statement::Assign(x) => {
                x.dst = x.dst.adjust(ff_delta, comb_delta);
                if x.dst.is_ff() {
                    x.dst_ff_current_offset += ff_delta;
                }
                x.expr.adjust_offsets(ff_delta, comb_delta);
                if let Some(dyn_sel) = &mut x.dynamic_select {
                    dyn_sel.index_expr.adjust_offsets(ff_delta, comb_delta);
                }
            }
            Statement::AssignDynamic(x) => {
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
            Statement::If(x) => {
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
            Statement::Case(x) => {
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
            Statement::SystemFunctionCall(x) => match x {
                SystemFunctionCall::Display { args, .. }
                | SystemFunctionCall::Write { args, .. } => {
                    for arg in args {
                        arg.adjust_offsets(ff_delta, comb_delta);
                    }
                }
                SystemFunctionCall::Readmemh {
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
                SystemFunctionCall::Assert {
                    condition, args, ..
                } => {
                    condition.adjust_offsets(ff_delta, comb_delta);
                    for arg in args {
                        arg.adjust_offsets(ff_delta, comb_delta);
                    }
                }
                SystemFunctionCall::Finish => {}
            },
            Statement::TemplateCall(_) => {
                debug_assert_eq!(
                    (ff_delta, comb_delta),
                    (0, 0),
                    "a call of a class stays where it is"
                );
            }
            Statement::For(x) => {
                x.var_offset = x.var_offset.adjust(ff_delta, comb_delta);
                let adjust_bound = |b: &mut ForBound| {
                    if let ForBound::Dynamic(expr) = b {
                        expr.adjust_offsets(ff_delta, comb_delta);
                    }
                };
                match &mut x.range {
                    ForRange::Forward { start, end, .. }
                    | ForRange::Reverse { start, end, .. }
                    | ForRange::Stepped { start, end, .. } => {
                        adjust_bound(start);
                        adjust_bound(end);
                    }
                }
                for s in &mut x.body {
                    s.adjust_offsets(ff_delta, comb_delta);
                }
            }
            Statement::SequentialBlock(body) | Statement::Gated(_, body) => {
                for s in body {
                    s.adjust_offsets(ff_delta, comb_delta);
                }
            }
            Statement::TbMethodCall { method, .. } => match method {
                TbMethodKind::ClockNext { count, period }
                | TbMethodKind::ClockStart {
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
                TbMethodKind::ResetAssert { duration, .. } => {
                    if let Some(d) = duration {
                        d.adjust_offsets(ff_delta, comb_delta);
                    }
                }
                TbMethodKind::FileWrite { args, .. } => {
                    for a in args {
                        a.adjust_offsets(ff_delta, comb_delta);
                    }
                }
                TbMethodKind::Component { args, .. } => {
                    for a in args {
                        for e in a.exprs_mut() {
                            e.adjust_offsets(ff_delta, comb_delta);
                        }
                    }
                }
                TbMethodKind::RandomSeed { value } => {
                    value.adjust_offsets(ff_delta, comb_delta);
                }
                TbMethodKind::Queue { value, .. } => {
                    if let Some(v) = value {
                        v.adjust_offsets(ff_delta, comb_delta);
                    }
                }
                TbMethodKind::RandomGetRange { min, max, .. } => {
                    min.adjust_offsets(ff_delta, comb_delta);
                    max.adjust_offsets(ff_delta, comb_delta);
                }
                TbMethodKind::FileOpen { path, .. } => {
                    path.0.adjust_offsets(ff_delta, comb_delta);
                }
                TbMethodKind::RuntimeArg { name, op, .. } => {
                    name.0.adjust_offsets(ff_delta, comb_delta);
                    if let Some(e) = op.default_expr_mut() {
                        e.adjust_offsets(ff_delta, comb_delta);
                    }
                }
                TbMethodKind::FileClose
                | TbMethodKind::FileFlush
                | TbMethodKind::RandomGet { .. }
                | TbMethodKind::RandomGetSeed { .. } => {}
            },
            Statement::Break => {}
            &mut Statement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            Statement::HierEvents(h) => {
                h.ff_delta += ff_delta;
                h.comb_delta += comb_delta;
                for (from, to) in &mut h.inputs {
                    *from = from.adjust(ff_delta, comb_delta);
                    *to = to.adjust(ff_delta, comb_delta);
                }
            }
        }
    }

    /// Replace embedded byte offsets present in `map`. Mirrors `adjust_offsets`'s
    /// walk; `map` holds only comb offsets, so FF offsets are never affected.
    pub fn remap_offsets(&mut self, map: &HashMap<VarOffset, VarOffset>) {
        self.remap_offsets_with(&|off| map.get(&off).copied().unwrap_or(off));
    }

    /// `remap_offsets` generalised over an arbitrary offset translation.
    /// `TemplateCall` stays a no-op here: its instances share the
    /// template's statements, so only a uniform delta is expressible (see
    /// `layout::apply_to_stmts` for the rigid-shift handling).
    pub fn remap_offsets_with(&mut self, f: &dyn Fn(VarOffset) -> VarOffset) {
        match self {
            Statement::Assign(x) => {
                x.dst = f(x.dst);
                x.expr.remap_offsets_with(f);
                if let Some(dyn_sel) = &mut x.dynamic_select {
                    dyn_sel.index_expr.remap_offsets_with(f);
                }
            }
            Statement::AssignDynamic(x) => {
                x.dst_base = f(x.dst_base);
                x.dst_index_expr.remap_offsets_with(f);
                x.expr.remap_offsets_with(f);
                if let Some(dyn_sel) = &mut x.dynamic_select {
                    dyn_sel.index_expr.remap_offsets_with(f);
                }
            }
            Statement::If(x) => {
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
            Statement::Case(x) => {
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
            Statement::SystemFunctionCall(x) => match x {
                SystemFunctionCall::Display { args, .. }
                | SystemFunctionCall::Write { args, .. } => {
                    for arg in args {
                        arg.remap_offsets_with(f);
                    }
                }
                SystemFunctionCall::Readmemh {
                    filename, elements, ..
                } => {
                    filename.0.remap_offsets_with(f);
                    for elem in elements {
                        elem.current = f(elem.current);
                    }
                }
                SystemFunctionCall::Assert {
                    condition, args, ..
                } => {
                    condition.remap_offsets_with(f);
                    for arg in args {
                        arg.remap_offsets_with(f);
                    }
                }
                SystemFunctionCall::Finish => {}
            },
            Statement::TemplateCall(_) => {}
            Statement::For(x) => {
                x.var_offset = f(x.var_offset);
                let remap_bound = |b: &mut ForBound| {
                    if let ForBound::Dynamic(expr) = b {
                        expr.remap_offsets_with(f);
                    }
                };
                match &mut x.range {
                    ForRange::Forward { start, end, .. }
                    | ForRange::Reverse { start, end, .. }
                    | ForRange::Stepped { start, end, .. } => {
                        remap_bound(start);
                        remap_bound(end);
                    }
                }
                for s in &mut x.body {
                    s.remap_offsets_with(f);
                }
            }
            Statement::SequentialBlock(body) | Statement::Gated(_, body) => {
                for s in body {
                    s.remap_offsets_with(f);
                }
            }
            Statement::TbMethodCall { method, .. } => match method {
                TbMethodKind::ClockNext { count, period }
                | TbMethodKind::ClockStart {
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
                TbMethodKind::ResetAssert { duration, .. } => {
                    if let Some(d) = duration {
                        d.remap_offsets_with(f);
                    }
                }
                TbMethodKind::FileWrite { args, .. } => {
                    for a in args {
                        a.remap_offsets_with(f);
                    }
                }
                TbMethodKind::Component { args, .. } => {
                    for a in args {
                        for e in a.exprs_mut() {
                            e.remap_offsets_with(f);
                        }
                    }
                }
                TbMethodKind::RandomSeed { value } => {
                    value.remap_offsets_with(f);
                }
                TbMethodKind::Queue { value, .. } => {
                    if let Some(v) = value {
                        v.remap_offsets_with(f);
                    }
                }
                TbMethodKind::RandomGetRange { min, max, .. } => {
                    min.remap_offsets_with(f);
                    max.remap_offsets_with(f);
                }
                TbMethodKind::FileOpen { path, .. } => {
                    path.0.remap_offsets_with(f);
                }
                TbMethodKind::RuntimeArg { name, op, .. } => {
                    name.0.remap_offsets_with(f);
                    if let Some(e) = op.default_expr_mut() {
                        e.remap_offsets_with(f);
                    }
                }
                TbMethodKind::FileClose
                | TbMethodKind::FileFlush
                | TbMethodKind::RandomGet { .. }
                | TbMethodKind::RandomGetSeed { .. } => {}
            },
            Statement::Break => {}
            &mut Statement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            &mut Statement::HierEvents(_) => {
                unreachable!("template events are expanded by expand_hier_events")
            }
        }
    }

    pub fn token(&self) -> Option<TokenRange> {
        match self {
            Statement::Assign(x) => Some(x.token),
            _ => None,
        }
    }

    /// Split a Statement::If with no condition (i.e. if_reset) into its two sides.
    pub fn split_if_reset(self) -> Option<(Vec<Statement>, Vec<Statement>)> {
        if let Statement::If(x) = self {
            if x.cond.is_some() {
                return None;
            }
            Some((x.true_side, x.false_side))
        } else {
            None
        }
    }
}

#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub struct AssignStatement {
    pub dst: VarOffset,
    pub dst_width: usize,
    pub select: Option<(usize, usize)>,
    pub dynamic_select: Option<Box<DynamicBitSelect>>,
    pub rhs_select: Option<(usize, usize)>,
    pub expr: Expression,
    /// Canonical (current) byte offset for FF variables.
    /// Used by append_ff_next_copies to compute the next offset.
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
    #[serde(with = "crate::ir::keep::encode::token")]
    pub token: TokenRange,
}

// `token` is a per-test source position (differs even between otherwise
// identical assigns), so it is excluded from both `Debug` and `Hash`. That makes
// the `Hash`-derived fingerprints token-agnostic: two
// structurally identical assigns from different source locations hash the same,
// which is sound because `token` never affects codegen (it feeds diagnostics
// only). The exhaustive destructure in each impl makes adding a field a compile
// error here, so a new codegen-affecting field can never be silently dropped
// from the fingerprint.
impl std::fmt::Debug for AssignStatement {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let AssignStatement {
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
        f.debug_struct("AssignStatement")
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

impl std::hash::Hash for AssignStatement {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        let AssignStatement {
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

#[derive(Clone, Debug, Hash, serde::Serialize, serde::Deserialize)]
pub struct IfStatement {
    pub cond: Option<Expression>,
    pub true_side: Vec<Statement>,
    pub false_side: Vec<Statement>,
}

#[derive(Clone, Debug, Hash, serde::Serialize, serde::Deserialize)]
pub struct CaseStatement {
    pub arms: Vec<CaseArm>,
    pub default: Vec<Statement>,
}

#[derive(Clone, Debug, Hash, serde::Serialize, serde::Deserialize)]
pub struct CaseArm {
    pub cond: Expression,
    pub body: Vec<Statement>,
}

/// Size a literal assignment RHS to the width its context evaluates it at.
///
/// The analyzer leaves an all-bit fill (`'0`/`'1`/`'x`/`'z`) unsized
/// (`width` 0) and lets the assignment context resolve it; the interpret
/// path fills it lazily at `assign`/`trunc` time.  Compiled code
/// materializes the value eagerly, so an unsized
/// sentinel would be filled to width 0 — all zeros — silently dropping the
/// value (e.g. `f.a = '1` reads back 0).
///
/// A signed literal is sized but still sign-extends at the store
/// (`Expression::store_sign_extend_from` keys on the expression's
/// `width`, not on the constant the analyzer evaluated).  Sizing it here
/// leaves the store nothing to do: a store path that cannot sign-extend
/// falls back to the interpreter, taking its enclosing statement with it.
pub(crate) fn size_literal_rhs(
    expr: &mut Expression,
    select: Option<(usize, usize)>,
    dyn_window: Option<usize>,
    dst_width: usize,
) {
    let Expression::Value {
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
    expr: &Expression,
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

pub(crate) fn contains_template_call(stmts: &[Statement]) -> bool {
    stmts.iter().any(|s| match s {
        Statement::TemplateCall(_) => true,
        Statement::SequentialBlock(body) | Statement::Gated(_, body) => {
            contains_template_call(body)
        }
        Statement::If(if_stmt) => {
            contains_template_call(&if_stmt.true_side)
                || contains_template_call(&if_stmt.false_side)
        }
        Statement::Case(case_stmt) => {
            case_stmt
                .arms
                .iter()
                .any(|arm| contains_template_call(&arm.body))
                || contains_template_call(&case_stmt.default)
        }
        Statement::For(for_stmt) => contains_template_call(&for_stmt.body),
        _ => false,
    })
}
