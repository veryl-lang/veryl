use crate::HashMap;
use crate::ir::Op;
use crate::ir::Value;
use crate::ir::variable::VarOffset;
use veryl_analyzer::ir as air;
use veryl_parser::resource_table::StrId;
use veryl_parser::token_range::TokenRange;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct ExpressionContext {
    pub width: usize,
    pub signed: bool,
}

impl ExpressionContext {
    /// Signedness used to evaluate a binary operation. Comparison results
    /// remain unsigned, but their operands may need signed interpretation.
    pub(crate) fn binary_operand_signed(&self, op: Op, x: &Self, y: &Self) -> bool {
        match op {
            Op::Div
            | Op::Rem
            | Op::Greater
            | Op::GreaterEq
            | Op::Less
            | Op::LessEq
            | Op::Eq
            | Op::Ne
            | Op::EqWildcard
            | Op::NeWildcard => x.signed && y.signed,
            _ => self.signed,
        }
    }
}

impl From<&air::ExpressionContext> for ExpressionContext {
    fn from(value: &air::ExpressionContext) -> Self {
        Self {
            width: value.width,
            signed: value.signed,
        }
    }
}

/// An operation on strings, whose value is the `string_pool` handle of the
/// text it makes. Only the interpreter evaluates it: the compiled backends
/// decline any statement that contains it.
#[derive(Clone, Debug, Hash, serde::Serialize, serde::Deserialize)]
pub enum StringOp<E> {
    /// The concatenated texts of the handles, each repeated its count of
    /// times.
    Concat(Vec<(Box<E>, usize)>),
    /// A call of a function that returns a string.
    FunctionCall { func: StringFunc, args: Vec<E> },
}

/// A function that returns a string.
#[derive(Clone, Debug, Hash, serde::Serialize, serde::Deserialize)]
pub enum StringFunc {
    /// `$sformatf`: formats the arguments by `format_str`, as `$display`
    /// does.
    Sformatf { format_str: String },
}

impl StringFunc {
    /// The text the function returns for the evaluated arguments `args`.
    pub(crate) fn call(&self, args: &[Value]) -> String {
        match self {
            StringFunc::Sformatf { format_str } => {
                crate::format::format_display_string(format_str, args)
            }
        }
    }
}

impl<E> StringOp<E> {
    /// The operands.
    pub fn children(&self) -> impl Iterator<Item = &E> {
        let (concat, call) = match self {
            StringOp::Concat(elements) => (Some(elements.iter().map(|(x, _)| x.as_ref())), None),
            StringOp::FunctionCall { args, .. } => (None, Some(args.iter())),
        };
        concat
            .into_iter()
            .flatten()
            .chain(call.into_iter().flatten())
    }

    pub fn children_mut(&mut self) -> impl Iterator<Item = &mut E> {
        let (concat, call) = match self {
            StringOp::Concat(elements) => {
                (Some(elements.iter_mut().map(|(x, _)| x.as_mut())), None)
            }
            StringOp::FunctionCall { args, .. } => (None, Some(args.iter_mut())),
        };
        concat
            .into_iter()
            .flatten()
            .chain(call.into_iter().flatten())
    }

    /// The same operation on the operands `f` makes.
    pub fn map<F>(&self, mut f: impl FnMut(&E) -> F) -> StringOp<F> {
        match self {
            StringOp::Concat(elements) => StringOp::Concat(
                elements
                    .iter()
                    .map(|(x, repeat)| (Box::new(f(x)), *repeat))
                    .collect(),
            ),
            StringOp::FunctionCall { func, args } => StringOp::FunctionCall {
                func: func.clone(),
                args: args.iter().map(f).collect(),
            },
        }
    }
}

impl Expression {
    /// Bits `[hi:lo]` of a bit-parallel expression, or `None`.  Below a cast,
    /// every level must be exactly its parent's width: only a cast changes the
    /// width, and a sign-extending one is not bit-parallel above its operand.
    pub(crate) fn bit_parallel_window(&self, hi: usize, lo: usize) -> Option<Expression> {
        let width = self.width();
        if width == 0 || lo > hi || hi >= width {
            return None;
        }
        let out_width = hi - lo + 1;
        let ctx = |signed: bool| ExpressionContext {
            width: out_width,
            signed,
        };
        match self {
            Expression::Value {
                value,
                expr_context,
                ..
            } if value.width() == width => Some(Expression::Value {
                value: value.select(hi, lo),
                width: out_width,
                expr_context: ctx(expr_context.signed),
            }),
            Expression::Variable {
                var_offset,
                select,
                dynamic_select: None,
                width: w,
                var_full_width,
                expr_context,
            } => {
                // Where bit 0 of the value sits in the variable.
                let base = match select {
                    None if *w == *var_full_width => 0,
                    Some((shi, slo)) if shi >= slo && *w == shi - slo + 1 => *slo,
                    _ => return None,
                };
                Some(Expression::Variable {
                    var_offset: *var_offset,
                    select: Some((base + hi, base + lo)),
                    dynamic_select: None,
                    width: out_width,
                    var_full_width: *var_full_width,
                    expr_context: ctx(expr_context.signed),
                })
            }
            Expression::Unary {
                op: op @ Op::BitNot,
                x,
                expr_context,
                ..
            } if x.width() == width => Some(Expression::Unary {
                op: *op,
                x: Box::new(x.bit_parallel_window(hi, lo)?),
                width: out_width,
                expr_context: ctx(expr_context.signed),
            }),
            Expression::Binary {
                x,
                op: op @ (Op::BitAnd | Op::BitOr | Op::BitXor | Op::BitXnor),
                y,
                expr_context,
                ..
            } if x.width() == width && y.width() == width => Some(Expression::Binary {
                x: Box::new(x.bit_parallel_window(hi, lo)?),
                op: *op,
                y: Box::new(y.bit_parallel_window(hi, lo)?),
                width: out_width,
                expr_context: ctx(expr_context.signed),
            }),
            // A cast keeps each bit of its operand where it was: a window
            // inside the operand is a window of it, one above it is the zero
            // extension.  A sign extension copies the top bit of the operand
            // into every bit above it, so it is not bit-parallel.
            Expression::Resize { x, sign_extend, .. } => {
                let xw = x.width();
                if *sign_extend && width > xw {
                    return None;
                }
                if hi < xw {
                    x.bit_parallel_window(hi, lo)
                } else if lo >= xw {
                    Some(Expression::Value {
                        value: Value::new(0, out_width, false),
                        width: out_width,
                        expr_context: ctx(false),
                    })
                } else {
                    let ext = hi - xw + 1;
                    Some(Expression::Concatenation {
                        elements: vec![
                            (
                                Box::new(Expression::Value {
                                    value: Value::new(0, ext, false),
                                    width: ext,
                                    expr_context: ExpressionContext {
                                        width: ext,
                                        signed: false,
                                    },
                                }),
                                1,
                                ext,
                            ),
                            (Box::new(x.bit_parallel_window(xw - 1, lo)?), 1, xw - lo),
                        ],
                        width: out_width,
                        expr_context: ctx(false),
                    })
                }
            }
            // Each element overlapping the window gives its own window; one
            // element alone needs no concatenation around it.
            Expression::Concatenation {
                elements,
                expr_context,
                ..
            } => {
                let total: usize = elements.iter().map(|(_, r, w)| r * w).sum();
                if total != width {
                    return None;
                }
                let mut parts: Vec<(Box<Expression>, usize, usize)> = Vec::new();
                // Elements are most-significant first.
                let mut top = width;
                for (expr, repeat, w) in elements {
                    for _ in 0..*repeat {
                        let bottom = top - w;
                        if expr.width() != *w {
                            return None;
                        }
                        if bottom < top && bottom <= hi && lo < top {
                            let (ehi, elo) = (hi.min(top - 1), lo.max(bottom));
                            let part = expr.bit_parallel_window(ehi - bottom, elo - bottom)?;
                            parts.push((Box::new(part), 1, ehi - elo + 1));
                        }
                        top = bottom;
                    }
                }
                if parts.len() == 1 {
                    Some(*parts.pop().unwrap().0)
                } else {
                    Some(Expression::Concatenation {
                        elements: parts,
                        width: out_width,
                        expr_context: ctx(expr_context.signed),
                    })
                }
            }
            // A select is scalar, so it picks the same arm for every bit: each
            // window keeps the whole condition and narrows only the arms.  The
            // condition is then evaluated once per window -- `max_parts` at the
            // caller is what bounds that, and it is what a bundle mux costs to
            // stop carrying every bit into every other.
            Expression::Ternary {
                cond,
                true_expr,
                false_expr,
                expr_context,
                ..
            } if true_expr.width() == width && false_expr.width() == width => {
                Some(Expression::Ternary {
                    cond: cond.clone(),
                    true_expr: Box::new(true_expr.bit_parallel_window(hi, lo)?),
                    false_expr: Box::new(false_expr.bit_parallel_window(hi, lo)?),
                    width: out_width,
                    expr_context: ctx(expr_context.signed),
                })
            }
            _ => None,
        }
    }
}

/// Dynamic bit selection for packed arrays / part-selects.
/// Writes start at `(index - low_adjust) * elem_width`, clipping a negative
/// start along with the corresponding low RHS bits. Reads use the same offset
/// to place defaults below the available source bits.
/// `elem_width` is the per-index stride; `window` is the total selected bits
/// (= elem_width for a plain element select, part-select-count * elem_width for `+:`/`-:`/step).
#[derive(Clone, Debug, Hash, serde::Serialize, serde::Deserialize)]
pub struct DynamicBitSelect {
    /// Element offset for descending writes and signed-index normalization.
    pub low_adjust: usize,
    /// Encoded rows have a power-of-two stride covering `row_elements + low_adjust`.
    pub row_elements: Option<usize>,
    pub index_expr: Box<Expression>,
    pub elem_width: usize,
    pub window: usize,
    pub num_elements: usize,
    pub limit: Option<u32>,
}

#[derive(Clone, Debug, Hash, serde::Serialize, serde::Deserialize)]
pub enum Expression {
    /// Resize the bit pattern without interpreting X/Z as arithmetic operands.
    /// `sign_extend` controls extension from x; expr_context describes the result.
    Resize {
        x: Box<Expression>,
        width: usize,
        sign_extend: bool,
        expr_context: ExpressionContext,
    },
    Variable {
        var_offset: VarOffset,
        select: Option<(usize, usize)>,
        dynamic_select: Option<Box<DynamicBitSelect>>,
        width: usize,
        /// Full bit width of the underlying variable, independent of
        /// `select`. Bit-select reads must size `native_bytes` by this
        /// width so the mask_xz section (at `ptr + nb` in 4-state storage)
        /// doesn't overlap the payload region when the select fits in
        /// fewer bytes than the variable.
        var_full_width: usize,
        expr_context: ExpressionContext,
    },
    Value {
        value: Value,
        width: usize,
        expr_context: ExpressionContext,
    },
    Unary {
        op: Op,
        x: Box<Expression>,
        width: usize,
        expr_context: ExpressionContext,
    },
    Binary {
        x: Box<Expression>,
        op: Op,
        y: Box<Expression>,
        width: usize,
        // Result context exposed to parent expressions. Operand signedness
        // is derived separately when evaluating the operation.
        expr_context: ExpressionContext,
    },
    Concatenation {
        elements: Vec<(Box<Expression>, usize, usize)>, // (expr, repeat, elem_width)
        width: usize,
        expr_context: ExpressionContext,
    },
    Ternary {
        cond: Box<Expression>,
        true_expr: Box<Expression>,
        false_expr: Box<Expression>,
        width: usize,
        expr_context: ExpressionContext,
    },
    DynamicVariable {
        base_offset: VarOffset,
        stride: isize,
        /// Array element's native byte width (`VariableMeta::native_bytes`).
        /// `width` is the post-select width; using it would under-size `nb`
        /// and mis-position the 4-state mask_xz half-read.
        element_native_bytes: usize,
        index_expr: Box<Expression>,
        num_elements: usize,
        select: Option<(usize, usize)>,
        dynamic_select: Option<Box<DynamicBitSelect>>,
        width: usize,
        expr_context: ExpressionContext,
    },
    /// The bytes of the text of a `string_pool` handle, for an operation on
    /// the bits of a `string`. Only the interpreter evaluates it: the compiled
    /// backends decline any statement that contains it.
    ///
    /// `bytes` is the width of the text's bytes; `select`/`dynamic_select`
    /// select from them as from a `bit<bytes>` variable, and `width` is the
    /// selected width.
    StringBytes {
        x: Box<Expression>,
        bytes: usize,
        select: Option<(usize, usize)>,
        dynamic_select: Option<Box<DynamicBitSelect>>,
        width: usize,
        expr_context: ExpressionContext,
    },
    /// An operation on strings: the handle of the text it makes. Only the
    /// interpreter evaluates it, as [`Expression::StringBytes`].
    String {
        op: StringOp<Expression>,
        expr_context: ExpressionContext,
    },
    /// Hierarchical testbench reference into a child module instance.
    /// Resolved to a plain `Variable` by `resolve_hier_refs` once the
    /// module's whole `ModuleVariableMeta` tree is assembled; no later
    /// stage (opt, backend, runtime) ever sees this variant.
    /// Boxed so the analyzer-IR select/index payload does not inflate
    /// `Expression` itself (deep RTL expressions recurse on it).
    #[serde(skip)]
    HierVariable(Box<HierVariable>),
}

#[derive(Clone, Debug)]
pub struct HierVariable {
    pub inst_path: Vec<StrId>,
    pub var_path: air::VarPath,
    pub index: air::VarIndex,
    pub select: air::VarSelect,
    pub width: usize,
    pub expr_context: ExpressionContext,
    pub token: TokenRange,
}

// `resolve_hier_refs` rewrites every `HierVariable` into a plain `Variable`
// before conv runs, so this variant never reaches the structural fingerprint —
// but `Expression`'s derived `Hash` still requires the bound. `token` is
// excluded (per-test source position, like `AssignStatement`). `index` and
// `select` are `air::Expression` trees that don't implement `Hash`; they are
// folded via `Debug` so the impl stays sound if the resolve invariant ever
// breaks. The exhaustive destructure makes a new field a compile error.
impl std::hash::Hash for HierVariable {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        let HierVariable {
            inst_path,
            var_path,
            index,
            select,
            width,
            expr_context,
            token: _,
        } = self;
        inst_path.hash(state);
        var_path.hash(state);
        format!("{index:?}{select:?}").hash(state);
        width.hash(state);
        expr_context.hash(state);
    }
}

impl Expression {
    /// Whether both trees compute the same value from the same storage.  A
    /// hierarchical reference is resolved before any caller can ask, so it
    /// never compares equal.
    pub fn same_structure(&self, other: &Expression) -> bool {
        fn same_dyn(a: &Option<Box<DynamicBitSelect>>, b: &Option<Box<DynamicBitSelect>>) -> bool {
            match (a, b) {
                (None, None) => true,
                (Some(a), Some(b)) => a.same_structure(b),
                _ => false,
            }
        }
        match (self, other) {
            (
                Expression::Resize {
                    x,
                    width,
                    sign_extend,
                    expr_context,
                },
                Expression::Resize {
                    x: x2,
                    width: width2,
                    sign_extend: sign_extend2,
                    expr_context: expr_context2,
                },
            ) => {
                width == width2
                    && sign_extend == sign_extend2
                    && expr_context == expr_context2
                    && x.same_structure(x2)
            }
            (
                Expression::Variable {
                    var_offset,
                    select,
                    dynamic_select,
                    width,
                    var_full_width,
                    expr_context,
                },
                Expression::Variable {
                    var_offset: var_offset2,
                    select: select2,
                    dynamic_select: dynamic_select2,
                    width: width2,
                    var_full_width: var_full_width2,
                    expr_context: expr_context2,
                },
            ) => {
                var_offset == var_offset2
                    && select == select2
                    && width == width2
                    && var_full_width == var_full_width2
                    && expr_context == expr_context2
                    && same_dyn(dynamic_select, dynamic_select2)
            }
            (
                Expression::Value {
                    value,
                    width,
                    expr_context,
                },
                Expression::Value {
                    value: value2,
                    width: width2,
                    expr_context: expr_context2,
                },
            ) => value == value2 && width == width2 && expr_context == expr_context2,
            (
                Expression::Unary {
                    op,
                    x,
                    width,
                    expr_context,
                },
                Expression::Unary {
                    op: op2,
                    x: x2,
                    width: width2,
                    expr_context: expr_context2,
                },
            ) => {
                op == op2
                    && width == width2
                    && expr_context == expr_context2
                    && x.same_structure(x2)
            }
            (
                Expression::Binary {
                    x,
                    op,
                    y,
                    width,
                    expr_context,
                },
                Expression::Binary {
                    x: x2,
                    op: op2,
                    y: y2,
                    width: width2,
                    expr_context: expr_context2,
                },
            ) => {
                op == op2
                    && width == width2
                    && expr_context == expr_context2
                    && x.same_structure(x2)
                    && y.same_structure(y2)
            }
            (
                Expression::Concatenation {
                    elements,
                    width,
                    expr_context,
                },
                Expression::Concatenation {
                    elements: elements2,
                    width: width2,
                    expr_context: expr_context2,
                },
            ) => {
                width == width2
                    && expr_context == expr_context2
                    && elements.len() == elements2.len()
                    && elements
                        .iter()
                        .zip(elements2)
                        .all(|((e, r, w), (e2, r2, w2))| r == r2 && w == w2 && e.same_structure(e2))
            }
            (
                Expression::Ternary {
                    cond,
                    true_expr,
                    false_expr,
                    width,
                    expr_context,
                },
                Expression::Ternary {
                    cond: cond2,
                    true_expr: true_expr2,
                    false_expr: false_expr2,
                    width: width2,
                    expr_context: expr_context2,
                },
            ) => {
                width == width2
                    && expr_context == expr_context2
                    && cond.same_structure(cond2)
                    && true_expr.same_structure(true_expr2)
                    && false_expr.same_structure(false_expr2)
            }
            (
                Expression::DynamicVariable {
                    base_offset,
                    stride,
                    element_native_bytes,
                    index_expr,
                    num_elements,
                    select,
                    dynamic_select,
                    width,
                    expr_context,
                },
                Expression::DynamicVariable {
                    base_offset: base_offset2,
                    stride: stride2,
                    element_native_bytes: element_native_bytes2,
                    index_expr: index_expr2,
                    num_elements: num_elements2,
                    select: select2,
                    dynamic_select: dynamic_select2,
                    width: width2,
                    expr_context: expr_context2,
                },
            ) => {
                base_offset == base_offset2
                    && stride == stride2
                    && element_native_bytes == element_native_bytes2
                    && num_elements == num_elements2
                    && select == select2
                    && width == width2
                    && expr_context == expr_context2
                    && index_expr.same_structure(index_expr2)
                    && same_dyn(dynamic_select, dynamic_select2)
            }
            _ => false,
        }
    }

    /// Adjust all embedded byte offsets by the given deltas.
    /// FF offsets are shifted by `ff_delta`, comb offsets by `comb_delta`.
    pub fn adjust_offsets(&mut self, ff_delta: isize, comb_delta: isize) {
        match self {
            // No offsets embedded yet; resolution assigns them later.
            Expression::HierVariable(_) => {}
            Expression::Variable {
                var_offset,
                dynamic_select,
                ..
            } => {
                *var_offset = var_offset.adjust(ff_delta, comb_delta);
                if let Some(dyn_sel) = dynamic_select {
                    dyn_sel.index_expr.adjust_offsets(ff_delta, comb_delta);
                }
            }
            Expression::DynamicVariable {
                base_offset,
                index_expr,
                dynamic_select,
                ..
            } => {
                *base_offset = base_offset.adjust(ff_delta, comb_delta);
                index_expr.adjust_offsets(ff_delta, comb_delta);
                if let Some(dyn_sel) = dynamic_select {
                    dyn_sel.index_expr.adjust_offsets(ff_delta, comb_delta);
                }
            }
            Expression::Unary { x, .. } | Expression::Resize { x, .. } => {
                x.adjust_offsets(ff_delta, comb_delta);
            }
            Expression::StringBytes {
                x, dynamic_select, ..
            } => {
                x.adjust_offsets(ff_delta, comb_delta);
                if let Some(d) = dynamic_select {
                    d.index_expr.adjust_offsets(ff_delta, comb_delta);
                }
            }
            Expression::String { op, .. } => {
                for x in op.children_mut() {
                    x.adjust_offsets(ff_delta, comb_delta);
                }
            }
            Expression::Binary { x, y, .. } => {
                x.adjust_offsets(ff_delta, comb_delta);
                y.adjust_offsets(ff_delta, comb_delta);
            }
            Expression::Ternary {
                cond,
                true_expr,
                false_expr,
                ..
            } => {
                cond.adjust_offsets(ff_delta, comb_delta);
                true_expr.adjust_offsets(ff_delta, comb_delta);
                false_expr.adjust_offsets(ff_delta, comb_delta);
            }
            Expression::Concatenation { elements, .. } => {
                for (expr, _, _) in elements {
                    expr.adjust_offsets(ff_delta, comb_delta);
                }
            }
            Expression::Value { .. } => {}
        }
    }

    /// Replace every referenced byte offset present in `map`.  Companion to
    /// `Statement::remap_offsets`.
    pub fn remap_offsets(&mut self, map: &HashMap<VarOffset, VarOffset>) {
        self.remap_offsets_with(&|off| map.get(&off).copied().unwrap_or(off));
    }

    /// `remap_offsets` generalised over an arbitrary offset translation.
    pub fn remap_offsets_with(&mut self, f: &dyn Fn(VarOffset) -> VarOffset) {
        match self {
            // No offsets embedded yet; resolution assigns them later.
            Expression::HierVariable(_) => {}
            Expression::Variable {
                var_offset,
                dynamic_select,
                ..
            } => {
                *var_offset = f(*var_offset);
                if let Some(dyn_sel) = dynamic_select {
                    dyn_sel.index_expr.remap_offsets_with(f);
                }
            }
            Expression::DynamicVariable {
                base_offset,
                index_expr,
                dynamic_select,
                ..
            } => {
                *base_offset = f(*base_offset);
                index_expr.remap_offsets_with(f);
                if let Some(dyn_sel) = dynamic_select {
                    dyn_sel.index_expr.remap_offsets_with(f);
                }
            }
            Expression::Unary { x, .. } | Expression::Resize { x, .. } => x.remap_offsets_with(f),
            Expression::StringBytes {
                x, dynamic_select, ..
            } => {
                x.remap_offsets_with(f);
                if let Some(d) = dynamic_select {
                    d.index_expr.remap_offsets_with(f);
                }
            }
            Expression::String { op, .. } => {
                for x in op.children_mut() {
                    x.remap_offsets_with(f);
                }
            }
            Expression::Binary { x, y, .. } => {
                x.remap_offsets_with(f);
                y.remap_offsets_with(f);
            }
            Expression::Ternary {
                cond,
                true_expr,
                false_expr,
                ..
            } => {
                cond.remap_offsets_with(f);
                true_expr.remap_offsets_with(f);
                false_expr.remap_offsets_with(f);
            }
            Expression::Concatenation { elements, .. } => {
                for (expr, _, _) in elements {
                    expr.remap_offsets_with(f);
                }
            }
            Expression::Value { .. } => {}
        }
    }

    pub fn width(&self) -> usize {
        match self {
            Expression::HierVariable(x) => x.width,
            Expression::Variable { width, .. } => *width,
            Expression::Value { width, .. } => *width,
            Expression::Unary { width, .. } | Expression::StringBytes { width, .. } => *width,
            Expression::String { .. } => crate::string_pool::HANDLE_WIDTH,
            Expression::Binary { width, .. } => *width,
            Expression::Concatenation { width, .. } | Expression::Resize { width, .. } => *width,
            Expression::Ternary { width, .. } => *width,
            Expression::DynamicVariable { width, .. } => *width,
        }
    }

    pub fn expr_context(&self) -> &ExpressionContext {
        match self {
            Expression::HierVariable(x) => &x.expr_context,
            Expression::Variable { expr_context, .. } => expr_context,
            Expression::Value { expr_context, .. } => expr_context,
            Expression::Unary { expr_context, .. }
            | Expression::Resize { expr_context, .. }
            | Expression::StringBytes { expr_context, .. }
            | Expression::String { expr_context, .. } => expr_context,
            Expression::Binary { expr_context, .. } => expr_context,
            Expression::Concatenation { expr_context, .. } => expr_context,
            Expression::Ternary { expr_context, .. } => expr_context,
            Expression::DynamicVariable { expr_context, .. } => expr_context,
        }
    }

    /// The leaf a store sees, as `(width, signed)`.  Operators already extend
    /// to the context width, so only leaf reads/literals reach a store at
    /// their natural width.
    fn store_leaf(&self) -> Option<(usize, bool)> {
        match self {
            Expression::Variable {
                width,
                expr_context,
                ..
            }
            | Expression::DynamicVariable {
                width,
                expr_context,
                ..
            } => Some((*width, expr_context.signed)),
            Expression::Value { value, width, .. } => Some((*width, value.signed())),
            // Casts and concatenations reach the store at their materialized
            // width; `$signed` can also mark a concatenation signed.
            Expression::Resize {
                width,
                expr_context,
                ..
            }
            | Expression::Concatenation {
                width,
                expr_context,
                ..
            } => Some((*width, expr_context.signed)),
            _ => None,
        }
    }

    /// SystemVerilog evaluates an assignment RHS at the destination width, so
    /// a bare narrower signed RHS sign-extends at the store.  All backends
    /// must key their store paths on this identically.
    pub fn store_sign_extend_from(&self, dst_width: usize) -> Option<usize> {
        let (width, signed) = self.store_leaf()?;
        // A constant with a clear sign bit extends with zeros either way.
        if let Expression::Value { value, .. } = self
            && width > 0
            && value.select(width - 1, width - 1).to_u64() == Some(0)
        {
            return None;
        }
        (signed && width > 0 && width < dst_width).then_some(width)
    }

    /// Whether the store's sign extension applies at any wider destination.
    /// Such an expression is bound to the width it was stored at: moved to a
    /// wider one it would be re-signed.
    pub fn is_signed_store_leaf(&self) -> bool {
        matches!(self.store_leaf(), Some((width, true)) if width > 0)
    }
}

/// Resize independently of the result's propagated signedness. In particular,
/// an unsigned outer expression must not suppress extension inside a cast.
pub(crate) fn resize_to_width(
    expr: Expression,
    width: usize,
    expr_context: ExpressionContext,
) -> Expression {
    let sign_extend = expr.expr_context().signed;
    if let Expression::Value { mut value, .. } = expr {
        value.set_signed(sign_extend);
        let mut value = value.expand(width, sign_extend).into_owned();
        value.trunc(width);
        value.set_signed(expr_context.signed);
        return Expression::Value {
            value,
            width,
            expr_context,
        };
    }
    Expression::Resize {
        x: Box::new(expr),
        width,
        sign_extend,
        expr_context,
    }
}

/// Materialize an element's full width before placing it in a concatenation.
pub(crate) fn extend_to_width(expr: Expression, width: usize) -> Expression {
    // Unsized literals also need truncation to a struct member's width.
    if !matches!(expr, Expression::Value { .. }) && expr.width() >= width {
        return expr;
    }
    let expr_context = ExpressionContext {
        width,
        ..*expr.expr_context()
    };
    resize_to_width(expr, width, expr_context)
}

impl DynamicBitSelect {
    fn same_structure(&self, other: &DynamicBitSelect) -> bool {
        let DynamicBitSelect {
            low_adjust,
            row_elements,
            index_expr,
            elem_width,
            window,
            num_elements,
            limit,
        } = self;
        *low_adjust == other.low_adjust
            && *row_elements == other.row_elements
            && *elem_width == other.elem_width
            && *window == other.window
            && *num_elements == other.num_elements
            && *limit == other.limit
            && index_expr.same_structure(&other.index_expr)
    }

    pub(crate) fn storage_width(&self) -> usize {
        let elements = self.row_elements.map_or(self.num_elements, |row| {
            self.num_elements / ((row + self.low_adjust).next_power_of_two()) * row
        });
        elements * self.elem_width
    }
}

/// A text a testbench statement takes (a file name, a component method's
/// argument): a string constant or a runtime `string`, as an expression of
/// its handle.
#[derive(Clone, Debug, Hash, serde::Serialize, serde::Deserialize)]
pub struct Text(pub Expression);

impl Text {
    /// The text of a constant.
    #[cfg(test)]
    pub fn constant(text: &str) -> Self {
        let width = crate::string_pool::HANDLE_WIDTH;
        Text(Expression::Value {
            value: Value::new(crate::string_pool::intern(text), width, false),
            width,
            expr_context: ExpressionContext {
                width,
                signed: false,
            },
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const VAR_WIDTH: usize = 80;

    fn build(
        select: Option<(usize, usize)>,
        width: usize,
        expr_context: ExpressionContext,
    ) -> Expression {
        Expression::Variable {
            var_offset: VarOffset::Comb(0),
            select,
            dynamic_select: None,
            width,
            var_full_width: VAR_WIDTH,
            expr_context,
        }
    }

    /// Pinned here rather than through Veryl source: every source that
    /// reaches the out-of-range arms has to stay illegal to be interesting,
    /// so a tighter bounds check would silently retire the coverage.
    #[test]
    fn storage_bounded_read_clips_to_the_variable() {
        let context = ExpressionContext {
            width: 24,
            signed: false,
        };
        let read = |select, use_4state| {
            crate::ir::interp::storage_bounded_read(
                Some(select),
                VAR_WIDTH,
                24,
                context,
                use_4state,
                build,
            )
        };

        let kept = read((71, 48), true);
        assert!(
            matches!(
                kept,
                Expression::Variable {
                    select: Some((71, 48)),
                    width: 24,
                    ..
                }
            ),
            "{kept:?}"
        );

        let partial = read((95, 72), true);
        let Expression::Concatenation {
            elements, width, ..
        } = &partial
        else {
            panic!("expected a concatenation: {partial:?}");
        };
        assert_eq!(*width, 24);
        assert_eq!(
            elements.iter().map(|x| x.2).collect::<Vec<_>>(),
            vec![16, 8]
        );
        let Expression::Value { value, .. } = elements[0].0.as_ref() else {
            panic!("expected an x fill: {:?}", elements[0].0);
        };
        assert!(value.is_xz(), "{value:?}");
        assert!(
            matches!(
                elements[1].0.as_ref(),
                Expression::Variable {
                    select: Some((79, 72)),
                    ..
                }
            ),
            "{:?}",
            elements[1].0
        );

        // Nothing of the variable survives in either state.
        for (use_4state, xz) in [(true, true), (false, false)] {
            let gone = read((119, 96), use_4state);
            let Expression::Value { value, width, .. } = &gone else {
                panic!("expected a folded value: {gone:?}");
            };
            assert_eq!(*width, 24);
            assert_eq!(value.is_xz(), xz, "{value:?}");
        }
    }
}
