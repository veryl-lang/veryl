use crate::analyzer_error::{AnalyzerError, InvalidSelectKind};
use crate::attribute::{AllowItem, Attribute};
use crate::attribute_table;
use crate::conv::Context;
use crate::conv::checker::clock_domain::check_clock_domain;
use crate::conv::checker::portability::check_initial_assign;
use crate::conv::utils::eval_width_select;
use crate::ir::ff_table::AssignTarget;
use crate::ir::select_range::{constant_part_select_below_zero, part_select_out_of_range};
use crate::ir::{
    AssignDestination, Comptime, Expression, Factor, FfTable, MemberSelectDomain, Op, Shape,
    ShapeRef, Signature, Type, TypeKind, ValueVariant,
};
use crate::symbol::Affiliation;
use crate::value::{Value, ValueBigUint};
use crate::{BigInt, BigUint, HashSet};
use num_traits::ToPrimitive;
use std::borrow::Cow;
use std::fmt;
use std::sync::Arc;
use veryl_parser::resource_table::{self, StrId};
use veryl_parser::token_range::TokenRange;

#[derive(
    Clone,
    Copy,
    Eq,
    PartialEq,
    PartialOrd,
    Ord,
    Hash,
    Debug,
    Default,
    serde::Serialize,
    serde::Deserialize,
)]
pub struct VarId(u32);

impl VarId {
    /// Sentinel value for synthetic events (no corresponding variable in storage).
    pub const SYNTHETIC: VarId = VarId(u32::MAX);

    pub fn inc(&mut self) {
        self.0 += 1;
    }

    /// Used by the simulator's `alloc_internal_event_id` to mint
    /// globally-unique event ids; see its doc for why per-module-scope
    /// ids are not enough there.
    pub const fn from_raw(raw: u32) -> Self {
        Self(raw)
    }
}

impl fmt::Display for VarId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let ret = format!("var{}", self.0);
        ret.fmt(f)
    }
}

#[derive(Clone, Debug, Default)]
pub struct VarPathSelect(pub VarPath, pub VarSelect, pub TokenRange);

impl VarPathSelect {
    pub fn to_assign_destination(
        self,
        context: &mut Context,
        ignore_error: bool,
    ) -> Option<AssignDestination> {
        let (path, mut select, token) = self.into();

        check_initial_assign(context, &path, &token);

        if let Some((id, mut comptime)) = context.find_path(&path) {
            let array_dims = comptime.rebase_part_select();

            // A write index/select from another domain is the same mux CDC
            // as the data-dependent read (Factor::Variable::gather_context);
            // check each select expression against the destination's domain.
            if !ignore_error {
                let select_exprs = select
                    .0
                    .iter_mut()
                    .chain(select.1.as_mut().map(|(_, expr)| expr));
                for expr in select_exprs {
                    let x = expr.eval_comptime(context, None);
                    check_clock_domain(context, &comptime, x, &token.beg);
                }
            }

            let (array_select, width_select) = select.split(array_dims);
            // Validate LHS array selects: a wrong-order/out-of-range slice
            // can't lower to valid SV, and an out-of-range index wraps modulo
            // the shape in VarIndex::from_index, emitting out-of-bounds SV and
            // corrupting the assign-table.
            array_select.eval_comptime(context, &comptime.r#type, true);
            if comptime.part_select.is_none() {
                // With part_select the width select is member-relative, so it
                // can't be checked against the base type here; to_base_select
                // checks it against the member instead, as it does for a packed
                // array of struct/union.
                if !comptime.r#type.is_struct_union() {
                    width_select.eval_comptime(context, &comptime.r#type, false);
                } else if comptime.r#type.width().is_empty() {
                    let mut flat = comptime.r#type.clone();
                    flat.flatten_struct_union_enum();
                    width_select.eval_comptime(context, &flat, false);
                }
            }
            comptime.r#type.array.drain(0..array_select.dimension());

            if let Some(variable) = context.variables.get(&id)
                && !variable.is_assignable()
                && !ignore_error
            {
                context.insert_error(AnalyzerError::invalid_assignment(
                    &path.to_string(),
                    &variable.kind.description(),
                    &token,
                ));
            }

            let width_select = if let Some(part_select) = &comptime.part_select {
                comptime.member_enum = part_select.selected_enum_write(&width_select).map(Box::new);
                let (select, domain) =
                    part_select.to_base_select_with_domain(context, &width_select)?;
                comptime.member_select_domain = domain;
                select
            } else {
                eval_width_select(context, &path, &comptime.r#type, width_select)?
            };

            if array_select.is_range() {
                // Range selects are expanded by `to_assign_destinations`.
                None
            } else {
                Some(AssignDestination {
                    id,
                    path,
                    index: array_select.to_index(),
                    select: width_select,
                    comptime,
                    token,
                })
            }
        } else {
            // If base path is SystemVerilog, valid AssignDestination should be generated.
            let base = VarPath::new(path.first());
            if let Some((id, mut comptime)) = context.find_path(&base)
                && comptime.r#type.kind == TypeKind::SystemVerilog
            {
                let (array_select, _) = select.split(comptime.r#type.array.dims());
                comptime.r#type.array.drain(0..array_select.dimension());

                Some(AssignDestination {
                    id,
                    path,
                    index: array_select.to_index(),
                    select: VarSelect::default(),
                    comptime,
                    token,
                })
            } else {
                None
            }
        }
    }

    /// Like `to_assign_destination` but expands an array range select
    /// (e.g., `w_arr[2*n+:2]`) into one destination per covered element.
    pub fn to_assign_destinations(
        self,
        context: &mut Context,
        ignore_error: bool,
    ) -> Vec<AssignDestination> {
        // In generic component, #type may not be concrete so this causes
        // false positive of `invalid_range_assign` error.
        let ignore_error = ignore_error || context.in_generic;

        let (path, select, token) = self.clone().into();

        check_initial_assign(context, &path, &token);

        let Some((id, mut base_comptime)) = context.find_path(&path) else {
            return self
                .to_assign_destination(context, ignore_error)
                .into_iter()
                .collect();
        };
        let array_dims = base_comptime.rebase_part_select();

        let (array_select, _) = select.clone().split(array_dims);
        if !array_select.is_range() {
            return self
                .to_assign_destination(context, ignore_error)
                .into_iter()
                .collect();
        }

        // The expansion needs fixed element indices, so the range must be constant
        // (is_const_with_range) and in-range/ascending (eval_comptime catches the
        // rest). Otherwise we'd fabricate/wrap indices and miscompile, so reject
        // here — guarding every LHS path (assign, connect, instance).
        let valid = array_select.is_const_with_range()
            && (ignore_error
                || array_select
                    .eval_comptime(context, &base_comptime.r#type, true)
                    .is_some());
        if !valid {
            if !ignore_error {
                context.insert_error(AnalyzerError::invalid_range_assign(&token));
            }
            return vec![];
        }

        let Some((beg, end)) = array_select.eval_value(context, &base_comptime.r#type, true) else {
            return vec![];
        };

        if let Some(variable) = context.variables.get(&id)
            && !variable.is_assignable()
            && !ignore_error
        {
            context.insert_error(AnalyzerError::invalid_assignment(
                &path.to_string(),
                &variable.kind.description(),
                &token,
            ));
        }

        let mut comptime = base_comptime.clone();
        comptime.r#type.array.drain(0..array_select.dimension());

        let width_select = VarSelect::default();

        // `beg..=end` are flat element indices; collapse to OUTER indices (divide out
        // the un-selected inner dims) so each dst matches its inner-drained type
        // (a 1-D slice is unchanged: inner_total == 1).
        let d = array_select.dimension();
        let full_shape = base_comptime.r#type.array.clone();
        let outer_dims: Vec<Option<usize>> = full_shape.iter().take(d).copied().collect();
        let outer_shape = ShapeRef::new(&outer_dims);
        let inner_total = full_shape
            .iter()
            .skip(d)
            .map(|x| x.unwrap_or(1))
            .product::<usize>()
            .max(1);
        (beg / inner_total..=end / inner_total)
            .map(|i| AssignDestination {
                id,
                path: path.clone(),
                index: VarIndex::from_index(i, outer_shape),
                select: width_select.clone(),
                comptime: comptime.clone(),
                token,
            })
            .collect()
    }

    /// Whether this path is an array *range* select (e.g. `o[0+:2]`). As an LHS
    /// only a plain `=` expands such a slice; other contexts (op-assign) must
    /// reject it.
    pub fn is_array_range(&self, context: &Context) -> bool {
        let (path, select, _) = self.clone().into();
        let Some((_, mut comptime)) = context.find_path(&path) else {
            return false;
        };
        let array_dims = comptime.rebase_part_select();
        select.split(array_dims).0.is_range()
    }

    pub fn to_expression(self, context: &mut Context) -> Option<Expression> {
        let (path, select, token) = self.into();

        if let Some((id, mut comptime)) = context.find_path(&path) {
            // A struct/union member path resolves to the base variable's id with a
            // part_select offset; rebase the type and remap the member-relative select
            // into base coords (like eval_factor_path_inner), else the read hits the
            // base's low bits, not the member.
            let array_dims = comptime.rebase_part_select();
            let (array_select, width_select) = select.split(array_dims);
            if !width_select.is_empty() {
                comptime.member_signed = None;
            }
            let width_select = if let Some(part_select) = &comptime.part_select {
                comptime.member_enum = part_select.selected_enum_read(&width_select).map(Box::new);
                let (select, domain) =
                    part_select.to_base_select_with_domain(context, &width_select)?;
                comptime.member_select_domain = domain;
                select
            } else {
                eval_width_select(context, &path, &comptime.r#type, width_select)?
            };
            comptime.r#type.array.drain(0..array_select.dimension());

            // Same const-with-dynamic-index guard as `eval_factor_path`.
            comptime.is_const &= array_select.is_const() && width_select.is_const();

            comptime.token = token;
            let src = Factor::Variable(id, array_select.to_index(), width_select, comptime);
            Some(Expression::Term(Box::new(src)))
        } else {
            None
        }
    }
}

impl From<VarPathSelect> for (VarPath, VarSelect, TokenRange) {
    fn from(value: VarPathSelect) -> Self {
        (value.0, value.1, value.2)
    }
}

#[derive(
    Clone,
    Debug,
    PartialEq,
    Eq,
    PartialOrd,
    Ord,
    Hash,
    Default,
    serde::Serialize,
    serde::Deserialize,
)]
pub struct VarPath(pub Vec<StrId>);

impl VarPath {
    pub fn new(x: StrId) -> Self {
        Self(vec![x])
    }
    pub fn from_slice(x: &[StrId]) -> Self {
        Self(x.to_vec())
    }
    pub fn push(&mut self, x: StrId) {
        self.0.push(x)
    }
    pub fn pop(&mut self) {
        self.0.pop();
    }
    pub fn append(&mut self, x: &[StrId]) {
        for x in x {
            self.0.push(*x)
        }
    }
    pub fn add_prelude(&mut self, x: &[StrId]) {
        let mut ret = x.to_vec();
        ret.append(&mut self.0);
        self.0 = ret;
    }
    pub fn remove_prelude(&mut self, x: &[StrId]) {
        if self.starts_with(x) {
            for _ in 0..x.len() {
                self.0.remove(0);
            }
        }
    }
    pub fn starts_with(&self, x: &[StrId]) -> bool {
        self.0.starts_with(x)
    }
    pub fn first(&self) -> StrId {
        self.0[0]
    }
}

impl fmt::Display for VarPath {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut ret = String::new();

        for id in &self.0 {
            ret.push('.');
            ret.push_str(&format!("{id}"));
        }

        ret[1..].fmt(f)
    }
}

impl std::str::FromStr for VarPath {
    type Err = ();
    fn from_str(s: &str) -> Result<Self, Self::Err> {
        let ids = s.split('.').map(resource_table::insert_str).collect();
        Ok(Self(ids))
    }
}

/// The instance of an interface array that a copy of a function body runs
/// on. Only the interface's members are per instance: the function's own
/// variables are shared, as every call runs to completion before the next.
pub struct InstanceIndex<'a> {
    pub position: Vec<usize>,
    pub index: VarIndex,
    pub shared: &'a HashSet<VarId>,
    /// Functions replicated per instance, whose calls take the position.
    pub replicated: &'a HashSet<VarId>,
}

impl<'a> InstanceIndex<'a> {
    pub fn new(
        position: Vec<usize>,
        shared: &'a HashSet<VarId>,
        replicated: &'a HashSet<VarId>,
    ) -> Self {
        let index = VarIndex::from_position(&position);
        Self {
            position,
            index,
            shared,
            replicated,
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct VarIndex {
    pub indices: Vec<Expression>,
    /// A range on the final selected unpacked dimension. Earlier dimensions
    /// remain point indices; trailing dimensions remain part of the value.
    pub range: Option<Box<(VarSelectOp, Expression)>>,
}

/// Valid part of an unpacked selection in storage and in the selected value.
#[derive(Clone, Copy, Debug)]
pub struct ArraySelectionRange {
    pub source_start: usize,
    pub result_start: usize,
    pub length: usize,
}

impl VarIndex {
    pub fn new(indices: Vec<Expression>) -> Self {
        Self {
            indices,
            range: None,
        }
    }

    pub fn is_range(&self) -> bool {
        self.range.is_some()
    }

    pub fn expressions(&self) -> impl Iterator<Item = &Expression> {
        self.indices
            .iter()
            .chain(self.range.as_deref().map(|(_, bound)| bound))
    }

    pub fn expressions_mut(&mut self) -> impl Iterator<Item = &mut Expression> {
        self.indices
            .iter_mut()
            .chain(self.range.as_deref_mut().map(|(_, bound)| bound))
    }

    pub fn from_index(index: usize, array: &ShapeRef) -> Self {
        Self::from_position(&array.position(index))
    }

    pub fn from_position(position: &[usize]) -> Self {
        let token = TokenRange::default();
        let ret: Vec<_> = position
            .iter()
            .map(|x| Expression::create_value(Value::new(*x as u64, 32, false), token))
            .collect();
        Self::new(ret)
    }

    pub fn push(&mut self, x: Expression) {
        self.indices.push(x)
    }

    /// An index is read outside the value expression it sits on, so a register
    /// used only as an index looks unread and loses its register: every read of
    /// it then lands in the post-edge slot.
    pub fn gather_ff(
        &self,
        context: &mut Context,
        table: &mut FfTable,
        decl: usize,
        assign_target: Option<&AssignTarget>,
        from_ff: bool,
    ) {
        for expression in self.expressions() {
            expression.gather_ff(context, table, decl, assign_target, from_ff);
        }
    }

    pub fn dimension(&self) -> usize {
        self.indices.len()
    }

    pub fn add_prelude(&mut self, x: &VarIndex) {
        debug_assert!(!x.is_range());
        let mut indices = x.indices.clone();
        indices.append(&mut self.indices);
        self.indices = indices;
    }

    pub fn append(&mut self, x: &VarIndex) {
        debug_assert!(!self.is_range() && !x.is_range());
        for x in &x.indices {
            self.indices.push(x.clone());
        }
    }

    pub fn is_const(&self) -> bool {
        let mut ret = true;

        for x in self.expressions() {
            ret &= x.comptime().is_const;
        }

        ret
    }

    pub fn eval_value(&self, context: &mut Context) -> Option<Vec<usize>> {
        if self.is_range() {
            return None;
        }
        let mut ret = vec![];
        for x in &self.indices {
            let x = x.eval_value(context)?;
            if x.signed() && x.is_semantically_not_positive() && x.to_usize_saturating() != Some(0)
            {
                return None;
            }
            ret.push(x.to_usize_saturating()?);
        }
        Some(ret)
    }

    pub fn to_select(self) -> VarSelect {
        VarSelect(self.indices, self.range.map(|range| *range), None)
    }

    /// Shape of an unpacked selection, retaining a range's dimension even
    /// when it has just one element.
    pub fn selected_shape(
        &self,
        context: &mut Context,
        shape: &ShapeRef,
        token: TokenRange,
    ) -> crate::ir::IrResult<Shape> {
        let dim = self.dimension();
        if dim > shape.dims() || (dim == 0 && self.is_range()) {
            return Err(crate::ir_error!(token));
        }
        if !self.is_range() {
            return Ok(Shape::new(shape.iter().skip(dim).copied().collect()));
        }
        let (op, bound) = self
            .range
            .as_deref()
            .ok_or_else(|| crate::ir_error!(token))?;
        let first = &self.indices[dim - 1];
        let count = if bound.comptime().is_const {
            let value = bound.eval_value(context);
            if !matches!(op, VarSelectOp::Colon)
                && let Some(value) = &value
                && value.is_semantically_not_positive()
                && value.to_usize_saturating() != Some(0)
            {
                context.insert_error(AnalyzerError::non_positive_value(
                    "non-positive",
                    "array slice width",
                    &bound.token_range(),
                ));
                return Err(crate::ir_error!(token));
            }
            value.and_then(|x| x.to_usize_saturating())
        } else {
            None
        };
        let count = match op {
            VarSelectOp::Colon if first.comptime().is_const => first
                .eval_value(context)
                .and_then(|x| x.to_usize_saturating())
                .zip(count)
                .and_then(|(first, last)| last.checked_sub(first)?.checked_add(1)),
            VarSelectOp::Colon => None,
            _ => count,
        };
        let Some(count) = count else {
            if !bound.comptime().is_const
                || (matches!(op, VarSelectOp::Colon) && !first.comptime().is_const)
            {
                context.insert_error(AnalyzerError::non_constant_select_width(&token));
            }
            return Err(crate::ir_error!(token));
        };
        if count == 0 {
            context.insert_error(AnalyzerError::zero_size(&token));
            return Err(crate::ir_error!(token));
        }

        let mut dims = vec![Some(count)];
        dims.extend(shape.iter().skip(dim).copied());
        Ok(Shape::new(dims))
    }

    /// Resolve a selected value's flat element position into source coordinates.
    pub fn element_index(
        &self,
        context: &mut Context,
        shape: &ShapeRef,
        element: usize,
        token: TokenRange,
    ) -> Self {
        let dim = self.dimension();
        let inner = Shape::new(shape.iter().skip(dim).copied().collect());
        if !self.is_range() {
            let mut index = self.clone();
            index.append(&Self::from_index(element, &inner));
            return index;
        }
        let stride = inner.total().unwrap_or(1);
        let mut indices = self.indices.clone();
        let base = indices.pop().unwrap();
        let (op, bound) = self.range.as_deref().unwrap();
        // Widen before adding/subtracting a position so an index just outside
        // the array cannot wrap back into it.
        let size = bound
            .eval_value(context)
            .and_then(|v| v.to_usize_saturating())
            .unwrap_or(1);
        let size_bits = (usize::BITS - size.leading_zeros()) as usize;
        let width = base.comptime().expr_context.width.max(size_bits)
            + if matches!(op, VarSelectOp::Step) {
                size_bits + 2
            } else {
                2
            };
        let mut first = Expression::Binary(
            Box::new(base),
            Op::As,
            Box::new(Expression::create_value(
                Value::new(width as u64, 32, false),
                token,
            )),
            Box::new(Comptime::create_unknown(token)),
        );
        first.eval_comptime(context, None);
        let binary = |left, op, right| {
            Expression::Binary(
                Box::new(left),
                op,
                Box::new(right),
                Box::new(Comptime::create_unknown(token)),
            )
        };
        let coordinate_constant = |value| {
            let mut expression = Expression::create_value(Value::new(value, width, true), token);
            expression.comptime_mut().r#type.signed = true;
            expression
        };
        first = match op {
            VarSelectOp::Colon | VarSelectOp::PlusColon => first,
            VarSelectOp::MinusColon => binary(
                first,
                Op::Sub,
                coordinate_constant(size.saturating_sub(1) as u64),
            ),
            VarSelectOp::Step => binary(first, Op::Mul, coordinate_constant(size as u64)),
        };
        if element / stride != 0 {
            first = binary(
                first,
                Op::Add,
                coordinate_constant((element / stride) as u64),
            );
        }
        // Keep coordinate arithmetic signed, including subtraction from an
        // unsigned base. The extra bits above preserve both its magnitude and
        // its sign; the cast seals it from unsigned bounds comparisons.
        let mut coordinate_type = Type::new(TypeKind::Logic);
        coordinate_type.set_concrete_width(Shape::new(vec![Some(width)]));
        coordinate_type.signed = true;
        let mut target_type = Type::new(TypeKind::Type);
        target_type.signed = true;
        first = binary(
            first,
            Op::As,
            Expression::Term(Box::new(Factor::Value(Comptime {
                value: ValueVariant::Type(Box::new(coordinate_type)),
                r#type: target_type,
                is_const: true,
                is_global: true,
                token,
                ..Default::default()
            }))),
        );
        first.eval_comptime(context, None);
        indices.push(first);
        indices.extend(VarIndex::from_index(element % stride, &inner).indices);
        Self::new(indices)
    }

    /// Exact flat interval, inclusive, for the currently evaluable selection.
    pub fn eval_range(&self, context: &mut Context, shape: &ShapeRef) -> Option<(usize, usize)> {
        let range = self.eval_selection(context, shape)?;
        Some((
            range.source_start,
            range
                .source_start
                .checked_add(range.length)?
                .checked_sub(1)?,
        ))
    }

    /// Clip in the selected dimension before flattening. An invalid prefix
    /// selects no storage; an invalid slice element must not discard its valid
    /// neighbors or shift their positions in the result.
    pub fn eval_selection(
        &self,
        context: &mut Context,
        shape: &ShapeRef,
    ) -> Option<ArraySelectionRange> {
        if shape.total()? == 0 {
            return None;
        }
        if !self.is_range() {
            let indices = self.eval_value(context)?;
            if indices
                .iter()
                .zip(shape.iter())
                .any(|(i, n)| n.is_some_and(|n| *i >= n))
            {
                return None;
            }
            let (start, end) = shape.calc_range(&indices)?;
            return Some(ArraySelectionRange {
                source_start: start,
                result_start: 0,
                length: end.checked_sub(start)?.checked_add(1)?,
            });
        }
        let token = self.indices.last()?.token_range();
        let selected = self.selected_shape(context, shape, token).ok()?;
        let dim = self.dimension() - 1;
        let mut prefix = Self::new(self.indices[..dim].to_vec()).eval_value(context)?;
        if prefix
            .iter()
            .zip(shape.iter())
            .any(|(i, n)| n.is_some_and(|n| *i >= n))
        {
            return None;
        }
        let first =
            self.element_index(context, shape, 0, token).indices[dim].eval_value(context)?;
        if first.is_xz() {
            return None;
        }
        let mut start = BigInt::from(first.payload().into_owned());
        if first.signed() && first.payload().bit((first.width() - 1) as u64) {
            start -= BigInt::from(1) << first.width();
        }
        let end = &start + BigInt::from(selected[0]?);
        let valid_start = start.clone().max(BigInt::from(0));
        let valid_end = end.min(BigInt::from(shape[dim]?));
        if valid_start >= valid_end {
            return None;
        }
        let stride = Shape::new(shape.iter().skip(dim + 1).copied().collect()).total()?;
        let result_start = (&valid_start - start).to_usize()?.checked_mul(stride)?;
        let length = (valid_end - &valid_start).to_usize()?.checked_mul(stride)?;
        prefix.push(valid_start.to_usize()?);
        let (source_start, _) = shape.calc_range(&prefix)?;
        Some(ArraySelectionRange {
            source_start,
            result_start,
            length,
        })
    }

    /// Possible reads stay within any statically known outer-coordinate prefix.
    pub fn read_range(&self, context: &mut Context, shape: &ShapeRef) -> Option<(usize, usize)> {
        if self.is_const() {
            return self.eval_range(context, shape);
        }
        let points = self
            .indices
            .len()
            .saturating_sub(usize::from(self.is_range()));
        let prefix = self.indices[..points]
            .iter()
            .take_while(|x| x.comptime().is_const)
            .cloned()
            .collect();
        let prefix = Self::new(prefix).eval_value(context)?;
        shape.calc_range(&prefix)
    }
}

impl fmt::Display for VarIndex {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, index) in self.indices.iter().enumerate() {
            if i + 1 == self.indices.len()
                && let Some((op, bound)) = self.range.as_deref()
            {
                write!(f, "[{index}{op}{bound}]")?;
            } else {
                write!(f, "[{index}]")?;
            }
        }
        Ok(())
    }
}

#[derive(Clone, Debug)]
pub enum VarSelectOp {
    Colon,
    PlusColon,
    MinusColon,
    Step,
}

impl fmt::Display for VarSelectOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            VarSelectOp::Colon => ":".fmt(f),
            VarSelectOp::PlusColon => "+:".fmt(f),
            VarSelectOp::MinusColon => "-:".fmt(f),
            VarSelectOp::Step => " step ".fmt(f),
        }
    }
}

impl VarSelectOp {
    pub fn eval_expr(&self, beg: &Expression, end: &Expression) -> (Expression, Expression) {
        let comptime = Box::new(Comptime::create_unknown(TokenRange::default()));
        match self {
            VarSelectOp::Colon => (beg.clone(), end.clone()),
            VarSelectOp::PlusColon => {
                let expr = Expression::Binary(
                    Box::new(beg.clone()),
                    Op::Add,
                    Box::new(end.clone()),
                    comptime.clone(),
                );
                let minus_one = Expression::Unary(
                    Op::Sub,
                    Box::new(Expression::create_value(
                        Value::new(1, 32, false),
                        TokenRange::default(),
                    )),
                    comptime.clone(),
                );
                let expr =
                    Expression::Binary(Box::new(expr), Op::Add, Box::new(minus_one), comptime);
                (expr, beg.clone())
            }
            VarSelectOp::MinusColon => {
                let expr = Expression::Unary(Op::Sub, Box::new(end.clone()), comptime.clone());
                let expr = Expression::Binary(
                    Box::new(beg.clone()),
                    Op::Add,
                    Box::new(expr),
                    comptime.clone(),
                );
                let expr = Expression::Binary(
                    Box::new(expr),
                    Op::Add,
                    Box::new(Expression::create_value(
                        Value::new(1, 32, false),
                        TokenRange::default(),
                    )),
                    comptime,
                );
                (beg.clone(), expr)
            }
            VarSelectOp::Step => {
                let mul = Expression::Binary(
                    Box::new(beg.clone()),
                    Op::Mul,
                    Box::new(end.clone()),
                    comptime.clone(),
                );
                let expr = Expression::Binary(
                    Box::new(mul.clone()),
                    Op::Add,
                    Box::new(end.clone()),
                    comptime.clone(),
                );
                let minus_one = Expression::Unary(
                    Op::Sub,
                    Box::new(Expression::create_value(
                        Value::new(1, 32, false),
                        TokenRange::default(),
                    )),
                    comptime.clone(),
                );
                let expr =
                    Expression::Binary(Box::new(expr), Op::Add, Box::new(minus_one), comptime);
                (expr, mul)
            }
        }
    }

    /// Compute endpoints without clamping. Ordering and storage bounds are caller checks.
    pub fn checked_eval_value(
        &self,
        beg: usize,
        end: usize,
        is_array: bool,
    ) -> Option<(usize, usize)> {
        let (high, low, swap) = match self {
            Self::Colon => (beg, end, false),
            Self::PlusColon => (beg.checked_add(end.checked_sub(1)?)?, beg, is_array),
            Self::MinusColon => (beg, beg.checked_sub(end.checked_sub(1)?)?, is_array),
            Self::Step => {
                let low = beg.checked_mul(end)?;
                (low.checked_add(end.checked_sub(1)?)?, low, is_array)
            }
        };
        Some(if swap { (low, high) } else { (high, low) })
    }

    pub fn eval_value(&self, beg: usize, end: usize, is_array: bool) -> (usize, usize) {
        let (beg, end, swap) = match self {
            VarSelectOp::Colon => (beg, end, false),
            VarSelectOp::PlusColon => {
                let high = if end == 0 {
                    beg.saturating_sub(1)
                } else {
                    beg.saturating_add(end - 1)
                };
                (high, beg, is_array)
            }
            VarSelectOp::MinusColon => {
                let low = if end == 0 {
                    beg.saturating_add(1)
                } else {
                    beg.saturating_sub(end - 1)
                };
                (beg, low, is_array)
            }
            VarSelectOp::Step => {
                let low = beg.saturating_mul(end);
                let high = if end == 0 {
                    0
                } else {
                    low.saturating_add(end - 1)
                };
                (high, low, is_array)
            }
        };
        if swap { (end, beg) } else { (beg, end) }
    }
}

#[derive(Clone, Debug, Default)]
pub struct VarSelect(
    pub Vec<Expression>,
    pub Option<(VarSelectOp, Expression)>,
    pub Option<usize>,
);

impl VarSelect {
    pub fn set_instance(&mut self, instance: &InstanceIndex) {
        for x in &mut self.0 {
            x.set_instance(instance);
        }

        if let Some((_, x)) = &mut self.1 {
            x.set_instance(instance);
        }
    }

    pub fn push(&mut self, x: Expression) {
        self.0.push(x)
    }

    /// See [`VarIndex::gather_ff`].
    pub fn gather_ff(
        &self,
        context: &mut Context,
        table: &mut FfTable,
        decl: usize,
        assign_target: Option<&AssignTarget>,
        from_ff: bool,
    ) {
        for expression in &self.0 {
            expression.gather_ff(context, table, decl, assign_target, from_ff);
        }

        if let Some((_, expression)) = &self.1 {
            expression.gather_ff(context, table, decl, assign_target, from_ff);
        }
    }

    pub fn append(&mut self, mut x: VarSelect) {
        self.0.append(&mut x.0);
        self.1 = x.1;
    }

    pub fn split(mut self, i: usize) -> (Self, Self) {
        if self.0.len() <= i {
            (self, VarSelect::default())
        } else {
            let x = self.0.drain(0..i).collect();
            (VarSelect(x, None, None), self)
        }
    }

    pub fn dimension(&self) -> usize {
        self.0.len()
    }

    pub fn is_range(&self) -> bool {
        self.1.is_some()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn is_const(&self) -> bool {
        let mut ret = true;

        for x in &self.0 {
            ret &= x.comptime().is_const;
        }

        ret
    }

    /// Like `is_const` but also requires the range bound (`+:`/`-:`/`:`/`step` end)
    /// to be constant — a dynamic bound can't expand to fixed element indices.
    pub fn is_const_with_range(&self) -> bool {
        self.is_const() && self.1.as_ref().is_none_or(|(_, e)| e.comptime().is_const)
    }

    pub fn eval_elaboration_const(&mut self, context: &Context) -> bool {
        self.0.iter_mut().all(|x| x.eval_elaboration_const(context))
            && self
                .1
                .as_mut()
                .is_none_or(|(_, x)| x.eval_elaboration_const(context))
    }

    /// Return the packed base-variable range which this access may touch.
    ///
    /// Constant accesses retain their exact range. A dynamic coordinate keeps
    /// only the constant outer-coordinate prefix, and a rebased member access
    /// is additionally confined to the domain retained by `PartSelectPath`.
    pub(crate) fn conservative_packed_range(
        &self,
        context: &mut Context,
        r#type: &Type,
        member_domain: Option<MemberSelectDomain>,
    ) -> Option<(usize, usize)> {
        let coordinate_range = if self.is_const_with_range() {
            self.eval_value(context, r#type, false)
        } else {
            // The final expression of a range is its starting position, not
            // an outer packed coordinate. It cannot narrow a dynamic range.
            let coordinate_len = self.0.len().saturating_sub(usize::from(self.1.is_some()));
            let coordinates = &self.0[..coordinate_len];
            let prefix_len = coordinates
                .iter()
                .take_while(|expression| expression.comptime().is_const)
                .count();
            let prefix = VarSelect(coordinates[..prefix_len].to_vec(), None, None);
            prefix.eval_value(context, r#type, false).or_else(|| {
                r#type
                    .total_width()
                    .and_then(|width| width.checked_sub(1).map(|high| (high, 0)))
            })
        };
        let member_range = member_domain.map(|domain| (domain.high, domain.low));

        match (coordinate_range, member_range) {
            (Some((coordinate_high, coordinate_low)), Some((member_high, member_low))) => {
                let high = coordinate_high.min(member_high);
                let low = coordinate_low.max(member_low);
                (high >= low).then_some((high, low))
            }
            (Some(range), None) | (None, Some(range)) => Some(range),
            (None, None) => None,
        }
    }

    pub fn to_index(self) -> VarIndex {
        VarIndex {
            indices: self.0,
            range: self.1.map(Box::new),
        }
    }

    pub fn token_range(&self) -> TokenRange {
        if let Some(x) = self.0.first() {
            let beg = x.token_range();

            let end = if let Some(x) = &self.1 {
                x.1.token_range()
            } else {
                self.0.last().unwrap().token_range()
            };
            TokenRange {
                beg: beg.beg,
                end: end.end,
            }
        } else {
            TokenRange::default()
        }
    }

    pub fn eval_comptime(
        &self,
        context: &mut Context,
        r#type: &Type,
        is_array: bool,
    ) -> Option<Shape> {
        if self.1.is_some() && self.0.is_empty() {
            return None;
        }
        if r#type.is_unknown() {
            None
        } else {
            let r#type = if is_array {
                &r#type.array
            } else {
                r#type.width()
            };

            if self.is_empty() {
                Some(r#type.to_owned())
            } else {
                let dim = self.dimension();
                // A currently evaluable runtime selector is not a constant
                // bound (a call can also have side effects). The array reference keeps
                // its fixed width and checks each coordinate at runtime.
                if is_array && self.is_range() && !self.is_const_with_range() {
                    return None;
                }
                let beg = self.0.last().unwrap();
                let mut range = beg.token_range();
                let constant_beg = beg.comptime().is_const;
                // Runtime placeholders are not bounds, even if a 2-state cast clears X/Z.
                let beg = if constant_beg {
                    beg.eval_value(context)
                } else {
                    Some(Value::new(0, 1, false))
                };
                let lead_value = beg.clone().filter(|_| constant_beg);

                // Neither a runtime position nor one with x or z bits bounds
                // the window.
                let known_beg = constant_beg && beg.as_ref().is_some_and(|x| !x.is_xz());
                let mut beg = if let Some(beg) = beg {
                    beg.to_usize_saturating().unwrap_or(0)
                } else {
                    // Even if beg is unknown, single select can be determined
                    if self.1.is_none() {
                        let mut ret = r#type.to_owned();
                        ret.drain(0..dim.min(ret.dims()));
                        let ret = if !is_array && ret.is_empty() {
                            Some(Shape::new(vec![Some(1)]))
                        } else {
                            Some(ret)
                        };
                        return ret;
                    } else {
                        return None;
                    }
                };

                let (beg, end) = if let Some((op, x)) = &self.1 {
                    range.set_end(x.token_range());
                    let end_value = x.eval_value(context)?;
                    let end = end_value.to_usize_saturating().unwrap_or(0);
                    if !matches!(op, VarSelectOp::Colon) && !end_value.is_xz() && end == 0 {
                        context.insert_error(AnalyzerError::zero_size(&range));
                        return None;
                    }
                    if !end_value.is_xz()
                        && let Some(lead) = &lead_value
                        && let Some(kind) = constant_part_select_below_zero(op, lead, end)
                    {
                        context.insert_error(AnalyzerError::invalid_select(&kind, &range, &[]));
                        return None;
                    }
                    if !constant_beg
                        && !is_array
                        && !end_value.is_xz()
                        && let Some(Some(size)) = r#type.get(dim - 1).copied()
                        && let Some(kind) =
                            part_select_out_of_range(context, op, self.0.last().unwrap(), end, size)
                    {
                        context.insert_error(AnalyzerError::invalid_select(&kind, &range, &[]));
                        return None;
                    }
                    if !known_beg && matches!(op, VarSelectOp::MinusColon) {
                        beg = end.saturating_sub(1);
                    }
                    // A `-:` width exceeding beg+1 underflows below index 0; `eval_value`
                    // would saturate (hide) the low bound, so reject it as out-of-range.
                    if matches!(op, VarSelectOp::MinusColon) && end > beg.saturating_add(1) {
                        return None;
                    }
                    op.eval_value(beg, end, is_array)
                } else {
                    (beg, beg)
                };

                if r#type.dims() < dim {
                    if dim == 1 && r#type.dims() == 0 && !is_array {
                        let width = beg.checked_sub(end)?.checked_add(1)?;
                        return Some(Shape::new(vec![Some(width)]));
                    } else {
                        context.insert_error(AnalyzerError::invalid_select(
                            &InvalidSelectKind::OutOfDimension {
                                dim,
                                size: r#type.dims(),
                            },
                            &range,
                            &[],
                        ));
                        return None;
                    }
                }

                let wrong_order = if is_array { beg > end } else { beg < end };
                if wrong_order {
                    context.insert_error(AnalyzerError::invalid_select(
                        &InvalidSelectKind::WrongOrder { beg, end },
                        &range,
                        &[],
                    ));
                    return None;
                }

                for (i, index) in self.0.iter().enumerate() {
                    if !index.comptime().is_const {
                        continue;
                    }
                    if let Some(size) = r#type.get(i)
                        && let Some(size) = size
                    {
                        let size = *size;
                        let index = index.eval_value(context)?;

                        if index.is_xz() {
                            // skip out_of_range check
                            continue;
                        }

                        let index = index.to_usize_saturating().unwrap_or(0);
                        // The last coordinate is the operator's leading
                        // expression, and `+:` and `step` lead with the LOW
                        // bound.  `beg`/`end` hold the normalised pair, high
                        // first when packed and low first for an array slice.
                        let (beg, end) = if i == dim - 1 {
                            (beg, end)
                        } else {
                            (index, index)
                        };
                        let high = if is_array { end } else { beg };

                        if high >= size {
                            context.insert_error(AnalyzerError::invalid_select(
                                &InvalidSelectKind::OutOfRange { beg, end, size },
                                &range,
                                &[],
                            ));
                            return None;
                        }
                    }
                }

                let width = if is_array {
                    end.checked_sub(beg)?.checked_add(1)?
                } else {
                    beg.checked_sub(end)?.checked_add(1)?
                };

                let mut ret = r#type.to_owned();

                if width == 1 && (!is_array || self.1.is_none()) {
                    ret.drain(0..dim);
                } else {
                    ret.drain(0..(dim - 1));
                    let first = ret.first_mut().unwrap();
                    *first = Some(width);
                }

                if !is_array && ret.is_empty() {
                    Some(Shape::new(vec![Some(1)]))
                } else {
                    Some(ret)
                }
            }
        }
    }

    pub fn eval_value(
        &self,
        context: &mut Context,
        r#type: &Type,
        is_array: bool,
    ) -> Option<(usize, usize)> {
        let finish = |context: &mut Context, pair: (usize, usize), array: bool| {
            let (low, high) = if array { pair } else { (pair.1, pair.0) };
            high.checked_sub(low)?.checked_add(1)?;
            if self.is_const_with_range() {
                Some((
                    context.check_size(pair.0, self.token_range())?,
                    context.check_size(pair.1, self.token_range())?,
                ))
            } else {
                // Failure to evaluate a runtime selection is not a source diagnostic.
                (pair.0 <= context.config.evaluate_size_limit
                    && pair.1 <= context.config.evaluate_size_limit)
                    .then_some(pair)
            }
        };
        let storage = if is_array {
            r#type.total_array()?
        } else {
            r#type.total_width()?
        };
        if storage == 0 {
            return None;
        }
        if self.0.is_empty() {
            if self.1.is_some() {
                return None;
            }
            return finish(context, (storage - 1, 0), false);
        }

        // A width select addresses BITS, so the innermost stride is the scalar
        // element's own width, which lives in `kind` and not in the width
        // shape: `logic<N, W>` has shape [N, W] and element width 1, while
        // `some_enum<N>` has shape [N] and element width $bits(enum).
        // An array select addresses ELEMENTS, so its stride is 1; and a
        // struct/union select arrives already remapped to bits by
        // `eval_width_select`, so scaling it again would count twice.
        let elem_width = if is_array || r#type.is_struct_union() {
            1
        } else {
            r#type.kind.width()?
        };

        let r#type = if is_array {
            Cow::Borrowed(&r#type.array)
        } else if r#type.is_struct_union() {
            Cow::Owned(Shape::new(vec![Some(storage)]))
        } else {
            Cow::Borrowed(r#type.width())
        };

        let mut beg: usize = 0;
        let mut end: usize = 0;
        let mut base = elem_width;

        let dim = self.dimension();
        if r#type.dims() < dim {
            if dim == 1 && r#type.dims() == 0 && !is_array {
                let x = &self.0[0];
                let x = x.eval_value(context)?.to_usize_saturating().unwrap_or(0);
                let (x, y) = if let Some((op, y)) = &self.1 {
                    let y = y.eval_value(context)?.to_usize_saturating().unwrap_or(0);
                    op.checked_eval_value(x, y, is_array)?
                } else {
                    (x, x)
                };
                return finish(context, (x, y), is_array);
            } else {
                return None;
            }
        }
        let skip = r#type.dims() - dim;
        for (i, w) in r#type.iter().rev().enumerate() {
            if let Some(w) = w {
                if i == skip {
                    let x = self.0.get(dim - (i - skip) - 1)?;
                    let x = x.eval_value(context)?.to_usize_saturating().unwrap_or(0);

                    let (x, y) = if let Some((op, y)) = &self.1 {
                        let y = y.eval_value(context)?.to_usize_saturating().unwrap_or(0);
                        op.checked_eval_value(x, y, is_array)?
                    } else {
                        (x, x)
                    };

                    if is_array {
                        beg = beg.checked_add(x.checked_mul(base)?)?;
                        end = end
                            .checked_add(y.checked_mul(base)?.checked_add(base.checked_sub(1)?)?)?;
                    } else {
                        beg = beg
                            .checked_add(x.checked_mul(base)?.checked_add(base.checked_sub(1)?)?)?;
                        end = end.checked_add(y.checked_mul(base)?)?;
                    }
                } else if i > skip {
                    let x = self.0.get(dim - (i - skip) - 1)?;
                    let x = x.eval_value(context)?.to_usize_saturating().unwrap_or(0);

                    beg = beg.checked_add(x.checked_mul(base)?)?;
                    end = end.checked_add(x.checked_mul(base)?)?;
                }
                base = base.checked_mul(*w)?;
            } else {
                return None;
            }
        }

        finish(context, (beg, end), is_array)
    }
}

impl fmt::Display for VarSelect {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut ret = String::new();
        let len = self.0.len();
        for (i, x) in self.0.iter().enumerate() {
            if i == len - 1 {
                if let Some((op, y)) = &self.1 {
                    ret.push_str(&format!("[{x}{op}{y}]"));
                } else {
                    ret.push_str(&format!("[{x}]"));
                }
            } else {
                ret.push_str(&format!("[{x}]"));
            }
        }
        ret.fmt(f)
    }
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum VarKind {
    Param,
    Const,
    Input,
    Output,
    Inout,
    Variable,
    Let,
}

impl VarKind {
    pub fn is_param(&self) -> bool {
        matches!(self, VarKind::Param)
    }

    pub fn is_port(&self) -> bool {
        matches!(self, VarKind::Input | VarKind::Output | VarKind::Inout)
    }

    pub fn description(&self) -> String {
        let ret = match self {
            VarKind::Param => "parameter",
            VarKind::Const => "constant",
            VarKind::Input => "input",
            VarKind::Output => "output",
            VarKind::Inout => "inout",
            VarKind::Variable => "variable",
            VarKind::Let => "let-bounded variable",
        };
        ret.to_string()
    }
}

impl fmt::Display for VarKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let ret = match self {
            VarKind::Param => "param",
            VarKind::Const => "const",
            VarKind::Input => "input",
            VarKind::Output => "output",
            VarKind::Inout => "inout",
            VarKind::Variable => "var",
            VarKind::Let => "let",
        };
        ret.fmt(f)
    }
}

/// Interface instance or port from which a flattened member was extracted.
#[derive(Clone, Debug)]
pub struct InterfaceOrigin {
    pub base: StrId,
    pub signature: Signature,
    pub modport: Option<StrId>,
    /// Number of leading unpacked dimensions contributed by the instance.
    pub instance_dims: usize,
    pub token: TokenRange,
}

#[derive(Clone)]
pub struct Variable {
    pub id: VarId,
    pub path: VarPath,
    pub kind: VarKind,
    pub r#type: Type,
    /// For each unpacked-array dimension in `type.array`, the number of path
    /// segments following the segment that owns the dimension. Most arrays
    /// belong to the final segment (offset zero); flattened interface members
    /// retain instance-array dimensions on an earlier segment.
    pub array_path_offsets: Vec<usize>,
    pub value: Vec<Value>,
    pub assigned: Vec<BigUint>,
    pub affiliation: Affiliation,
    pub token: TokenRange,
    /// Original declaration, retained when extraction replaces the diagnostic token.
    pub decl_token: TokenRange,
    pub origin: Option<Arc<InterfaceOrigin>>,
    /// Left out of the native simulator's waveform (`#[nodump]`). Resolved
    /// here, while the attribute table is at hand, rather than by the
    /// simulator.
    pub nodump: bool,
}

fn fit_width(mut value: Value, width: usize) -> Value {
    if value.width() >= width {
        value.trunc(width);
        value
    } else {
        value.expand(width, true).into_owned()
    }
}

impl Variable {
    /// Writes in `initial` are not drivers (`#[allow(initial_assign)]`).
    pub fn allow_initial_assign(&self) -> bool {
        attribute_table::contains(&self.token.beg, Attribute::Allow(AllowItem::InitialAssign))
    }

    /// Several drivers are accepted (`#[allow(multiple_assign)]`).
    pub fn allow_multiple_assign(&self) -> bool {
        attribute_table::contains(&self.token.beg, Attribute::Allow(AllowItem::MultipleAssign))
    }

    #[allow(clippy::too_many_arguments)]
    pub fn new(
        id: VarId,
        path: VarPath,
        kind: VarKind,
        r#type: Type,
        value: Vec<Value>,
        affiliation: Affiliation,
        token: &TokenRange,
        array_limit: usize,
    ) -> Self {
        // `assigned` tracks per-element coverage and must match the full
        // array length (not `value.len()`, since `value` may hold a single
        // template entry for all-same init). `set_assigned` / `unassigned()`
        // callers gate on `> array_limit` before touching `assigned`, so
        // arrays past the limit can leave the vec empty.
        let total_array = r#type.total_array().unwrap_or(value.len()).max(value.len());
        let assigned: Vec<BigUint> = if total_array > array_limit {
            Vec::new()
        } else {
            vec![0u32.into(); total_array]
        };
        let array_path_offsets = vec![0; r#type.array.dims()];
        // An initial value such as a port default keeps the width of its
        // expression; hold it at the declared width, as a write would.
        let value = match r#type.total_width() {
            Some(width) if !r#type.is_string() => {
                value.into_iter().map(|x| fit_width(x, width)).collect()
            }
            _ => value,
        };

        Self {
            id,
            path,
            kind,
            r#type,
            array_path_offsets,
            value,
            assigned,
            affiliation,
            token: *token,
            decl_token: *token,
            origin: None,
            nodump: attribute_table::contains(&token.beg, Attribute::NoDump),
        }
    }

    pub fn get_value(&self, index: &[usize]) -> Option<&Value> {
        let index = self.r#type.array.calc_index(index)?;
        self.value.get(index)
    }

    pub fn set_value(
        &mut self,
        index: &[usize],
        value: Value,
        range: Option<(usize, usize)>,
    ) -> bool {
        let Some(index) = self.r#type.array.calc_index(index) else {
            return false;
        };
        // A `string` carries its own width -- the declared one is the nominal
        // 1 bit, which is also the range an empty select computes -- so both
        // the fit and the partial write would keep one bit of the text.
        if self.r#type.is_string() {
            let Some(x) = self.value.get_mut(index) else {
                return false;
            };
            *x = value;
            return true;
        }
        if let Some(total_width) = self.total_width() {
            let value = fit_width(value, total_width);
            let signed = match &self.r#type.kind {
                TypeKind::Enum(x) => x.r#type.signed,
                _ => self.r#type.signed,
            };

            if let Some(x) = self.value.get_mut(index) {
                if let Some((beg, end)) = range {
                    x.assign(value, beg, end);
                } else {
                    *x = value;
                }
                // A source may be signed where the variable is not, as a
                // literal is.
                x.set_signed(signed);
                true
            } else {
                false
            }
        } else {
            false
        }
    }

    pub fn set_assigned(&mut self, index: usize, value: BigUint) -> bool {
        if let Some(x) = self.assigned.get_mut(index) {
            *x = value;
            true
        } else {
            false
        }
    }

    pub fn unassigned(&self) -> Vec<usize> {
        let mut ret = vec![];
        if let Some(total_width) = self.total_width() {
            let mask = ValueBigUint::gen_mask(total_width);

            for (i, assigned) in self.assigned.iter().enumerate() {
                if *assigned != mask {
                    ret.push(i);
                }
            }
        }

        ret
    }

    pub fn is_assignable(&self) -> bool {
        matches!(
            self.kind,
            VarKind::Output | VarKind::Inout | VarKind::Variable
        )
    }

    pub fn total_width(&self) -> Option<usize> {
        self.r#type.total_width()
    }

    pub fn prepend_array(&mut self, array: &ShapeRef) {
        self.prepend_array_at_path(array, 0);
    }

    pub fn prepend_array_at_path(&mut self, array: &ShapeRef, path_offset: usize) {
        if !array.is_empty() {
            if let Some(total_array) = array.total() {
                let value_len = self.value.len();
                let assigned_len = self.assigned.len();
                for _ in 0..total_array.saturating_sub(1) {
                    self.value.extend_from_within(..value_len);
                    self.assigned.extend_from_within(..assigned_len);
                }
            }
            // Unknown extents still contribute dimensions and select path offsets.
            let mut offsets = vec![path_offset; array.dims()];
            offsets.append(&mut self.array_path_offsets);
            self.array_path_offsets = offsets;
            self.r#type.prepend_array(array);
        }
    }

    pub fn set_leading_array_path_offset(&mut self, dimensions: usize, path_offset: usize) {
        for offset in self.array_path_offsets.iter_mut().take(dimensions) {
            *offset = path_offset;
        }
    }
}

impl fmt::Display for Variable {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut ret = String::new();

        // adjust type format
        let mut r#type = self.r#type.clone();
        if r#type.width().as_shape_ref() == ShapeRef::new(&[Some(1)]) {
            r#type.clear_width();
        }
        r#type.array.clear();

        // Template form (`value.len() == 1 && total_array > 1`) means every
        // element shares value[0]; otherwise treat value.len() as the
        // effective element count.
        let type_len = self.r#type.total_array();
        let is_template = self.value.len() == 1 && matches!(type_len, Some(n) if n > 1);
        let display_len = if is_template {
            type_len.unwrap()
        } else {
            self.value.len()
        };
        let is_array = display_len != 1;
        for i in 0..display_len {
            let value = if is_template {
                &self.value[0]
            } else {
                &self.value[i]
            };
            if is_array {
                ret.push_str(&format!(
                    "{} {}[{}]({}): ",
                    self.kind, self.id, i, self.path
                ));
            } else {
                ret.push_str(&format!("{} {}({}): ", self.kind, self.id, self.path));
            }
            ret.push_str(&format!("{}", r#type));

            ret.push_str(&format!(" = {:x};\n", value));
        }
        ret.trim_end().fmt(f)
    }
}

#[derive(Clone)]
pub struct VariableInfo {
    pub id: VarId,
    pub path: VarPath,
    pub kind: VarKind,
    pub r#type: Type,
    pub affiliation: Affiliation,
    pub token: TokenRange,
}

impl VariableInfo {
    pub fn new(x: &Variable) -> Self {
        Self {
            id: x.id,
            path: x.path.clone(),
            kind: x.kind,
            r#type: x.r#type.clone(),
            affiliation: x.affiliation,
            token: x.token,
        }
    }

    pub fn total_width(&self) -> Option<usize> {
        self.r#type.total_width()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::TypeKind;
    use veryl_parser::token_range::TokenRange;

    fn gen_var_select(x: &[u32], y: Option<u32>) -> VarSelect {
        let mut ret = VarSelect::default();

        for x in x {
            let token = TokenRange::default();
            let expr = Expression::create_value(Value::new(*x as u64, 8, false), token);
            ret.push(expr);
        }

        if let Some(y) = y {
            let token = TokenRange::default();
            let expr = Expression::create_value(Value::new(y as u64, 8, false), token);
            let op = VarSelectOp::Colon;
            ret.1 = Some((op, expr));
        }

        ret
    }

    #[test]
    fn array_slice_clips_in_its_dimension_and_retains_result_positions() {
        let mut context = Context::default();
        let shape = Shape::new(vec![Some(2), Some(2), Some(2)]);
        for (row, first, op, expected) in [
            (0, 0, VarSelectOp::MinusColon, Some((0, 2, 2))),
            (1, 0, VarSelectOp::MinusColon, Some((4, 2, 2))),
            (0, 1, VarSelectOp::PlusColon, Some((2, 0, 2))),
            (1, 1, VarSelectOp::PlusColon, Some((6, 0, 2))),
            (0, 2, VarSelectOp::PlusColon, None),
            (2, 0, VarSelectOp::PlusColon, None),
        ] {
            let mut select = gen_var_select(&[row, first], Some(2));
            select.1.as_mut().unwrap().0 = op;
            let mut index = select.to_index();
            for expression in index.expressions_mut() {
                expression.eval_comptime(&mut context, None);
            }
            let range = index.eval_selection(&mut context, &shape);
            assert_eq!(
                range.map(|r| (r.source_start, r.result_start, r.length)),
                expected,
                "{index}"
            );
        }
    }

    #[test]
    fn var_select_array() {
        let mut context = Context::default();

        let x0 = gen_var_select(&[2, 3, 4], None);
        let x1 = gen_var_select(&[2, 3, 4], Some(5));
        let x2 = gen_var_select(&[2, 3], None);
        let x3 = gen_var_select(&[2, 3], Some(4));
        let x4 = gen_var_select(&[2], None);
        let x5 = gen_var_select(&[2], Some(3));

        assert_eq!(x0.to_string(), "[8'h02][8'h03][8'h04]");
        assert_eq!(x1.to_string(), "[8'h02][8'h03][8'h04:8'h05]");
        assert_eq!(x2.to_string(), "[8'h02][8'h03]");
        assert_eq!(x3.to_string(), "[8'h02][8'h03:8'h04]");
        assert_eq!(x4.to_string(), "[8'h02]");
        assert_eq!(x5.to_string(), "[8'h02:8'h03]");

        let array = Shape::new(vec![Some(4), Some(5), Some(6)]);

        let mut r#type = Type::new(TypeKind::Logic);
        r#type.array = array.clone();

        let y0 = x0.eval_comptime(&mut context, &r#type, true).unwrap();
        let y1 = x1.eval_comptime(&mut context, &r#type, true).unwrap();
        let y2 = x2.eval_comptime(&mut context, &r#type, true).unwrap();
        let y3 = x3.eval_comptime(&mut context, &r#type, true).unwrap();
        let y4 = x4.eval_comptime(&mut context, &r#type, true).unwrap();
        let y5 = x5.eval_comptime(&mut context, &r#type, true).unwrap();

        assert_eq!(&y0, ShapeRef::new(&[]));
        assert_eq!(&y1, ShapeRef::new(&[Some(2)]));
        assert_eq!(&y2, ShapeRef::new(&[Some(6)]));
        assert_eq!(&y3, ShapeRef::new(&[Some(2), Some(6)]));
        assert_eq!(&y4, ShapeRef::new(&[Some(5), Some(6)]));
        assert_eq!(&y5, ShapeRef::new(&[Some(2), Some(5), Some(6)]));

        let mut context = Context::default();

        let z0 = x0.eval_value(&mut context, &r#type, true).unwrap();
        let z1 = x1.eval_value(&mut context, &r#type, true).unwrap();
        let z2 = x2.eval_value(&mut context, &r#type, true).unwrap();
        let z3 = x3.eval_value(&mut context, &r#type, true).unwrap();
        let z4 = x4.eval_value(&mut context, &r#type, true).unwrap();
        let z5 = x5.eval_value(&mut context, &r#type, true).unwrap();

        assert_eq!(z0, (82, 82));
        assert_eq!(z1, (82, 83));
        assert_eq!(z2, (78, 83));
        assert_eq!(z3, (78, 89));
        assert_eq!(z4, (60, 89));
        assert_eq!(z5, (60, 119));
    }

    #[test]
    fn var_select_width() {
        let mut context = Context::default();

        let x0 = gen_var_select(&[2, 3, 4], None);
        let x1 = gen_var_select(&[2, 3, 5], Some(4));
        let x2 = gen_var_select(&[2, 3], None);
        let x3 = gen_var_select(&[2, 4], Some(3));
        let x4 = gen_var_select(&[2], None);
        let x5 = gen_var_select(&[3], Some(2));
        let x6 = gen_var_select(&[], None);

        assert_eq!(x0.to_string(), "[8'h02][8'h03][8'h04]");
        assert_eq!(x1.to_string(), "[8'h02][8'h03][8'h05:8'h04]");
        assert_eq!(x2.to_string(), "[8'h02][8'h03]");
        assert_eq!(x3.to_string(), "[8'h02][8'h04:8'h03]");
        assert_eq!(x4.to_string(), "[8'h02]");
        assert_eq!(x5.to_string(), "[8'h03:8'h02]");
        assert_eq!(x6.to_string(), "");

        let width = Shape::new(vec![Some(4), Some(5), Some(6)]);

        let mut r#type = Type::new(TypeKind::Logic);
        r#type.set_concrete_width(width.clone());

        let y0 = x0.eval_comptime(&mut context, &r#type, false).unwrap();
        let y1 = x1.eval_comptime(&mut context, &r#type, false).unwrap();
        let y2 = x2.eval_comptime(&mut context, &r#type, false).unwrap();
        let y3 = x3.eval_comptime(&mut context, &r#type, false).unwrap();
        let y4 = x4.eval_comptime(&mut context, &r#type, false).unwrap();
        let y5 = x5.eval_comptime(&mut context, &r#type, false).unwrap();
        let y6 = x6.eval_comptime(&mut context, &r#type, false).unwrap();

        assert_eq!(&y0, ShapeRef::new(&[Some(1)]));
        assert_eq!(&y1, ShapeRef::new(&[Some(2)]));
        assert_eq!(&y2, ShapeRef::new(&[Some(6)]));
        assert_eq!(&y3, ShapeRef::new(&[Some(2), Some(6)]));
        assert_eq!(&y4, ShapeRef::new(&[Some(5), Some(6)]));
        assert_eq!(&y5, ShapeRef::new(&[Some(2), Some(5), Some(6)]));
        assert_eq!(&y6, ShapeRef::new(&[Some(4), Some(5), Some(6)]));

        let mut context = Context::default();

        let z0 = x0.eval_value(&mut context, &r#type, false).unwrap();
        let z1 = x1.eval_value(&mut context, &r#type, false).unwrap();
        let z2 = x2.eval_value(&mut context, &r#type, false).unwrap();
        let z3 = x3.eval_value(&mut context, &r#type, false).unwrap();
        let z4 = x4.eval_value(&mut context, &r#type, false).unwrap();
        let z5 = x5.eval_value(&mut context, &r#type, false).unwrap();
        let z6 = x6.eval_value(&mut context, &r#type, false).unwrap();

        assert_eq!(z0, (82, 82));
        assert_eq!(z1, (83, 82));
        assert_eq!(z2, (83, 78));
        assert_eq!(z3, (89, 78));
        assert_eq!(z4, (89, 60));
        assert_eq!(z5, (119, 60));
        assert_eq!(z6, (119, 0));
    }

    #[test]
    fn var_index_from_index() {
        let array = Shape::new(vec![Some(2), Some(3), Some(4)]);

        let x00 = VarIndex::from_index(0, &array);
        let x01 = VarIndex::from_index(1, &array);
        let x02 = VarIndex::from_index(2, &array);
        let x03 = VarIndex::from_index(3, &array);
        let x04 = VarIndex::from_index(4, &array);
        let x05 = VarIndex::from_index(5, &array);
        let x06 = VarIndex::from_index(6, &array);
        let x07 = VarIndex::from_index(7, &array);
        let x08 = VarIndex::from_index(8, &array);
        let x09 = VarIndex::from_index(9, &array);
        let x10 = VarIndex::from_index(10, &array);
        let x11 = VarIndex::from_index(11, &array);
        let x12 = VarIndex::from_index(12, &array);
        let x13 = VarIndex::from_index(13, &array);
        let x14 = VarIndex::from_index(14, &array);
        let x15 = VarIndex::from_index(15, &array);
        let x16 = VarIndex::from_index(16, &array);
        let x17 = VarIndex::from_index(17, &array);
        let x18 = VarIndex::from_index(18, &array);
        let x19 = VarIndex::from_index(19, &array);
        let x20 = VarIndex::from_index(20, &array);
        let x21 = VarIndex::from_index(21, &array);
        let x22 = VarIndex::from_index(22, &array);
        let x23 = VarIndex::from_index(23, &array);

        assert_eq!(
            x00.to_string(),
            "[32'h00000000][32'h00000000][32'h00000000]"
        );
        assert_eq!(
            x01.to_string(),
            "[32'h00000000][32'h00000000][32'h00000001]"
        );
        assert_eq!(
            x02.to_string(),
            "[32'h00000000][32'h00000000][32'h00000002]"
        );
        assert_eq!(
            x03.to_string(),
            "[32'h00000000][32'h00000000][32'h00000003]"
        );
        assert_eq!(
            x04.to_string(),
            "[32'h00000000][32'h00000001][32'h00000000]"
        );
        assert_eq!(
            x05.to_string(),
            "[32'h00000000][32'h00000001][32'h00000001]"
        );
        assert_eq!(
            x06.to_string(),
            "[32'h00000000][32'h00000001][32'h00000002]"
        );
        assert_eq!(
            x07.to_string(),
            "[32'h00000000][32'h00000001][32'h00000003]"
        );
        assert_eq!(
            x08.to_string(),
            "[32'h00000000][32'h00000002][32'h00000000]"
        );
        assert_eq!(
            x09.to_string(),
            "[32'h00000000][32'h00000002][32'h00000001]"
        );
        assert_eq!(
            x10.to_string(),
            "[32'h00000000][32'h00000002][32'h00000002]"
        );
        assert_eq!(
            x11.to_string(),
            "[32'h00000000][32'h00000002][32'h00000003]"
        );
        assert_eq!(
            x12.to_string(),
            "[32'h00000001][32'h00000000][32'h00000000]"
        );
        assert_eq!(
            x13.to_string(),
            "[32'h00000001][32'h00000000][32'h00000001]"
        );
        assert_eq!(
            x14.to_string(),
            "[32'h00000001][32'h00000000][32'h00000002]"
        );
        assert_eq!(
            x15.to_string(),
            "[32'h00000001][32'h00000000][32'h00000003]"
        );
        assert_eq!(
            x16.to_string(),
            "[32'h00000001][32'h00000001][32'h00000000]"
        );
        assert_eq!(
            x17.to_string(),
            "[32'h00000001][32'h00000001][32'h00000001]"
        );
        assert_eq!(
            x18.to_string(),
            "[32'h00000001][32'h00000001][32'h00000002]"
        );
        assert_eq!(
            x19.to_string(),
            "[32'h00000001][32'h00000001][32'h00000003]"
        );
        assert_eq!(
            x20.to_string(),
            "[32'h00000001][32'h00000002][32'h00000000]"
        );
        assert_eq!(
            x21.to_string(),
            "[32'h00000001][32'h00000002][32'h00000001]"
        );
        assert_eq!(
            x22.to_string(),
            "[32'h00000001][32'h00000002][32'h00000002]"
        );
        assert_eq!(
            x23.to_string(),
            "[32'h00000001][32'h00000002][32'h00000003]"
        );
    }
}
