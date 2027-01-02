use crate::analyzer_error::{AnalyzerError, InvalidSelectKind};
use crate::conv::Context;
use crate::conv::utils::get_component;
use crate::ir::select_range::part_select_out_of_range;
use crate::ir::{
    Component, Expression, Factor, IrResult, Op, Shape, ShapeRef, Signature, VarIndex, VarPath,
    VarSelect, VarSelectOp,
};
use crate::ir_error;
use crate::literal::TypeLiteral;
use crate::symbol::ClockDomain;
use crate::symbol::{Direction, SymbolId};
use crate::value::Value;
use std::borrow::Cow;
use std::fmt;
use std::sync::{Arc, LazyLock};
use veryl_parser::resource_table::StrId;
use veryl_parser::token_range::TokenRange;

#[derive(Clone, Default, Debug)]
pub struct PartSelect {
    pub pos: usize,
    pub r#type: Type,
}

impl fmt::Display for PartSelect {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        format!("{}: {}", self.pos, self.r#type).fmt(f)
    }
}

#[derive(Clone, Debug)]
pub struct PartSelectPath {
    pub base: Type,
    pub path: VarPath,
    pub part_select: Vec<PartSelect>,
}

/// Contiguous base-variable storage identified by the member path and the
/// constant coordinates before an access's first dynamic coordinate (the
/// longest static prefix, IEEE 1800-2023 11.5.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MemberSelectDomain {
    pub high: usize,
    pub low: usize,
}

impl PartSelectPath {
    /// Enum type selected by a member-relative `select` before rebasing onto
    /// the base variable. Returns `Some` on reads landing on a whole enum
    /// member (`s.e`, `s[0].e`) or a single element of a packed enum array
    /// member (`s.arr[0]`, `s[0].arr[1]`), and `None` for bit/range selects.
    pub fn selected_enum_read(&self, select: &VarSelect) -> Option<Type> {
        let (member, prefix) = self.part_select.split_last()?;
        if !member.r#type.is_enum() || select.1.is_some() {
            return None;
        }
        let prefix_dims: usize =
            self.base.width.dims() + prefix.iter().map(|p| p.r#type.width.dims()).sum::<usize>();
        let total_dims = prefix_dims + member.r#type.width.dims();
        if select.0.len() == prefix_dims {
            Some(member.r#type.clone())
        } else if select.0.len() == total_dims {
            let mut elem = member.r#type.clone();
            if let TypeKind::Enum(x) = &member.r#type.kind {
                elem.signed = x.r#type.signed;
            }
            elem.set_concrete_width(Shape::default());
            Some(elem)
        } else {
            None
        }
    }

    /// Sign of what a member-relative `select` reads, before rebasing onto the
    /// base variable: a whole member, or an element of a signed named type.
    pub fn selected_signed(&self, select: &VarSelect) -> bool {
        let Some((member, prefix)) = self.part_select.split_last() else {
            return false;
        };
        if select.1.is_some() {
            return false;
        }
        let prefix_dims: usize =
            self.base.width.dims() + prefix.iter().map(|p| p.r#type.width.dims()).sum::<usize>();
        match select.0.len().checked_sub(prefix_dims) {
            Some(0) => member.r#type.signed,
            x => x.is_some() && x == member.r#type.signed_element,
        }
    }

    /// Scalar enum type targeted by an assignment destination's member-relative
    /// `select` before rebasing onto the base variable. Returns `Some` when the
    /// assignment targets a scalar enum member (`s.e`, `s[0].e`, `s.e[0]`) or a
    /// single element of a packed enum array member (`s.arr[0]`, `s[0].arr[1]`,
    /// `s.arr[0][0]`), and `None` when writing a packed enum array as a vector.
    pub fn selected_enum_write(&self, select: &VarSelect) -> Option<Type> {
        let (member, prefix) = self.part_select.split_last()?;
        if !member.r#type.is_enum() {
            return None;
        }
        let prefix_dims: usize =
            self.base.width.dims() + prefix.iter().map(|p| p.r#type.width.dims()).sum::<usize>();
        let total_dims = prefix_dims + member.r#type.width.dims();
        let targets_scalar = if member.r#type.width.is_empty() {
            select.0.len() >= prefix_dims
        } else if select.1.is_some() {
            select.0.len() > total_dims
        } else {
            select.0.len() >= total_dims
        };
        if targets_scalar {
            let mut elem = member.r#type.clone();
            elem.set_concrete_width(Shape::default());
            Some(elem)
        } else {
            None
        }
    }

    pub(crate) fn to_base_select_with_domain(
        &self,
        context: &mut Context,
        select: &VarSelect,
    ) -> Option<(VarSelect, Option<MemberSelectDomain>)> {
        let rebased = self.to_base_select(context, select)?;
        let domain = self.longest_static_domain(context, select);
        Some((rebased, domain))
    }

    /// Return the base-coordinate span denoted by the constant coordinates
    /// before the first dynamic coordinate. A field below a dynamic packed
    /// coordinate is not part of that prefix, so stop at the containing aggregate.
    fn longest_static_domain(
        &self,
        context: &mut Context,
        select: &VarSelect,
    ) -> Option<MemberSelectDomain> {
        if select.is_const_with_range() {
            return None;
        }

        // A range consumes its final expression as the bound in the current
        // dimension. A dynamic range therefore retains only the coordinates
        // of the dimensions outside it.
        let coordinate_len = select
            .0
            .len()
            .checked_sub(usize::from(select.1.is_some()))?;
        let coordinates = &select.0[..coordinate_len];
        let prefix_len = coordinates
            .iter()
            .take_while(|expression| expression.comptime().is_const)
            .count();

        let mut consumed_dims = 0;
        let mut containing_part = None;
        let last = self.part_select.len();
        for (part, r#type) in std::iter::once(&self.base)
            .chain(self.part_select.iter().map(|part| &part.r#type))
            .enumerate()
        {
            let selects_below_member = part == last
                && select.0.len().saturating_sub(consumed_dims) > r#type.width.dims()
                && (r#type.is_struct_union() || r#type.is_enum());
            consumed_dims += if selects_below_member {
                member_select_type(r#type).width.dims()
            } else {
                r#type.width.dims()
            };
            if prefix_len < consumed_dims {
                containing_part = Some(part);
                break;
            }
        }

        let containing_part = containing_part?;
        let prefix_path = Self {
            base: self.base.clone(),
            path: self.path.clone(),
            part_select: self.part_select[..containing_part].to_vec(),
        };
        let prefix_select = VarSelect(coordinates[..prefix_len].to_vec(), None, None);
        let (high, low) = prefix_path
            .to_base_select(context, &prefix_select)?
            .eval_value(context, &self.base, false)?;
        Some(MemberSelectDomain { high, low })
    }

    pub fn to_base_select(&self, context: &mut Context, select: &VarSelect) -> Option<VarSelect> {
        if self.base.total_width()? == 0 || (select.1.is_some() && select.0.is_empty()) {
            return None;
        }
        let mut pos_width: Option<(Expression, usize, Option<usize>)> = None;
        let mut valid_coordinate: Option<Expression> = None;

        let (range_select, range_op_width) = if let Some((op, end)) = &select.1 {
            // Keep the width so the rebased select stays `low +: w`. A constant
            // `[hi:lo]` needs it too when an outer coordinate is dynamic.
            let op_width = if matches!(op, VarSelectOp::Colon) {
                let (coords, beg) = select.0.split_at(select.0.len() - 1);
                let beg = &beg[0];
                if coords.iter().any(|x| !x.comptime().is_const)
                    && beg.comptime().is_const
                    && end.comptime().is_const
                {
                    let beg = const_usize(context, beg);
                    let end = const_usize(context, end);
                    beg.zip(end)
                        .and_then(|(beg, end)| beg.checked_sub(end)?.checked_add(1))
                } else {
                    None
                }
            } else {
                let width = end
                    .clone()
                    .eval_value(context)
                    .and_then(|v| v.to_usize_saturating());
                if width == Some(0) {
                    if const_usize(context, end) == Some(0) {
                        let mut range = select.0.last().unwrap().token_range();
                        range.set_end(end.token_range());
                        context.insert_error(AnalyzerError::zero_size(&range));
                    }
                    return None;
                }
                width
            };
            let (beg, end) = op.eval_expr(select.0.last().unwrap(), end);
            (Some((beg, end)), op_width)
        } else {
            (None, None)
        };

        let range_part = select
            .1
            .as_ref()
            .zip(select.0.last())
            .map(|((op, width), lead)| (op, lead, width));
        let mut select = select.0.as_slice();
        if range_select.is_some() {
            select = &select[0..select.len() - 1];
        }

        let token = TokenRange::default();
        let comptime = Box::new(Comptime::create_unknown(token));

        let base_select = [PartSelect {
            pos: 0,
            r#type: self.base.clone(),
        }];
        let part_select = itertools::chain(&base_select, self.part_select.iter());
        let len = self.part_select.len() + 1;

        for (i, x) in part_select.enumerate() {
            let has_sub_part = i != (len - 1);
            let x = if !has_sub_part
                && select.len() + usize::from(range_select.is_some()) > x.r#type.width.dims()
                && (x.r#type.is_struct_union() || x.r#type.is_enum())
            {
                Cow::Owned(PartSelect {
                    pos: x.pos,
                    r#type: member_select_type(&x.r#type),
                })
            } else {
                Cow::Borrowed(x)
            };
            let dims = x.r#type.width.dims();
            let select_dims = select.len().min(dims);
            let remaining_dims = dims - select_dims;
            let is_select = !select.is_empty();

            // `VarSelect::eval_comptime` also lets one select through on a type
            // without a packed dimension.
            let dim = select.len() + usize::from(range_part.is_some());
            if !has_sub_part && dim > dims.max(1) {
                let mut range = range_part
                    .map_or_else(|| select.last(), |(_, lead, _)| Some(lead))?
                    .token_range();
                if let Some((_, _, end)) = range_part {
                    range.set_end(end.token_range());
                }
                context.insert_error(AnalyzerError::invalid_select(
                    &InvalidSelectKind::OutOfDimension { dim, size: dims },
                    &range,
                    &[],
                ));
                return None;
            }

            // check remaining dimension before the next parts
            if has_sub_part && dims > select.len() {
                return None;
            }

            let index = if is_select {
                let sel = &select[0..select_dims];
                select = &select[select_dims..];

                // Bounds-check each coordinate against its dimension: an
                // out-of-range member index would otherwise remap past the
                // member into an adjacent field, emitting out-of-bounds SV.
                for (k, coord) in sel.iter().enumerate() {
                    if !coord.comptime().is_const
                        && repeatable_coordinate(coord)
                        && let Some(Some(size)) = x.r#type.width.get(k).copied()
                    {
                        let limit =
                            Expression::create_value(Value::new(size as u64, 64, false), token);
                        let mut valid = Expression::Binary(
                            Box::new(coord.clone()),
                            Op::Less,
                            Box::new(limit),
                            comptime.clone(),
                        );
                        if coord.comptime().r#type.signed {
                            let zero = Expression::create_value(Value::new(0, 64, true), token);
                            let nonnegative = Expression::Binary(
                                Box::new(coord.clone()),
                                Op::GreaterEq,
                                Box::new(zero),
                                comptime.clone(),
                            );
                            valid = Expression::Binary(
                                Box::new(nonnegative),
                                Op::LogicAnd,
                                Box::new(valid),
                                comptime.clone(),
                            );
                        }
                        valid_coordinate = Some(if let Some(previous) = valid_coordinate {
                            Expression::Binary(
                                Box::new(previous),
                                Op::LogicAnd,
                                Box::new(valid),
                                comptime.clone(),
                            )
                        } else {
                            valid
                        });
                    }
                    if let Some(Some(size)) = x.r#type.width.get(k).copied()
                        && let Some(value) = coord.eval_value(context)
                        && !value.is_xz()
                    {
                        let idx = value.to_usize_saturating().unwrap_or(0);
                        if idx >= size {
                            context.insert_error(AnalyzerError::invalid_select(
                                &InvalidSelectKind::OutOfRange {
                                    beg: idx,
                                    end: idx,
                                    size,
                                },
                                &coord.token_range(),
                                &[],
                            ));
                            return None;
                        }
                    }
                }

                // If select dimension doesn't satisfy type dimension,
                // calculate index using only the selected (outer) dimensions
                // so that `width * index` gives the correct bit position
                if remaining_dims != 0 {
                    let outer_width = x.r#type.width.as_shape_ref();
                    let outer_width = ShapeRef::new(&outer_width[0..select_dims]);
                    outer_width.calc_index_expr(sel)?
                } else {
                    x.r#type.width.calc_index_expr(sel)?
                }
            } else {
                Expression::create_value(Value::new(0, 32, false), TokenRange::default())
            };

            let remaining_width = x.r#type.width.as_shape_ref();
            let remaining_width = ShapeRef::new(&remaining_width[select_dims..]);

            // Bounds-check a bit-select range against the deepest member's
            // innermost dimension, the same modulo-wrap hazard as an index.
            if !has_sub_part
                && let Some((op, lead, width)) = range_part
                && !matches!(op, VarSelectOp::Colon)
                && let Some(Some(size)) = remaining_width.first().copied()
                && let Some(op_width) = range_op_width
                && let Some(kind) = part_select_out_of_range(context, op, lead, op_width, size)
            {
                let mut range = lead.token_range();
                range.set_end(width.token_range());
                context.insert_error(AnalyzerError::invalid_select(&kind, &range, &[]));
                return None;
            }
            if !has_sub_part
                && let Some((VarSelectOp::Colon, lead, last)) = range_part
                && lead.comptime().is_const
                && last.comptime().is_const
                && let Some(beg) = const_usize(context, lead)
                && let Some(end) = const_usize(context, last)
                && beg < end
            {
                let mut range = lead.token_range();
                range.set_end(last.token_range());
                context.insert_error(AnalyzerError::invalid_select(
                    &InvalidSelectKind::WrongOrder { beg, end },
                    &range,
                    &[],
                ));
                return None;
            }
            if !has_sub_part
                && let Some((op, _, _)) = range_part
                && matches!(op, VarSelectOp::Colon)
                && let Some((range_beg, range_end)) = &range_select
                && let Some(Some(size)) = remaining_width.first().copied()
            {
                for coord in [range_beg, range_end] {
                    if let Some(value) = coord.eval_value(context)
                        && !value.is_xz()
                    {
                        let idx = value.to_usize_saturating().unwrap_or(0);
                        if idx >= size {
                            context.insert_error(AnalyzerError::invalid_select(
                                &InvalidSelectKind::OutOfRange {
                                    beg: idx,
                                    end: idx,
                                    size,
                                },
                                &coord.token_range(),
                                &[],
                            ));
                            return None;
                        }
                    }
                }
            }

            let width = if is_select {
                let mut r#type = x.r#type.clone();
                r#type.set_concrete_width(remaining_width.to_owned());
                r#type.total_width()?
            } else {
                x.r#type.total_width()?
            };

            if width == 0 {
                return None;
            }
            let range_width = if let Some(x) = remaining_width.first() {
                let x = (*x)?;
                Some(width.checked_div(x)?)
            } else {
                None
            };

            // pos += x.pos + width * index;
            let x_pos = Expression::create_value(Value::new(x.pos as u64, 32, false), token);

            let expr = Expression::create_value(Value::new(width as u64, 32, false), token);
            let expr =
                Expression::Binary(Box::new(expr), Op::Mul, Box::new(index), comptime.clone());
            let expr =
                Expression::Binary(Box::new(x_pos), Op::Add, Box::new(expr), comptime.clone());

            if let Some((pos, _, _)) = pos_width {
                let expr =
                    Expression::Binary(Box::new(pos), Op::Add, Box::new(expr), comptime.clone());
                pos_width = Some((expr, width, range_width));
            } else {
                pos_width = Some((expr, width, range_width));
            }
        }

        if let Some((pos, width, range_width)) = pos_width {
            let limit = range_select
                .as_ref()
                .and_then(|_| {
                    let mut pos = pos.clone();
                    pos.eval_comptime(context, None);
                    pos.eval_value(context)?.to_usize()
                })
                .and_then(|pos| pos.checked_add(width))
                .filter(|limit| Some(*limit) < self.base.total_width());
            let single = width == 1;
            // `low +: select_width` keeps a dynamic base's width; `[beg:end]`
            // loses it in the simulator's dynamic-select folding.
            let mut select_width = Some(width);
            let width = Expression::create_value(Value::new(width as u64, 32, false), token);

            // beg = pos + width - 1
            // end = pos
            let one = Expression::create_value(Value::new(1, 32, false), token);
            let minus_one = Expression::Unary(Op::Sub, Box::new(one.clone()), comptime.clone());
            let expr = Expression::Binary(
                Box::new(pos.clone()),
                Op::Add,
                Box::new(width.clone()),
                comptime.clone(),
            );
            let expr = Expression::Binary(
                Box::new(expr),
                Op::Add,
                Box::new(minus_one.clone()),
                comptime.clone(),
            );
            let mut beg = expr;
            let mut end = pos;

            // beg = end + (range_beg + 1) * range_width - 1
            // end = end + range_end * range_width
            if let Some((range_beg, range_end)) = range_select {
                let rw = range_width?;
                let range_width = Expression::create_value(Value::new(rw as u64, 32, false), token);

                let expr = Expression::Binary(
                    Box::new(range_beg),
                    Op::Add,
                    Box::new(one.clone()),
                    comptime.clone(),
                );
                let expr = Expression::Binary(
                    Box::new(expr),
                    Op::Mul,
                    Box::new(range_width.clone()),
                    comptime.clone(),
                );
                let expr = Expression::Binary(
                    Box::new(expr),
                    Op::Add,
                    Box::new(minus_one),
                    comptime.clone(),
                );
                beg = Expression::Binary(
                    Box::new(end.clone()),
                    Op::Add,
                    Box::new(expr),
                    comptime.clone(),
                );

                let expr = Expression::Binary(
                    Box::new(range_end),
                    Op::Mul,
                    Box::new(range_width),
                    comptime.clone(),
                );
                end = Expression::Binary(Box::new(end), Op::Add, Box::new(expr), comptime);

                select_width = match range_op_width {
                    Some(w) => Some(w.checked_mul(rw)?),
                    None => None,
                };
            }

            if let Some(valid) = valid_coordinate {
                let outside = Expression::create_value(
                    Value::new(self.base.total_width()? as u64, 64, false),
                    token,
                );
                let guard = Box::new(Comptime::create_unknown(token));
                beg = Expression::Ternary(
                    Box::new(valid.clone()),
                    Box::new(beg),
                    Box::new(outside.clone()),
                    guard.clone(),
                );
                end = Expression::Ternary(Box::new(valid), Box::new(end), Box::new(outside), guard);
            }

            beg.eval_comptime(context, None);
            end.eval_comptime(context, None);

            if single {
                Some(VarSelect(vec![beg], None, None))
            } else if let Some(w) = select_width {
                let w = Expression::create_value(Value::new(w as u64, 32, false), token);
                Some(VarSelect(
                    vec![end],
                    Some((VarSelectOp::PlusColon, w)),
                    limit,
                ))
            } else {
                // Colon fallback: width unavailable, so constant bounds only.
                Some(VarSelect(vec![beg], Some((VarSelectOp::Colon, end)), None))
            }
        } else {
            None
        }
    }
}

// Bounds guards repeat their coordinates; calls must keep their single evaluation.
fn repeatable_coordinate(expression: &Expression) -> bool {
    match expression {
        Expression::Term(factor) => match &**factor {
            Factor::Value(_) => true,
            Factor::Variable(_, index, select, _) => {
                index.expressions().all(repeatable_coordinate)
                    && select.0.iter().all(repeatable_coordinate)
                    && select
                        .1
                        .as_ref()
                        .is_none_or(|(_, end)| repeatable_coordinate(end))
            }
            _ => false,
        },
        Expression::Unary(_, value, _) => repeatable_coordinate(value),
        Expression::Binary(left, _, right, _) => {
            repeatable_coordinate(left) && repeatable_coordinate(right)
        }
        Expression::Ternary(condition, left, right, _) => {
            repeatable_coordinate(condition)
                && repeatable_coordinate(left)
                && repeatable_coordinate(right)
        }
        _ => false,
    }
}

fn member_select_type(r#type: &Type) -> Type {
    let mut r#type = r#type.clone();
    if r#type.is_enum() {
        r#type.flatten_struct_union_enum();
    } else {
        let mut dims = r#type.width.as_slice().to_vec();
        dims.push(r#type.kind.width());
        r#type.kind = if r#type.is_2state() {
            TypeKind::Bit
        } else {
            TypeKind::Logic
        };
        r#type.signed = false;
        r#type.set_concrete_width(Shape::new(dims));
    }
    r#type
}

fn const_usize(context: &mut Context, x: &Expression) -> Option<usize> {
    x.eval_value(context)
        .filter(|v| !v.is_xz())
        .and_then(|v| v.to_usize_saturating())
}

impl fmt::Display for PartSelectPath {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut ret = format!("{}: ", self.path);

        for x in &self.part_select {
            ret.push_str(&format!("[{x}]"));
        }

        ret.fmt(f)
    }
}

#[derive(Copy, Clone, Default, Debug)]
pub struct ExpressionContext {
    pub width: usize,
    pub signed: bool,
    pub is_const: bool,
    pub is_global: bool,
}

impl ExpressionContext {
    pub fn cast_operand(&self, width: usize) -> Self {
        Self {
            width: self.width.max(width),
            ..*self
        }
    }

    pub fn merge(&self, other: ExpressionContext) -> ExpressionContext {
        ExpressionContext {
            width: self.width.max(other.width),
            signed: self.signed & other.signed,
            is_const: self.is_const & other.is_const,
            is_global: self.is_global & other.is_global,
        }
    }
}

/// Every expression node carries one, so the fields few nodes set are boxed.
#[derive(Default, Debug)]
pub struct Comptime {
    pub value: ValueVariant,
    pub r#type: Type,
    /// Eligible for evaluation/constant folding within the current IR context.
    /// This includes procedural loop variables while their loop is unrolled.
    pub is_const: bool,
    /// The source expression depends on runtime values, even if optimization
    /// has replaced it with a value. Keep this when folding or substituting IR.
    /// Type queries do not depend on the value of their queried operand.
    pub runtime_dependent: bool,
    /// Cached source classification, independent of value evaluation. Cleared
    /// when cloning metadata, which may be reused for a different expression.
    pub elaboration_const: Option<bool>,
    pub is_global: bool,
    pub part_select: Option<Box<PartSelectPath>>,
    /// Packed base-variable domain retained from the member path and the
    /// constant coordinates before this access's first dynamic coordinate.
    pub member_select_domain: Option<MemberSelectDomain>,
    /// Signedness of the member that `rebase_part_select` replaced by the
    /// base type.
    pub member_signed: Option<bool>,
    /// Clock/reset kind of the member that `rebase_part_select` replaced by
    /// the base type. `None` for any other member.
    pub member_clock_reset: Option<TypeKind>,
    /// Enum type resolved from a member-relative select before `to_base_select`
    /// replaces it with a flat bit range.
    pub member_enum: Option<Box<Type>>,
    pub clock_domain: ClockDomain,
    pub expr_context: ExpressionContext,
    pub evaluated: bool,
    pub token: TokenRange,
}

impl Clone for Comptime {
    fn clone(&self) -> Self {
        Self {
            value: self.value.clone(),
            r#type: self.r#type.clone(),
            is_const: self.is_const,
            runtime_dependent: self.runtime_dependent,
            elaboration_const: None,
            is_global: self.is_global,
            part_select: self.part_select.clone(),
            member_select_domain: self.member_select_domain,
            member_signed: self.member_signed,
            member_clock_reset: self.member_clock_reset.clone(),
            member_enum: self.member_enum.clone(),
            clock_domain: self.clock_domain,
            expr_context: self.expr_context,
            evaluated: self.evaluated,
            token: self.token,
        }
    }
}

impl Comptime {
    /// Whether an evaluated expression is a legal elaboration-time constant.
    /// A concrete numeric value is not required (e.g. an external SV constant).
    pub fn is_elaboration_const(&self) -> bool {
        self.is_const && !self.runtime_dependent
    }

    /// Rebase a struct/union member onto the whole variable's type, and report
    /// the array dimensions a select has to be split on.
    ///
    /// `part_select.base` is the type as DECLARED, so it misses an array the
    /// member picked up afterwards: importing an interface instance array
    /// prepends the instance's dimensions to each member's own type, not to
    /// the base it was declared with. Taking the larger of the two keeps both
    /// -- an array of structs (`s[2].f`, on the base) and a member of an
    /// interface array (`arr[2].s.f`, on the member).
    pub fn rebase_part_select(&mut self) -> usize {
        if let Some(part_select) = &self.part_select {
            let mut member = self.r#type.clone();
            member.flatten_struct_union_enum();
            self.member_signed = Some(member.signed);
            self.member_clock_reset = self.r#type.clock_reset_kind();
            let own = self.r#type.array.clone();
            let mut base = part_select.base.clone();
            if own.dims() > base.array.dims() {
                base.array = own;
            }
            self.r#type = base;
        }
        self.r#type.array.dims()
    }

    /// The sign of the value `select` reads: the one of the member rebased onto
    /// the whole variable, or else the one of a packed element.
    pub fn select_signed(&self, select: &VarSelect) -> bool {
        self.member_signed
            .unwrap_or_else(|| self.r#type.selected_signed(select))
    }

    /// The clock/reset kind a select of this keeps: the one of the member
    /// rebased onto the whole variable, or else its own.
    pub fn select_clock_reset(&self) -> Option<TypeKind> {
        self.member_clock_reset
            .clone()
            .or_else(|| self.r#type.clock_reset_kind())
    }

    pub fn create_unknown(token: TokenRange) -> Self {
        Self {
            value: ValueVariant::Unknown,
            r#type: Type {
                kind: TypeKind::Unknown,
                ..Default::default()
            },
            token,
            ..Default::default()
        }
    }

    pub fn create_value(value: Value, token: TokenRange) -> Self {
        let width = value.width();
        Self {
            value: ValueVariant::Numeric(value),
            r#type: Type {
                kind: TypeKind::Bit,
                width: Shape::new(vec![Some(width)]),
                ..Default::default()
            },
            is_const: true,
            is_global: true,
            token,
            ..Default::default()
        }
    }

    pub fn from_type(r#type: Type, clock_domain: ClockDomain, token: TokenRange) -> Self {
        Self {
            r#type,
            clock_domain,
            token,
            ..Default::default()
        }
    }

    pub fn get_value(&self) -> IrResult<&Value> {
        if let ValueVariant::Numeric(x) = &self.value {
            Ok(x)
        } else {
            Err(ir_error!(self.token))
        }
    }
}

#[derive(Clone, Default, Debug, Hash, PartialEq, Eq, PartialOrd, Ord)]
pub enum ValueVariant {
    Numeric(Value),
    NumericArray(Vec<Value>),
    Type(Box<Type>),
    #[default]
    Unknown,
}

impl ValueVariant {
    pub fn expand_value(&mut self, width: usize) {
        if let ValueVariant::Numeric(x) = self {
            let expanded = x.expand(width, false).into_owned();
            *x = expanded;
        }
    }

    /// Drop the bits above `width`. Narrower values are left alone: a
    /// parameter's use site sizes them, and widening here would change what
    /// every existing override means.
    pub fn trunc_value(&mut self, width: usize) {
        if let ValueVariant::Numeric(x) = self
            && x.width() > width
        {
            x.trunc(width);
        }
    }

    pub fn is_unknown(&self) -> bool {
        matches!(self, ValueVariant::Unknown)
    }
}

/// Shared empty singleton so `Type::default()` is a refcount bump, not an
/// allocation — `Arc::<[T]>::default()` would allocate a header per call.
fn empty_width_expr() -> Arc<[crate::ir::WidthExpr]> {
    static EMPTY: LazyLock<Arc<[crate::ir::WidthExpr]>> = LazyLock::new(|| Arc::from([]));
    Arc::clone(&EMPTY)
}

#[derive(Clone, Debug, Hash, PartialEq, Eq, PartialOrd, Ord)]
pub struct Type {
    pub kind: TypeKind,
    pub signed: bool,
    /// Number of packed dimensions to select to reach an element of a signed
    /// named type, which a packed array of it does not show in `signed`.
    pub signed_element: Option<usize>,
    pub is_positive: bool,
    pub array: Shape,
    width: Shape,
    // Shared, not owned: Type is cloned heavily on the hot analysis path, so
    // each clone becomes a refcount bump; the set_* methods only ever replace
    // the whole list.
    width_expr: Arc<[crate::ir::WidthExpr]>,
    array_expr: Arc<[crate::ir::WidthExpr]>,
}

impl Default for Type {
    fn default() -> Self {
        Type {
            kind: TypeKind::default(),
            signed: false,
            signed_element: None,
            is_positive: false,
            array: Shape::default(),
            width: Shape::default(),
            width_expr: empty_width_expr(),
            array_expr: empty_width_expr(),
        }
    }
}

impl Type {
    pub fn width(&self) -> &Shape {
        &self.width
    }

    pub fn width_mut(&mut self) -> &mut Shape {
        &mut self.width
    }

    pub fn width_expr(&self) -> &[crate::ir::WidthExpr] {
        &self.width_expr
    }

    pub fn array_expr(&self) -> &[crate::ir::WidthExpr] {
        &self.array_expr
    }

    pub fn set_array_expr(&mut self, exprs: Vec<crate::ir::WidthExpr>) {
        self.array_expr = exprs.into();
    }

    pub fn new(kind: TypeKind) -> Type {
        Type {
            kind,
            ..Default::default()
        }
    }

    pub fn create_unknown() -> Type {
        Type {
            kind: TypeKind::Unknown,
            ..Default::default()
        }
    }

    pub fn set_concrete_width(&mut self, shape: Shape) {
        self.width_expr = crate::ir::WidthExpr::from_shape(&shape).into();
        self.width = shape;
    }

    pub fn set_parametric_width(&mut self, shape: Shape, width_expr: Vec<crate::ir::WidthExpr>) {
        debug_assert_eq!(
            shape.as_slice().len(),
            width_expr.len(),
            "shape and width_expr length mismatch"
        );
        self.width = shape;
        self.width_expr = width_expr.into();
    }

    pub fn clear_width(&mut self) {
        self.width = Shape::default();
        self.width_expr = empty_width_expr();
    }

    pub fn to_sv_type_name(&self) -> Option<&'static str> {
        match &self.kind {
            TypeKind::Bit => Some("bit"),
            TypeKind::Logic => Some("logic"),
            TypeKind::F32 => Some("shortreal"),
            TypeKind::F64 => Some("real"),
            TypeKind::String => Some("string"),
            TypeKind::Clock | TypeKind::ClockPosedge | TypeKind::ClockNegedge => Some("logic"),
            TypeKind::Reset
            | TypeKind::ResetAsyncHigh
            | TypeKind::ResetAsyncLow
            | TypeKind::ResetSyncHigh
            | TypeKind::ResetSyncLow => Some("logic"),
            _ => None,
        }
    }

    pub fn to_sv_width(&self) -> String {
        if self.width_expr.is_empty() {
            return String::new();
        }
        let mut s = String::new();
        for dim in self.width_expr.iter() {
            s.push_str(&dim.to_sv_width_string());
        }
        s
    }

    pub fn to_sv_array(&self) -> String {
        // Prefer the symbolic dims so a parametric dimension isn't baked
        // to the parameter's default value.
        if !self.array_expr.is_empty() && self.array_expr.len() == self.array.as_slice().len() {
            return self
                .array_expr
                .iter()
                .map(|e| format!("[{}]", e.to_sv_expr()))
                .collect();
        }
        let mut s = String::new();
        for n in self.array.as_slice().iter().flatten() {
            s.push_str(&format!("[{n}]"));
        }
        s
    }

    pub fn is_4state(&self) -> bool {
        match &self.kind {
            TypeKind::Struct(x) => x.is_4state(),
            TypeKind::Union(x) => x.is_4state(),
            TypeKind::Enum(x) => x.is_4state(),
            _ => matches!(self.kind, TypeKind::Logic) | self.is_clock() | self.is_reset(),
        }
    }

    pub fn is_2state(&self) -> bool {
        match &self.kind {
            TypeKind::Struct(x) => x.is_2state(),
            TypeKind::Union(x) => x.is_2state(),
            TypeKind::Enum(x) => x.is_2state(),
            _ => {
                matches!(self.kind, TypeKind::Bit | TypeKind::F32 | TypeKind::F64)
            }
        }
    }

    pub fn is_clock(&self) -> bool {
        matches!(
            self.kind,
            TypeKind::Clock | TypeKind::ClockPosedge | TypeKind::ClockNegedge
        )
    }

    pub fn is_reset(&self) -> bool {
        matches!(
            self.kind,
            TypeKind::Reset
                | TypeKind::ResetAsyncHigh
                | TypeKind::ResetAsyncLow
                | TypeKind::ResetSyncHigh
                | TypeKind::ResetSyncLow
        )
    }

    pub fn is_explicit_reset(&self) -> bool {
        matches!(
            self.kind,
            TypeKind::ResetAsyncHigh
                | TypeKind::ResetAsyncLow
                | TypeKind::ResetSyncHigh
                | TypeKind::ResetSyncLow
        )
    }

    pub fn is_type(&self) -> bool {
        matches!(self.kind, TypeKind::Type)
    }

    pub fn is_unknown(&self) -> bool {
        matches!(self.kind, TypeKind::Unknown)
    }

    pub fn is_array(&self) -> bool {
        !self.array.is_empty()
    }

    pub fn is_binary(&self) -> bool {
        self.total_width() == Some(1)
    }

    /// The width of a `$sv` type is unknown, so it may be 1-bit.
    pub fn may_be_binary(&self) -> bool {
        self.is_binary() || self.is_systemverilog()
    }

    pub fn is_struct(&self) -> bool {
        matches!(&self.kind, TypeKind::Struct(_))
    }

    pub fn is_union(&self) -> bool {
        matches!(&self.kind, TypeKind::Union(_))
    }

    pub fn is_struct_union(&self) -> bool {
        matches!(&self.kind, TypeKind::Struct(_) | TypeKind::Union(_))
    }

    pub fn is_enum(&self) -> bool {
        matches!(&self.kind, TypeKind::Enum(_))
    }

    /// An enum that is not a packed array of it (`E`, `E [N]`), which takes
    /// only a value of the same enum.
    pub fn is_scalar_enum(&self) -> bool {
        self.is_enum() && self.width.is_empty()
    }

    pub fn is_interface(&self) -> bool {
        match &self.kind {
            TypeKind::Instance(_, kind) => *kind == InstanceKind::Interface,
            TypeKind::Modport(_, _) | TypeKind::AbstractInterface(_) => true,
            _ => false,
        }
    }

    pub fn is_interface_instance(&self) -> bool {
        match &self.kind {
            TypeKind::Instance(_, kind) => *kind == InstanceKind::Interface,
            _ => false,
        }
    }

    pub fn is_string(&self) -> bool {
        matches!(&self.kind, TypeKind::String)
    }

    pub fn is_systemverilog(&self) -> bool {
        matches!(&self.kind, TypeKind::SystemVerilog)
    }

    /// Whether a struct has a clock/reset member, nested ones included.
    pub fn has_clock_reset_member(&self) -> bool {
        if let TypeKind::Struct(x) = &self.kind {
            x.members.iter().any(|x| x.r#type.include_clock_reset())
        } else {
            false
        }
    }

    /// The kinds of the leaves of a struct, nested structs expanded, or the
    /// kind itself for any other type.
    pub fn leaf_kinds(&self) -> Vec<&TypeKind> {
        if let TypeKind::Struct(x) = &self.kind {
            x.members
                .iter()
                .flat_map(|x| x.r#type.leaf_kinds())
                .collect()
        } else {
            vec![&self.kind]
        }
    }

    /// The clock/reset kind of a clock/reset, or of a struct whose leaves are
    /// all of that kind. A select keeps it, since every bit has that kind.
    pub fn clock_reset_kind(&self) -> Option<TypeKind> {
        let kinds = self.leaf_kinds();
        let first = *kinds.first()?;
        let is_clock_reset = matches!(
            first,
            TypeKind::Clock
                | TypeKind::ClockPosedge
                | TypeKind::ClockNegedge
                | TypeKind::Reset
                | TypeKind::ResetAsyncHigh
                | TypeKind::ResetAsyncLow
                | TypeKind::ResetSyncHigh
                | TypeKind::ResetSyncLow
        );
        (is_clock_reset && kinds.iter().all(|x| *x == first)).then(|| first.clone())
    }

    /// Whether it is a clock/reset or a struct having one.
    pub fn include_clock_reset(&self) -> bool {
        self.is_clock() || self.is_reset() || self.has_clock_reset_member()
    }

    /// A struct having clock/reset members accepts only the same type, so that
    /// the clock/reset-ness of the members is never given by a value of another
    /// type.
    pub fn accepts_clock_reset_aggregate(&self, src: &Type) -> bool {
        self.kind == src.kind && self.width == src.width
    }

    pub fn get_member_type(&self, name: StrId) -> Option<Type> {
        if let TypeKind::Struct(x) = &self.kind {
            for x in &x.members {
                if x.name == name {
                    return Some(x.r#type.clone());
                }
            }
        }
        None
    }

    pub fn is_inferable_width(&self) -> bool {
        self.width.dims() == 1 && self.width.last().unwrap().is_none()
    }

    pub fn total_width(&self) -> Option<usize> {
        self.kind.width()?.checked_mul(self.width.total()?)
    }

    /// Every bit the type holds, unpacked dimensions included. This is what
    /// `$bits` answers; `total_width` stops at one element.
    pub fn total_bits(&self) -> Option<usize> {
        self.total_width()?.checked_mul(self.array.total()?)
    }

    /// Size of the `n`th dimension (1-based) as numbered by `$size(x, n)`:
    /// unpacked array dimensions first, then packed ones.
    pub fn dimension(&self, n: usize) -> Option<usize> {
        let index = n.checked_sub(1)?;
        let array = self.array.dims();
        if index < array {
            return *self.array.get(index)?;
        }
        let index = index - array;
        if self.width.is_empty() {
            if index == 0 { self.kind.width() } else { None }
        } else {
            *self.width.get(index)?
        }
    }

    /// Elements in the leftmost dimension, which is what `$size` answers:
    /// the outermost unpacked dimension, else the outermost packed one, else
    /// the kind's own width (a struct or enum is one packed vector).
    pub fn leading_dimension(&self) -> Option<usize> {
        self.dimension(1)
    }

    /// An unevaluated width (generics) counts as single-bit to avoid
    /// false positives.
    pub fn is_single_bit_plain(&self) -> bool {
        matches!(self.kind, TypeKind::Logic | TypeKind::Bit)
            && self.total_width().unwrap_or(1) == 1
            && self.array.is_empty()
    }

    /// Adjust the sign for `outer` packed dimensions put around this named
    /// type: an array of a signed type is unsigned, its elements are not.
    pub fn sign_as_element(&mut self, outer: usize) {
        if outer == 0 {
            return;
        }
        self.signed_element = if self.signed {
            Some(outer)
        } else {
            self.signed_element.map(|x| x + outer)
        };
        self.signed = false;
    }

    /// Whether `select` reads a whole element of a signed named type.
    pub fn selected_signed(&self, select: &VarSelect) -> bool {
        select.1.is_none() && self.signed_element == Some(select.0.len())
    }

    /// When `self` is a packed array of enums (`E<N>`) and `select` indexes
    /// every packed dimension without a range (`arr[i]`), returns the element's
    /// enum kind so callers can restore scalar `Enum` after flattening.
    pub fn selected_packed_enum(&self, select: &VarSelect) -> Option<Arc<TypeKindEnum>> {
        if let TypeKind::Enum(enum_kind) = &self.kind
            && !self.width.is_empty()
            && select.1.is_none()
            && select.0.len() == self.width.dims()
        {
            Some(enum_kind.clone())
        } else {
            None
        }
    }

    /// Whether a write through `select` targets one element of a packed enum
    /// array (`arr[i]`) or bits within it, which take only that enum.
    pub fn writes_packed_enum_element(&self, select: &VarSelect) -> bool {
        self.is_enum()
            && !self.width.is_empty()
            && select.1.is_none()
            && select.0.len() >= self.width.dims()
    }

    /// Restore the enum type that flattening for a select dropped: the
    /// element of a packed enum array, or else a selected enum member.
    pub fn restore_selected_enum(
        &mut self,
        packed_element: Option<Arc<TypeKindEnum>>,
        member: Option<&Type>,
    ) {
        if let Some(element) = packed_element {
            self.signed = element.r#type.signed;
            self.kind = TypeKind::Enum(element);
            self.set_concrete_width(Shape::default());
        } else if let Some(member) = member {
            self.kind = member.kind.clone();
            self.signed = member.signed;
            self.set_concrete_width(member.width.clone());
        }
    }

    /// Restore what a member read keeps from the member's own type after the
    /// rebased select flattened it: its sign and its clock/reset kind, which a
    /// bit select of a multi-bit clock/reset keeps as it does for a plain
    /// variable.
    pub fn restore_member(&mut self, signed: bool, clock_reset: Option<&TypeKind>) {
        self.signed = signed;
        self.signed_element = None;
        if let Some(kind) = clock_reset {
            self.kind = kind.clone();
        }
    }

    /// INVARIANT: operated values never carry clock/reset-ness — only a
    /// direct reference or an `as` cast does.  Every operator result
    /// type must pass through this helper.
    pub fn strip_clock_reset(&mut self) {
        if self.is_clock() || self.is_reset() {
            self.kind = TypeKind::Logic;
        }
    }

    pub fn total_array(&self) -> Option<usize> {
        self.array.total()
    }

    /// Whether an incompatibility is a mismatch of the UNPACKED dimensions.
    /// That one is illegal SystemVerilog (IEEE 1800-2023 7.6 at a port, an
    /// unmatched array assignment elsewhere) and it miscompiles in silence,
    /// so the diagnostic names it rather than reporting a bare
    /// incompatibility.
    pub fn array_shape_mismatch(&self, src: &Comptime) -> bool {
        if self.is_unknown()
            || self.is_systemverilog()
            || src.r#type.is_unknown()
            || src.r#type.is_systemverilog()
        {
            return false;
        }
        // An UNSIZED fill (`'0` / `'1`) has no width of its own -- the
        // sentinel is `bit<0>` -- and SystemVerilog lets it fill any target,
        // an unpacked array included. It is not a shape mismatch, and calling
        // it one rejects `mem = '0;`, which every port writes.
        if src.r#type.array.is_empty()
            && let ValueVariant::Numeric(x) = &src.value
            && x.width() == 0
        {
            return false;
        }
        (self.is_array() || src.r#type.is_array())
            && !array_compatible(&self.array, &src.r#type.array)
    }

    pub fn compatible(&self, src: &Comptime, in_generic: bool) -> bool {
        // TODO type compatible check
        if self.is_unknown()
            | self.is_systemverilog()
            | src.r#type.is_unknown()
            | src.r#type.is_systemverilog()
        {
            true
        } else if let Some(mut dst_sig) = self.kind.signature() {
            if let Some(mut src_sig) = src.r#type.kind.signature() {
                dst_sig.normalize();
                src_sig.normalize();
                // In generic components, signatures are compared by using symbol only
                // becuase they may not have generic args.
                let match_sig = dst_sig.is_compatible(&src_sig, true, in_generic);
                if let TypeKind::Modport(_, dst_mp) = self.kind
                    && let TypeKind::Modport(_, src_mp) = src.r#type.kind
                {
                    match_sig && dst_mp == src_mp
                } else {
                    match_sig
                }
            } else {
                false
            }
        } else if self.is_type() || src.r#type.is_type() {
            self.is_type() && src.r#type.is_type()
        } else if self.has_clock_reset_member() {
            // Unlike a single clock/reset, no binding-point conversion: the
            // value has to say where its clocks/resets are.
            src.is_const || self.accepts_clock_reset_aggregate(&src.r#type)
        } else if self.is_2state() {
            src.r#type.is_2state()
        } else if self.is_array() || src.r#type.is_array() {
            array_compatible(&self.array, &src.r#type.array)
        } else if self.is_clock() {
            // Binding-point conversion: the declaration asserts
            // clock-ness.  Input port connections are checked
            // separately by `check_implicit_clock_conversion`.
            src.r#type.is_clock() || src.is_const || src.r#type.is_single_bit_plain()
        } else if self.is_reset() {
            src.r#type.is_reset() || src.is_const || src.r#type.is_single_bit_plain()
        } else {
            // TODO width array check
            true
        }
    }

    pub fn expand_struct_union(
        &self,
        path: &VarPath,
        part_select: &[PartSelect],
        base: Option<&Type>,
    ) -> Vec<PartSelectPath> {
        let base = if base.is_some() { base } else { Some(self) };
        match &self.kind {
            TypeKind::Struct(x) => x.expand_struct_union(path, part_select, base),
            TypeKind::Union(x) => x.expand_struct_union(path, part_select, base),
            _ => vec![],
        }
    }

    pub fn expand_interface(
        &self,
        context: &mut Context,
        path: &VarPath,
        token: TokenRange,
    ) -> IrResult<Vec<(VarPath, Type)>> {
        let mut ret = vec![];
        match &self.kind {
            TypeKind::Modport(sig, name) => {
                let component = get_component(context, sig, token)?;
                let Component::Interface(component) = component.as_ref() else {
                    unreachable!();
                };

                let modport_members = component.get_modport(name);

                let mut temp = vec![];
                for (id, variable) in &component.variables {
                    if modport_members.contains_key(&variable.path.first()) {
                        let mut member_path = variable.path.clone();
                        member_path.add_prelude(&path.0);
                        temp.push((id, member_path, variable.r#type.clone()));
                    }
                }
                temp.sort_by_key(|x| x.0);
                ret = temp.into_iter().map(|x| (x.1, x.2)).collect();
            }
            TypeKind::Instance(sig, kind) if *kind == InstanceKind::Interface => {
                let component = get_component(context, sig, token)?;
                let Component::Interface(component) = component.as_ref() else {
                    unreachable!();
                };
                let mut temp = vec![];
                for (id, variable) in &component.variables {
                    let mut member_path = variable.path.clone();
                    member_path.add_prelude(&path.0);
                    temp.push((id, member_path, variable.r#type.clone()));
                }
                temp.sort_by_key(|x| x.0);
                ret = temp.into_iter().map(|x| (x.1, x.2)).collect();
            }
            _ => (),
        }
        Ok(ret)
    }

    pub fn expand_modport(
        &self,
        context: &mut Context,
        path: &VarPath,
        token: TokenRange,
    ) -> IrResult<Vec<(VarPath, Direction)>> {
        let mut ret = vec![];
        if let TypeKind::Modport(sig, name) = &self.kind {
            let component = get_component(context, sig, token)?;
            let Component::Interface(component) = component.as_ref() else {
                unreachable!();
            };

            let modport_members = component.get_modport(name);

            let mut temp = vec![];
            for (id, variable) in &component.variables {
                if let Some(x) = modport_members.get(&variable.path.first()) {
                    let mut member_path = variable.path.clone();
                    member_path.add_prelude(&path.0);
                    temp.push((id, member_path, *x));
                }
            }
            temp.sort_by_key(|x| x.0);
            ret = temp.into_iter().map(|x| (x.1, x.2)).collect();
        }
        Ok(ret)
    }

    pub fn flatten_struct_union_enum(&mut self) {
        match self.kind.clone() {
            TypeKind::Struct(_) => {
                let width = self.total_width();
                self.kind = if self.is_2state() {
                    TypeKind::Bit
                } else {
                    TypeKind::Logic
                };
                self.signed = false;
                self.set_concrete_width(Shape::new(vec![width]));
            }
            TypeKind::Union(_) => {
                let width = self.total_width();
                self.kind = if self.is_2state() {
                    TypeKind::Bit
                } else {
                    TypeKind::Logic
                };
                self.signed = false;
                self.set_concrete_width(Shape::new(vec![width]));
            }
            TypeKind::Enum(x) => {
                self.kind = x.r#type.kind.clone();
                let mut array = x.r#type.array.clone();
                array.append(&mut self.array);
                self.array = array;
                // The DECLARED packed dimensions are the outer ones and the
                // enum's own width the innermost: `e3_t<8>` emits
                // `p_e3_t [8-1:0]`, eight elements of three bits. Composing
                // them the other way round bounded an index by the element's
                // width, so `i[3]` on an eight-element array was rejected as
                // "out of range [3] > 3" while `i[2]` was accepted.
                let mut width = self.width.clone();
                width.append(&mut x.r#type.width.clone());
                self.set_concrete_width(width);
            }
            _ => (),
        }
    }

    pub fn prepend_array(&mut self, array: &ShapeRef) {
        if !array.is_empty() {
            let mut array = array.to_owned();
            array.append(&mut self.array);
            self.array = array;
        }
    }

    pub fn selected_dimension(&self, index: &VarIndex, select: &VarSelect) -> (usize, usize) {
        let array_dim = self.array.dims();
        let width_dim = self.width.dims();

        let array_dim = array_dim.saturating_sub(index.dimension());
        let width_dim = width_dim.saturating_sub(select.dimension());

        if self.total_width() == Some(1) {
            (array_dim, 0)
        } else {
            (array_dim, width_dim)
        }
    }
}

/// Compare array shapes with `None` (e.g. a dimension from a `$sv::`
/// constant that Veryl can't evaluate) treated as a wildcard.
fn array_compatible(a: &Shape, b: &Shape) -> bool {
    a.dims() == b.dims()
        && a.iter().zip(b.iter()).all(|(x, y)| match (x, y) {
            (None, _) | (_, None) => true,
            (Some(x), Some(y)) => x == y,
        })
}

impl From<&TypeLiteral> for Type {
    fn from(value: &TypeLiteral) -> Self {
        let kind = match value {
            TypeLiteral::Bit => TypeKind::Bit,
            TypeLiteral::BBool => TypeKind::Bit,
            TypeLiteral::LBool => TypeKind::Logic,
            TypeLiteral::Clock => TypeKind::Clock,
            TypeLiteral::ClockPosedge => TypeKind::ClockPosedge,
            TypeLiteral::ClockNegedge => TypeKind::ClockNegedge,
            TypeLiteral::F32 => TypeKind::F32,
            TypeLiteral::F64 => TypeKind::F64,
            TypeLiteral::I8 => TypeKind::Bit,
            TypeLiteral::I16 => TypeKind::Bit,
            TypeLiteral::I32 => TypeKind::Bit,
            TypeLiteral::I64 => TypeKind::Bit,
            TypeLiteral::Logic => TypeKind::Logic,
            TypeLiteral::Reset => TypeKind::Reset,
            TypeLiteral::ResetAsyncHigh => TypeKind::ResetAsyncHigh,
            TypeLiteral::ResetAsyncLow => TypeKind::ResetAsyncLow,
            TypeLiteral::ResetSyncHigh => TypeKind::ResetSyncHigh,
            TypeLiteral::ResetSyncLow => TypeKind::ResetSyncLow,
            TypeLiteral::String => TypeKind::Unknown,
            TypeLiteral::U8 => TypeKind::Bit,
            TypeLiteral::U16 => TypeKind::Bit,
            TypeLiteral::U32 => TypeKind::Bit,
            TypeLiteral::U64 => TypeKind::Bit,
        };

        let signed = matches!(
            value,
            TypeLiteral::F32
                | TypeLiteral::F64
                | TypeLiteral::I8
                | TypeLiteral::I16
                | TypeLiteral::I32
                | TypeLiteral::I64
        );

        let width = match value {
            TypeLiteral::Bit
            | TypeLiteral::BBool
            | TypeLiteral::LBool
            | TypeLiteral::Clock
            | TypeLiteral::ClockPosedge
            | TypeLiteral::ClockNegedge
            | TypeLiteral::Logic
            | TypeLiteral::Reset
            | TypeLiteral::ResetAsyncHigh
            | TypeLiteral::ResetAsyncLow
            | TypeLiteral::ResetSyncHigh
            | TypeLiteral::ResetSyncLow
            | TypeLiteral::String => Shape::new(vec![Some(1)]),
            TypeLiteral::F32 => Shape::new(vec![Some(32)]),
            TypeLiteral::F64 => Shape::new(vec![Some(64)]),
            TypeLiteral::I8 => Shape::new(vec![Some(8)]),
            TypeLiteral::I16 => Shape::new(vec![Some(16)]),
            TypeLiteral::I32 => Shape::new(vec![Some(32)]),
            TypeLiteral::I64 => Shape::new(vec![Some(64)]),
            TypeLiteral::U8 => Shape::new(vec![Some(8)]),
            TypeLiteral::U16 => Shape::new(vec![Some(16)]),
            TypeLiteral::U32 => Shape::new(vec![Some(32)]),
            TypeLiteral::U64 => Shape::new(vec![Some(64)]),
        };

        Type {
            kind,
            signed,
            width,
            ..Default::default()
        }
    }
}

impl fmt::Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // An enum's own text shows its base type.
        let mut ret = if self.signed && !self.is_enum() {
            "signed ".to_string()
        } else {
            String::new()
        };
        ret.push_str(&self.kind.to_string());

        if !self.width.is_empty() {
            ret.push_str(&format!("<{}>", self.width));
        }

        if !self.array.is_empty() {
            ret.push_str(&format!("[{}]", self.array));
        }

        ret.fmt(f)
    }
}

#[derive(Clone, Default, Debug, Hash, PartialEq, Eq, PartialOrd, Ord)]
pub enum InstanceKind {
    #[default]
    Module,
    Interface,
    SystemVerilog,
}

#[derive(Clone, Default, Debug, Hash, PartialEq, Eq, PartialOrd, Ord)]
pub enum TypeKind {
    Clock,
    ClockPosedge,
    ClockNegedge,
    Reset,
    ResetAsyncHigh,
    ResetAsyncLow,
    ResetSyncHigh,
    ResetSyncLow,
    Bit,
    F32,
    F64,
    Logic,
    Struct(Arc<TypeKindStruct>),
    Union(Arc<TypeKindUnion>),
    Enum(Arc<TypeKindEnum>),
    // Shared: a Signature is a large recursive structure, Signature-kinded
    // Types are cloned heavily on the hot analysis path, and it is immutable
    // once here — so each clone becomes a refcount bump.
    Module(Arc<Signature>),
    Interface(Arc<Signature>),
    Modport(Arc<Signature>, StrId),
    Package(Arc<Signature>),
    Instance(Arc<Signature>, InstanceKind),
    AbstractInterface(Option<StrId>),
    Type,
    String,
    SystemVerilog,
    Void,
    #[default]
    Unknown,
}

impl TypeKind {
    /// Whether `width()` is a real BIT width. It answers `Some(1)` for a
    /// whole bucket of kinds that have no bit width at all -- `String`,
    /// `F32`/`F64`, `Type`, a module or interface handle -- so anything that
    /// resizes a value by it has to ask this first.
    pub fn is_bit_sized(&self) -> bool {
        match self {
            TypeKind::Clock
            | TypeKind::ClockPosedge
            | TypeKind::ClockNegedge
            | TypeKind::Reset
            | TypeKind::ResetAsyncHigh
            | TypeKind::ResetAsyncLow
            | TypeKind::ResetSyncHigh
            | TypeKind::ResetSyncLow
            | TypeKind::Bit
            | TypeKind::Logic => true,
            TypeKind::Union(_) | TypeKind::Struct(_) | TypeKind::Enum(_) => true,
            TypeKind::F32
            | TypeKind::F64
            | TypeKind::Type
            | TypeKind::String
            | TypeKind::Unknown
            | TypeKind::SystemVerilog
            | TypeKind::Module(_)
            | TypeKind::Interface(_)
            | TypeKind::Modport(_, _)
            | TypeKind::Package(_)
            | TypeKind::Instance(_, _)
            | TypeKind::AbstractInterface(_)
            | TypeKind::Void => false,
        }
    }

    /// True for a user `enum`, whose element width lives in the kind while
    /// its packed dimensions stay in the shape. The dynamic-select lowering
    /// asks, because that is the one kind whose select index is an element
    /// number rather than an absolute bit position.
    pub fn is_enum(&self) -> bool {
        matches!(self, TypeKind::Enum(_))
    }

    pub fn width(&self) -> Option<usize> {
        match self {
            TypeKind::Clock
            | TypeKind::ClockPosedge
            | TypeKind::ClockNegedge
            | TypeKind::Reset
            | TypeKind::ResetAsyncHigh
            | TypeKind::ResetAsyncLow
            | TypeKind::ResetSyncHigh
            | TypeKind::ResetSyncLow
            | TypeKind::Bit
            | TypeKind::F32
            | TypeKind::F64
            | TypeKind::Logic
            | TypeKind::Type
            | TypeKind::String
            | TypeKind::Unknown
            | TypeKind::Module(_)
            | TypeKind::Interface(_)
            | TypeKind::Modport(_, _)
            | TypeKind::Package(_)
            | TypeKind::Instance(_, _)
            | TypeKind::AbstractInterface(_) => Some(1),
            TypeKind::Union(x) => x.width(),
            TypeKind::Struct(x) => x.width(),
            TypeKind::Enum(x) => x.width(),
            TypeKind::SystemVerilog | TypeKind::Void => None,
        }
    }

    pub fn is_float(&self) -> bool {
        matches!(self, TypeKind::F32 | TypeKind::F64)
    }

    /// The defining symbol of a struct or union type.
    pub fn aggregate_id(&self) -> Option<SymbolId> {
        match self {
            TypeKind::Struct(x) => Some(x.id),
            TypeKind::Union(x) => Some(x.id),
            _ => None,
        }
    }

    pub fn signature(&self) -> Option<Signature> {
        match self {
            TypeKind::Module(x)
            | TypeKind::Interface(x)
            | TypeKind::Package(x)
            | TypeKind::Instance(x, _) => Some(x.as_ref().clone()),
            TypeKind::Modport(x, _) => Some(x.as_ref().clone()),
            _ => None,
        }
    }
}

impl fmt::Display for TypeKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TypeKind::Clock => "clock".fmt(f),
            TypeKind::ClockPosedge => "clock_posedge".fmt(f),
            TypeKind::ClockNegedge => "clock_negedge".fmt(f),
            TypeKind::Reset => "reset".fmt(f),
            TypeKind::ResetAsyncHigh => "reset_async_high".fmt(f),
            TypeKind::ResetAsyncLow => "reset_async_low".fmt(f),
            TypeKind::ResetSyncHigh => "reset_sync_high".fmt(f),
            TypeKind::ResetSyncLow => "reset_sync_low".fmt(f),
            TypeKind::Bit => "bit".fmt(f),
            TypeKind::F32 => "f32".fmt(f),
            TypeKind::F64 => "f64".fmt(f),
            TypeKind::Logic => "logic".fmt(f),
            TypeKind::Struct(x) => x.fmt(f),
            TypeKind::Union(x) => x.fmt(f),
            TypeKind::Enum(x) => x.fmt(f),
            TypeKind::Module(x) => format!("module {x}").fmt(f),
            TypeKind::Interface(x) => format!("interface {x}").fmt(f),
            TypeKind::Modport(sig, mp) => format!("modport {sig}::{mp}").fmt(f),
            TypeKind::Package(x) => format!("package {x}").fmt(f),
            TypeKind::Instance(x, _) => format!("instance {x}").fmt(f),
            TypeKind::AbstractInterface(x) => {
                if let Some(x) = x {
                    format!("interface::{x}").fmt(f)
                } else {
                    "interface".fmt(f)
                }
            }
            TypeKind::Type => "type".fmt(f),
            TypeKind::String => "string".fmt(f),
            TypeKind::SystemVerilog => "systemverilog".fmt(f),
            TypeKind::Unknown => "unknown".fmt(f),
            TypeKind::Void => "void".fmt(f),
        }
    }
}

#[derive(Clone, Debug, Hash, PartialEq, Eq, PartialOrd, Ord)]
pub struct TypeKindStruct {
    pub id: SymbolId,
    pub members: Vec<TypeKindMember>,
}

impl TypeKindStruct {
    pub fn is_4state(&self) -> bool {
        self.members.iter().any(|x| x.r#type.is_4state())
    }

    pub fn is_2state(&self) -> bool {
        self.members.iter().all(|x| x.r#type.is_2state())
    }

    pub fn width(&self) -> Option<usize> {
        let mut ret = 0usize;
        for x in &self.members {
            ret = ret.checked_add(x.width()?)?;
        }
        Some(ret)
    }

    pub fn expand_struct_union(
        &self,
        path: &VarPath,
        part_select: &[PartSelect],
        base: Option<&Type>,
    ) -> Vec<PartSelectPath> {
        let mut ret = vec![];
        let mut offset = 0usize;
        for x in self.members.iter().rev() {
            let width = x.width().unwrap_or(1);
            let Some(next_offset) = offset.checked_add(width) else {
                return vec![];
            };
            let x = x.expand_struct_union(path, part_select, base);
            for mut x in x.into_iter().rev() {
                if let Some(x) = x.part_select.get_mut(part_select.len()) {
                    x.pos += offset;
                }
                ret.push(x);
            }
            offset = next_offset;
        }
        ret.reverse();
        ret
    }
}

impl fmt::Display for TypeKindStruct {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut text = String::new();
        for x in &self.members {
            text.push_str(&format!(", {x}"));
        }
        let text = if text.is_empty() { &text } else { &text[2..] };

        format!("struct {{{}}}", text).fmt(f)
    }
}

#[derive(Clone, Debug, Hash, PartialEq, Eq, PartialOrd, Ord)]
pub struct TypeKindUnion {
    pub id: SymbolId,
    pub members: Vec<TypeKindMember>,
}

impl TypeKindUnion {
    pub fn is_4state(&self) -> bool {
        self.members.iter().any(|x| x.r#type.is_4state())
    }

    pub fn is_2state(&self) -> bool {
        self.members.iter().all(|x| x.r#type.is_2state())
    }

    pub fn width(&self) -> Option<usize> {
        self.members.first()?.width()
    }

    pub fn expand_struct_union(
        &self,
        path: &VarPath,
        part_select: &[PartSelect],
        base: Option<&Type>,
    ) -> Vec<PartSelectPath> {
        let mut ret = vec![];
        for x in &self.members {
            ret.append(&mut x.expand_struct_union(path, part_select, base));
        }
        ret
    }

    pub fn expand_union(&self, path: &VarPath, array: &ShapeRef) -> Vec<(VarPath, Type)> {
        let mut ret = vec![];
        for x in &self.members {
            ret.append(&mut x.expand_union(path, array));
        }
        ret
    }
}

impl fmt::Display for TypeKindUnion {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut text = String::new();
        for x in &self.members {
            text.push_str(&format!(", {x}"));
        }
        let text = if text.is_empty() { &text } else { &text[2..] };

        format!("union {{{}}}", text).fmt(f)
    }
}

#[derive(Clone, Debug, Hash, PartialEq, Eq, PartialOrd, Ord)]
pub struct TypeKindMember {
    pub name: StrId,
    pub r#type: Type,
}

impl TypeKindMember {
    pub fn width(&self) -> Option<usize> {
        self.r#type.total_width()
    }

    pub fn expand_struct_union(
        &self,
        path: &VarPath,
        part_select: &[PartSelect],
        base: Option<&Type>,
    ) -> Vec<PartSelectPath> {
        let mut path = path.clone();
        path.push(self.name);

        let mut part_select = part_select.to_vec();
        part_select.push(PartSelect {
            pos: 0,
            r#type: self.r#type.clone(),
        });

        let mut ret = self.r#type.expand_struct_union(&path, &part_select, base);

        ret.push(PartSelectPath {
            base: base.unwrap().clone(),
            path: path.clone(),
            part_select,
        });

        ret
    }

    pub fn expand_union(&self, path: &VarPath, array: &ShapeRef) -> Vec<(VarPath, Type)> {
        let mut path = path.clone();
        path.push(self.name);
        let mut r#type = self.r#type.clone();
        r#type.array = array.to_owned();
        vec![(path, r#type)]
    }
}

impl fmt::Display for TypeKindMember {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        format!("{}: {}", self.name, self.r#type).fmt(f)
    }
}

#[derive(Clone, Debug, Hash, PartialEq, Eq, PartialOrd, Ord)]
pub struct TypeKindEnum {
    pub id: SymbolId,
    pub r#type: Box<Type>,
}

impl TypeKindEnum {
    pub fn is_4state(&self) -> bool {
        self.r#type.is_4state()
    }

    pub fn is_2state(&self) -> bool {
        self.r#type.is_2state()
    }

    pub fn width(&self) -> Option<usize> {
        self.r#type.total_width()
    }
}

impl fmt::Display for TypeKindEnum {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        format!("enum {{{}}}", self.r#type).fmt(f)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use veryl_parser::resource_table;

    fn create_logic(width: usize) -> Type {
        let mut t = Type {
            kind: TypeKind::Logic,
            array: Shape::default(),
            signed: false,
            is_positive: false,
            ..Default::default()
        };
        t.set_concrete_width(Shape::new(vec![Some(width)]));
        t
    }

    fn create_logic_multi_dim(width: &[Option<usize>]) -> Type {
        let mut t = Type {
            kind: TypeKind::Logic,
            array: Shape::default(),
            signed: false,
            is_positive: false,
            ..Default::default()
        };
        t.set_concrete_width(Shape::new(width.to_vec()));
        t
    }

    fn create_struct(members: &[(&'static str, Type)], width: usize) -> Type {
        let members = members
            .iter()
            .map(|(n, t)| TypeKindMember {
                name: resource_table::insert_str(n),
                r#type: t.clone(),
            })
            .collect();
        let mut t = Type {
            kind: TypeKind::Struct(Arc::new(TypeKindStruct {
                id: SymbolId::default(),
                members,
            })),
            array: Shape::default(),
            signed: false,
            is_positive: false,
            ..Default::default()
        };
        t.set_concrete_width(Shape::new(vec![Some(width)]));
        t
    }

    fn create_union(members: &[(&'static str, Type)], width: usize) -> Type {
        let members = members
            .iter()
            .map(|(n, t)| TypeKindMember {
                name: resource_table::insert_str(n),
                r#type: t.clone(),
            })
            .collect();
        let mut t = Type {
            kind: TypeKind::Union(Arc::new(TypeKindUnion {
                id: SymbolId::default(),
                members,
            })),
            array: Shape::default(),
            signed: false,
            is_positive: false,
            ..Default::default()
        };
        t.set_concrete_width(Shape::new(vec![Some(width)]));
        t
    }

    #[track_caller]
    fn check(
        path: &PartSelectPath,
        select: &[usize],
        end: Option<usize>,
        expect: Option<(usize, usize)>,
    ) {
        let mut expr = vec![];
        let token = TokenRange::default();
        for x in select {
            expr.push(Expression::create_value(
                Value::new(*x as u64, 32, false),
                token,
            ));
        }
        let end = end.map(|end| {
            (
                VarSelectOp::Colon,
                Expression::create_value(Value::new(end as u64, 32, false), token),
            )
        });
        let select = VarSelect(expr, end, None);

        let mut context = Context::default();
        let expr = path.to_base_select(&mut context, &select);
        let range = if let Some(expr) = expr {
            let r#type = Type::default();
            expr.eval_value(&mut context, &r#type, false)
        } else {
            None
        };

        assert_eq!(range, expect)
    }

    #[rustfmt::skip]
    #[test]
    fn expand_struct() {
        // struct x0 {
        //   a: logic<2>,
        //   b: logic<3>,
        // }
        // struct x1 {
        //   c: logic<5>,
        //   d: logic<6>,
        // }
        // struct x2 {
        //   e: x0<4>,
        //   f: x1<7>,
        // }
        let x0 = create_struct(&[("a", create_logic(2)), ("b", create_logic(3))], 4);
        let x1 = create_struct(&[("c", create_logic(5)), ("d", create_logic(6))], 7);
        let x2 = create_struct(&[("e", x0.clone()), ("f", x1.clone())], 8);

        let path = VarPath::new(resource_table::insert_str("x"));

        let x0 = x0.expand_struct_union(&path, &[], None);
        let x1 = x1.expand_struct_union(&path, &[], None);
        let x2 = x2.expand_struct_union(&path, &[], None);

        assert_eq!(x0[0].to_string(), "x.a: [3: logic<2>]");
        assert_eq!(x0[1].to_string(), "x.b: [0: logic<3>]");
        assert_eq!(x1[0].to_string(), "x.c: [6: logic<5>]");
        assert_eq!(x1[1].to_string(), "x.d: [0: logic<6>]");
        assert_eq!(x2[0].to_string(), "x.e.a: [77: struct {a: logic<2>, b: logic<3>}<4>][3: logic<2>]");
        assert_eq!(x2[1].to_string(), "x.e.b: [77: struct {a: logic<2>, b: logic<3>}<4>][0: logic<3>]");
        assert_eq!(x2[2].to_string(), "x.e: [77: struct {a: logic<2>, b: logic<3>}<4>]");
        assert_eq!(x2[3].to_string(), "x.f.c: [0: struct {c: logic<5>, d: logic<6>}<7>][6: logic<5>]");
        assert_eq!(x2[4].to_string(), "x.f.d: [0: struct {c: logic<5>, d: logic<6>}<7>][0: logic<6>]");
        assert_eq!(x2[5].to_string(), "x.f: [0: struct {c: logic<5>, d: logic<6>}<7>]");

        /* x[0].a           */ check(&x0[0], &[0]      , None   , Some((4, 3)));
        /* x[0].a[0]        */ check(&x0[0], &[0, 0]   , None   , Some((3, 3)));
        /* x[0].a[1:0]      */ check(&x0[0], &[0, 1]   , Some(0), Some((4, 3)));
        /* x[0].b           */ check(&x0[1], &[0, ]    , None   , Some((2, 0)));
        /* x[0].b[2]        */ check(&x0[1], &[0, 2]   , None   , Some((2, 2)));
        /* x[0].b[2:1]      */ check(&x0[1], &[0, 2]   , Some(1), Some((2, 1)));
        /* x[0].c           */ check(&x1[0], &[0]      , None   , Some((10, 6)));
        /* x[0].d           */ check(&x1[1], &[0]      , None   , Some((5, 0)));
        /* x[0].e.a         */ check(&x2[0], &[0]      , None   , None);
        /* x[0].e[0].a      */ check(&x2[0], &[0, 0]   , None   , Some((81, 80)));
        /* x[0].e[1].a      */ check(&x2[0], &[0, 1]   , None   , Some((86, 85)));
        /* x[0].e[2].a      */ check(&x2[0], &[0, 2]   , None   , Some((91, 90)));
        /* x[0].e[3].a      */ check(&x2[0], &[0, 3]   , None   , Some((96, 95)));
        /* x[0].e.b         */ check(&x2[1], &[0]      , None   , None);
        /* x[0].e[0].b      */ check(&x2[1], &[0, 0]   , None   , Some((79, 77)));
        /* x[0].e[1].b      */ check(&x2[1], &[0, 1]   , None   , Some((84, 82)));
        /* x[0].e[2].b      */ check(&x2[1], &[0, 2]   , None   , Some((89, 87)));
        /* x[0].e[3].b      */ check(&x2[1], &[0, 3]   , None   , Some((94, 92)));
        /* x[0].e[3].b      */ check(&x2[1], &[0, 3]   , None   , Some((94, 92)));
        /* x[0].e[3].b[2]   */ check(&x2[1], &[0, 3, 2], None   , Some((94, 94)));
        /* x[0].e[3].b[1:0] */ check(&x2[1], &[0, 3, 1], Some(0), Some((93, 92)));
        /* x[0].e           */ check(&x2[2], &[0]      , None   , Some((96, 77)));
        /* x[0].e[0]        */ check(&x2[2], &[0, 0]   , None   , Some((81, 77)));
        /* x[0].e[1]        */ check(&x2[2], &[0, 1]   , None   , Some((86, 82)));
        /* x[0].e[2]        */ check(&x2[2], &[0, 2]   , None   , Some((91, 87)));
        /* x[0].e[3]        */ check(&x2[2], &[0, 3]   , None   , Some((96, 92)));
        /* x[0].e[2:1]      */ check(&x2[2], &[0, 2]   , Some(1), Some((91, 82)));
        /* x[0].f.c         */ check(&x2[3], &[0]      , None   , None);
        /* x[0].f[0].c      */ check(&x2[3], &[0, 0]   , None   , Some((10, 6)));
        /* x[0].f[1].c      */ check(&x2[3], &[0, 1]   , None   , Some((21, 17)));
        /* x[0].f[2].c      */ check(&x2[3], &[0, 2]   , None   , Some((32, 28)));
        /* x[0].f[3].c      */ check(&x2[3], &[0, 3]   , None   , Some((43, 39)));
        /* x[0].f[4].c      */ check(&x2[3], &[0, 4]   , None   , Some((54, 50)));
        /* x[0].f[5].c      */ check(&x2[3], &[0, 5]   , None   , Some((65, 61)));
        /* x[0].f[6].c      */ check(&x2[3], &[0, 6]   , None   , Some((76, 72)));
        /* x[0].f.d         */ check(&x2[4], &[0]      , None   , None);
        /* x[0].f[0].d      */ check(&x2[4], &[0, 0]   , None   , Some((5, 0)));
        /* x[0].f[1].d      */ check(&x2[4], &[0, 1]   , None   , Some((16, 11)));
        /* x[0].f[2].d      */ check(&x2[4], &[0, 2]   , None   , Some((27, 22)));
        /* x[0].f[3].d      */ check(&x2[4], &[0, 3]   , None   , Some((38, 33)));
        /* x[0].f[4].d      */ check(&x2[4], &[0, 4]   , None   , Some((49, 44)));
        /* x[0].f[5].d      */ check(&x2[4], &[0, 5]   , None   , Some((60, 55)));
        /* x[0].f[6].d      */ check(&x2[4], &[0, 6]   , None   , Some((71, 66)));
        /* x[0].f           */ check(&x2[5], &[0]      , None   , Some((76, 0)));
        /* x[0].f[0]        */ check(&x2[5], &[0, 0]   , None   , Some((10, 0)));
        /* x[0].f[1]        */ check(&x2[5], &[0, 1]   , None   , Some((21, 11)));
        /* x[0].f[2]        */ check(&x2[5], &[0, 2]   , None   , Some((32, 22)));
        /* x[0].f[3]        */ check(&x2[5], &[0, 3]   , None   , Some((43, 33)));
        /* x[0].f[4]        */ check(&x2[5], &[0, 4]   , None   , Some((54, 44)));
        /* x[0].f[5]        */ check(&x2[5], &[0, 5]   , None   , Some((65, 55)));
        /* x[0].f[6]        */ check(&x2[5], &[0, 6]   , None   , Some((76, 66)));
    }

    #[rustfmt::skip]
    #[test]
    fn expand_union() {
        // struct x0 {
        //   a: logic<2>,
        //   b: logic<3>,
        // }
        // union x1 {
        //   e: x0<2>,
        //   f: logic<10>,
        // }
        // struct x2 {
        //   g: x1<2>,
        //   h: logic<5>,
        // }
        let x0 = create_struct(&[("a", create_logic(2)), ("b", create_logic(3))], 2);
        let x1 = create_union (&[("e", x0.clone()), ("f", create_logic(10))], 2);
        let x2 = create_struct(&[("g", x1.clone()), ("h", create_logic(5))], 2);

        let path = VarPath::new(resource_table::insert_str("x"));

        let x0 = x0.expand_struct_union(&path, &[], None);
        let x1 = x1.expand_struct_union(&path, &[], None);
        let x2 = x2.expand_struct_union(&path, &[], None);

        assert_eq!(x0[0].to_string(), "x.a: [3: logic<2>]");
        assert_eq!(x0[1].to_string(), "x.b: [0: logic<3>]");
        assert_eq!(x1[0].to_string(), "x.e.a: [0: struct {a: logic<2>, b: logic<3>}<2>][3: logic<2>]");
        assert_eq!(x1[1].to_string(), "x.e.b: [0: struct {a: logic<2>, b: logic<3>}<2>][0: logic<3>]");
        assert_eq!(x1[2].to_string(), "x.e: [0: struct {a: logic<2>, b: logic<3>}<2>]");
        assert_eq!(x1[3].to_string(), "x.f: [0: logic<10>]");
        assert_eq!(x2[0].to_string(), "x.g.e.a: [5: union {e: struct {a: logic<2>, b: logic<3>}<2>, f: logic<10>}<2>][0: struct {a: logic<2>, b: logic<3>}<2>][3: logic<2>]");
        assert_eq!(x2[1].to_string(), "x.g.e.b: [5: union {e: struct {a: logic<2>, b: logic<3>}<2>, f: logic<10>}<2>][0: struct {a: logic<2>, b: logic<3>}<2>][0: logic<3>]");
        assert_eq!(x2[2].to_string(), "x.g.e: [5: union {e: struct {a: logic<2>, b: logic<3>}<2>, f: logic<10>}<2>][0: struct {a: logic<2>, b: logic<3>}<2>]");
        assert_eq!(x2[3].to_string(), "x.g.f: [5: union {e: struct {a: logic<2>, b: logic<3>}<2>, f: logic<10>}<2>][0: logic<10>]");
        assert_eq!(x2[4].to_string(), "x.g: [5: union {e: struct {a: logic<2>, b: logic<3>}<2>, f: logic<10>}<2>]");
        assert_eq!(x2[5].to_string(), "x.h: [0: logic<5>]");

        /* x[0].a           */ check(&x0[0], &[0]      , None   , Some((4, 3)));
        /* x[0].b           */ check(&x0[1], &[0]      , None   , Some((2, 0)));
        /* x[0].e.a         */ check(&x1[0], &[0]      , None   , None);
        /* x[0].e[0].a      */ check(&x1[0], &[0, 0]   , None   , Some((4, 3)));
        /* x[0].e[1].a      */ check(&x1[0], &[0, 1]   , None   , Some((9, 8)));
        /* x[0].e.b         */ check(&x1[1], &[0]      , None   , None);
        /* x[0].e[0].b      */ check(&x1[1], &[0, 0]   , None   , Some((2, 0)));
        /* x[0].e[1].b      */ check(&x1[1], &[0, 1]   , None   , Some((7, 5)));
        /* x[0].e[1].b[2]   */ check(&x1[1], &[0, 1, 2], None   , Some((7, 7)));
        /* x[0].e[1].b[1:0] */ check(&x1[1], &[0, 1, 1], Some(0), Some((6, 5)));
        /* x[0].e           */ check(&x1[2], &[0]      , None   , Some((9, 0)));
        /* x[0].e[0]        */ check(&x1[2], &[0, 0]   , None   , Some((4, 0)));
        /* x[0].e[1]        */ check(&x1[2], &[0, 1]   , None   , Some((9, 5)));
        /* x[0].f           */ check(&x1[3], &[0]      , None   , Some((9, 0)));
        /* x[0].f[5]        */ check(&x1[3], &[0, 5]   , None   , Some((5, 5)));
        /* x[0].f[5:4]      */ check(&x1[3], &[0, 5]   , Some(4), Some((5, 4)));
        /* x[0].g.e.a       */ check(&x2[0], &[0]      , None   , None);
        /* x[0].g[0].e.a    */ check(&x2[0], &[0, 0]   , None   , None);
        /* x[0].g[0].e[0].a */ check(&x2[0], &[0, 0, 0], None   , Some((9, 8)));
        /* x[0].g[0].e[1].a */ check(&x2[0], &[0, 0, 1], None   , Some((14, 13)));
        /* x[0].g[1].e.a    */ check(&x2[0], &[0, 1]   , None   , None);
        /* x[0].g[1].e[0].a */ check(&x2[0], &[0, 1, 0], None   , Some((19, 18)));
        /* x[0].g[1].e[1].a */ check(&x2[0], &[0, 1, 1], None   , Some((24, 23)));
        /* x[0].g.e.b       */ check(&x2[1], &[0]      , None   , None);
        /* x[0].g[0].e.b    */ check(&x2[1], &[0, 0]   , None   , None);
        /* x[0].g[0].e[0].b */ check(&x2[1], &[0, 0, 0], None   , Some((7, 5)));
        /* x[0].g[0].e[1].b */ check(&x2[1], &[0, 0, 1], None   , Some((12, 10)));
        /* x[0].g[1].e.b    */ check(&x2[1], &[0, 1]   , None   , None);
        /* x[0].g[1].e[0].b */ check(&x2[1], &[0, 1, 0], None   , Some((17, 15)));
        /* x[0].g[1].e[1].b */ check(&x2[1], &[0, 1, 1], None   , Some((22, 20)));
        /* x[0].g.e         */ check(&x2[2], &[0]      , None   , None);
        /* x[0].g[0].e      */ check(&x2[2], &[0, 0]   , None   , Some((14, 5)));
        /* x[0].g[0].e[0]   */ check(&x2[2], &[0, 0, 0], None   , Some((9, 5)));
        /* x[0].g[0].e[1]   */ check(&x2[2], &[0, 0, 1], None   , Some((14, 10)));
        /* x[0].g[0].e[1:0] */ check(&x2[2], &[0, 0, 1], Some(0), Some((14, 5)));
        /* x[0].g[1].e      */ check(&x2[2], &[0, 1]   , None   , Some((24, 15)));
        /* x[0].g[1].e[0]   */ check(&x2[2], &[0, 1, 0], None   , Some((19, 15)));
        /* x[0].g[1].e[1]   */ check(&x2[2], &[0, 1, 1], None   , Some((24, 20)));
        /* x[0].g.f         */ check(&x2[3], &[0, ]    , None   , None);
        /* x[0].g[0].f      */ check(&x2[3], &[0, 0]   , None   , Some((14, 5)));
        /* x[0].g[1].f      */ check(&x2[3], &[0, 1]   , None   , Some((24, 15)));
        /* x[0].g           */ check(&x2[4], &[0, ]    , None   , Some((24, 5)));
        /* x[0].g[0]        */ check(&x2[4], &[0, 0]   , None   , Some((14, 5)));
        /* x[0].g[1]        */ check(&x2[4], &[0, 1]   , None   , Some((24, 15)));
        /* x[0].h           */ check(&x2[5], &[0, ]    , None   , Some((4, 0)));
        /* x[0].h[3]        */ check(&x2[5], &[0, 3]   , None   , Some((3, 3)));
        /* x[0].h[3:2]      */ check(&x2[5], &[0, 3]   , Some(2), Some((3, 2)));
    }

    #[rustfmt::skip]
    #[test]
    fn expand_struct_with_multi_dim() {
        // struct x0 {
        //   a: logic<2, 4>,
        //   b: logic<3, 6>,
        // }
        let x0 = create_struct(&[("a", create_logic_multi_dim(&[Some(2), Some(4)])), ("b", create_logic_multi_dim(&[Some(3), Some(6)]))], 4);

        let path = VarPath::new(resource_table::insert_str("x"));

        let x0 = x0.expand_struct_union(&path, &[], None);

        assert_eq!(x0[0].to_string(), "x.a: [18: logic<2, 4>]");
        assert_eq!(x0[1].to_string(), "x.b: [0: logic<3, 6>]");

        /* x[0].a           */ check(&x0[0], &[0]      , None   , Some((25, 18)));
        /* x[0].a[0]        */ check(&x0[0], &[0, 0]   , None   , Some((21, 18)));
        /* x[0].a[1]        */ check(&x0[0], &[0, 1]   , None   , Some((25, 22)));
        /* x[0].a[1:0]      */ check(&x0[0], &[0, 1]   , Some(0), Some((25, 18)));
        /* x[0].a[0][0]     */ check(&x0[0], &[0, 0, 0], None   , Some((18, 18)));
        /* x[0].a[0][1]     */ check(&x0[0], &[0, 0, 1], None   , Some((19, 19)));
        /* x[0].a[0][2]     */ check(&x0[0], &[0, 0, 2], None   , Some((20, 20)));
        /* x[0].a[0][3]     */ check(&x0[0], &[0, 0, 3], None   , Some((21, 21)));
        /* x[0].a[0][2:1]   */ check(&x0[0], &[0, 0, 2], Some(1), Some((20, 19)));
        /* x[0].a[1][0]     */ check(&x0[0], &[0, 1, 0], None   , Some((22, 22)));
        /* x[0].a[1][1]     */ check(&x0[0], &[0, 1, 1], None   , Some((23, 23)));
        /* x[0].a[1][2]     */ check(&x0[0], &[0, 1, 2], None   , Some((24, 24)));
        /* x[0].a[1][3]     */ check(&x0[0], &[0, 1, 3], None   , Some((25, 25)));
        /* x[0].a[1][2:1]   */ check(&x0[0], &[0, 1, 2], Some(1), Some((24, 23)));
    }
}
