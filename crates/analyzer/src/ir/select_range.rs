use crate::analyzer_error::InvalidSelectKind;
use crate::conv::Context;
use crate::ir::{Expression, Factor, ForBound, ForRange, Op, VarSelectOp};
use crate::value::Value;
use veryl_parser::veryl_token::TokenSource;

/// Smallest and largest value `expr` can take, or `None` when unknown.
/// Every bound over-approximates, so an empty intersection with a dimension
/// is a proof that no value selects inside it.
fn index_range(context: &mut Context, expr: &Expression) -> Option<(u128, u128)> {
    index_range_unbounded(context, expr).filter(|(_, high)| *high <= u128::from(u64::MAX))
}

fn index_range_unbounded(context: &mut Context, expr: &Expression) -> Option<(u128, u128)> {
    if expr.comptime().is_const {
        let value = expr.eval_value(context)?;
        if value.is_xz() || value.to_i64_saturating()? < 0 {
            return None;
        }
        let value = u128::from(value.to_u64()?);
        return Some((value, value));
    }
    match expr {
        Expression::Binary(x, op, y, _) => {
            let (xl, xh) = index_range_unbounded(context, x)?;
            let (yl, yh) = index_range_unbounded(context, y)?;
            let range = match op {
                Op::Add => xh.checked_add(yh).map(|high| (xl + yl, high)),
                Op::Sub if xl >= yh => Some((xl - yh, xh - yl)),
                Op::Mul => xh.checked_mul(yh).map(|high| (xl * yl, high)),
                Op::LogicShiftL | Op::ArithShiftL if yh < 64 => {
                    xh.checked_mul(1 << yh).map(|high| (xl << yl, high))
                }
                Op::LogicShiftR => Some((xl >> yh.min(127), xh >> yl.min(127))),
                Op::BitAnd => Some((0, xh.min(yh))),
                Op::Rem if yl > 0 => Some((0, xh.min(yh - 1))),
                Op::Div if yl > 0 => Some((xl / yh, xh / yl)),
                _ => None,
            };
            let Some(range) = range else {
                return type_range(expr);
            };
            match type_range(expr) {
                Some((_, max)) if range.1 > max => Some((0, max)),
                _ => Some(range),
            }
        }
        Expression::Concatenation(items, _) => {
            let (mut low, mut high, mut shift) = (0u128, 0u128, 0u32);
            for (item, repeat) in items.iter().rev() {
                if repeat.is_some() {
                    return type_range(expr);
                }
                let width = u32::try_from(item.comptime().r#type.total_width()?).ok()?;
                if shift + width >= 64 {
                    return type_range(expr);
                }
                let (il, ih) = index_range(context, item)?;
                low += il << shift;
                high += ih << shift;
                shift += width;
            }
            Some((low, high))
        }
        Expression::Ternary(_, t, f, _) => {
            let (tl, th) = index_range(context, t)?;
            let (fl, fh) = index_range(context, f)?;
            Some((tl.min(fl), th.max(fh)))
        }
        Expression::Term(factor) => match factor.as_ref() {
            Factor::Variable(id, index, select, _)
                if index.indices.is_empty() && select.is_empty() =>
            {
                let range = context
                    .for_ranges
                    .iter()
                    .rev()
                    .find(|(var, _)| var == id)
                    .map(|(_, range)| range.clone());
                match range {
                    Some(range) => loop_range(&range),
                    None => type_range(expr),
                }
            }
            _ => type_range(expr),
        },
        _ => type_range(expr),
    }
}

fn type_range(expr: &Expression) -> Option<(u128, u128)> {
    let r#type = &expr.comptime().r#type;
    if r#type.signed {
        return None;
    }
    let width = r#type.total_width()?;
    (width < 64).then(|| (0, (1u128 << width) - 1))
}

fn loop_range(range: &ForRange) -> Option<(u128, u128)> {
    let bound = |bound: &ForBound| match bound {
        ForBound::Const(value, _) => isize::try_from(*value).ok().map(|x| x as u128),
        ForBound::Expression(_) => None,
    };
    let (start, end, inclusive) = match range {
        ForRange::Forward {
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
        } => (start, end, *inclusive),
        ForRange::Stepped {
            start,
            end,
            inclusive,
            op: Op::Add | Op::Mul | Op::LogicShiftL | Op::ArithShiftL,
            ..
        } => (start, end, *inclusive),
        ForRange::Stepped { .. } => return None,
    };
    let (start, end) = (bound(start)?, bound(end)?);
    let last = if inclusive { end } else { end.checked_sub(1)? };
    // An empty loop never runs its body, so nothing in it is out of range.
    (start <= last).then_some((start, last))
}

/// High and low bit of `lead op width`.
fn window(op: &VarSelectOp, lead: i128, width: i128) -> (i128, i128) {
    let low = match op {
        VarSelectOp::PlusColon | VarSelectOp::Colon => lead,
        VarSelectOp::MinusColon => return (lead, lead.saturating_sub(width - 1)),
        VarSelectOp::Step => lead.saturating_mul(width),
    };
    (low.saturating_add(width - 1), low)
}

fn saturate<T: TryFrom<i128> + Copy>(x: i128, min: T, max: T) -> T {
    T::try_from(x).unwrap_or(if x < 0 { min } else { max })
}

fn out_of_range(
    op: &VarSelectOp,
    lead: i128,
    width: i128,
    size: usize,
) -> Option<InvalidSelectKind> {
    let (high, low) = window(op, lead, width);
    if low < 0 {
        Some(InvalidSelectKind::BelowZero {
            beg: saturate(high, i64::MIN, i64::MAX),
            end: saturate(low, i64::MIN, i64::MAX),
        })
    } else if high >= size as i128 {
        Some(InvalidSelectKind::OutOfRange {
            beg: saturate(high, 0, usize::MAX),
            end: saturate(low, 0, usize::MAX),
            size,
        })
    } else {
        None
    }
}

/// Reports a constant part-select that reaches below bit 0, which the
/// unsigned bounds check cannot see.
pub(crate) fn constant_part_select_below_zero(
    op: &VarSelectOp,
    lead: &Value,
    width: usize,
) -> Option<InvalidSelectKind> {
    if matches!(op, VarSelectOp::Colon) || width == 0 {
        return None;
    }
    let lead = i128::from(lead.to_i64_saturating()?);
    let width = width as i128;
    let (high, low) = window(op, lead, width);
    (low < 0).then(|| InvalidSelectKind::BelowZero {
        beg: saturate(high, i64::MIN, i64::MAX),
        end: saturate(low, i64::MIN, i64::MAX),
    })
}

/// Checks the part-select `lead op width` against a dimension of `size`.
/// A runtime `lead` is reported only when every value it can take is out of
/// range, because a select that a surrounding condition keeps in range is
/// legal. A select the analyzer built itself, such as a member select rebased
/// onto its variable, is not checked: the select it came from already was.
pub(crate) fn part_select_out_of_range(
    context: &mut Context,
    op: &VarSelectOp,
    lead: &Expression,
    width: usize,
    size: usize,
) -> Option<InvalidSelectKind> {
    if matches!(op, VarSelectOp::Colon)
        || width == 0
        || !matches!(lead.token_range().beg.source, TokenSource::File { .. })
    {
        return None;
    }
    if lead.comptime().is_const
        && let Some(value) = lead.eval_value(context)
        && value.to_i64_saturating().is_some_and(|x| x < 0)
    {
        return constant_part_select_below_zero(op, &value, width);
    }
    let width = width as i128;
    let (low, high) = index_range(context, lead)?;
    let (low, high) = (low as i128, high as i128);
    if low == high {
        return out_of_range(op, low, width, size);
    }
    // The window moves up with `lead`, so its lowest value decides whether
    // the select ever ends inside the dimension, and its highest value
    // decides whether a `-:` ever starts at or above bit 0.
    let kind = match op {
        VarSelectOp::MinusColon if low < size as i128 => {
            let (beg, end) = window(op, high, width);
            if end >= 0 {
                return None;
            }
            InvalidSelectKind::BelowZero {
                beg: saturate(beg, i64::MIN, i64::MAX),
                end: saturate(end, i64::MIN, i64::MAX),
            }
        }
        _ => out_of_range(op, low, width, size)?,
    };
    Some(InvalidSelectKind::ForEveryIndex(Box::new(kind)))
}
