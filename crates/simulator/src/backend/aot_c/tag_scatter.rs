//! Turn adjacent rows of one-hot tag decodes into indexed byte writes.
//! A run of `hits[row][lane] = valid[lane] && tag[lane] == row` can
//! clear the written bits once and set one indexed bit per enabled lane.
use super::{
    Op, ProtoExpression, ProtoStatement, VarOffset, emit_expr, is_localized, native_bytes,
};
use crate::backend::eq_chain::extract_eq_const;
use std::fmt::Write;
use std::ops::Range;

#[derive(Clone, Default, PartialEq)]
struct Bit {
    tag: Option<String>,
    guards: Vec<String>,
    zero: bool,
}

#[derive(Default, PartialEq)]
struct Byte {
    // A whole-byte assignment also clears padding above its declared width.
    mask: u8,
    bits: [Option<Bit>; 8],
}

#[derive(Default)]
struct Row {
    base: isize,
    index: Option<u64>,
    bytes: Vec<Byte>,
    reads: Vec<Range<isize>>,
}

impl Row {
    fn read(&mut self, expr: &ProtoExpression) -> Option<String> {
        let ProtoExpression::Variable {
            var_offset,
            dynamic_select: None,
            var_full_width,
            ..
        } = expr
        else {
            return None;
        };
        if !(1..=64).contains(&expr.width()) {
            return None;
        }
        if let VarOffset::Comb(off) = *var_offset {
            let size = isize::try_from(native_bytes(*var_full_width)).ok()?;
            self.reads.push(off..off.checked_add(size)?);
        }
        emit_expr(expr)
    }

    /// An earlier bit assignment in this row can itself qualify another output.
    fn earlier(&self, expr: &ProtoExpression) -> Option<&Bit> {
        let ProtoExpression::Variable {
            var_offset: VarOffset::Comb(off),
            select: Some((hi, lo)),
            dynamic_select: None,
            var_full_width,
            ..
        } = expr
        else {
            return None;
        };
        if hi != lo || *lo >= *var_full_width || *var_full_width > 8 {
            return None;
        }
        let col = usize::try_from(off.checked_sub(self.base)?).ok()?;
        self.bytes.get(col)?.bits.get(*lo)?.as_ref()
    }

    fn predicate(&mut self, expr: &ProtoExpression, bit: &mut Bit) -> Option<()> {
        match expr {
            ProtoExpression::Binary {
                x,
                op: Op::LogicAnd,
                y,
                ..
            } => {
                self.predicate(x, bit)?;
                self.predicate(y, bit)
            }
            ProtoExpression::Binary {
                x, op: Op::Eq, y, ..
            } => {
                let (tag, index) = extract_eq_const(expr)?;
                if !(1..=64).contains(&x.width())
                    || !(1..=64).contains(&y.width())
                    || index > super::width_mask(x.width().min(y.width()))
                    || *self.index.get_or_insert(index) != index
                    || bit.tag.is_some()
                {
                    return None;
                }
                bit.tag = Some(self.read(tag)?);
                Some(())
            }
            ProtoExpression::Value { value, width, .. }
                if *width > 0 && *width <= 64 && value.width() > 0 =>
            {
                bit.zero |= value.to_u64()? & super::width_mask(*width) == 0;
                Some(())
            }
            ProtoExpression::Variable { .. } => {
                if let Some(prev) = self.earlier(expr) {
                    if let Some(tag) = &prev.tag {
                        if bit.tag.is_some() {
                            return None;
                        }
                        bit.tag = Some(tag.clone());
                    }
                    bit.zero |= prev.zero;
                    bit.guards.extend_from_slice(&prev.guards);
                } else {
                    bit.guards.push(self.read(expr)?);
                }
                Some(())
            }
            ProtoExpression::Unary {
                op: Op::LogicNot,
                x,
                ..
            } => {
                bit.guards.push(format!("!({})", self.read(x)?));
                Some(())
            }
            _ => None,
        }
    }

    fn bit(&mut self, expr: &ProtoExpression) -> Option<Bit> {
        // A one-bit store uses the low bit, so only a one-bit RHS can be
        // used directly as its predicate.
        if expr.width() != 1 {
            return None;
        }
        let mut bit = Bit::default();
        self.predicate(expr, &mut bit)?;
        if !bit.zero && bit.tag.is_none() {
            return None;
        }
        if bit.zero {
            bit.tag = None;
            bit.guards.clear();
        }
        Some(bit)
    }

    fn parse(stmt: &ProtoStatement) -> Option<(u64, Self)> {
        let body = match stmt {
            ProtoStatement::Assign(_) => std::slice::from_ref(stmt),
            ProtoStatement::SequentialBlock(body) => body.as_slice(),
            _ => return None,
        };
        let (ProtoStatement::Assign(first), _) = body.split_first()? else {
            return None;
        };
        let VarOffset::Comb(base) = first.dst else {
            return None;
        };
        if base < 0 {
            return None;
        }
        let mut row = Row {
            base,
            ..Row::default()
        };
        for s in body {
            let ProtoStatement::Assign(a) = s else {
                return None;
            };
            let VarOffset::Comb(off) = a.dst else {
                return None;
            };
            if !(1..=8).contains(&a.dst_width)
                || a.dynamic_select.is_some()
                || a.rhs_select.is_some()
                || a.expr.store_sign_extend_from(a.dst_width).is_some()
                || is_localized(off)
            {
                return None;
            }
            let col = usize::try_from(off.checked_sub(base)?).ok()?;
            if col == row.bytes.len() {
                row.bytes.push(Byte::default());
            }
            let byte = row.bytes.get_mut(col)?;
            if let Some((hi, lo)) = a.select {
                if hi != lo || hi >= a.dst_width {
                    return None;
                }
                if byte.mask & (1 << lo) != 0 {
                    return None;
                }
                byte.mask |= 1 << lo;
                let value = row.bit(&a.expr)?;
                row.bytes[col].bits[lo] = Some(value);
            } else {
                if byte.mask != 0 || a.expr.width() != a.dst_width {
                    return None;
                }
                let mut written = Byte {
                    mask: u8::MAX,
                    ..Byte::default()
                };
                if let ProtoExpression::Concatenation { elements, .. } = &a.expr {
                    if elements.len() != a.dst_width {
                        return None;
                    }
                    for (pos, (expr, repeat, width)) in elements.iter().rev().enumerate() {
                        if (*repeat, *width) != (1, 1) {
                            return None;
                        }
                        written.bits[pos] = Some(row.bit(expr)?);
                    }
                } else {
                    written.bits[0] = Some(row.bit(&a.expr)?);
                }
                row.bytes[col] = written;
            }
        }
        Some((row.index?, row))
    }

    fn emit(&self, start: u64, count: usize) -> String {
        let stride = self.bytes.len();
        let mut c = format!("{{ uint8_t *_rows = comb_values + {:#x}; ", self.base);
        if self.bytes.iter().all(|b| b.mask == u8::MAX) {
            write!(c, "__builtin_memset(_rows, 0, {}); ", stride * count).unwrap();
        } else {
            write!(c, "for (unsigned _r = 0; _r < {count}; ++_r) {{ ").unwrap();
            for (col, byte) in self.bytes.iter().enumerate() {
                write!(c, "_rows[_r * {stride} + {col}] &= {:#x}; ", !byte.mask).unwrap();
            }
            c.push_str("} ");
        }
        for (col, byte) in self.bytes.iter().enumerate() {
            for (pos, bit) in byte.bits.iter().enumerate() {
                let Some(bit) = bit else {
                    continue;
                };
                if bit.zero {
                    continue;
                }
                let tag = bit.tag.as_ref().unwrap();
                write!(
                    c,
                    "{{ uint64_t _r = (uint64_t)({tag}) - {start}ULL; if (_r < {count}"
                )
                .unwrap();
                for g in &bit.guards {
                    write!(c, " && ({g})").unwrap();
                }
                write!(
                    c,
                    ") _rows[_r * {stride} + {col}] |= {:#x}; }} ",
                    1u8 << pos
                )
                .unwrap();
            }
        }
        c.push('}');
        c
    }
}

/// Return the number of leading statements to consume and their optional indexed stores.
/// The caller emits the statements individually when no replacement is returned.
pub(super) fn group(stmts: &[&ProtoStatement]) -> (usize, Option<String>) {
    const MIN_ROWS: usize = 8;
    if stmts.len() < MIN_ROWS {
        return (stmts.len(), None);
    }
    let Some((start, first)) = Row::parse(stmts[0]) else {
        return (1, None);
    };
    let stride = first.bytes.len();
    let mut count = 1;
    let mut end = first.base.checked_add_unsigned(stride);
    for &stmt in &stmts[1..] {
        let Some((index, row)) = Row::parse(stmt) else {
            break;
        };
        if Some(index) != start.checked_add(count as u64)
            || Some(row.base) != end
            || row.bytes != first.bytes
            || row.reads != first.reads
        {
            break;
        }
        count += 1;
        end = row.base.checked_add_unsigned(stride);
    }
    let Some(end) = end else {
        return (count, None);
    };
    if count < MIN_ROWS {
        return (count, None);
    }
    // Emit through the last overlapping input in order. The remaining rows
    // can still form an indexed group once that input has its final value.
    if let Some(last) = first
        .reads
        .iter()
        .filter(|r| r.start < end && first.base < r.end)
        .map(|r| r.end.min(end))
        .max()
    {
        let prefix = first.base.abs_diff(last).div_ceil(stride);
        return (prefix, None);
    }
    (count, Some(first.emit(start, count)))
}
