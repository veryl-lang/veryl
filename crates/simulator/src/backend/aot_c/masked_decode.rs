//! A long OR of wildcard comparisons on one input, as used by RTL instruction
//! decoders. Each table entry is a bit per pattern that matches that slice of
//! the input. A pattern matches the whole input if its bit survives every AND.
use super::{Op, ProtoExpression, VarOffset, emit_var_load, width_mask};
use std::fmt::Write;
use std::sync::OnceLock;

fn literal(expr: &ProtoExpression) -> Option<u64> {
    let ProtoExpression::Value { value, width, .. } = expr else {
        return None;
    };
    let bits = value.to_u64()?;
    if !(1..=64).contains(width) || (value.width() == 0 && bits != 0) {
        return None;
    }
    Some(bits & width_mask(*width))
}

fn pattern(expr: &ProtoExpression) -> Option<((VarOffset, usize), u64, u64)> {
    let ProtoExpression::Binary {
        x, op: Op::Eq, y, ..
    } = expr
    else {
        return None;
    };
    let expected = literal(y)?;
    let ProtoExpression::Binary {
        x,
        op: Op::BitAnd,
        y,
        width,
        expr_context,
        ..
    } = x.as_ref()
    else {
        return None;
    };
    let mask = literal(y)?;
    let ProtoExpression::Variable {
        var_offset,
        select: None,
        dynamic_select: None,
        width: input_width,
        var_full_width,
        ..
    } = x.as_ref()
    else {
        return None;
    };
    if input_width != var_full_width
        || !(1..=64).contains(input_width)
        || x.expr_context().signed
        || y.expr_context().signed
        || expr_context.signed
        || mask > width_mask((*width).min(expr_context.width).min(*input_width))
        || expected & !mask != 0
    {
        return None;
    }
    Some(((*var_offset, *input_width), mask, expected))
}

/// Set `VERYL_AOT_C_MASKED_DECODE=0` to keep the comparison chain.
pub(super) fn enabled() -> bool {
    static ENABLED: OnceLock<bool> = OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var("VERYL_AOT_C_MASKED_DECODE").as_deref() != Ok("0"))
}

pub(super) fn emit(mut expr: &ProtoExpression) -> Option<String> {
    let mut selector = None;
    let mut terms = Vec::new();
    let mut push_pattern = |term: &ProtoExpression| {
        let (input, mask, expected) = pattern(term)?;
        if *selector.get_or_insert(input) != input || terms.len() == 128 {
            return None;
        }
        terms.push((mask, expected));
        Some(())
    };
    while let ProtoExpression::Binary {
        x,
        op: Op::LogicOr,
        y,
        ..
    } = expr
    {
        push_pattern(y)?;
        expr = x;
    }
    // A case arm or inside list starts with its first comparison. An explicit
    // OR reduction may instead start with false.
    if literal(expr) != Some(0) {
        push_pattern(expr)?;
    }
    // Short chains do not justify the indexed loads; identical patterns
    // across cells produce identical constant tables.
    terms.sort_unstable();
    terms.dedup();
    if terms.len() < 12 {
        return None;
    }
    let (offset, width) = selector?;
    let load = emit_var_load(&offset, width)?;
    let mut src = format!("({{ uint64_t _op = {load}; ");
    let mut groups = Vec::new();
    for (group, terms) in terms.chunks(64).enumerate() {
        let bits = terms.len().next_power_of_two().max(8);
        let mut remaining = terms.iter().fold(0, |all, (mask, _)| all | mask);
        let mut entries = Vec::new();
        while remaining != 0 {
            let shift = remaining.trailing_zeros();
            // Bound each table to 64 entries even for a sparse, wide opcode.
            let slice = (remaining >> shift) & 63;
            let count = 1usize << (64 - slice.leading_zeros());
            let table = format!("_md{group}_{shift}");
            write!(src, "static const uint{bits}_t {table}[] = {{").unwrap();
            for index in 0..count {
                let mut matches = 0u64;
                for (bit, &(mask, value)) in terms.iter().enumerate() {
                    if ((index as u64 ^ (value >> shift)) & (mask >> shift) & slice) == 0 {
                        matches |= 1 << bit;
                    }
                }
                write!(src, "{matches:#x}ULL,").unwrap();
            }
            src.push_str("}; ");
            entries.push(format!("{table}[(_op >> {shift}) & {}u]", count - 1));
            remaining &= !(slice << shift);
        }
        if entries.is_empty() {
            return None;
        }
        groups.push(format!("(({}) != 0)", entries.join(" & ")));
    }
    write!(src, "(uint64_t)({}); }})", groups.join(" | ")).unwrap();
    Some(src)
}
