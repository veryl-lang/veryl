use super::TemplateCell;
use crate::ir::variable::{VarOffset, native_bytes};
use crate::ir::{ProtoStatement, RangedRead};

/// Disjoint half-open bit ranges read by a two-state hierarchy cell.
pub(super) struct BitReads(Vec<(u64, u64)>);

fn gather(stmt: &ProtoStatement, reads: &mut Vec<RangedRead>) -> Option<()> {
    match stmt {
        ProtoStatement::Assign(a) => {
            a.expr.gather_reads_expanded_ranged(reads);
            if a.select.is_some() || a.dynamic_select.is_some() {
                // A partial store preserves the other bits of its destination.
                reads.push((a.dst, None, native_bytes(a.dst_width)));
            }
            if let Some(select) = &a.dynamic_select {
                select.index_expr.gather_reads_expanded_ranged(reads);
            }
        }
        ProtoStatement::If(i) => {
            if let Some(cond) = &i.cond {
                cond.gather_reads_expanded_ranged(reads);
            }
            for s in i.true_side.iter().chain(&i.false_side) {
                gather(s, reads)?;
            }
        }
        ProtoStatement::Case(c) => {
            for arm in &c.arms {
                arm.cond.gather_reads_expanded_ranged(reads);
                for s in &arm.body {
                    gather(s, reads)?;
                }
            }
            for s in &c.default {
                gather(s, reads)?;
            }
        }
        ProtoStatement::SequentialBlock(stmts) => {
            for s in stmts {
                gather(s, reads)?;
            }
        }
        _ => return None,
    }
    Some(())
}

impl BitReads {
    /// Unknown statement effects or a non-native byte order keep the byte-level marks.
    pub(super) fn of(cell: &TemplateCell) -> Option<Self> {
        if !cfg!(target_endian = "little") {
            return None;
        }
        let mut reads = Vec::new();
        for stmt in &cell.stmts {
            gather(stmt, &mut reads)?;
        }
        let mut spans = Vec::new();
        let mut selected = false;
        for (off, select, bytes) in reads {
            let VarOffset::Comb(off) = off else { continue };
            let base = u64::try_from(off).ok()?.checked_mul(8)?;
            let width = u64::try_from(bytes).ok()?.checked_mul(8)?;
            let (lo, end) = match select {
                Some((hi, lo)) if lo <= hi && (hi as u64) < width => {
                    selected = true;
                    (lo as u64, hi as u64 + 1)
                }
                _ => (0, width),
            };
            if lo < end {
                spans.push((base.checked_add(lo)?, base.checked_add(end)?));
            }
        }
        if !selected {
            return None;
        }
        spans.sort_unstable();
        let mut merged: Vec<(u64, u64)> = Vec::new();
        for (lo, end) in spans {
            if let Some(last) = merged.last_mut()
                && lo <= last.1
            {
                last.1 = end.max(last.1);
            } else {
                merged.push((lo, end));
            }
        }
        Some(Self(merged))
    }

    fn mask(&self, start: u32, bytes: u32) -> u64 {
        let lo = u64::from(start) * 8;
        let end = lo + u64::from(bytes) * 8;
        let first = self.0.partition_point(|&(_, b)| b <= lo);
        let mut mask = 0;
        for &(a, b) in self.0[first..].iter().take_while(|&&(a, _)| a < end) {
            let a = a.max(lo);
            let b = b.min(end);
            mask |= (u64::MAX >> (64 - (b - a))) << (a - lo);
        }
        mask
    }
}

type MaskedMarks = (u64, Vec<(u32, u64)>);

/// Readers sharing a mask can be marked by a single test of the changed bits.
fn groups(
    reads: &[Option<BitReads>],
    start: u32,
    bytes: u32,
    marks: &[(u32, u64)],
) -> Option<Vec<MaskedMarks>> {
    if !matches!(bytes, 1 | 2 | 4 | 8) {
        return None;
    }
    let full = u64::MAX >> (64 - bytes * 8);
    let mut groups: Vec<MaskedMarks> = Vec::new();
    for &(w, mut bits) in marks {
        while bits != 0 {
            let index = bits.trailing_zeros();
            let bit = 1u64 << index;
            bits &= bits - 1;
            let mask = reads[w as usize * 64 + index as usize]
                .as_ref()
                .map_or(full, |r| r.mask(start, bytes));
            let group = match groups.iter().position(|g| g.0 == mask) {
                Some(g) => &mut groups[g].1,
                None => {
                    groups.push((mask, Vec::new()));
                    &mut groups.last_mut().unwrap().1
                }
            };
            if let Some(last) = group.last_mut()
                && last.0 == w
            {
                last.1 |= bit;
            } else {
                group.push((w, bit));
            }
        }
    }
    groups.iter().any(|g| g.0 != full).then_some(groups)
}

pub(super) fn emit_watched_range(
    c: &mut String,
    reads: &[Option<BitReads>],
    shadow_at: u32,
    a: u32,
    len: u32,
    marks: &[(u32, u64)],
    own: u32,
) {
    let Some(groups) = groups(reads, a, len, marks) else {
        return super::emit_watched_range(c, shadow_at, a, len, marks, own);
    };
    let ty = format!("uint{}_t", len * 8);
    c.push_str(&format!(
        "    {{ {ty} old, cur; __builtin_memcpy(&old, _sh + {shadow_at}, {len}); \
         __builtin_memcpy(&cur, comb_values + {a:#x}, {len}); {ty} diff = old ^ cur;\n"
    ));
    if let [(mask, words)] = &groups[..]
        && let [(w, m)] = &words[..]
        && *w == own
    {
        c.push_str(&format!("      __builtin_memcpy(_sh + {shadow_at}, &cur, {len}); _own |= {m:#x}ULL & -(uint64_t)((diff & {mask:#x}ULL) != 0);\n"));
    } else {
        c.push_str(&format!(
            "      if (diff) {{ __builtin_memcpy(_sh + {shadow_at}, &cur, {len});\n"
        ));
        for (mask, words) in groups {
            if mask == 0 {
                continue;
            }
            c.push_str(&format!("        if (diff & {mask:#x}ULL) {{\n"));
            for (w, m) in words {
                if w == own {
                    c.push_str(&format!("          _own |= {m:#x}ULL;\n"));
                } else {
                    c.push_str(&format!("          dirty[{w}] |= {m:#x}ULL;\n"));
                }
            }
            c.push_str("        }\n");
        }
        c.push_str("      }\n");
    }
    c.push_str("    }\n");
}
