//! Narrow clock writes to consecutive FF elements of one mixed array.
use super::*;
use crate::ir::ModuleVariableMeta;
use std::hash::Hash;

#[derive(Default)]
struct Banks {
    // (first byte, end byte, element size) in the root event's FF buffer.
    spans: Vec<(isize, isize, usize)>,
}

impl Banks {
    fn collect(&mut self, module: &ModuleVariableMeta) {
        for var in module.variable_meta.values() {
            if var.uniform_buffer || !matches!(var.native_bytes, 1 | 2 | 4) {
                continue;
            }
            let mut elements = var.elements.iter().filter(|e| e.is_ff());
            let Some(first) = elements.next() else {
                continue;
            };
            let start = first.current_offset();
            let stride = var.native_bytes as isize;
            let mut end = start + stride;
            if first.next_offset == start
                && elements.all(|e| {
                    let contiguous = e.current_offset() == end && e.next_offset == end;
                    end += stride;
                    contiguous
                })
                && end - start >= 2 * stride
            {
                self.spans.push((start, end, var.native_bytes));
            }
        }
        for child in module.children.iter() {
            self.collect(child);
        }
    }

    fn bank_end(&self, off: isize, size: usize) -> Option<isize> {
        let i = self.spans.partition_point(|s| s.0 <= off).checked_sub(1)?;
        let (start, end, stride) = self.spans[i];
        (size == stride && off < end && (off - start) % stride as isize == 0).then_some(end)
    }
}

thread_local! {
    static BANKS: RefCell<Banks> = RefCell::default();
    static FINGERPRINT: Cell<u128> = const { Cell::new(0) };
}

pub(crate) fn set_banks(module: Option<&ModuleVariableMeta>) {
    let mut banks = Banks::default();
    if let Some(module) = module {
        banks.collect(module);
        banks.spans.sort_unstable();
        banks.spans.dedup();
    }
    FINGERPRINT.set(if banks.spans.is_empty() {
        0
    } else {
        let mut h = crate::backend::registry::Fp128::new();
        banks.spans.hash(&mut h);
        h.finish_128()
    });
    BANKS.replace(banks);
}

pub(super) fn fingerprint() -> u128 {
    FINGERPRINT.get()
}

fn lane(stmt: &ProtoStatement) -> Option<&ProtoAssignStatement> {
    let ProtoStatement::Assign(a) = stmt else {
        return None;
    };
    (a.dst == VarOffset::Ff(a.dst_ff_current_offset)
        && !a.comb_direct
        && a.dst_width > 0
        && a.dst_width <= 32
        && a.select.is_none()
        && a.dynamic_select.is_none()
        && a.rhs_select.is_none()
        && matches!(
            a.expr,
            ProtoExpression::Value { .. }
                | ProtoExpression::Variable {
                    dynamic_select: None,
                    ..
                }
        )
        && a.expr.store_sign_extend_from(a.dst_width).is_none())
    .then_some(a)
}

fn comb_store(stmt: &ProtoStatement) -> bool {
    matches!(stmt, ProtoStatement::Assign(a) if !a.dst.is_ff() && a.select.is_none()
        && a.dynamic_select.is_none() && a.rhs_select.is_none() && a.dst_width <= 64
        && matches!(a.expr, ProtoExpression::Value { .. } | ProtoExpression::Variable { dynamic_select: None, .. }))
}

/// Emit the largest native-width group at the start of this block. Comb
/// copies between FF writes still execute between their respective RHS reads.
pub(super) fn group(stmts: &[ProtoStatement]) -> Option<(usize, String)> {
    let first = lane(stmts.first()?)?;
    let size = native_bytes(first.dst_width);
    let base = first.dst_ff_current_offset;
    let end = BANKS.with_borrow(|banks| banks.bank_end(base, size))?;
    let mut indices = [0; 8];
    let mut n = 1usize;
    for (i, st) in stmts.iter().enumerate().skip(1) {
        if let Some(a) = lane(st) {
            let off = base + (n * size) as isize;
            if a.dst_ff_current_offset != off || off >= end || native_bytes(a.dst_width) != size {
                break;
            }
            indices[n] = i;
            n += 1;
            if n * size == 8 {
                break;
            }
        } else if !comb_store(st) {
            break;
        }
    }
    if n < 2 {
        return None;
    }
    let n = 1usize << n.ilog2();
    let total = n * size;
    let cty = native_c_type(size)?;
    let word = native_c_type(total)?;
    let mut body = format!("{{ {cty} _lanes[{n}]; ");
    let mut marks = Vec::with_capacity(n);
    for (j, &i) in indices[..n].iter().enumerate() {
        if j > 0 {
            for gap in &stmts[indices[j - 1] + 1..i] {
                body.push_str(&emit_stmt(gap)?);
            }
        }
        let a = lane(&stmts[i])?;
        let rhs = emit_expr_root(&a.expr)?;
        let mask = width_mask(a.dst_width);
        body.push_str(&format!(
            " _lanes[{j}] = ({cty})((uint64_t)({rhs}) & {mask:#x}ULL);"
        ));
        marks.push(
            df_ff_push_target(&LogOffset::constant(a.dst_ff_current_offset), size, None)
                .map(|(_, words, kind)| df_mark_set(&words, kind))
                .unwrap_or_default(),
        );
    }
    body.push_str(&format!(" {word} _next, _cur; __builtin_memcpy(&_next, _lanes, {total}); __builtin_memcpy(&_cur, ff_values + {base:#x}, {total}); if (_next != _cur) {{ "));
    if marks.iter().all(|m| m == &marks[0]) {
        body.push_str(&marks[0]);
    } else {
        for (j, mark) in marks.iter().enumerate() {
            if !mark.is_empty() {
                let off = base + (j * size) as isize;
                body.push_str(&format!(
                    "if (_lanes[{j}] != *(const {cty}*)(ff_values + {off:#x})) {{ {mark} }} "
                ));
            }
        }
    }
    body.push_str(&emit_log_entry(&LogOffset::constant(base), "_next", total));
    body.push_str(" } }");
    Some((indices[n - 1] + 1, body))
}

pub(super) fn active() -> bool {
    event_mode()
        && skip_unchanged()
        && !shared_event()
        && BANKS.with_borrow(|b| !b.spans.is_empty())
}

#[cfg(test)]
mod tests {
    use super::super::tests::{const_expr, dummy_token, if_on, run_wide_ff_event};
    use super::*;

    fn ff(offset: isize) -> ProtoStatement {
        ProtoStatement::Assign(ProtoAssignStatement {
            dst: VarOffset::Ff(offset),
            dst_width: 32,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: const_expr(0xdeadbeef, 32),
            dst_ff_current_offset: offset,
            comb_direct: false,
            token: dummy_token(),
        })
    }

    #[test]
    fn groups_clock_writes_within_one_array_only() {
        BANKS.replace(Banks {
            spans: vec![(3, 11, 4), (11, 19, 4)],
        });
        let emit =
            |a, b, clock| emit_event_function(&[if_on(0, vec![ff(a), ff(b)])], clock, &[]).unwrap();
        let together = emit(3, 7, true);
        let separate = emit(7, 11, true);
        let reset = emit(3, 7, false);
        let root = emit_event_function(&[ff(3), ff(7)], true, &[]).unwrap();
        let gate = EventGate {
            lo: 1,
            hi: 2,
            state_off: 32,
            compare: vec![(false, 0, 1)],
            out_comb: Vec::new(),
            cone: String::new(),
        };
        let gated = emit_event_function(&[ff(3), ff(7)], true, &[gate]).unwrap();
        set_dataflow_ff_marks(Some(std::sync::Arc::new(vec![
            (3, 7, vec![(0, 1)]),
            (7, 11, vec![(0, 2)]),
        ])));
        let marked = emit_event_function(&[ff(3), ff(7)], true, &[]).unwrap();
        set_dataflow_ff_marks(None);
        set_banks(None);
        assert!(together.contains("__builtin_memcpy(&_cur, ff_values + 0x3, 8)"));
        assert!(!separate.contains("_lanes["));
        assert!(root.contains("_lanes["));
        assert!(!gated.contains("_lanes["));
        assert!(marked.contains("if (_lanes[0]") && marked.contains("_dfm_0 |= 0x1ULL"));
        assert!(marked.contains("if (_lanes[1]") && marked.contains("_dfm_0 |= 0x2ULL"));
        let mut ff = [0u8; 12];
        if crate::backend::aot_c::cc_available()
            && let Some(entries) = run_wide_ff_event(&root, "packed_array", &mut ff)
        {
            let payload = 0xdeadbeef_u32.to_ne_bytes().repeat(2);
            assert_eq!(entries, [(3, payload.clone())]);
            ff[3..11].copy_from_slice(&payload);
            assert!(
                run_wide_ff_event(&root, "packed_array_repeat", &mut ff)
                    .unwrap()
                    .is_empty()
            );
        }
        assert!(!reset.contains("_lanes["));
    }
}
