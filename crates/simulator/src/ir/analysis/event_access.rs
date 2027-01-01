//! What the statements of an event write and read.

use crate::ir::opt::owners;
use crate::ir::variable::{native_bytes, value_size};
use crate::ir::{Event, sir};
use crate::{HashMap, HashSet};

/// Appends a declaration's statements for `event`.  `initial` blocks, a
/// nested instance's included, are not concatenated but keyed apart so the
/// testbench can run each as its own process.
pub(crate) fn merge_event_statements(
    all: &mut HashMap<Event, Vec<sir::Statement>>,
    event: Event,
    mut stmts: Vec<sir::Statement>,
) {
    let event = if event.is_initial() {
        Event::next_initial(all.keys().filter(|e| e.is_initial()).count() as u32)
    } else {
        event
    };
    all.entry(event)
        .and_modify(|v| v.append(&mut stmts))
        .or_insert(stmts);
}

/// Narrowest storage an element can occupy, turning an element count into a
/// lower bound on the bytes the owner tables' fold weighs.
const MIN_ELEMENT_BYTES: usize = 4;

/// Comb offsets written anywhere in the event statement lists
/// (misclassified-FF: ICG enables and other event-written comb): no comb
/// statement writes them, but their value changes across settles.
/// Dynamic writes taint their whole element range.
/// `None` when an event contains writes this walker cannot bound (a
/// tb-method call whose return destination is an unresolved `VarId`).
pub(crate) fn collect_event_written_comb(
    events: &HashMap<Event, Vec<sir::Statement>>,
) -> Option<HashSet<isize>> {
    fn walk(s: &sir::Statement, out: &mut HashSet<isize>) -> bool {
        match s {
            sir::Statement::Assign(a) => {
                if !a.dst.is_ff() {
                    out.insert(a.dst.raw());
                }
                true
            }
            sir::Statement::AssignDynamic(a) => {
                if !a.dst_base.is_ff() && a.dst_stride != 0 {
                    // Past that size the array owns one folded span, so
                    // its ends reach what the interior would; below it each
                    // element owns a span and has to be named.  The fold weighs
                    // elements, not the range they stride over.
                    let least_bytes = a.dst_num_elements * MIN_ELEMENT_BYTES;
                    if least_bytes > owners::MAX_ELEMENT_OWNER_BYTES {
                        let last = a.dst_num_elements.saturating_sub(1) as isize;
                        out.insert(a.dst_base.raw());
                        out.insert(a.dst_base.raw() + a.dst_stride * last);
                    } else {
                        for k in 0..a.dst_num_elements {
                            out.insert(a.dst_base.raw() + a.dst_stride * k as isize);
                        }
                    }
                }
                true
            }
            sir::Statement::If(x) => x
                .true_side
                .iter()
                .chain(x.false_side.iter())
                .all(|s| walk(s, out)),
            sir::Statement::Case(x) => x
                .arms
                .iter()
                .flat_map(|a| a.body.iter())
                .chain(x.default.iter())
                .all(|s| walk(s, out)),
            sir::Statement::SequentialBlock(inner) | sir::Statement::Gated(_, inner) => {
                inner.iter().all(|s| walk(s, out))
            }
            sir::Statement::TemplateCall(cb) => {
                // `output_offsets` compresses a dynamic array write to
                // base + last element, hiding interior elements — walk the
                // original statements.
                cb.originals().iter().all(|s| walk(s, out))
            }
            // The loop counter itself is an event-written comb variable;
            // every body write is either a fixed offset or an AssignDynamic
            // whose whole element range is tainted — both bounded.
            sir::Statement::For(f) => {
                if !f.var_offset.is_ff() {
                    out.insert(f.var_offset.raw());
                }
                f.body.iter().all(|s| walk(s, out))
            }
            sir::Statement::SystemFunctionCall(c) => {
                // Readmemh writes are boundable: one offset per element, or
                // just the ends once the image owns a folded span (see
                // `AssignDynamic` above).
                if let sir::SystemFunctionCall::Readmemh { elements, .. } = c {
                    let comb = || elements.iter().filter(|e| !e.current.is_ff());
                    // The elements carry no width, so bound the fold's measure
                    // by the narrowest element there is.
                    let least_bytes = comb().count() * MIN_ELEMENT_BYTES;
                    let lo = comb().map(|e| e.current.raw()).min();
                    let hi = comb().map(|e| e.current.raw()).max();
                    if let (Some(lo), Some(hi)) = (lo, hi) {
                        if least_bytes > owners::MAX_ELEMENT_OWNER_BYTES {
                            out.insert(lo);
                            out.insert(hi);
                        } else {
                            for e in comb() {
                                out.insert(e.current.raw());
                            }
                        }
                    }
                }
                true
            }
            // A tb-method return value lands in a variable this walker
            // cannot resolve (`VarId`, not an offset) — unboundable.
            sir::Statement::TbMethodCall { method, .. } => !matches!(
                method,
                sir::TbMethodKind::Component { ret: Some(_), .. }
                    | sir::TbMethodKind::RandomGet { ret: Some(_), .. }
                    | sir::TbMethodKind::RandomGetRange { ret: Some(_), .. }
                    | sir::TbMethodKind::RandomGetSeed { ret: Some(_) }
                    | sir::TbMethodKind::Queue { ret: Some(_), .. }
                    | sir::TbMethodKind::RuntimeArg { ret: Some(_), .. }
            ),
            // No comb writes.
            sir::Statement::Break => true,
            &sir::Statement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            &sir::Statement::HierEvents(_) => {
                unreachable!("template events are expanded by expand_hier_events")
            }
        }
    }
    let mut out = HashSet::default();
    for stmts in events.values() {
        for s in stmts {
            if !walk(s, &mut out) {
                return None;
            }
        }
    }
    Some(out)
}

/// Comb byte ranges `(lo, hi)` — element base offsets, `lo == hi` for a
/// static write, `hi` the last element of a dynamic one — one event's
/// statements can write, for the dataflow settle.  `None` when a write
/// cannot be bounded (`$readmemh` element stores and tb-method returns
/// land outside the FF write log, for one): the event must then mark the comb on every fire.
/// `Some` lets the simulator value-compare exactly the ranges the comb can
/// read (an always_ff's comb-scoped scratch is invisible to the settle).
///
/// Unlike [`collect_event_written_comb`], a zero-stride dynamic write still
/// records its base — a missed offset here would skip a required settle.
pub(crate) fn event_comb_write_offsets(stmts: &[sir::Statement]) -> Option<Vec<(isize, isize)>> {
    fn walk(s: &sir::Statement, out: &mut Vec<(isize, isize)>) -> bool {
        match s {
            sir::Statement::Assign(a) => {
                if !a.dst.is_ff() {
                    let w = native_bytes(a.dst_width).max(1) as isize;
                    out.push((a.dst.raw(), a.dst.raw() + w - 1));
                }
                true
            }
            sir::Statement::AssignDynamic(a) => {
                if !a.dst_base.is_ff() {
                    let last = a.dst_num_elements.saturating_sub(1) as isize;
                    let end = a.dst_base.raw() + a.dst_stride * last;
                    let w = native_bytes(a.dst_width).max(1) as isize;
                    out.push((a.dst_base.raw().min(end), a.dst_base.raw().max(end) + w - 1));
                }
                true
            }
            sir::Statement::If(x) => x
                .true_side
                .iter()
                .chain(x.false_side.iter())
                .all(|s| walk(s, out)),
            sir::Statement::Case(x) => x
                .arms
                .iter()
                .flat_map(|a| a.body.iter())
                .chain(x.default.iter())
                .all(|s| walk(s, out)),
            sir::Statement::For(f) => {
                if !f.var_offset.is_ff() {
                    out.push((f.var_offset.raw(), f.var_offset.raw()));
                }
                f.body.iter().all(|s| walk(s, out))
            }
            sir::Statement::SequentialBlock(b) | sir::Statement::Gated(_, b) => {
                b.iter().all(|s| walk(s, out))
            }
            sir::Statement::TemplateCall(cb) => cb.originals().iter().all(|s| walk(s, out)),
            // Positive enumeration on purpose: a future variant must be
            // classified here or fail to compile — defaulting it to "writes
            // nothing" would silently skip required settles.
            sir::Statement::SystemFunctionCall(c) => {
                use crate::ir::sir::SystemFunctionCall as F;
                match c {
                    // Readmemh writes elements directly — FF ones bypass
                    // the log too.
                    F::Readmemh { .. } => false,
                    F::Display { .. } | F::Write { .. } | F::Assert { .. } | F::Finish => true,
                }
            }
            // A return value lands via a `VarId` outside the log.
            sir::Statement::TbMethodCall { method, .. } => {
                use sir::TbMethodKind as K;
                match method {
                    K::Component { ret, .. }
                    | K::RandomGet { ret, .. }
                    | K::RandomGetRange { ret, .. }
                    | K::RandomGetSeed { ret }
                    | K::Queue { ret, .. }
                    | K::RuntimeArg { ret, .. } => ret.is_none(),
                    K::ClockNext { .. }
                    | K::ClockStart { .. }
                    | K::ResetAssert { .. }
                    | K::FileOpen { .. }
                    | K::FileWrite { .. }
                    | K::FileClose
                    | K::FileFlush
                    | K::RandomSeed { .. } => true,
                }
            }
            sir::Statement::Break => true,
            sir::Statement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            sir::Statement::HierEvents(_) => {
                unreachable!("template events are expanded by expand_hier_events")
            }
        }
    }
    let mut out = Vec::new();
    for s in stmts {
        if !walk(s, &mut out) {
            return None;
        }
    }
    out.sort_unstable();
    out.dedup();
    Some(out)
}

/// What one event's statements touch that another event of its edge could
/// see: the FF bytes `(lo, hi)`, both inclusive, they push to the write log,
/// the comb bytes they store, which the others see at once, and the comb
/// bytes they read; and whether a statement also prints, stops the
/// simulation or calls the testbench.
#[derive(Clone, Debug, Default, serde::Serialize, serde::Deserialize)]
pub struct EventAccess {
    pub ff_writes: Vec<(isize, isize)>,
    pub comb_writes: Vec<(isize, isize)>,
    pub comb_reads: Vec<(isize, isize)>,
    pub effects: bool,
}

/// `None` when an access cannot be bounded (`$readmemh` stores in place).
pub(crate) fn collect_event_access(
    stmts: &[sir::Statement],
    use_4state: bool,
) -> Option<EventAccess> {
    fn walk(s: &sir::Statement, four: bool, out: &mut EventAccess) -> bool {
        match s {
            // The log names the current slot, which the destination may not
            // be; a direct store bypasses the log.
            sir::Statement::Assign(a) => {
                if !a.dst.is_ff() {
                    return true;
                }
                if a.comb_direct || a.dst_ff_current_offset < 0 {
                    return false;
                }
                let w = value_size(native_bytes(a.dst_width).max(1), four) as isize;
                for at in [a.dst.raw(), a.dst_ff_current_offset] {
                    out.ff_writes.push((at, at + w - 1));
                }
                true
            }
            sir::Statement::AssignDynamic(a) => {
                if !a.dst_base.is_ff() {
                    // The comb store's span comes from its deps, which skip
                    // one they cannot model.
                    return a.dst_stride >= 0 && a.dst_num_elements > 0;
                }
                if a.comb_direct || a.dst_ff_current_base_offset < 0 {
                    return false;
                }
                let last = a.dst_num_elements.saturating_sub(1) as isize;
                let w = value_size(native_bytes(a.dst_width).max(1), four) as isize;
                for base in [a.dst_base.raw(), a.dst_ff_current_base_offset] {
                    let end = base + a.dst_stride * last;
                    out.ff_writes.push((base.min(end), base.max(end) + w - 1));
                }
                true
            }
            sir::Statement::If(x) => x
                .true_side
                .iter()
                .chain(x.false_side.iter())
                .all(|s| walk(s, four, out)),
            sir::Statement::Case(x) => x
                .arms
                .iter()
                .flat_map(|a| a.body.iter())
                .chain(x.default.iter())
                .all(|s| walk(s, four, out)),
            sir::Statement::For(f) => {
                !f.var_offset.is_ff() && f.body.iter().all(|s| walk(s, four, out))
            }
            sir::Statement::SequentialBlock(b) | sir::Statement::Gated(_, b) => {
                b.iter().all(|s| walk(s, four, out))
            }
            sir::Statement::TemplateCall(cb) => cb.originals().iter().all(|s| walk(s, four, out)),
            sir::Statement::SystemFunctionCall(c) => {
                use crate::ir::sir::SystemFunctionCall as F;
                match c {
                    F::Readmemh { .. } => false,
                    F::Display { .. } | F::Write { .. } | F::Assert { .. } | F::Finish => {
                        out.effects = true;
                        true
                    }
                }
            }
            sir::Statement::TbMethodCall { .. } => {
                out.effects = true;
                true
            }
            sir::Statement::Break => true,
            sir::Statement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            sir::Statement::HierEvents(_) => {
                unreachable!("template events are expanded by expand_hier_events")
            }
        }
    }
    let mut out = EventAccess::default();
    for s in stmts {
        if !walk(s, use_4state, &mut out) {
            return None;
        }
        let mut deps = crate::ir::analysis::deps::StmtDeps::default();
        crate::ir::analysis::deps::collect_stmt_deps(s, &mut deps);
        for (list, to) in [
            (&deps.ins, &mut out.comb_reads),
            (&deps.outs, &mut out.comb_writes),
        ] {
            for d in list.iter().filter(|d| !d.off.is_ff()) {
                let len = value_size(d.bytes? as usize, use_4state).max(1) as isize;
                to.push((d.off.raw(), d.off.raw() + len - 1));
            }
        }
    }
    for list in [
        &mut out.ff_writes,
        &mut out.comb_writes,
        &mut out.comb_reads,
    ] {
        list.sort_unstable();
        list.dedup();
    }
    Some(out)
}

#[cfg(test)]
mod event_written_comb_tests {
    use super::*;
    use crate::ir::VarOffset;
    use crate::ir::analysis::reset::{RESET_FUSE_MAX_MASS, merge_reset_dispatch};
    use veryl_analyzer::value::{Value, ValueU64};
    use veryl_parser::resource_table::StrId;
    use veryl_parser::token_range::TokenRange;

    fn lit(payload: u64, width: usize) -> sir::Expression {
        sir::Expression::Value {
            value: Value::U64(ValueU64 {
                payload,
                mask_xz: 0,
                width: width as u32,
                signed: false,
            }),
            width,
            expr_context: sir::ExpressionContext {
                width,
                signed: false,
            },
        }
    }

    /// `if (rst) { .. } else { .. }` on `rst`, the shape the fusion merges.
    fn reset_dispatch(rst: VarOffset) -> sir::Statement {
        sir::Statement::If(sir::IfStatement {
            cond: Some(sir::Expression::Variable {
                var_offset: rst,
                select: None,
                dynamic_select: None,
                width: 1,
                var_full_width: 1,
                expr_context: sir::ExpressionContext {
                    width: 1,
                    signed: false,
                },
            }),
            true_side: vec![cassign(VarOffset::Ff(0x100), 32)],
            false_side: vec![cassign(VarOffset::Ff(0x100), 32)],
        })
    }

    #[test]
    fn reset_fusion_stops_at_the_cap() {
        // Uncapped, a run of same-net dispatches fuses into ONE statement of
        // unbounded size — which is what defeats the register
        // allocator.
        let rst = VarOffset::Comb(0x40);
        let mut resets = crate::HashSet::default();
        resets.insert(rst);
        let n = 3000;
        let mut stmts: Vec<sir::Statement> = (0..n).map(|_| reset_dispatch(rst)).collect();
        let total: usize = stmts.iter().map(|s| s.statement_mass()).sum();
        merge_reset_dispatch(&mut stmts, &resets);

        let worst = stmts.iter().map(|s| s.statement_mass()).max().unwrap_or(0);
        assert!(
            worst <= RESET_FUSE_MAX_MASS,
            "a fused group reached {worst} statements, over the {RESET_FUSE_MAX_MASS} cap",
        );
        // Still fusing: the cap costs one reset test per split, not the saving.
        // Bound from what the groups actually hold -- merging drops each
        // absorbed dispatch's own `If`, so the pre-fusion sum over-counts.
        let fused: usize = stmts.iter().map(|s| s.statement_mass()).sum();
        let lower = fused.div_ceil(RESET_FUSE_MAX_MASS);
        assert!(
            stmts.len() >= lower && stmts.len() <= lower * 2,
            "{n} dispatches ({total} statements, {fused} after fusion) became {} groups; \
             expected about {lower}",
            stmts.len(),
        );
        assert!(stmts.len() < n, "nothing fused at all");
    }

    fn cassign(dst: VarOffset, w: usize) -> sir::Statement {
        sir::Statement::Assign(sir::AssignStatement {
            dst,
            dst_width: w,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: lit(0, w),
            dst_ff_current_offset: 0,
            comb_direct: false,
            token: TokenRange::default(),
        })
    }

    fn cdyn_write(base: isize, stride: isize, num: usize) -> sir::Statement {
        sir::Statement::AssignDynamic(Box::new(sir::AssignDynamicStatement {
            dst_base: VarOffset::Comb(base),
            dst_stride: stride,
            dst_num_elements: num,
            dst_index_expr: lit(0, 8),
            dst_width: 32,
            select: None,
            dynamic_select: None,
            rhs_select: None,
            expr: lit(0, 32),
            dst_ff_current_base_offset: 0,
            comb_direct: false,
        }))
    }

    fn events(stmts: Vec<sir::Statement>) -> HashMap<Event, Vec<sir::Statement>> {
        HashMap::from_iter([(Event::Initial, stmts)])
    }

    #[test]
    fn collects_static_and_expands_dynamic_writes() {
        // FF writes are ignored; a dynamic write taints every element,
        // including the middle ones a base+last compression would hide.
        let out = collect_event_written_comb(&events(vec![
            cassign(VarOffset::Comb(0x0), 32),
            cassign(VarOffset::Ff(0x8), 32),
            cdyn_write(0x10, 0x8, 3),
        ]))
        .unwrap();
        assert_eq!(out, HashSet::from_iter([0x0isize, 0x10, 0x18, 0x20]));
    }

    #[test]
    fn registers_readmemh_element_offsets() {
        let stmts = vec![sir::Statement::SystemFunctionCall(
            sir::SystemFunctionCall::Readmemh {
                filename: sir::Text::constant("x.hex"),
                elements: vec![
                    sir::ReadmemhElement {
                        current: VarOffset::Comb(0x30),
                        next_offset: None,
                    },
                    sir::ReadmemhElement {
                        current: VarOffset::Ff(0x8),
                        next_offset: None,
                    },
                ],
                width: 32,
                hier: None,
            },
        )];
        let out = collect_event_written_comb(&events(stmts)).unwrap();
        assert_eq!(out, HashSet::from_iter([0x30isize]));
    }

    #[test]
    fn event_comb_write_classification() {
        // FF-only writes ride the value-compared commit; comb writes are
        // reported by offset for the reach classification.
        assert_eq!(
            event_comb_write_offsets(&[cassign(VarOffset::Ff(0x8), 32)]),
            Some(vec![])
        );
        assert_eq!(
            event_comb_write_offsets(&[cassign(VarOffset::Comb(0x4), 32)]),
            Some(vec![(0x4, 0x7)])
        );
        // A dynamic write reports its whole element range (write width
        // included); a zero-stride one collapses to its base element.
        assert_eq!(
            event_comb_write_offsets(&[cdyn_write(0x10, 0x8, 3)]),
            Some(vec![(0x10, 0x23)])
        );
        assert_eq!(
            event_comb_write_offsets(&[cdyn_write(0x10, 0, 1)]),
            Some(vec![(0x10, 0x13)])
        );
        assert_eq!(
            event_comb_write_offsets(&[sir::Statement::SequentialBlock(vec![
                cassign(VarOffset::Ff(0x8), 32),
                cassign(VarOffset::Comb(0x0), 32),
            ])]),
            Some(vec![(0x0, 0x3)])
        );
        // Readmemh writes elements directly — FF ones bypass the log.
        assert_eq!(
            event_comb_write_offsets(&[sir::Statement::SystemFunctionCall(
                sir::SystemFunctionCall::Readmemh {
                    filename: sir::Text::constant("x.hex"),
                    elements: vec![sir::ReadmemhElement {
                        current: VarOffset::Ff(0x8),
                        next_offset: None,
                    }],
                    width: 32,
                    hier: None,
                }
            )]),
            None
        );
        // $display is pure.
        assert_eq!(
            event_comb_write_offsets(&[sir::Statement::SystemFunctionCall(
                sir::SystemFunctionCall::Display {
                    format_str: "x".into(),
                    args: vec![],
                }
            )]),
            Some(vec![])
        );
        // A tb-method return lands via a VarId outside the log.
        let call = |ret| sir::Statement::TbMethodCall {
            inst: StrId::default(),
            method: sir::TbMethodKind::RandomGet {
                width: 32,
                signed: false,
                ret,
            },
        };
        assert_eq!(event_comb_write_offsets(&[call(None)]), Some(vec![]));
        assert_eq!(
            event_comb_write_offsets(&[call(Some((
                crate::ir::VarId::SYNTHETIC,
                sir::RetWidthCheck::Dst,
            )))]),
            None
        );
    }

    #[test]
    fn disarms_on_a_tb_method_with_an_unresolvable_return() {
        let call = |ret| sir::Statement::TbMethodCall {
            inst: StrId::default(),
            method: sir::TbMethodKind::RandomGet {
                width: 32,
                signed: false,
                ret,
            },
        };
        assert!(collect_event_written_comb(&events(vec![call(None)])).is_some());
        assert!(
            collect_event_written_comb(&events(vec![call(Some((
                crate::ir::VarId::SYNTHETIC,
                sir::RetWidthCheck::Dst,
            )))]))
            .is_none()
        );
    }
}
