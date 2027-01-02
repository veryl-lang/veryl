//! Resets: the kind of each net, and `if_reset` dispatches put together.

use crate::HashMap;
use crate::ir::sir;
use crate::ir::variable::{ModuleVariableMeta, VarOffset, VariableMeta};
use crate::ir::{Event, VarId};
use crate::switches::{Diag, Off};
use veryl_analyzer::ir as air;
use veryl_analyzer::symbol::Affiliation;

/// An async reset event fires on assertion only, while its body is every
/// block the net resets, laid out per instance: past this mass, compiling it
/// costs far more than interpreting its few fires.
const RESET_EVENT_INTERPRET_MASS: usize = 1 << 12;

pub(crate) fn interprets_reset_event(event: &Event, stmts: &[sir::Statement]) -> bool {
    event.is_reset()
        && stmts
            .iter()
            .map(sir::Statement::statement_mass)
            .sum::<usize>()
            >= RESET_EVENT_INTERPRET_MASS
}

/// Statement calls write their arguments into function storage. Those
/// writes must never generate clock or reset events.
pub(crate) fn edge_signals(module: &air::Module) -> impl Iterator<Item = (&VarId, &air::Variable)> {
    module.variables.iter().filter(|(_, var)| {
        var.affiliation != Affiliation::Function && (var.r#type.is_clock() || var.r#type.is_reset())
    })
}

/// `(active low, synchronous)` per module-local net, from the instance ports
/// it is wired to.  `None` records a wire whose ports disagree, which no
/// single level satisfies.
pub(crate) fn collect_inst_reset_kinds(
    declarations: &[air::Declaration],
) -> HashMap<air::VarId, Option<(bool, bool)>> {
    let mut out: HashMap<air::VarId, Option<(bool, bool)>> = HashMap::default();
    for decl in declarations {
        let air::Declaration::Inst(inst) = decl else {
            continue;
        };
        let air::Component::Module(child) = inst.component.as_ref() else {
            continue;
        };
        for (port_id, expr) in inst.inputs.iter().map(|x| (x.id, &x.expr)) {
            let Some(kind) = child
                .variables
                .get(&port_id)
                .and_then(|v| declared_reset_kind(&v.r#type.kind))
            else {
                continue;
            };
            let air::Expression::Term(factor) = expr else {
                continue;
            };
            let air::Factor::Variable(net, idx, sel, _) = factor.as_ref() else {
                continue;
            };
            if !idx.indices.is_empty() || !sel.is_empty() {
                continue;
            }
            record(&mut out, *net, kind);
        }
        // A reset the child DRIVES (a release synchroniser) decides it too.
        for output in &inst.outputs {
            let Some(kind) = child
                .variables
                .get(&output.id)
                .and_then(|v| declared_reset_kind(&v.r#type.kind))
            else {
                continue;
            };
            for dst in &output.dst {
                if dst.index.indices.is_empty() && dst.select.is_empty() {
                    record(&mut out, dst.id, kind);
                }
            }
        }
    }
    out
}

fn record(
    out: &mut HashMap<air::VarId, Option<(bool, bool)>>,
    net: air::VarId,
    kind: (bool, bool),
) {
    out.entry(net)
        .and_modify(|e| {
            if *e != Some(kind) {
                *e = None;
            }
        })
        .or_insert(Some(kind));
}

/// `(active low, asynchronous)` of a NON-PORT reset net, resolved exactly as
/// `declaration.rs` resolves it for the blocks that read it: the declared type
/// first, then the instance ports the net is wired to, then the project's
/// `reset_type`.  Disagreeing with that lowering would monitor the opposite
/// edge, so the two must stay in step.
pub(crate) fn resolved_reset_kind(
    kind: &air::TypeKind,
    inst_kind: Option<(bool, bool)>,
    config: &crate::ir::Config,
) -> (bool, bool) {
    let (active_low, sync) = declared_reset_kind(kind).or(inst_kind).unwrap_or((
        !config.abstract_reset_active_high,
        config.abstract_reset_sync,
    ));
    (active_low, !sync)
}

/// `(active low, synchronous)` of a declared reset type.
fn declared_reset_kind(kind: &air::TypeKind) -> Option<(bool, bool)> {
    match kind {
        air::TypeKind::ResetAsyncLow => Some((true, false)),
        air::TypeKind::ResetAsyncHigh => Some((false, false)),
        air::TypeKind::ResetSyncLow => Some((true, true)),
        air::TypeKind::ResetSyncHigh => Some((false, true)),
        _ => None,
    }
}

/// Offsets of the reset-typed variables in one module's meta.
pub(crate) fn collect_reset_offsets(
    variable_meta: &HashMap<VarId, VariableMeta>,
    out: &mut crate::HashSet<VarOffset>,
) {
    for meta in variable_meta.values() {
        if !meta.r#type.is_reset() {
            continue;
        }
        for elem in &meta.elements {
            out.insert(elem.current);
        }
    }
}

pub(crate) fn collect_reset_offsets_recursive(
    m: &ModuleVariableMeta,
    out: &mut crate::HashSet<VarOffset>,
) {
    collect_reset_offsets(&m.variable_meta, out);
    for child in m.children.iter() {
        collect_reset_offsets_recursive(child, out);
    }
}

/// The reset net an `if_reset` dispatch tests, or `None` for any other `if`.
fn reset_dispatch_key(
    x: &sir::IfStatement,
    reset_offsets: &crate::HashSet<VarOffset>,
) -> Option<(VarOffset, Option<(usize, usize)>)> {
    match x.cond.as_ref()? {
        sir::Expression::Variable {
            var_offset,
            select,
            dynamic_select: None,
            ..
        } if reset_offsets.contains(var_offset) => Some((*var_offset, *select)),
        _ => None,
    }
}

/// How many statements fusion may ADD to one group.  A dispatch whose own tree
/// already exceeds this still passes through whole: the cap bounds the merge,
/// not the input.  A fused group is ONE statement to the register allocator, so
/// uncapped it defeats it.
pub(crate) const RESET_FUSE_MAX_MASS: usize = 1024;

/// Fuse adjacent `if_reset` dispatches on the same reset net, up to
/// [`RESET_FUSE_MAX_MASS`] statements per group.
///
/// Sound because the analyzer rejects an `always_ff` that writes a reset-typed
/// variable, so nothing a clock event evaluates can change the condition
/// between two dispatches.  Only ADJACENT ones fuse, so nothing is reordered;
/// stopping early is equally safe — an unfused dispatch just tests reset itself.
pub(crate) fn merge_reset_dispatch(
    stmts: &mut Vec<sir::Statement>,
    reset_offsets: &crate::HashSet<VarOffset>,
) {
    // `VERYL_SIM_OFF=reset-fuse` leaves each `if_reset` dispatch standing, so the
    // saving the fusion buys can be measured against it rather than assumed.
    if Off::ResetFuse.on() {
        return;
    }
    let diag = Diag::ResetFuse.on();
    let cap = RESET_FUSE_MAX_MASS;
    let before = stmts.len();
    let mut out: Vec<sir::Statement> = Vec::with_capacity(stmts.len());
    // How many source dispatches went into each output statement, so the diag
    // can report the reset tests actually saved rather than a statement count.
    let mut fused: Vec<usize> = Vec::with_capacity(stmts.len());
    let mut last_key: Option<(VarOffset, Option<(usize, usize)>)> = None;
    // Running size of the group at `out.last()`, carried rather than recomputed
    // (walking the growing tree per dispatch would be quadratic).
    let mut group_mass = 0usize;
    for stmt in stmts.drain(..) {
        let key = match &stmt {
            sir::Statement::If(x) => reset_dispatch_key(x, reset_offsets),
            _ => None,
        };
        let mass = stmt.statement_mass();
        if key.is_some()
            && key == last_key
            && group_mass + mass <= cap
            && let Some(sir::Statement::If(prev)) = out.last_mut()
        {
            let sir::Statement::If(cur) = stmt else {
                unreachable!("key is Some only for If")
            };
            prev.true_side.extend(cur.true_side);
            prev.false_side.extend(cur.false_side);
            *fused.last_mut().expect("out is non-empty here") += 1;
            // The merge discards `cur`'s own `If`, so the tree grows by one
            // less than its mass.
            group_mass += mass - 1;
            continue;
        }
        // A new group, including when the cap stopped the previous one: the
        // key is unchanged there, so the next dispatch fuses into this one.
        fused.push(1);
        group_mass = mass;
        last_key = key;
        out.push(stmt);
    }
    if diag {
        let (mut groups, mut saved, mut top_n, mut top_mass) = (0usize, 0usize, 0usize, 0usize);
        for (i, n) in fused.iter().enumerate() {
            if *n > 1 {
                groups += 1;
                saved += n - 1;
                let mass = out[i].statement_mass();
                if mass > top_mass {
                    top_mass = mass;
                    top_n = *n;
                }
            }
        }
        eprintln!(
            "[reset_fuse] cap={cap} {before} -> {} top-level stmts; {groups} fused group(s), \
             {saved} reset test(s) saved per edge; largest fuses {top_n} dispatches \
             into one If of {top_mass} statements",
            out.len(),
        );
    }
    *stmts = out;
}
