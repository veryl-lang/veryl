//! The comb of a module put in order, cleaned up and laid out.

use crate::ir::analysis::event_access::collect_event_written_comb;
use crate::ir::comb::cache::{self, CombPipeline};
use crate::ir::comb::layout;
use crate::ir::comb::order::passes::{
    backward_edge_tokens, build_offset_path_map, compute_required_passes, compute_scc_stats,
};
use crate::ir::comb::order::{analyze_dependency_at, permute_in_place, preserves_edge_directions};
use crate::ir::comb::ordered::{self, Ordered};
use crate::ir::convert::Converted;
use crate::ir::convert::context::Context;
use crate::ir::opt::dup_assign_dce::dce_aggressive;
use crate::ir::opt::{comb_fusion, cone_order, dead_var_dce, field_unfuse, owners, version_split};
use crate::ir::stage_time::StageTimer;
use crate::ir::variable::{ModuleVariableMeta, VarOffset, VariableMeta};
use crate::ir::{Event, VarId, sir};
use crate::simulator_error::SimulatorError;
use crate::switches::Diag;
use crate::{HashMap, HashSet};
use std::sync::Arc;
use veryl_analyzer::ir as air;
use veryl_parser::resource_table::StrId;

pub(crate) fn pass_diag_phase(phase: &str) {
    if Diag::Pass.on() {
        log::info!("pass_diag: analyze_dependency exit = {phase}");
    }
}

/// Structural key for the whole comb pipeline: the comb list's fingerprint
/// folded with a digest of the event statements and DCE protect set. Those two
/// are the only inputs, besides the comb list, that dead-var DCE reads, so a key
/// match guarantees the memoised pipeline reproduces the exact result. Token-
/// and pointer-agnostic (see `sir::AssignStatement`'s `Debug`).
///
/// `unified_fp` fingerprints the comb list before `field_unfuse`, which is
/// deterministic in that list and in what `unfuse_inputs_digest` covers (the
/// blocklist, the census of the event statements, the allocator's start), so
/// the pair pins the pipeline's input as tightly as hashing the transformed
/// list did, and is known before the pass runs.
pub(crate) fn comb_pipeline_key(
    unified_fp: u128,
    unfuse_inputs_digest: u128,
    events: &HashMap<Event, Vec<sir::Statement>>,
    protect: &HashSet<VarOffset>,
) -> u128 {
    use crate::ir::comb::cache::comb_list_fingerprint_from;
    use std::collections::hash_map::DefaultHasher;
    use std::hash::{Hash, Hasher};

    // Event digest: only the liveness the dead-var DCE actually reads, not the
    // full event content — otherwise per-test constants / `$readmemh` paths /
    // `$display` strings (which don't change deadness) would make every test a
    // miss. Pooled across all events (DCE sees them as one joint census).
    let event_slices: Vec<&[sir::Statement]> = events.values().map(|v| v.as_slice()).collect();
    let evt = dead_var_dce::census_digest(&event_slices);
    // Protect digest: hash the sorted offsets (order-independent, collision-safe).
    let mut prot_offs: Vec<isize> = protect.iter().map(|o| o.raw()).collect();
    prot_offs.sort_unstable();
    let mut h = DefaultHasher::new();
    evt.hash(&mut h);
    prot_offs.hash(&mut h);
    unfuse_inputs_digest.hash(&mut h);
    comb_list_fingerprint_from(unified_fp, h.finish() as u128)
}

/// The dead-var drop of a pipeline that did not run here.
pub(crate) fn drop_dead_stores(
    events: &mut HashMap<Event, Vec<sir::Statement>>,
    dead: &[VarOffset],
) {
    if dead.is_empty() {
        return;
    }
    let dead: HashSet<VarOffset> = dead.iter().copied().collect();
    for stmts in events.values_mut() {
        let taken = std::mem::take(stmts);
        *stmts = dead_var_dce::apply_counting(taken, &dead).0;
    }
    dead_var_dce::apply_to_hier_events(events, &dead);
}

/// The comb pipeline up to the final order: `unified` sorted, rid of what
/// nobody reads and folded.  Mutates `all_event_statements` in place with the
/// dead-var drop, which `Ordered::dead` lets a later taker repeat, and has
/// `cone_inputs` own the storage taken here.  `cut` is the `split` of
/// [`analyze_dependency_at`].
#[allow(clippy::too_many_arguments)]
pub(crate) fn order_comb(
    context: &mut Context,
    unified: Vec<sir::Statement>,
    all_event_statements: &mut HashMap<Event, Vec<sir::Statement>>,
    protect: &HashSet<VarOffset>,
    fusion_extra: Option<&[VarOffset]>,
    cone_inputs: Option<&mut owners::OwnerInputs>,
    cut: bool,
    module_name: StrId,
) -> Result<Ordered, SimulatorError> {
    let mut stage = StageTimer::new(module_name);
    // Version-split: fuse multi-write (versioned) comb chains into single
    // writers.  Module-level always_combs were already handled during conv
    // (see `crate::ir::convert::declaration::Declaration::conv`); this covers testbench-level blocks
    // that appear directly in the merged list.

    // Comb bytes this pass reserves for rename temps; recorded on the
    // pipeline so a cache hit — which skips this whole function — can
    // reserve the same span (see `CombPipeline::vsplit_temp_bytes`, which
    // covers every comb temp this function allocates, the scheduler's version
    // renames included).
    let temps_before = context.comb_total_bytes;
    // The temps allocated below have no `VariableMeta`; the cone plan adopts
    // each as storage of the variable it stands in for (see
    // `OwnerInputs::adopt_relocations`).
    let mut temp_reloc: Vec<(isize, isize, usize)> = Vec::new();
    let unified = {
        let mut unified = unified;
        if version_split::pass_enabled(context.config.use_4state) {
            let use_4state = context.config.use_4state;
            let before = context.comb_total_bytes;
            let comb_total = &mut context.comb_total_bytes;
            let mut alloc = |width: usize, from: isize| -> isize {
                let nb = crate::ir::variable::native_bytes(width);
                let vs = crate::ir::variable::value_size(nb, use_4state);
                let off = *comb_total as isize;
                *comb_total += vs;
                temp_reloc.push((from, off, vs));
                off
            };
            let stats = version_split::run(&mut unified, &mut alloc);
            let _ = before;
            version_split::accumulate(&stats);
            log::debug!(
                "version_split totals ({module_name}): {}",
                version_split::totals_line()
            );
        }
        unified
    };
    stage.mark("version_split");
    let (unified_sorted, passes_hint, linearized) = {
        let use_4state = context.config.use_4state;
        let comb_total = &mut context.comb_total_bytes;
        let mut alloc = |width: usize, from: isize| -> isize {
            let nb = crate::ir::variable::native_bytes(width);
            let vs = crate::ir::variable::value_size(nb, use_4state);
            let off = *comb_total as isize;
            *comb_total += vs;
            temp_reloc.push((from, off, vs));
            off
        };
        analyze_dependency_at(unified, &mut alloc, cut)?
    };
    stage.mark("analyze_dependency");
    let vsplit_temp_bytes = context.comb_total_bytes - temps_before;
    // No DCE/inlining: unified list includes internal child comb that would be incorrectly removed.
    let required_comb_passes =
        passes_hint.unwrap_or_else(|| compute_required_passes("comb", &unified_sorted));
    if passes_hint.is_some() && Diag::Pass.on() {
        log::info!(
            "pass_diag: exact hint {} passes (positional metric would give {})",
            required_comb_passes,
            compute_required_passes("comb", &unified_sorted)
        );
    }

    // A non-trivial SCC in the expanded dataflow view is either
    // structurally-cyclic-but-logically-false feedback (the multi-pass
    // settle resolves it) or duplicate BuiltStatements from an IR
    // assembly bug.  Under the positional metric the settled kind
    // always leaves a counted backward edge, so SCC + single-pass can
    // only be the duplicate bug.  Exact-hint paths and linearized orders are
    // exempt: either honours every edge at a finer grain than this view, so
    // it legitimately settles a false SCC in one pass; the test-local
    // `nontrivial_comb_scc == 0` assertions cover the historical duplicate
    // scenarios there.
    //
    // Skip the (heavy: Tarjan + per-stmt I/O scan) computation in
    // release-without-tests since the assert is a no-op there and the
    // field is only consumed by tests.
    let nontrivial_comb_scc = if cfg!(any(debug_assertions, test)) {
        compute_scc_stats(&unified_sorted).0
    } else {
        0
    };
    debug_assert!(
        nontrivial_comb_scc == 0 || passes_hint.is_some() || linearized || required_comb_passes > 1,
        "BuiltModule {:?}: {} nontrivial SCC(s) in unified_sorted but a \
         single-pass schedule — this indicates duplicate BuiltStatements \
         in the simulator IR.",
        module_name,
        nontrivial_comb_scc,
    );

    stage.mark("required_passes");
    let unified_sorted = dce_aggressive(unified_sorted);
    stage.mark("dce");

    // Dead Variable DCE: drop full-width `Assign`s whose dst has zero
    // consumers anywhere in this module's comb stmts and every
    // event stmt set.  Complements `dup_assign_dce` (which handles the
    // overwriting-store case) by killing writes that nobody reads in
    // the first place — typical residue of `comb_to_ff_hoist` leaving
    // the original comb-side Variable dead once the FF consumes the
    // hoisted expression.  `protect` is built by the caller (it
    // feeds the cache key too).  The union of every pass's dead
    // set is returned so a cache hit can re-apply it to another test's events.
    let mut dead_union: HashSet<VarOffset> = HashSet::default();
    let unified_sorted = if dead_var_dce::enabled() {
        let mut unified_sorted = unified_sorted;
        let flat = sir::flat_events(all_event_statements);
        let mut slices: Vec<&[sir::Statement]> = Vec::with_capacity(1 + flat.len());
        slices.push(unified_sorted.as_slice());
        for stmts in flat.values() {
            slices.push(stmts.as_slice());
        }
        let mut dead = dead_var_dce::collect_dead_closure(&slices, protect);
        for p in protect {
            dead.remove(p);
        }
        if !dead.is_empty() {
            let (rewritten, mut dropped) = dead_var_dce::apply_counting(unified_sorted, &dead);
            unified_sorted = rewritten;
            for stmts in all_event_statements.values_mut() {
                let taken = std::mem::take(stmts);
                let (new_stmts, d) = dead_var_dce::apply_counting(taken, &dead);
                *stmts = new_stmts;
                dropped += d;
            }
            dead_var_dce::apply_to_hier_events(all_event_statements, &dead);
            if Diag::DeadVar.on() {
                eprintln!(
                    "[DeadVarDce] module={} dead_set={} dropped_stmts={}",
                    module_name,
                    dead.len(),
                    dropped,
                );
            }
            dead_union.extend(dead);
        }
        unified_sorted
    } else {
        unified_sorted
    };

    // Comb fusion: fold single-reader comb defs into their reader's
    // expression.  Runs before the relayout so the freed storage is already unreferenced when the
    // schedule is built (it parks as a cold unit; DCE cannot see it earlier
    // because the def only loses its reader here).
    //
    // The cone reorder only serves the dataflow cells.  A module the
    // configuration or its pass count already rules out keeps the scheduled
    // order; the reorder never lowers the pass count, so this decides no
    // module that could still get cells.  The size threshold is not consulted:
    // it counts event statements, which the pipeline cache key does not pin.
    let cone_reorder = crate::ir::opt::dataflow::enabled()
        && crate::ir::opt::dataflow::decline_reason(&context.config, required_comb_passes)
            .is_none();
    stage.mark("dead_var_dce");
    // The passes below only read the events.
    let events_view = sir::flat_events(all_event_statements);
    let (unified_sorted, fused_offsets, copied) = if comb_fusion::enabled(context.config.use_4state)
    {
        let mut externals: HashSet<VarOffset> = protect.clone();
        if let Some(extra) = fusion_extra {
            externals.extend(extra.iter().copied());
        }
        comb_fusion::inline_single_readers(unified_sorted, &events_view, &externals)
    } else {
        (unified_sorted, Vec::new(), Vec::new())
    };

    stage.mark("fusion");

    // Cone reorder: cluster each qualifying module subtree into few
    // contiguous runs.  A dataflow node takes in whatever a sequential chain
    // spans, so laying each block's chain out contiguously is what keeps its
    // nodes small.  The reorder is a legal schedule of the same dependency
    // graph, so the relayout below stays valid.
    // Whether the reorder below kept every dataflow edge pointing the same
    // way, checked on the permutation itself: that is what decides whether an
    // exact one-pass hint still describes the order that actually runs.
    let mut cone_kept_edge_directions = false;
    let cone_inputs = cone_inputs.map(|ci| {
        ci.adopt_relocations(&temp_reloc);
        &*ci
    });
    let (unified_sorted, reordered) = match cone_inputs.filter(|_| cone_reorder) {
        Some(ci) => match cone_order::cone_order(&unified_sorted, ci) {
            Some(order) => {
                let mut new_of = vec![0usize; order.len()];
                for (new, &old) in order.iter().enumerate() {
                    new_of[old as usize] = new;
                }
                cone_kept_edge_directions = preserves_edge_directions(&unified_sorted, &new_of);
                let order: Vec<usize> = order.iter().map(|&oi| oi as usize).collect();
                let mut reordered = unified_sorted;
                permute_in_place(&mut reordered, &order);
                (reordered, true)
            }
            None => (unified_sorted, false),
        },
        None => (unified_sorted, false),
    };
    // An exact hint for the OLD order carries only if no edge changed
    // direction; otherwise re-take the positional metric, never lower.
    let required_comb_passes = if reordered {
        let repositioned = compute_required_passes("comb-after-cone-reorder", &unified_sorted);
        if owners::diag() {
            eprintln!(
                "[cone_order] passes: pre-reorder {required_comb_passes} positional {repositioned}"
            );
        }
        match passes_hint {
            Some(hint) if cone_kept_edge_directions => {
                if Diag::Pass.on() {
                    log::info!(
                        "pass_diag: reorder preserved every dataflow edge direction; \
                         keeping the exact hint of {hint} (positional would give {repositioned})"
                    );
                }
                hint
            }
            _ => required_comb_passes.max(repositioned),
        }
    } else {
        required_comb_passes
    };
    if required_comb_passes > 1 {
        log::info!("{module_name}: combinational logic settles in {required_comb_passes} passes");
    }
    let pass_witness = (required_comb_passes > 1).then(|| cache::MultiPass {
        linearized,
        participants: backward_edge_tokens(&unified_sorted),
    });

    stage.mark("cone_order");

    Ok(Ordered {
        stmts: unified_sorted,
        passes: required_comb_passes,
        multi_pass: pass_witness,
        nontrivial_scc: nontrivial_comb_scc,
        dead: dead_union.into_iter().collect(),
        fused: fused_offsets,
        copied,
        apart: 0,
        // Filled in by the caller, which owns the unfuse it ran before this.
        unfuse_bytes: 0,
        unfuse_reloc: Vec::new(),
        temp_bytes: vsplit_temp_bytes,
        temp_reloc,
    })
}

/// The rest of the comb pipeline: places the storage of `ordered`, whose
/// temporaries `context` and `cone_inputs` hold already.
pub(crate) fn lay_out_comb(
    context: &mut Context,
    ordered: Ordered,
    all_event_statements: &HashMap<Event, Vec<sir::Statement>>,
    layout_inputs: Option<&layout::LayoutInputs>,
    cone_inputs: Option<owners::OwnerInputs>,
    module_name: StrId,
) -> cache::CombPipeline {
    let mut stage = StageTimer::new(module_name);
    let events_view = sir::flat_events(all_event_statements);
    let mut unified_sorted = ordered.stmts;

    // Settle-order relayout: derive the storage
    // permutation from the final execution order and rewrite the comb
    // statements through it before compiling bakes their offsets in.  The
    // event statements are only READ here (rank + orphan detection, in the
    // old offset space); the caller replays the schedule on them and on
    // every other offset-bearing structure the pipeline does not own.
    let names = crate::ir::keep::last_build::Names::new(
        context.comb_reloc.iter().chain(&ordered.temp_reloc),
    );
    let layout = layout_inputs.and_then(|li| {
        layout::build_schedule(
            &li.meta_units,
            &unified_sorted,
            &events_view,
            &li.extra_offsets,
            // The live total, not the Conv-time one: version_split just
            // bump-allocated its rename temps above it, and they need units too.
            context.comb_total_bytes,
            (context.last.part("layout"), &names),
        )
        .map(Arc::new)
    });
    if let Some(sched) = layout.as_deref() {
        layout::apply_to_stmts(&mut unified_sorted, sched);
    }

    stage.mark("layout");

    let comb_stmts = Arc::new(unified_sorted);
    let comb_touched_offsets = Arc::new(collect_comb_touched_offsets(&comb_stmts));
    #[cfg(target_family = "wasm")]
    let localize_comb_ranges = Vec::new();
    #[cfg(not(target_family = "wasm"))]
    let localize_comb_ranges = if crate::backend::cell_locals::enabled() {
        dead_var_dce::localize_comb_ranges(&comb_stmts)
    } else {
        Vec::new()
    };
    cache::CombPipeline {
        cone_inputs: cone_inputs.map(|mut ci| {
            if let Some(sched) = layout.as_deref() {
                ci.relayout(sched);
            }
            Arc::new(ci)
        }),
        comb_touched_offsets,
        localize_comb_ranges,
        unfuse_comb_bytes: ordered.unfuse_bytes,
        unfuse_comb_reloc: ordered.unfuse_reloc,
        comb_stmts,
        required_comb_passes: ordered.passes,
        multi_pass: ordered.multi_pass,
        dead_offsets: ordered.dead,
        // Fused (retired) offsets in the FINAL storage space: the checker
        // compares element addresses derived from the replayed meta, so a
        // pre-layout offset would name the wrong storage.
        fused_offsets: match layout.as_deref() {
            Some(sched) => ordered.fused.iter().map(|&o| sched.translate(o)).collect(),
            None => ordered.fused,
        },
        layout,
        nontrivial_comb_scc: ordered.nontrivial_scc,
        vsplit_temp_bytes: ordered.temp_bytes,
        master_cone: Default::default(),
        layout_meta: Default::default(),
    }
}

/// Every variable offset the settled comb list can touch, as a SUPERSET.
///
/// Consumed by the testbench's comb-dirty filter: a testbench statement that
/// writes nothing in here cannot change what the next comb evaluation reads,
/// so it does not have to invalidate the comb.
///
/// This deliberately does NOT reuse `sir::Statement::gather_variable_offsets`
/// at block level. That one is tuned for dependency analysis and drops a
/// `TemplateCall`'s FF offsets, which it is right to drop there and wrong to
/// drop here. So the walk is done here, unioning inputs and outputs alike —
/// over-approximating costs only a missed optimization, under-approximating
/// would silently skip a required settle, leaving a stale comb value to be
/// read as settled.
pub(crate) fn collect_comb_touched_offsets(stmts: &[sir::Statement]) -> HashSet<VarOffset> {
    let mut acc = HashSet::default();
    walk_touched_offsets(stmts, &mut acc);
    acc
}

fn walk_touched_offsets(stmts: &[sir::Statement], acc: &mut HashSet<VarOffset>) {
    fn walk(stmts: &[sir::Statement], acc: &mut HashSet<VarOffset>) {
        let mut ins: Vec<VarOffset> = Vec::new();
        let mut outs: Vec<VarOffset> = Vec::new();
        for s in stmts {
            match s {
                sir::Statement::SequentialBlock(body) | sir::Statement::Gated(_, body) => {
                    walk(body, acc)
                }
                sir::Statement::If(x) => {
                    if let Some(cond) = &x.cond {
                        cond.gather_variable_offsets(&mut ins);
                    }
                    walk(&x.true_side, acc);
                    walk(&x.false_side, acc);
                }
                sir::Statement::Case(x) => {
                    for arm in &x.arms {
                        arm.cond.gather_variable_offsets(&mut ins);
                        walk(&arm.body, acc);
                    }
                    walk(&x.default, acc);
                }
                sir::Statement::For(x) => {
                    // Written on every pass, so it belongs in the set even
                    // when the body does not read it.
                    acc.insert(x.var_offset);
                    for e in x.range.dynamic_bounds() {
                        e.gather_variable_offsets(&mut ins);
                    }
                    walk(&x.body, acc);
                }
                sir::Statement::TemplateCall(x) => {
                    acc.extend(x.input_offsets.iter().copied());
                    acc.extend(x.output_offsets.iter().copied());
                    let (stmts, ff_delta, comb_delta) = x.unshifted_originals();
                    if ff_delta == 0 && comb_delta == 0 {
                        walk(stmts, acc);
                    } else {
                        let mut inner = HashSet::default();
                        walk(stmts, &mut inner);
                        acc.extend(inner.into_iter().map(|o| o.adjust(ff_delta, comb_delta)));
                    }
                }
                other => other.gather_variable_offsets(&mut ins, &mut outs),
            }
            acc.extend(ins.drain(..));
            acc.extend(outs.drain(..));
        }
    }
    walk(stmts, acc);
}

/// What the comb is ordered and laid out by besides its statements.
struct Inputs {
    /// Fields `field_unfuse` leaves alone, see `unfuse_blocklist`.
    unfuse_blocklist: HashSet<isize>,
    /// Offsets that must survive the dead-variable elimination.
    dce_protect: HashSet<VarOffset>,
    /// Offsets referenced outside any statement list: the relayout must not
    /// treat them as dead space, nor the fusion inline the defs they read.
    /// The unfused field defs join once that pass has run.
    extra: Option<Vec<VarOffset>>,
    meta_units: Option<Vec<(isize, isize)>>,
    /// The owner tables are the input of the cone reorder, the dataflow
    /// plan and the event gates; event writes that cannot be bounded
    /// decline all three.
    event_writes_bounded: bool,
    /// Where the unfuse allocator starts; a hit reserves the same span.
    comb_total: usize,
}

impl Inputs {
    fn new(
        context: &Context,
        src: &air::Module,
        module: &Converted,
        events: &HashMap<Event, Vec<sir::Statement>>,
    ) -> Self {
        let use_4state = context.config.use_4state;
        let test_storage = module.test_storage();
        let unfuse_blocklist = match field_unfuse::enabled(use_4state) {
            true => unfuse_blocklist(module, &test_storage),
            false => HashSet::default(),
        };
        let dce_protect = match dead_var_dce::enabled() {
            true => dce_protect(src, module, &test_storage),
            false => HashSet::default(),
        };
        let extra: Option<Vec<VarOffset>> = if layout::enabled(context.config.use_4state)
            || comb_fusion::enabled(context.config.use_4state)
        {
            let mut extra_offsets: Vec<VarOffset> =
                Vec::with_capacity(module.clock_candidates.len());
            for (_, off, _, _, _) in &module.clock_candidates {
                extra_offsets.push(*off);
            }
            extra_offsets.extend(module.component_reads());
            let from = extra_offsets.len();
            extra_offsets.extend(test_storage);
            // The pipeline key hashes the list.
            extra_offsets[from..].sort_unstable_by_key(|x| (x.is_ff(), x.raw()));
            Some(extra_offsets)
        } else {
            None
        };
        let meta_units: Option<Vec<(isize, isize)>> = if layout::enabled(context.config.use_4state)
        {
            let mut meta_units: Vec<(isize, isize)> = Vec::new();
            layout::collect_meta_units_map(
                &module.variable_meta,
                context.config.use_4state,
                &mut meta_units,
            );
            for child in &module.children {
                layout::collect_meta_units_tree(child, context.config.use_4state, &mut meta_units);
            }
            // The maps iterate in their insertion order, which differs
            // between tests sharing a DUT; the key must not.
            meta_units.sort_unstable();
            Some(meta_units)
        } else {
            None
        };
        Self {
            unfuse_blocklist,
            dce_protect,
            extra,
            meta_units,
            event_writes_bounded: collect_event_written_comb(events).is_some(),
            comb_total: context.comb_total_bytes,
        }
    }

    /// Fusion and relayout rewrite offsets, so their inputs must flavor
    /// the key: a shared base key would serve cached statements that
    /// address a different comb layout.
    fn key(
        &self,
        context: &Context,
        unified_fp: u128,
        events: &HashMap<Event, Vec<sir::Statement>>,
    ) -> u128 {
        // Pins the pass by its inputs; the statements go in through `unified_fp`.
        let unfuse_inputs_digest: u128 = if field_unfuse::enabled(context.config.use_4state) {
            use std::collections::hash_map::DefaultHasher;
            use std::hash::{Hash, Hasher};
            let mut offs: Vec<isize> = self.unfuse_blocklist.iter().copied().collect();
            offs.sort_unstable();
            let mut h = DefaultHasher::new();
            offs.hash(&mut h);
            context.comb_total_bytes.hash(&mut h);
            field_unfuse::event_census_digest(events).hash(&mut h);
            // The high bit keeps an enabled pass apart from the 0 of a disabled one.
            u128::from(h.finish()) | (1u128 << 64)
        } else {
            0
        };

        let base = comb_pipeline_key(unified_fp, unfuse_inputs_digest, events, &self.dce_protect);
        if self.meta_units.is_some()
            || comb_fusion::enabled(context.config.use_4state)
            || self.event_writes_bounded
        {
            use std::collections::hash_map::DefaultHasher;
            use std::hash::{Hash, Hasher};
            let mut h = DefaultHasher::new();
            comb_fusion::enabled(context.config.use_4state).hash(&mut h);
            self.event_writes_bounded.hash(&mut h);
            if let Some(extra) = &self.extra {
                extra.hash(&mut h);
            }
            if let Some(units) = &self.meta_units {
                units.hash(&mut h);
                self.comb_total.hash(&mut h);
            }
            base ^ (h.finish() as u128)
        } else {
            base
        }
    }

    /// Orders, cleans up and lays out `unified`.
    fn run(
        mut self,
        context: &mut Context,
        src: &air::Module,
        module: &mut Converted,
        mut unified: Vec<sir::Statement>,
        stage: &mut StageTimer,
    ) -> Result<CombPipeline, SimulatorError> {
        let hier_names =
            (crate::ir::hier::diag() && !module.hier_instances.is_empty()).then(|| {
                build_offset_path_map(&ModuleVariableMeta {
                    name: src.name,
                    hierarchy: Vec::new(),
                    is_test: module.is_test,
                    variable_meta: module.variable_meta.clone(),
                    children: Arc::new(module.children.clone()),
                    nodump: false,
                })
            });
        crate::ir::hier::inject(
            context,
            &mut unified,
            &module.hier_instances,
            hier_names.as_ref(),
        );
        stage.mark("templates");
        #[cfg(not(target_family = "wasm"))]
        let order_key = ordered::key(context, &unified, self.comb_total);
        #[cfg(not(target_family = "wasm"))]
        let left = order_key.and_then(|key| {
            let events = sir::flat_events(&module.events);
            let outside = ordered::Outside::new(
                &events,
                &self.dce_protect,
                self.extra.as_deref().unwrap_or_default(),
                &self.unfuse_blocklist,
            );
            let left = ordered::load(context, key, &unified, &outside, src.name);
            if let Err(why) = &left {
                log::debug!("{}: ordered anew: {why}", src.name);
            }
            let (left, patched) = left.ok()?;
            if patched {
                ordered::save(context, key, &unified, &left, self.comb_total);
            }
            Some(left)
        });
        #[cfg(target_family = "wasm")]
        let left: Option<ordered::Ordered> = None;
        stage.mark("last order");

        let owner_inputs = |context: &Context| {
            let mut inputs = owners::build_inputs(
                &src.name.to_string(),
                &module.variable_meta,
                &module.children,
                &context.comb_reloc,
                context.config.use_4state,
            );
            inputs.last = context.last.part("cells");
            inputs
        };
        // Unfused field defs stay materialized: letting the fusion
        // fold them too costs more run time than it saves.
        let with_fields = |reloc: &[(isize, isize, usize)]| {
            let mut all = self.extra.clone()?;
            all.extend(reloc.iter().map(|r| VarOffset::Comb(r.1)));
            Some(all)
        };
        let (ordered, cone_inputs) = if let Some(ordered) = left {
            drop_dead_stores(&mut module.events, &ordered.dead);
            context.comb_total_bytes += ordered.unfuse_bytes + ordered.temp_bytes;
            context.comb_reloc.extend(&ordered.unfuse_reloc);
            let mut cone_inputs = self.event_writes_bounded.then(|| owner_inputs(context));
            if let Some(inputs) = &mut cone_inputs {
                inputs.adopt_relocations(&ordered.temp_reloc);
            }
            (ordered, cone_inputs)
        } else {
            #[cfg(not(target_family = "wasm"))]
            let given = order_key.map(|key| (key, unified.clone()));
            let reloc_before = context.comb_reloc.len();
            if field_unfuse::enabled(context.config.use_4state) {
                let use_4state = context.config.use_4state;
                let context = &mut *context;
                let comb_total = &mut context.comb_total_bytes;
                let mut alloc = |width: usize| -> isize {
                    let nb = crate::ir::variable::native_bytes(width);
                    let off = *comb_total as isize;
                    *comb_total += crate::ir::variable::value_size(nb, use_4state);
                    off
                };
                let events = sir::flat_events(&module.events);
                let stats = field_unfuse::run(
                    &mut unified,
                    &events,
                    &self.unfuse_blocklist,
                    &mut alloc,
                    &mut context.comb_reloc,
                    use_4state,
                );
                log::debug!("field_unfuse ({}): {stats:?}", src.name);
            }
            let unfuse_bytes = context.comb_total_bytes - self.comb_total;
            let unfuse_reloc = context.comb_reloc[reloc_before..].to_vec();
            let mut cone_inputs = self.event_writes_bounded.then(|| owner_inputs(context));
            stage.mark("unfuse");
            #[cfg(all(test, not(target_family = "wasm")))]
            let made = unified.clone();
            let mut ordered = order_comb(
                context,
                unified,
                &mut module.events,
                &self.dce_protect,
                with_fields(&unfuse_reloc).as_deref(),
                cone_inputs.as_mut(),
                false,
                src.name,
            )?;
            ordered.unfuse_bytes = unfuse_bytes;
            ordered.unfuse_reloc = unfuse_reloc;
            #[cfg(all(test, not(target_family = "wasm")))]
            let ordered = ordered::round_trip(made, ordered);
            #[cfg(not(target_family = "wasm"))]
            if let Some((key, given)) = given {
                ordered::save(context, key, &given, &ordered, self.comb_total);
            }
            (ordered, cone_inputs)
        };
        stage.mark("order");

        let layout_inputs = self
            .meta_units
            .take()
            .map(|meta_units| layout::LayoutInputs {
                meta_units,
                extra_offsets: with_fields(&ordered.unfuse_reloc).unwrap_or_default(),
            });
        Ok(lay_out_comb(
            context,
            ordered,
            &module.events,
            layout_inputs.as_ref(),
            cone_inputs,
            src.name,
        ))
    }
}

/// Offsets the statement census cannot see: the testbench-facing top-level
/// surface (`Simulator::set`/`get`, wavedrom), external component connects,
/// derived-clock candidates, and storage whose initial value is not zero (a
/// split field starts at zero, so a conditionally-written non-zero-initial
/// field would read differently before its first write).
fn unfuse_blocklist(module: &Converted, test_storage: &HashSet<VarOffset>) -> HashSet<isize> {
    let mut blocklist: HashSet<isize> = HashSet::default();
    let note_meta =
        |vars: &HashMap<VarId, VariableMeta>, top: bool, blocklist: &mut HashSet<isize>| {
            for meta in vars.values() {
                let nonzero_init = meta.initial_values.iter().any(|v| !v.is_zero());
                if !(top || nonzero_init) {
                    continue;
                }
                for el in &meta.elements {
                    if let VarOffset::Comb(o) = el.current {
                        blocklist.insert(o);
                    }
                }
            }
        };
    note_meta(&module.variable_meta, true, &mut blocklist);
    let mut stack: Vec<&ModuleVariableMeta> = module.children.iter().collect();
    while let Some(m) = stack.pop() {
        note_meta(&m.variable_meta, false, &mut blocklist);
        stack.extend(m.children.iter());
    }
    for (_, off, _, _, _) in &module.clock_candidates {
        if let VarOffset::Comb(o) = off {
            blocklist.insert(*o);
        }
    }
    for o in module.component_reads() {
        blocklist.insert(o.raw());
    }
    blocklist.extend(test_storage.iter().filter(|x| !x.is_ff()).map(|x| x.raw()));
    blocklist
}

/// Offsets that must survive the dead-variable elimination.
///
/// `comb_to_ff_hoist` only rewrites `VarKind::Let`, so the dead residue it
/// targets is always Let-kind; user `var`s and ports may have no in-module
/// reader yet be live externally (parent port wiring, or `Simulator::get_var`
/// from a harness), and clock-typed lets (derived clocks) are read only
/// through `always_ff` sensitivity: both are kept.
fn dce_protect(
    src: &air::Module,
    module: &Converted,
    test_storage: &HashSet<VarOffset>,
) -> HashSet<VarOffset> {
    use veryl_analyzer::ir::VarKind;
    let mut protect: HashSet<VarOffset> = HashSet::default();
    for (vid, var) in &src.variables {
        let is_let = matches!(var.kind, VarKind::Let);
        let is_clock = var.r#type.is_clock();
        if is_let && !is_clock {
            continue;
        }
        if let Some(meta) = module.variable_meta.get(vid) {
            for elem in &meta.elements {
                protect.insert(elem.current);
            }
        }
    }
    // Child-instance clock vars: only reader is `always_ff` sensitivity
    // (invisible to DCE); dropping the writer freezes the clock.
    for (_, off, _, _, _) in &module.clock_candidates {
        protect.insert(*off);
    }
    // Component input connections read these offsets but appear in no
    // statement list.
    protect.extend(module.component_reads());
    protect.extend(test_storage.iter().copied());
    protect
}

/// The comb of `module` ordered and laid out, with the key it is known by:
/// memoised across tests that share a DUT (see `comb_pipeline_cache`).
/// `module` follows the layout.
pub(crate) fn build(
    context: &mut Context,
    src: &air::Module,
    module: &mut Converted,
    stage: &mut StageTimer,
) -> Result<(u128, Arc<CombPipeline>), SimulatorError> {
    let unified = std::mem::take(&mut module.comb);
    // See `comb_pipeline_key` for why this pins the pipeline's input.
    let use_4state = context.config.use_4state;
    let unified_fp = crate::ir::comb::cache::comb_list_fingerprint(use_4state, &unified, 0)
        ^ crate::ir::hier::fingerprint(&module.hier_instances);
    // Laying every template instance out copies the whole design's event
    // statements, so the readers share one copy.
    let events = sir::flat_events(&module.events);
    let inputs = Inputs::new(context, src, module, &events);
    let key = inputs.key(context, unified_fp, &events);
    drop(events);
    stage.mark("pipeline key");
    let claimed = context
        .comb_cache
        .try_get_or_claim(key, context.config.dut_reuse);
    let comb: Arc<CombPipeline> = match claimed {
        cache::Outcome::Hit(cached) => {
            // The pipeline (incl. the in-place event DCE) did not run for
            // this test; reproduce the dead-var drop on its events.
            drop_dead_stores(&mut module.events, &cached.dead_offsets);
            // ...nor did field unfuse or the version-split pass, whose
            // storage the cached statements address.  A key match implies
            // the same layout, so reserving the same spans puts them back
            // where the compiled code expects them.
            context.comb_total_bytes += cached.unfuse_comb_bytes;
            context
                .comb_reloc
                .extend(cached.unfuse_comb_reloc.iter().copied());
            context.comb_total_bytes += cached.vsplit_temp_bytes;
            cached
        }
        // Compute (single-flight claim) or Disabled (reuse off).
        other => {
            let result = inputs.run(context, src, module, unified.into_vec(), stage)?;
            match other {
                // Compute holds the claim its peers are blocked on, so their
                // cores are free; Disabled blocks nobody.
                cache::Outcome::Compute(guard) => guard.store(result),
                _ => Arc::new(result),
            }
        }
    };
    stage.mark("pipeline");
    follow_layout(context, module, &comb);
    Ok((key, comb))
}

/// Moves what the pipeline does not own along with the relayout: the event
/// statements, the variable meta tree (testbench handles, derived clocks,
/// localize blocklist and buffer fill all read it), the derived-clock
/// candidates and the external connects.  `comb_total_bytes` advances to the
/// layout's end so later comb allocations stay clear of the packed region.
fn follow_layout(context: &mut Context, module: &mut Converted, comb: &CombPipeline) {
    if let Some(sched) = comb.layout.clone() {
        for stmts in module.events.values_mut() {
            if stmts
                .iter()
                .any(|s| matches!(s, sir::Statement::HierEvents(_)))
            {
                let taken = std::mem::take(stmts);
                for s in taken {
                    match s {
                        sir::Statement::HierEvents(mut h) => {
                            if layout::shift_hier_events(&mut h, &sched) {
                                stmts.push(sir::Statement::HierEvents(h));
                            } else {
                                stmts.extend(h.expand());
                            }
                        }
                        other => stmts.push(other),
                    }
                }
            }
            layout::apply_to_stmts(stmts, &sched);
        }
        layout::translate_meta_map(&mut module.variable_meta, &sched);
        let mut memo = comb.layout_meta.lock().unwrap();
        layout::prune_meta_memo(&mut memo);
        for child in &mut module.children {
            layout::translate_meta_shared(child, &sched, &mut memo);
        }
        for (_, off, _, _, _) in &mut module.clock_candidates {
            *off = sched.translate_off(*off);
        }
        for reset in &mut module.reset_nets {
            reset.offset = sched.translate_off(reset.offset);
        }
        layout::translate_meta_map(&mut module.tb_variables, &sched);
        for external in &mut module.components {
            for connect in &mut external.connects {
                connect.expr.remap_offsets_with(&|o| sched.translate_off(o));
                if let Some(output) = &mut connect.output {
                    output.offset = sched.translate_off(output.offset);
                }
            }
        }
        if sched.buffer_end > context.comb_total_bytes {
            context.comb_total_bytes = sched.buffer_end;
        }
    }
}
