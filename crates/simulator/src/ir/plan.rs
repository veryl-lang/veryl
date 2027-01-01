//! What runs when: the clocks and resets, the gates of the events and the
//! cells of the settle.

pub mod derived_clock;
pub(crate) mod inst_layout;
pub(crate) mod planned;
pub(crate) mod site_table;

use crate::ir::analysis::event_access::{
    EventAccess, collect_event_access, event_comb_write_offsets,
};
use crate::ir::analysis::reset::{
    collect_reset_offsets, collect_reset_offsets_recursive, merge_reset_dispatch,
    resolved_reset_kind,
};
use crate::ir::comb::cache::CombPipeline;
use crate::ir::comb::order::passes::{check_multi_pass, trace_scc_cycles};
use crate::ir::convert::Converted;
use crate::ir::convert::context::Context;
use crate::ir::opt::dataflow::{DataflowPlan, GateReads};
use crate::ir::plan::derived_clock::{
    DerivedClockSchedule, EdgeCandidate, build_schedule as build_derived_clock_schedule,
};
use crate::ir::plan::inst_layout::InstLayout;
#[cfg(not(target_family = "wasm"))]
use crate::ir::plan::planned::PlannedCells;
use crate::ir::plan::planned::{LocalizeInfo, Planned, PlannedCone};
use crate::ir::plan::site_table::{SiteInfo, SiteKind, SiteTable};
use crate::ir::stage_time::StageTimer;
use crate::ir::variable::{ModuleVariableMeta, VarOffset, VariableMeta, value_size};
use crate::ir::{Event, VarId, sir};
use crate::simulator_error::SimulatorError;
use crate::switches::Diag;
use crate::{HashMap, HashSet};
use std::sync::Arc;
use veryl_analyzer::ir as air;
use veryl_parser::resource_table::StrId;

/// What each event stores and reads.
struct EventIo {
    comb_writes: HashMap<Event, Option<Vec<(isize, isize)>>>,
    access: HashMap<Event, Option<EventAccess>>,
    /// Only events on threads need their access.
    on_threads: bool,
    use_4state: bool,
}

impl EventIo {
    fn new(use_4state: bool) -> Self {
        Self {
            comb_writes: HashMap::default(),
            access: HashMap::default(),
            on_threads: crate::sim_threads::threads() >= 2 || cfg!(test),
            use_4state,
        }
    }

    fn note(&mut self, event: &Event, stmts: &[sir::Statement]) {
        let flat = sir::flat_stmts(stmts);
        // An initial or final block stores into FF slots directly
        // (`make_ff_stores_direct`), so no log commit marks the readers.
        let direct_ff_store = (event.is_initial() || *event == Event::Final)
            && flat.iter().any(sir::Statement::writes_ff);
        let writes = match direct_ff_store {
            true => None,
            false => event_comb_write_offsets(&flat),
        };
        self.comb_writes.insert(event.clone(), writes);
        if self.on_threads {
            let access = collect_event_access(&flat, self.use_4state);
            self.access.insert(event.clone(), access);
        }
    }
}

/// The clock and reset nets of a design, by storage.
#[derive(Default)]
struct EdgeNets {
    /// Those the settle may make an edge of.
    clocks: Vec<EdgeCandidate>,
    /// Clocks the simulator drives.
    inputs: HashMap<VarOffset, VarId>,
    negedge_inputs: HashSet<VarId>,
    resets: HashMap<VarOffset, (VarId, air::TypeKind)>,
}

impl EdgeNets {
    /// Looks at both the top module's own clock vars and any bubbled up from
    /// child instances: without the nested ones, a testbench top whose DUT
    /// contains a gated clock would never fire its `always_ff`.
    fn new(
        context: &Context,
        src: &air::Module,
        module: &mut Converted,
        edge_ids: &HashMap<(VarId, u32), VarId>,
    ) -> Self {
        let has_any_edge_var = src
            .variables
            .values()
            .any(|v| v.r#type.is_clock() || v.r#type.is_reset())
            || !module.clock_candidates.is_empty()
            || !module.reset_nets.is_empty();
        if !has_any_edge_var {
            return Self::default();
        }
        // O(V+P) port lookup via HashSet.
        let port_var_set: crate::HashSet<VarId> = src.ports.values().copied().collect();
        let edge_id = |vid: &VarId, elem: usize| -> VarId {
            edge_ids.get(&(*vid, elem as u32)).copied().unwrap_or(*vid)
        };
        let mut dc_vars: Vec<crate::ir::EdgeCandidate> = src
            .variables
            .iter()
            .filter(|(vid, var)| var.r#type.is_clock() && !port_var_set.contains(*vid))
            .filter_map(|(vid, var)| Some((vid, var, module.variable_meta.get(vid)?)))
            .flat_map(|(vid, var, meta)| {
                let negedge = matches!(var.r#type.kind, air::TypeKind::ClockNegedge);
                meta.elements.iter().enumerate().map(move |(i, elem)| {
                    (
                        edge_id(vid, i),
                        elem.current,
                        elem.native_bytes,
                        None,
                        negedge,
                    )
                })
            })
            .collect();
        // The top module's own async resets, for the same reason the
        // child ones are candidates: nothing else generates their
        // assertion edge.  Only those an `always_ff` actually resets
        // on — a reset with no `if_reset` has nothing to fire.
        for (vid, var) in &src.variables {
            if !var.r#type.is_reset() || port_var_set.contains(vid) {
                continue;
            }
            let Some(meta) = module.variable_meta.get(vid) else {
                continue;
            };
            let mut reset_kind = None;
            for (i, elem) in meta.elements.iter().enumerate() {
                let id = edge_id(vid, i);
                if !module.events.contains_key(&Event::reset(id)) {
                    continue;
                }
                let (active_low, is_async) = *reset_kind.get_or_insert_with(|| {
                    resolved_reset_kind(
                        &var.r#type.kind,
                        module.inst_reset_kinds.get(vid).copied().flatten(),
                        &context.config,
                    )
                });
                if is_async {
                    dc_vars.push((id, elem.current, elem.native_bytes, Some(active_low), false));
                }
            }
        }
        // Nested candidates already carry absolute (parent-rebased)
        // offsets and exclude child ports.  Dedup by (var_id, offset)
        // so a clock-typed input port re-exported through aliasing
        // can't be added twice.
        let mut seen: crate::HashSet<(VarId, VarOffset)> =
            dc_vars.iter().map(|(v, o, _, _, _)| (*v, *o)).collect();
        for (vid, off, nb, polarity, negedge) in module.clock_candidates.drain(..) {
            if seen.insert((vid, off)) {
                dc_vars.push((vid, off, nb, polarity, negedge));
            }
        }
        // "Input clock" candidates: top-module clock-typed variables
        // whose value the simulator needs to drive directly so the
        // gated-clock expression sees a rising edge.  Historically
        // restricted to input ports, but testbench tops drive the
        // clock through `inst clk: $tb::clock_gen` (a non-port inst
        // output that's still a clock-typed top-level var), so
        // collect every clock-typed top var that has a backing
        // storage entry — `set_input_clock_bit` only walks the
        // top-level `module_variables.variables` map.
        let mut pc_offsets: HashMap<VarOffset, VarId> = HashMap::default();
        let mut negedge_inputs: crate::HashSet<VarId> = crate::HashSet::default();
        for (vid, var) in &src.variables {
            if !var.r#type.is_clock() {
                continue;
            }
            let negedge = matches!(var.r#type.kind, air::TypeKind::ClockNegedge);
            if let Some(meta) = module.variable_meta.get(vid) {
                for (i, elem) in meta.elements.iter().enumerate() {
                    pc_offsets.insert(elem.current, edge_id(vid, i));
                    if negedge {
                        negedge_inputs.insert(edge_id(vid, i));
                    }
                }
            }
        }
        // A nested test module's clock is driven the same way.
        for (id, meta) in &module.tb_variables {
            if meta.r#type.is_clock()
                && let Some(elem) = meta.elements.first()
            {
                pc_offsets.insert(elem.current, *id);
                if matches!(meta.r#type.kind, air::TypeKind::ClockNegedge) {
                    negedge_inputs.insert(*id);
                }
            }
        }
        // Resolve reset copies across the flattened testbench by storage.
        let mut reset_offsets: HashMap<VarOffset, (VarId, air::TypeKind)> =
            std::mem::take(&mut module.reset_nets)
                .into_iter()
                .map(|net| (net.offset, (net.id, net.kind)))
                .collect();
        if !module.components.is_empty() {
            for (vid, var) in &src.variables {
                if var.r#type.is_reset()
                    && let Some(meta) = module.variable_meta.get(vid)
                {
                    for (i, elem) in meta.elements.iter().enumerate() {
                        reset_offsets
                            .insert(elem.current, (edge_id(vid, i), var.r#type.kind.clone()));
                    }
                }
            }
        }
        Self {
            clocks: dc_vars,
            inputs: pc_offsets,
            negedge_inputs,
            resets: reset_offsets,
        }
    }
}

/// The plan of cells made before under a key, if there is one.
pub(crate) type KnownPlan<'a> = &'a mut dyn FnMut(u128) -> Option<Arc<DataflowPlan>>;

/// Plans `module` around its ordered `comb`, known by `key`.
pub(crate) fn plan(
    context: &mut Context,
    src: &air::Module,
    mut module: Converted,
    #[cfg_attr(target_family = "wasm", allow(unused_variables))] key: u128,
    comb: &CombPipeline,
    #[cfg_attr(target_family = "wasm", allow(unused_variables))] known: KnownPlan,
    stage: &mut StageTimer,
) -> Result<Planned, SimulatorError> {
    // Everything below here is logic storage; the gate state appended
    // past it mutates as bookkeeping, which the event validator excludes
    // from its comparison.
    let gate_state_base = context.comb_total_bytes as u32;
    // `comb_stmts` is shared read-only downstream (Arc, no deep clone).
    // Checked on every build, not when the pipeline ran: a cached
    // pipeline may have been built under another configuration.
    if let Some(multi) = &comb.multi_pass {
        check_multi_pass(context, src, multi, comb.required_comb_passes)?;
    }
    let comb_stmts = Arc::clone(&comb.comb_stmts);
    let required_comb_passes = comb.required_comb_passes;
    let hier_shared_blocks = comb_stmts
        .iter()
        .filter(|s| matches!(s, sir::Statement::TemplateCall(_)))
        .count();
    let has_hier_cells = hier_shared_blocks > 0;
    // Numbering the partitions below writes them into the blocks.
    let mut hier_blocks = if has_hier_cells {
        comb_stmts.to_vec()
    } else {
        Vec::new()
    };
    // Every template instance is a partition of the dataflow dirty buffer.
    // A wasm build has no dataflow settle to give the partitions to.
    #[cfg_attr(target_family = "wasm", allow(unused_variables))]
    let (hier_partitions, hier_partition_index) =
        crate::ir::hier::cells::assign_partitions(&mut hier_blocks);
    let nontrivial_comb_scc = comb.nontrivial_comb_scc;

    let rtl_driven = match module.components.is_empty() {
        true => HashSet::default(),
        false => rtl_driven(&module, &comb_stmts),
    };

    // Build FF write site_table from the event statements.
    // Walks all events before compiling consumes them; FF writes only
    // appear inside event scopes (always_ff blocks).
    // The event readers up to the reset-dispatch fusion share one layout of
    // the template instances.
    let flat_event_view = sir::flat_events(&module.events);
    let mut site_table = SiteTable::new();
    for stmts in flat_event_view.values() {
        site_table.extend_from_sir(stmts);
    }

    if Diag::SiteTable.on() {
        eprintln!(
            "[site_table_diag] module={:?} sites={}",
            src.name,
            site_table.len(),
        );
    }
    #[cfg(target_family = "wasm")]
    let localize_info: Option<LocalizeInfo> = None;
    #[cfg(not(target_family = "wasm"))]
    let localize_info = crate::backend::cell_locals::enabled()
        .then(|| localize_info(src, &module, &flat_event_view, comb));
    drop(flat_event_view);
    multi_write_diag(src, &module, &site_table);

    fuse_resets(&mut module);
    let edge_ids = split_edge_arrays(context, src, &mut module);
    let comb_touched_offsets = Arc::clone(&comb.comb_touched_offsets);
    let tb_private = tb_private_offsets(&module.variable_meta, &comb_touched_offsets);
    let mut io = EventIo::new(context.config.use_4state);
    for (event, stmts) in &module.events {
        io.note(event, stmts);
    }
    let nets = EdgeNets::new(context, src, &mut module, &edge_ids);

    let module_variable_meta = ModuleVariableMeta {
        name: src.name,
        hierarchy: vec![],
        is_test: module.is_test,
        variable_meta: module.variable_meta,
        children: Arc::new(module.children),
        nodump: false,
    };

    let inst_layout = InstLayout::build_from_top(&module_variable_meta);
    debug_assert!(
        inst_layout.ranges_disjoint(),
        "inst_layout: top-level Inst FF ranges overlap (module={:?})",
        src.name,
    );
    if Diag::InstLayout.on() {
        eprintln!(
            "[inst_layout_diag] module={:?} insts={} disjoint={}",
            src.name,
            inst_layout.len(),
            inst_layout.ranges_disjoint(),
        );
        for r in &inst_layout.ranges {
            eprintln!(
                "  inst={:?} ff_range=[{}..{}) bytes={}",
                r.name,
                r.ff_start,
                r.ff_end,
                r.ff_end - r.ff_start,
            );
        }
    }

    if Diag::SccTrace.on() {
        trace_scc_cycles(&comb_stmts, &module_variable_meta);
    }

    let mut derived_clock_schedule = if nets.clocks.is_empty() {
        DerivedClockSchedule::default()
    } else {
        build_derived_clock_schedule(
            &nets.clocks,
            &comb_stmts,
            &nets.inputs,
            &nets.negedge_inputs,
        )
    };
    let master_cone = master_cone(
        &derived_clock_schedule,
        &nets.inputs,
        comb,
        &hier_partition_index,
    );
    merge_copies(
        &mut derived_clock_schedule,
        &nets,
        &module.tb_events,
        &mut module.events,
        &mut io,
        &comb_stmts,
    );

    stage.mark("pre-event");
    let planes = value_size(1, context.config.use_4state);
    #[cfg_attr(target_family = "wasm", allow(unused_mut, unused_variables))]
    let (mut gate_numbers, mut gate_reads) = match crate::ir::opt::statement_gate::enabled() {
        true => crate::ir::opt::statement_gate::plan(&mut module.events, &comb_stmts, planes),
        false => Default::default(),
    };
    watch_nets(&mut derived_clock_schedule, &mut gate_reads, planes);
    stage.mark("event_gate");
    // A gate compares comb bytes its event may never name, so a register
    // would leave it a stale buffer. Per byte: ranges are scanned linearly.
    #[cfg_attr(target_family = "wasm", allow(unused_variables))]
    let localize_info = localize_info.map(|(mut block, ranges)| {
        for g in &gate_reads {
            for &(a, b) in &g.comb {
                block.extend((a..b).map(|o| o as isize));
            }
        }
        // A watched reset may be a net no event reads: the source of a
        // chain of reset copies.
        for r in &derived_clock_schedule.resets {
            if !r.current_offset.is_ff() {
                block.insert(r.current_offset.raw());
            }
        }
        (block, ranges)
    });

    if crate::ir::opt::dataflow::enabled() && crate::ir::opt::dataflow::diag() {
        eprintln!(
            "[dataflow] module {}: 4state={} passes={} cone_inputs={}",
            src.name,
            context.config.use_4state,
            comb.required_comb_passes,
            comb.cone_inputs.is_some()
        );
    }
    #[cfg(not(target_family = "wasm"))]
    let cells = plan_cells(
        context,
        key,
        comb,
        localize_info,
        gate_reads,
        &hier_partitions,
        known,
    );
    #[cfg(not(target_family = "wasm"))]
    if cells.whole() {
        gate_numbers.clear();
    }
    let planned = Planned {
        name: src.name,
        token: src.token,
        ports: src.ports.clone(),
        ff_bytes: context.ff_total_bytes,
        comb_bytes: context.comb_total_bytes,
        module_variable_meta,
        events: module.events,
        tb_private,
        comb_stmts,
        hier_blocks: has_hier_cells.then_some(hier_blocks),
        templates: crate::ir::hier::cells::templates(&hier_partitions),
        #[cfg(not(target_family = "wasm"))]
        cells,
        required_comb_passes,
        site_table,
        inst_layout,
        derived_clock_schedule,
        nontrivial_comb_scc,
        hier_shared_blocks,
        master_cone,
        external_components: module.components,
        tb_variables: module.tb_variables,
        tb_events: module.tb_events,
        rtl_driven,
        fused_comb_offsets: comb.fused_offsets.clone(),
        comb_touched_offsets,
        event_comb_writes: io.comb_writes,
        event_access: io.access,
        gate_state_base,
        gate_numbers,
    };
    Ok(planned)
}

/// Top-level variables written by RTL (post-DCE), for the sole-driver check
/// on component outputs at load time.
fn rtl_driven(module: &Converted, comb_stmts: &[sir::Statement]) -> HashSet<VarOffset> {
    let mut write_offsets: crate::HashSet<VarOffset> = crate::HashSet::default();
    let mut ins = vec![];
    let mut outs = vec![];
    for (event, stmts) in &module.events {
        // Testbench-side writes (e.g. initialization in `initial`)
        // are not RTL drivers; a component may drive such a
        // variable.
        if event.is_initial() || *event == Event::Final {
            continue;
        }
        for stmt in sir::flat_stmts(stmts).iter() {
            ins.clear();
            outs.clear();
            stmt.gather_variable_offsets(&mut ins, &mut outs);
            write_offsets.extend(outs.drain(..));
        }
    }
    for stmt in comb_stmts.iter() {
        ins.clear();
        outs.clear();
        stmt.gather_variable_offsets(&mut ins, &mut outs);
        write_offsets.extend(outs.drain(..));
    }
    // Keyed by storage: a nested test module's component drives
    // a variable of a child scope.
    let mut driven = crate::HashSet::default();
    let mut metas: Vec<&HashMap<VarId, VariableMeta>> = vec![&module.variable_meta];
    let mut stack: Vec<&ModuleVariableMeta> = module.children.iter().collect();
    while let Some(child) = stack.pop() {
        metas.push(&child.variable_meta);
        stack.extend(child.children.iter());
    }
    for meta in metas.into_iter().flat_map(|x| x.values()) {
        if meta
            .elements
            .iter()
            .any(|e| write_offsets.contains(&e.current))
            && let Some(first) = meta.elements.first()
        {
            driven.insert(first.current);
        }
    }
    driven
}

/// The comb offsets no cell may keep in a register: event-touched, in a
/// runtime-indexed array range, or externally-visible (port / user-var /
/// clock / component connect).
#[cfg(not(target_family = "wasm"))]
fn localize_info(
    src: &air::Module,
    module: &Converted,
    events: &HashMap<Event, Vec<sir::Statement>>,
    comb: &CombPipeline,
) -> LocalizeInfo {
    let event_slices: Vec<&[sir::Statement]> = events.values().map(|v| v.as_slice()).collect();
    let (mut block_vo, mut ranges) =
        crate::ir::opt::dead_var_dce::collect_localize_info(&event_slices);
    ranges.extend(comb.localize_comb_ranges.iter().copied());
    // The events come in map order, which differs between tests
    // sharing a DUT; the dataflow cache key hashes this list.
    ranges.sort_unstable();
    // Protect externally-visible comb offsets (mirrors the
    // dead_var_dce protect set): a parent module's comb or a
    // testbench reads these from comb_values, bypassing any local.
    use veryl_analyzer::ir::VarKind;
    for (vid, var) in &src.variables {
        let is_let = matches!(var.kind, VarKind::Let);
        let is_clock = var.r#type.is_clock();
        if is_let && !is_clock {
            continue;
        }
        if let Some(meta) = module.variable_meta.get(vid) {
            for elem in &meta.elements {
                block_vo.insert(elem.current);
            }
        }
    }
    for (_, off, _, _, _) in &module.clock_candidates {
        block_vo.insert(*off);
    }
    // A component reads its input connections from comb_values too.
    block_vo.extend(module.component_reads());
    // The relayout moved the storage.
    block_vo.extend(module.test_storage());
    let mut block: HashSet<isize> = HashSet::default();
    for vo in &block_vo {
        if !vo.is_ff() {
            block.insert(vo.raw());
        }
    }
    (block, ranges)
}

/// Fuses the per-block `if_reset` dispatches of one reset net, so a module's
/// clock event pays one test instead of one per `always_ff`.
fn fuse_resets(module: &mut Converted) {
    let mut reset_offsets: crate::HashSet<VarOffset> = crate::HashSet::default();
    collect_reset_offsets(&module.variable_meta, &mut reset_offsets);
    for child in &module.children {
        collect_reset_offsets_recursive(child, &mut reset_offsets);
    }
    if !reset_offsets.is_empty() {
        // Clock events only: a testbench `initial` may assign a
        // reset-typed variable, making the condition mutable between
        // two dispatches.  `always_ff` cannot (`invalid_clock_assignment`).
        // Each entry holds its source so the address stays unique.
        type Fused = (Arc<Vec<sir::Statement>>, Arc<Vec<sir::Statement>>);
        let mut bodies: HashMap<usize, Fused> = HashMap::default();
        for (event, stmts) in module.events.iter_mut() {
            if matches!(event, Event::Clock(..)) {
                merge_reset_dispatch(stmts, &reset_offsets);
                // A template's shared statements fuse once, in the
                // reference coordinates: its own reset nets shift
                // back, and a port read from a parent reset net
                // stands for that net.
                for s in stmts.iter_mut() {
                    if let sir::Statement::HierEvents(h) = s {
                        let fused =
                            bodies
                                .entry(Arc::as_ptr(&h.stmts) as usize)
                                .or_insert_with(|| {
                                    let back = |o: &VarOffset| o.adjust(-h.ff_delta, -h.comb_delta);
                                    let resets: crate::HashSet<VarOffset> = reset_offsets
                                        .iter()
                                        .map(back)
                                        .chain(
                                            h.inputs
                                                .iter()
                                                .filter(|(_, to)| reset_offsets.contains(to))
                                                .map(|(from, _)| back(from)),
                                        )
                                        .collect();
                                    let mut body = h.stmts.as_ref().clone();
                                    merge_reset_dispatch(&mut body, &resets);
                                    (Arc::clone(&h.stmts), Arc::new(body))
                                });
                        h.stmts = Arc::clone(&fused.1);
                    }
                }
            }
        }
    }
}

/// Gives the elements of a clock or reset array an event of their own: the
/// clock schedule identifies a net by its id alone.  Returns the new ids.
fn split_edge_arrays(
    context: &mut Context,
    src: &air::Module,
    module: &mut Converted,
) -> HashMap<(VarId, u32), VarId> {
    let mut edge_elem_ids: HashMap<(VarId, u32), VarId> = HashMap::default();
    let port_var_set: crate::HashSet<VarId> = src.ports.values().copied().collect();
    for (vid, var) in &src.variables {
        let is_reset = var.r#type.is_reset();
        if !var.r#type.is_clock() && !is_reset {
            continue;
        }
        let Some(meta) = module.variable_meta.get(vid) else {
            continue;
        };
        // A PORT array has no parent to take an element from, and
        // the caller drives all of it with the single edge
        // `get_clock` / `get_reset` names.  Fold onto that, or the
        // elements past the first hold statements nothing can fire.
        if port_var_set.contains(vid) {
            let whole = if is_reset {
                Event::reset(*vid)
            } else {
                Event::clock(*vid)
            };
            for elem in 1..meta.elements.len() as u32 {
                let part = if is_reset {
                    Event::Reset(*vid, elem)
                } else {
                    Event::Clock(*vid, elem)
                };
                if let Some(stmts) = module.events.remove(&part) {
                    module
                        .events
                        .entry(whole.clone())
                        .or_default()
                        .extend(stmts);
                }
            }
            continue;
        }
        for elem in 1..meta.elements.len() as u32 {
            let unique_id = context.alloc_internal_event_id();
            edge_elem_ids.insert((*vid, elem), unique_id);
            let (old, new) = if is_reset {
                (Event::Reset(*vid, elem), Event::reset(unique_id))
            } else {
                (Event::Clock(*vid, elem), Event::clock(unique_id))
            };
            if let Some(stmts) = module.events.remove(&old) {
                module.events.insert(new, stmts);
            }
        }
    }

    // An array element's clock or reset fires on its own event id.
    for component in &mut module.components {
        for connect in &mut component.connects {
            if let Some((id, element)) = &mut connect.event_var
                && let Some(&elem_id) = edge_elem_ids.get(&(*id, *element))
            {
                (*id, *element) = (elem_id, 0);
            }
        }
    }
    edge_elem_ids
}

/// See `derived_clock::master_cone`; kept with the comb for the next test.
fn master_cone(
    schedule: &DerivedClockSchedule,
    inputs: &HashMap<VarOffset, VarId>,
    comb: &CombPipeline,
    partitions: &crate::ir::hier::cells::PartitionIndex,
) -> Option<PlannedCone> {
    let mut masters: Vec<isize> = inputs
        .iter()
        .filter(|(_, v)| schedule.master_input_clocks.contains(v))
        .map(|(o, _)| o.raw())
        .collect();
    masters.sort_unstable();
    let mut slot = match comb.master_cone.lock() {
        Ok(slot) => slot,
        // A test that panicked while holding it may have left it half
        // built; start over rather than fail every later test.
        Err(poisoned) => {
            let mut slot = poisoned.into_inner();
            *slot = None;
            slot
        }
    };
    match slot.as_ref() {
        Some((key, cone)) if *key == masters => cone.clone(),
        _ => {
            let cone = crate::ir::plan::derived_clock::master_cone(
                schedule,
                &comb.comb_stmts,
                inputs,
                partitions,
            );
            *slot = Some((masters, cone.clone()));
            cone
        }
    }
}

/// Finds the nets that copy another, and has the event of a clock copied do
/// what those of its copies did.
fn merge_copies(
    schedule: &mut DerivedClockSchedule,
    nets: &EdgeNets,
    tb_events: &HashMap<StrId, Event>,
    events: &mut HashMap<Event, Vec<sir::Statement>>,
    io: &mut EventIo,
    comb_stmts: &[sir::Statement],
) {
    let reset_ids: HashMap<VarOffset, VarId> = nets
        .resets
        .iter()
        .map(|(off, (vid, _))| (*off, *vid))
        .collect();
    let reset_kinds: HashMap<_, _> = nets.resets.values().map(|(id, kind)| (*id, kind)).collect();
    let reset_event_sources: crate::HashSet<_> = tb_events
        .values()
        .filter_map(|event| match event {
            Event::Reset(id, _) => Some(*id),
            _ => None,
        })
        .chain(
            schedule
                .resets
                .iter()
                .flat_map(|reset| reset.members.iter().copied()),
        )
        .collect();
    schedule.reset_aliases = crate::ir::plan::derived_clock::reset_aliases(&reset_ids, comb_stmts)
        .into_iter()
        .filter(|(copy, source)| {
            reset_event_sources.contains(source) && reset_kinds.get(copy) == reset_kinds.get(source)
        })
        .collect();
    let mut merged_into: HashSet<VarId> = HashSet::default();
    for &(copy, source) in &schedule.aliases {
        if let Some(stmts) = events.remove(&Event::clock(copy)) {
            io.comb_writes.remove(&Event::clock(copy));
            io.access.remove(&Event::clock(copy));
            let merged = events.entry(Event::clock(source)).or_default();
            merged.extend(stmts);
            merged_into.insert(source);
        }
    }
    // Once per source: a design has hundreds of copies of a big clock.
    for source in merged_into {
        let event = Event::clock(source);
        if let Some(stmts) = events.get(&event) {
            io.note(&event, stmts);
        }
    }
}

/// Gives each derived clock and reset net a number after the gates', so that
/// what changes one marks it for the edge detection.
fn watch_nets(schedule: &mut DerivedClockSchedule, reads: &mut Vec<GateReads>, planes: usize) {
    use crate::ir::VarOffset;
    if schedule.is_empty() {
        return;
    }
    let whole_words = |reads: &mut Vec<GateReads>| {
        reads.resize_with(reads.len().next_multiple_of(64), GateReads::default)
    };
    let net = |offset: VarOffset, native_bytes: usize| {
        let mut net = GateReads::default();
        if let Ok(at) = u32::try_from(offset.raw()) {
            let range = (at, at + (native_bytes * planes) as u32);
            match offset.is_ff() {
                true => net.ff.push(range),
                false => net.comb.push(range),
            }
        }
        net
    };
    whole_words(reads);
    schedule.first_gate = reads.len() as u32;
    let clocks = schedule.clocks.iter();
    reads.extend(clocks.map(|c| net(c.current_offset, c.native_bytes)));
    whole_words(reads);
    let resets = schedule.resets.iter();
    reads.extend(resets.map(|r| net(r.current_offset, r.native_bytes)));
}

/// The cells of the settle.
#[cfg(not(target_family = "wasm"))]
fn plan_cells(
    context: &Context,
    key: u128,
    comb: &CombPipeline,
    localize: Option<LocalizeInfo>,
    gates: Vec<GateReads>,
    instances: &[crate::ir::hier::cells::Instance],
    known: KnownPlan,
) -> PlannedCells {
    let stmts = &comb.comb_stmts[..];
    // A module built with dataflow or the backend switched off on purpose
    // is not expected to have it; reporting those would bury the declines
    // that cost a big module its settle.
    let candidate = context.config.use_jit
        && crate::backend::native::enabled()
        && crate::ir::opt::dataflow::enabled();
    // What marks cannot lead still runs compiled, all of it.
    let whole = || {
        let takes = |s: &sir::Statement| context.compiler.takes(s);
        (context.compiler.compiles() && !stmts.is_empty())
            .then(|| crate::ir::opt::dataflow::whole(stmts, takes))
    };
    let mut declined: Option<String> = if candidate {
        crate::ir::opt::dataflow::decline_reason(&context.config, comb.required_comb_passes)
    } else {
        None
    };
    let wanted = candidate && declined.is_none();
    let key =
        crate::ir::plan::planned::cells_key(key, stmts, &context.config, localize.as_ref(), &gates);
    let earlier = wanted.then(|| known(key)).flatten();
    let known = earlier.is_some();
    let mut plan = if known {
        earlier
    } else if wanted {
        let plan = comb
            .cone_inputs
            .as_deref()
            .and_then(|ci| crate::ir::opt::dataflow::plan_gated(stmts, ci, &gates));
        if plan.is_none() {
            declined = Some(if comb.cone_inputs.is_none() {
                "event comb writes unbounded".into()
            } else {
                "planner declined".into()
            });
        }
        plan.or_else(whole).map(Arc::new)
    } else {
        whole().map(Arc::new)
    };
    // No mark opens a gate, and a cell may leave nothing in registers that
    // the next pass reads.
    let (localize, gates) = match plan.as_ref().is_some_and(|p| p.whole) {
        true => (None, Vec::new()),
        false => (localize, gates),
    };
    let layout = crate::ir::plan::planned::cell_layout(plan.as_deref(), instances);
    if let (Some(plan), Some(layout), false) = (plan.as_mut(), layout.as_ref(), known) {
        crate::ir::opt::dataflow::mark_instance_readers(Arc::make_mut(plan), layout);
    }
    PlannedCells {
        wanted,
        declined,
        plan,
        known,
        layout,
        inputs: comb.cone_inputs.clone(),
        localize,
        gates,
        key,
    }
}

/// Counts the FF offsets written at more than one site: those need their
/// writes forwarded to keep NBA semantics.  Sites alone are an upper bound, as
/// the arms of an `if` exclude each other; the count by execution path is not.
fn multi_write_diag(src: &air::Module, module: &Converted, site_table: &SiteTable) {
    if Diag::MultiWrite.on() {
        use std::collections::BTreeMap;
        let mut by_offset: BTreeMap<u32, Vec<&SiteInfo>> = BTreeMap::new();
        for s in &site_table.sites {
            by_offset.entry(s.current_offset).or_default().push(s);
        }
        let total_offsets = by_offset.len();
        let upper_single = by_offset.values().filter(|v| v.len() == 1).count();
        let upper_multi = by_offset.values().filter(|v| v.len() > 1).count();
        let total_sites = site_table.len();

        // Path-aware: per-FF max-writes-in-any-execution-path.
        // Uses O(tree_size) recursive analysis instead of 2^n path
        // enumeration.  An offset with max_writes ≥ 2 is "true
        // multi-RMW" — requires scratch/cache forwarding.
        let mut true_multi: std::collections::BTreeSet<u32> = std::collections::BTreeSet::default();
        let mut max_chain_per_offset: BTreeMap<u32, u32> = BTreeMap::new();
        for stmts in module.events.values() {
            let mw = collect_max_writes(&sir::flat_stmts(stmts));
            for (off, cnt) in mw {
                if cnt >= 2 {
                    true_multi.insert(off);
                }
                let e = max_chain_per_offset.entry(off).or_insert(0);
                if cnt > *e {
                    *e = cnt;
                }
            }
        }
        let true_multi_bytes: u32 = true_multi
            .iter()
            .filter_map(|off| by_offset.get(off).and_then(|v| v.first()))
            .map(|s| s.native_bytes as u32)
            .sum();
        eprintln!(
            "[ff_multi_write_diag] module={:?} total_offsets={} sites={} \
             upper_single={} upper_multi={} true_multi={} true_multi_bytes={}",
            src.name,
            total_offsets,
            total_sites,
            upper_single,
            upper_multi,
            true_multi.len(),
            true_multi_bytes,
        );
        let mut multi_list: Vec<_> = max_chain_per_offset
            .iter()
            .filter(|(_, c)| **c >= 2)
            .collect();
        multi_list.sort_by_key(|(_, c)| std::cmp::Reverse(**c));
        for (off, chain) in multi_list.iter().take(10) {
            let width = by_offset
                .get(off)
                .and_then(|v| v.first())
                .map(|s| s.width_bits)
                .unwrap_or(0);
            let kind = by_offset
                .get(off)
                .and_then(|v| v.first())
                .map(|s| s.kind)
                .unwrap_or(SiteKind::Static);
            eprintln!(
                "  off=0x{:x} max_chain={} width_bits={} kind={:?}",
                off, chain, width, kind,
            );
        }
    }
}

/// sir::Statement-walking per-FF-offset max-writes-in-any-execution-path
/// analysis.  Used by the `VERYL_SIM_DIAG=multi-write` diag block (above)
/// to corroborate the analyzer-IR multi_write_analysis result against the
/// post-build sir::Statement view.  Not on the hot path.
///
/// This counts a loop as one iteration throughout, where the analyzer side
/// raises a partial write inside a runtime-bounded loop
/// (`multi_write_analysis::add_dst_write`), so the two differ there by design.
fn collect_max_writes(stmts: &[sir::Statement]) -> HashMap<u32, u32> {
    let mut acc: HashMap<u32, u32> = HashMap::default();
    for s in stmts {
        let sub = collect_max_writes_one(s);
        for (off, n) in sub {
            *acc.entry(off).or_insert(0) += n;
        }
    }
    acc
}

fn collect_max_writes_one(stmt: &sir::Statement) -> HashMap<u32, u32> {
    use crate::ir::sir::Statement as P;
    let mut result: HashMap<u32, u32> = HashMap::default();
    match stmt {
        P::Assign(a) if a.dst.is_ff() => {
            result.insert(a.dst_ff_current_offset as u32, 1);
        }
        P::AssignDynamic(a) if a.dst_base.is_ff() => {
            result.insert(a.dst_ff_current_base_offset as u32, 1);
        }
        P::If(i) => {
            let t = collect_max_writes(&i.true_side);
            let f = collect_max_writes(&i.false_side);
            for (off, n) in &t {
                let e = result.entry(*off).or_insert(0);
                if *n > *e {
                    *e = *n;
                }
            }
            for (off, n) in &f {
                let e = result.entry(*off).or_insert(0);
                if *n > *e {
                    *e = *n;
                }
            }
        }
        P::Case(c) => {
            // Only one arm (or the default) executes, so the per-offset write
            // count is the max across all arms and the default (as for `If`).
            let branches = c
                .arms
                .iter()
                .map(|arm| collect_max_writes(&arm.body))
                .chain(std::iter::once(collect_max_writes(&c.default)));
            for branch in branches {
                for (off, n) in &branch {
                    let e = result.entry(*off).or_insert(0);
                    if *n > *e {
                        *e = *n;
                    }
                }
            }
        }
        P::For(f) => {
            return collect_max_writes(&f.body);
        }
        P::SequentialBlock(body) => {
            return collect_max_writes(body);
        }
        _ => {}
    }
    result
}

/// Offsets compiled testbench statements may write: those of the testbench's own
/// variables that the design's comb does not read.  A comb-touched element
/// disqualifies its whole variable, which is the granularity `tb_dirty`'s
/// spans use; this test has to be at least as strict as that filter, since
/// the filter only gets to judge them once compiled.
pub(crate) fn tb_private_offsets(
    variable_meta: &HashMap<VarId, VariableMeta>,
    comb_touched: &HashSet<VarOffset>,
) -> HashSet<VarOffset> {
    let mut private = HashSet::default();
    for meta in variable_meta.values() {
        let offsets: Vec<VarOffset> = meta
            .elements
            .iter()
            .flat_map(|e| {
                let next = e.is_ff().then_some(VarOffset::Ff(e.next_offset));
                std::iter::once(e.current).chain(next)
            })
            .collect();
        if !offsets.iter().any(|o| comb_touched.contains(o)) {
            private.extend(offsets);
        }
    }
    private
}
