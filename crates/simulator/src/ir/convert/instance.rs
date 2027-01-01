//! Instances of modules.

use crate::ir::Event;
use crate::ir::analysis::event_access::merge_event_statements;
use crate::ir::convert::comb_list::CombList;
use crate::ir::convert::context::{Context, Conv, PreparedModule, ScopeContext};
use crate::ir::convert::declaration::Declaration;
use crate::ir::convert::interface::{
    coalesce_interface_references, connect_interface_references, interface_reference_aliases,
    interface_reference_bindings,
};
use crate::ir::convert::nested_tb::{self, ResetNet, TbVariable};
use crate::ir::convert::ports::{
    alias_inputs, alias_outputs, clock_reset_inputs, connect_inputs, connect_outputs,
};
use crate::ir::convert::reuse::{HierOutcome, ReuseOutcome, ReusedStatements};
use crate::ir::hier::HierInstance;
use crate::ir::opt::multi_write_analysis::{analyze_multi_write, collect_dyn_indexed_vars};
use crate::ir::sir::{self};
use crate::ir::variable::{
    ModuleVariableMeta, VarOffset, VariableMeta, collect_string_widths, create_variable_meta,
};
use crate::simulator_error::SimulatorError;
use crate::{HashMap, HashSet};
use std::sync::Arc;
use veryl_analyzer::ir as air;
use veryl_analyzer::ir::peel::is_test_module;
use veryl_parser::resource_table::{self, StrId};

/// The fingerprint of a template subtree's statements before the template
/// is built, relative to its start, and of the storage it takes.
fn hier_raw_fingerprint(
    context: &Context,
    ff_start: isize,
    comb_start: isize,
    comb: &CombList,
    events: &HashMap<Event, Vec<sir::Statement>>,
    nested: &[HierInstance],
) -> u128 {
    use std::hash::{Hash, Hasher};
    let relative = |stmts: &mut dyn Iterator<Item = &sir::Statement>| -> u128 {
        let mut h = crate::fingerprint::Fp128::new();
        for s in stmts {
            let mut s = s.clone();
            s.adjust_offsets(-ff_start, -comb_start);
            s.hash(&mut h);
        }
        h.finish_128()
    };
    let mut per_event: Vec<u128> = events
        .iter()
        .map(|(event, stmts)| {
            let mut h = crate::fingerprint::Fp128::new();
            event.hash(&mut h);
            h.write_u128(relative(&mut stmts.iter()));
            h.finish_128()
        })
        .collect();
    per_event.sort_unstable();
    let mut h = crate::fingerprint::Fp128::new();
    h.write_usize(context.ff_total_bytes - ff_start as usize);
    h.write_usize(context.comb_total_bytes - comb_start as usize);
    h.write_u128(relative(&mut comb.iter()));
    per_event.hash(&mut h);
    // A nested template's statements are not in the lists above.
    for inst in nested {
        h.write_u128(inst.template.fingerprint());
        h.write_isize(inst.ff_delta - ff_start);
        h.write_isize(inst.comb_delta - comb_start);
    }
    h.finish_128()
}

/// `PreparedModule` of `module`, whose variables and functions
/// `analyzer_context` holds. `aliases` are the registers of an instance that
/// interface references give more than one name.
fn prepare_module(
    context: &mut Context,
    module: &air::Module,
    component: *const air::Component,
    analyzer_context: &mut veryl_analyzer::conv::Context,
    aliases: &[Vec<(air::VarId, usize)>],
) -> Result<PreparedModule, SimulatorError> {
    let peeled = context
        .peel_cache
        .entry(component)
        .or_insert_with(|| crate::ir::convert::peeled_declarations(module, analyzer_context))
        .clone();
    let (declarations, ff_table) = crate::ir::convert::simulated_declarations(
        module,
        analyzer_context,
        context.config.disable_ff_opt,
        peeled,
        aliases,
    );
    // Which registers more than one write of an event reaches.
    let mut multi_write = analyze_multi_write(
        &declarations,
        analyzer_context,
        context.config.disable_ff_opt,
    );
    // Writes through different port names can be partial writes to one
    // FF. Give their common slot a shadow for ordered read-modify-writes.
    for group in aliases {
        multi_write.extend(group.iter().copied());
    }
    Ok(PreparedModule {
        dyn_indexed: collect_dyn_indexed_vars(&declarations),
        string_widths: collect_string_widths(
            &module.variables,
            &analyzer_context.functions,
            &declarations,
        )?,
        declarations,
        ff_table: Arc::new(ff_table),
        multi_write,
    })
}

impl Conv<&air::InstDeclaration> for Declaration {
    fn conv(context: &mut Context, src: &air::InstDeclaration) -> Result<Self, SimulatorError> {
        let air::Component::Module(child_module) = src.component.as_ref() else {
            // `$sv::` blackbox instances reach this conv path with a
            // SystemVerilog component — the simulator cannot model them.
            return Err(SimulatorError::unsupported_description(&src.token));
        };

        let mut child_analyzer_context = veryl_analyzer::conv::Context::default();
        child_analyzer_context.variables = child_module.variables.clone();
        let component = Arc::as_ptr(&src.component);
        match context.lowered_functions.get(&component) {
            Some(Some(functions)) => child_analyzer_context.functions = functions.clone(),
            Some(None) => child_analyzer_context.functions = child_module.functions.clone(),
            None => {
                child_analyzer_context.functions = child_module.functions.clone();
                let changed = crate::ir::convert::lower_function_loops(
                    child_module,
                    &mut child_analyzer_context,
                );
                context.lowered_functions.insert(
                    component,
                    changed.then(|| child_analyzer_context.functions.clone()),
                );
            }
        }
        let scope = context.scope();
        let reference_bindings = interface_reference_bindings(
            &mut scope.analyzer_context,
            &scope.variable_meta,
            src,
            child_module,
        )?;
        let reference_aliases =
            interface_reference_aliases(context, src, child_module, &reference_bindings)?;
        let reference_ids: HashSet<_> = reference_bindings.iter().map(|b| b.child).collect();
        // Aliased interfaces give this instance registers of its own.
        let shared = context
            .prepared
            .get(&component)
            .filter(|_| reference_aliases.is_empty())
            .cloned();
        let prepared = match shared {
            Some(prepared) => prepared,
            None => {
                let prepared = Arc::new(prepare_module(
                    context,
                    child_module,
                    component,
                    &mut child_analyzer_context,
                    &reference_aliases,
                )?);
                if reference_aliases.is_empty() {
                    context.prepared.insert(component, prepared.clone());
                }
                prepared
            }
        };
        let child_decls: &[air::Declaration] = &prepared.declarations;
        let child_ff_table = &prepared.ff_table;

        leave_room(context);
        let ff_start = context.ff_total_bytes as isize;
        let comb_start = context.comb_total_bytes as isize;
        let comb_reloc_start = context.comb_reloc.len();

        let has_reference_aliases = !reference_aliases.is_empty();
        let (mut child_variable_meta, child_ff_count, child_comb_count) = create_variable_meta(
            &child_module.variables,
            &prepared.string_widths,
            child_ff_table,
            &prepared.multi_write,
            &prepared.dyn_indexed,
            context.config.use_4state,
            ff_start,
            comb_start,
        )?;

        context.ff_total_bytes += child_ff_count;
        context.comb_total_bytes += child_comb_count;
        coalesce_interface_references(&reference_aliases, &mut child_variable_meta);

        // Alias child input/output port storage to the parent slot it's wired
        // to, eliminating the inter-module copy at settle_comb.  De-aliased only
        // for the reuse-target DUT boundary — see `port_alias_enabled`.
        let component_key = Arc::as_ptr(&src.component);
        // A reused subtree replays its statements only, not the testbench
        // handles renamed below.
        let reusable = context.config.dut_reuse
            && !has_reference_aliases
            && !nested_tb::has_testbench(context, &src.component);
        let hier_template = context
            .dut_reuse
            .is_hier_template_in(component_key, &context.hier_open)
            && !has_reference_aliases
            && !nested_tb::has_testbench(context, &src.component);
        let alias_enabled = !hier_template
            && context.dut_reuse.port_alias_enabled(
                component_key,
                child_ff_count,
                child_comb_count,
                context.in_reuse_dut,
                reusable,
            );
        let (inputs, outputs) = if alias_enabled {
            let ff = child_ff_table;
            (
                alias_inputs(context, src, &reference_ids, &mut child_variable_meta),
                alias_outputs(context, src, ff, &reference_ids, &mut child_variable_meta),
            )
        } else {
            Default::default()
        };
        let mut out = Declaration::default();
        let mut hier_instance: Option<HierInstance> = None;

        // Cross-test DUT reuse: if this component was already converted (earlier
        // test/instance), restore its subtree relocated to this instance's
        // offsets, skipping IR assembly AND codegen.  `child_variable_meta` and
        // the port copies / event remap below are still rebuilt fresh.
        let mut _hier_claim = None;
        let mut hier_verify = None;
        let (reuse_hit, claim_guard) = if hier_template {
            match context
                .dut_reuse
                .hier_lookup(component_key, ff_start, comb_start)
            {
                HierOutcome::Hit(r, inst) => {
                    hier_instance = inst;
                    (Some(r), None)
                }
                HierOutcome::Compute(claim) => {
                    _hier_claim = claim;
                    (None, None)
                }
                HierOutcome::Verify(entry) => {
                    hier_verify = Some(entry);
                    (None, None)
                }
            }
        } else {
            match context.dut_reuse.try_reuse_or_claim(
                component_key,
                alias_enabled,
                ff_start,
                comb_start,
                reusable,
            ) {
                ReuseOutcome::Hit(r) => (Some(r), None),
                ReuseOutcome::Compute(g) => (None, Some(g)),
                ReuseOutcome::Disabled => (None, None),
            }
        };
        if let Some(reuse) = reuse_hit {
            out = take_reused(context, reuse, ff_start, comb_start);
        } else {
            let child_scope = ScopeContext {
                variable_meta: child_variable_meta.clone(),
                analyzer_context: child_analyzer_context,
                ff_table: child_ff_table.clone(),
                inst_reset_kind: crate::ir::analysis::reset::collect_inst_reset_kinds(
                    &child_module.declarations,
                ),
                func_offset_index: None,
                ff_shadow_offsets: None,
            };
            context.scope_contexts.push(child_scope);

            // If this component is the de-aliased DUT boundary, mark its whole
            // subtree so descendants stay aliased (only the topmost boundary is
            // de-aliased; internals relocate uniformly with the DUT).
            let prev_in_reuse_dut = context.in_reuse_dut;
            context.in_reuse_dut = prev_in_reuse_dut || !alias_enabled;
            if hier_template {
                context
                    .hier_open
                    .push(context.dut_reuse.hier_group(component_key));
            }
            // A template nested in another reads what either lifts.
            let lifted = match (
                hier_template
                    .then(|| context.dut_reuse.hier_lifted(component_key))
                    .flatten(),
                context.hier_lifted.clone(),
            ) {
                (Some(own), Some(outer)) => {
                    Some(Arc::new(own.union(&outer).copied().collect::<HashSet<_>>()))
                }
                (own, outer) => own.or(outer),
            };
            let prev_hier_lifted = std::mem::replace(&mut context.hier_lifted, lifted);

            out = convert_declarations(context, child_decls)?;

            context.in_reuse_dut = prev_in_reuse_dut;
            if hier_template {
                context.hier_open.pop();
            }
            let lifted = std::mem::replace(&mut context.hier_lifted, prev_hier_lifted);
            context.scope_contexts.pop();

            let raw_fingerprint = (hier_template && lifted.is_some()).then(|| {
                hier_raw_fingerprint(
                    context,
                    ff_start,
                    comb_start,
                    &out.comb_statements,
                    &out.event_statements,
                    &out.hier_instances,
                )
            });
            let verifying = hier_verify.is_some();
            let verified = hier_verify.filter(|entry| {
                let same =
                    entry.raw_fingerprint().is_some() && entry.raw_fingerprint() == raw_fingerprint;
                if crate::ir::hier::diag() {
                    eprintln!(
                        "[hier] specialization {} {}",
                        child_module.name,
                        if same {
                            "matches its template"
                        } else {
                            "differs, converted flat"
                        }
                    );
                }
                same
            });
            if let Some(entry) = verified {
                #[cfg(test)]
                context
                    .dut_reuse
                    .hier_matched
                    .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                let (reused, inst) =
                    crate::ir::convert::reuse::hier_relocate(&entry, ff_start, comb_start);
                out.event_statements = reused.event_statements;
                out.comb_statements = reused.comb_statements;
                out.hier_instances = reused.hier_instances;
                hier_instance = inst;
            } else if hier_template && !verifying {
                hier_instance = make_template(
                    context,
                    child_module.name,
                    component_key,
                    (ff_start, comb_start, comb_reloc_start),
                    raw_fingerprint,
                    &child_variable_meta,
                    &mut out,
                );
            }

            // Publish this component's whole internal subtree (statements +
            // child-module metas + nested derived-clock candidates) for later
            // instances/tests via the single-flight claim guard.  Dropping the
            // guard unfulfilled (on an earlier `?` error) releases the claim.
            // `out.derived_clock_candidates` here holds only the NESTED
            // (grandchild) candidates; this component's own derived clocks are
            // added later by the always-run event remap and stay per-instance.
            if let Some(guard) = claim_guard {
                let ff_size = context.ff_total_bytes - ff_start as usize;
                let comb_size = context.comb_total_bytes - comb_start as usize;
                let comb = Arc::new(std::mem::take(&mut out.comb_statements).into_vec());
                out.comb_statements = CombList::shared(Arc::clone(&comb));
                guard.store(
                    ff_start,
                    comb_start,
                    ff_size,
                    comb_size,
                    &out.event_statements,
                    comb,
                    &out.child_modules,
                    &out.derived_clock_candidates,
                    &context.comb_reloc[comb_reloc_start..],
                    &out.hier_instances,
                );
            }
        }
        out.hier_instances.extend(hier_instance);

        // Direction-free interface references exchange only the bits written
        // on each side. Whole-member copies would overwrite disjoint drivers.
        out.comb_statements.extend(connect_interface_references(
            context,
            src,
            child_module,
            &child_variable_meta,
            &reference_bindings,
        )?);

        let connected: HashSet<_> = inputs.iter().chain(&reference_ids).copied().collect();
        let comb = connect_inputs(context, src, &child_variable_meta, &connected)?;
        out.comb_statements.extend(comb);
        let connected: HashSet<_> = outputs.iter().chain(&reference_ids).copied().collect();
        out.comb_statements.extend(connect_outputs(
            context,
            src,
            &child_variable_meta,
            &connected,
        )?);

        let parents = parent_nets(context, src, child_module);

        // A template's events compile after this point, so all of them see
        // the remap.
        if hier_template {
            let map = clock_reset_inputs(context, src, child_module, &child_variable_meta);
            let mut inputs: Vec<(VarOffset, VarOffset)> =
                map.iter().map(|(a, b)| (*a, *b)).collect();
            inputs.sort_unstable_by_key(|(a, _)| (a.is_ff(), a.raw()));
            for stmts in out.event_statements.values_mut() {
                for s in stmts {
                    match s {
                        sir::Statement::HierEvents(h) => {
                            crate::ir::hier::read_from_parent(h, &map, &inputs)
                        }
                        other if !map.is_empty() => other.remap_offsets(&map),
                        _ => {}
                    }
                }
            }
        }

        out.event_statements = events_of_parent(out.event_statements, &parents);
        rekey_nets(
            context,
            src,
            child_module,
            &child_variable_meta,
            &parents,
            &mut out,
        );

        let child_module_meta = ModuleVariableMeta {
            name: src.name,
            hierarchy: src.hierarchy.clone(),
            is_test: is_test_module(child_module),
            variable_meta: child_variable_meta,
            children: Arc::new(out.child_modules),
            nodump: src.nodump,
        };

        out.child_modules = vec![child_module_meta];
        Ok(out)
    }
}

/// An earlier conversion of the same component, moved to this instance's place.
fn take_reused(
    context: &mut Context,
    reuse: ReusedStatements,
    ff_start: isize,
    comb_start: isize,
) -> Declaration {
    let mut out = Declaration::default();
    // Re-key the cached subtree's grandchild derived-clock event ids
    // (minted near u32::MAX) to fresh ones, else they collide with ids
    // this context mints for its own parts.  Small per-scope ids pass through.
    let mut id_map: HashMap<air::VarId, air::VarId> = HashMap::default();
    let mut intern = |vid: air::VarId, ctx: &mut Context| {
        if Context::is_internal_event_id(vid) {
            id_map
                .entry(vid)
                .or_insert_with(|| ctx.alloc_internal_event_id());
        }
    };
    for ev in reuse.event_statements.keys() {
        if let Event::Clock(v, _) | Event::Reset(v, _) = ev {
            intern(*v, context);
        }
    }
    for (v, _, _, _, _) in &reuse.derived_clock_candidates {
        intern(*v, context);
    }
    let rekey = |ev: Event| -> Event {
        match ev {
            Event::Clock(v, e) => Event::Clock(id_map.get(&v).copied().unwrap_or(v), e),
            Event::Reset(v, e) => Event::Reset(id_map.get(&v).copied().unwrap_or(v), e),
            other => other,
        }
    };
    out.event_statements = reuse
        .event_statements
        .into_iter()
        .map(|(ev, stmts)| (rekey(ev), stmts))
        .collect();
    out.comb_statements = reuse.comb_statements;
    out.child_modules = reuse.child_modules;
    out.hier_instances = reuse.hier_instances;
    out.derived_clock_candidates = reuse
        .derived_clock_candidates
        .into_iter()
        .map(|(v, off, nb, pol, neg)| (id_map.get(&v).copied().unwrap_or(v), off, nb, pol, neg))
        .collect();
    // Reserve the full region the reference conv consumed (declared
    // vars + function-local / temporary allocations + the whole nested
    // subtree).  `create_variable_meta` above only advanced by this
    // component's declared-var counts; the skipped child-decl loop is
    // where the rest was allocated.
    context.ff_total_bytes = ff_start as usize + reuse.ff_size;
    context.comb_total_bytes = comb_start as usize + reuse.comb_size;
    context.comb_reloc.extend(reuse.comb_reloc);
    out
}

/// What is inside an instance, while its scope is current.
fn convert_declarations(
    context: &mut Context,
    declarations: &[air::Declaration],
) -> Result<Declaration, SimulatorError> {
    let mut out = Declaration::default();
    for decl in declarations {
        let mut sir_decl: Declaration = Conv::conv(context, decl)?;

        for (event, stmts) in sir_decl.event_statements {
            merge_event_statements(&mut out.event_statements, event, stmts);
        }
        // Move, not clone: `sir_decl` is dropped after this iteration.
        out.comb_statements.append(&mut sir_decl.comb_statements);
        out.child_modules.extend(sir_decl.child_modules);
        out.derived_clock_candidates
            .extend(sir_decl.derived_clock_candidates);
        out.external_components.extend(sir_decl.external_components);
        out.tb_variables.extend(sir_decl.tb_variables);
        out.tb_reset_nets.extend(sir_decl.tb_reset_nets);
        out.hier_instances.extend(sir_decl.hier_instances);
    }

    // A nested test module's initial/final statements merge into the
    // parent, where the same instance names may mean other instances;
    // resolve them against its own child tree while its scope is
    // current.
    crate::ir::convert::external::bind_component_refs(
        &mut out.event_statements,
        &mut out.external_components,
    )?;
    crate::ir::convert::hier_ref::resolve_hier_refs(
        context,
        &mut out.event_statements,
        &out.child_modules,
    )?;
    crate::ir::convert::hier_ref::resolve_component_connects(
        context,
        &mut out.external_components,
        &out.child_modules,
        &out.derived_clock_candidates,
        &nested_tb::signal_offsets(out.tb_variables.iter().map(|x| (&x.id, &x.meta))),
    )?;
    Ok(out)
}

/// Makes a template of the statements in `out`, which then come from it.
fn make_template(
    context: &mut Context,
    module: StrId,
    component_key: *const air::Component,
    (ff_start, comb_start, comb_reloc_start): (isize, isize, usize),
    raw_fingerprint: Option<u128>,
    child_variable_meta: &HashMap<air::VarId, VariableMeta>,
    out: &mut Declaration,
) -> Option<HierInstance> {
    let stmts = std::mem::take(&mut out.comb_statements).into_vec();
    // Specializations of one module have one name.
    let nth = context.templates.entry(module).or_default();
    *nth += 1;
    let nth = *nth;
    let name = module.to_string();
    let last = context.last.part((&name, nth));
    let template = match crate::ir::hier::HierTemplate::build(
        context, module, stmts, last, ff_start, comb_start,
    ) {
        Ok(t) => Some(t),
        Err(flat) => {
            out.comb_statements = CombList::from(flat);
            None
        }
    };
    if let Some(t) = &template
        && context.config.use_jit
    {
        let mut inputs = crate::ir::opt::owners::build_inputs(
            &name,
            child_variable_meta,
            &out.child_modules,
            &context.comb_reloc[comb_reloc_start..],
            context.config.use_4state,
        );
        inputs.last = last;
        let events = sir::flat_events(&out.event_statements);
        t.plan_cells(&context.compiler, inputs, &events);
    }
    let hier_instance = template.as_ref().map(|t| HierInstance {
        template: Arc::clone(t),
        ff_delta: 0,
        comb_delta: 0,
    });
    // Nested templates' events stay their own nodes, beside the
    // ones over this template's statements.
    let nested_events = if template.is_some() {
        crate::ir::hier::take_nested_events(&mut out.event_statements)
    } else {
        HashMap::default()
    };
    let comb = Arc::new(std::mem::take(&mut out.comb_statements).into_vec());
    out.comb_statements = CombList::shared(Arc::clone(&comb));
    let nodes = context.dut_reuse.hier_store(
        component_key,
        ff_start,
        comb_start,
        context.ff_total_bytes - ff_start as usize,
        context.comb_total_bytes - comb_start as usize,
        &out.event_statements,
        comb,
        &out.child_modules,
        &out.derived_clock_candidates,
        &context.comb_reloc[comb_reloc_start..],
        template,
        raw_fingerprint,
        &out.hier_instances,
        &nested_events,
    );
    if let Some(nodes) = nodes {
        out.event_statements = nodes;
    }
    for (event, stmts) in nested_events {
        out.event_statements.entry(event).or_default().extend(stmts);
    }
    hier_instance
}

/// The parent net each port of the child is tied to, for its events.  The
/// element rides along as a base: handing over the whole array lines
/// the child's element k up with the parent's, handing over one
/// element ties the child's scalar to that element alone.
fn parent_nets(
    context: &mut Context,
    src: &air::InstDeclaration,
    child_module: &air::Module,
) -> HashMap<air::VarId, (air::VarId, u32)> {
    let mut child_to_parent_var: HashMap<air::VarId, (air::VarId, u32)> = HashMap::default();
    for input in &src.inputs {
        if let air::Expression::Term(factor) = &input.expr
            && let air::Factor::Variable(parent_var_id, index, _, _) = factor.as_ref()
        {
            let base = if index.dimension() == 0 {
                Some(0)
            } else if index.is_const() {
                let parent_scope = context.scope();
                let values = index.eval_value(&mut parent_scope.analyzer_context);
                match (values, parent_scope.variable_meta.get(parent_var_id)) {
                    (Some(values), Some(meta)) => meta.r#type.array.calc_index(&values),
                    _ => None,
                }
            } else {
                None
            };
            if let Some(base) = base {
                child_to_parent_var.insert(input.id, (*parent_var_id, base as u32));
            }
        }
    }

    for binding in &src.interface_bindings {
        if !child_module
            .variables
            .get(&binding.child)
            .is_some_and(|v| v.kind == air::VarKind::Inout)
        {
            continue;
        }
        let scope = context.scope();
        if binding.index.is_const()
            && let Some(meta) = scope.variable_meta.get(&binding.parent)
            && let Some(selection) = binding
                .index
                .eval_selection(&mut scope.analyzer_context, &meta.r#type.array)
        {
            child_to_parent_var.insert(
                binding.child,
                (binding.parent, selection.source_start as u32),
            );
        }
    }
    child_to_parent_var
}

/// `events` under the nets of the parent.
fn events_of_parent(
    events: HashMap<Event, Vec<sir::Statement>>,
    child_to_parent_var: &HashMap<air::VarId, (air::VarId, u32)>,
) -> HashMap<Event, Vec<sir::Statement>> {
    let mut remapped_events: HashMap<Event, Vec<sir::Statement>> = HashMap::default();
    for (event, stmts) in events {
        let new_event = match &event {
            Event::Clock(child_id, elem) => {
                if let Some((parent_id, base)) = child_to_parent_var.get(child_id) {
                    Event::Clock(*parent_id, base + elem)
                } else {
                    event.clone()
                }
            }
            Event::Reset(child_id, elem) => {
                if let Some((parent_id, base)) = child_to_parent_var.get(child_id) {
                    Event::Reset(*parent_id, base + elem)
                } else {
                    event.clone()
                }
            }
            _ => event.clone(),
        };
        remapped_events
            .entry(new_event)
            .and_modify(|v| v.extend(stmts.clone()))
            .or_insert(stmts);
    }
    remapped_events
}

/// Derived-clock candidates: clock-typed non-port vars of this
/// child, monitored for 0→1 edges by the top simulator.  Offsets
/// in `child_variable_meta` are already absolute (parent-rebased);
/// non-port vars need no alias rewriting.
///
/// Candidate and event key are re-keyed to a globally-unique id
/// here, where the owner scope closes: VarIds are per-module-scope,
/// so a nested id can numerically equal an ancestor's input-port
/// id, and the event remap at that boundary would hijack the key
/// onto an unrelated clock.
///
/// An ASYNC reset-typed internal var is a candidate too: no
/// testbench drives it, so without one its `Event::Reset` never
/// fires and `if_reset` waits for the next clock edge instead of
/// asserting when the net does.  Its kind is read from the child's
/// own declarations because this runs after the child scope closed.
fn rekey_nets(
    context: &mut Context,
    src: &air::InstDeclaration,
    child_module: &air::Module,
    child_variable_meta: &HashMap<air::VarId, VariableMeta>,
    child_to_parent_var: &HashMap<air::VarId, (air::VarId, u32)>,
    out: &mut Declaration,
) {
    let child_port_var_set: HashSet<air::VarId> = child_module.ports.values().copied().collect();
    let mut child_inst_reset_kinds = None;
    // A clock or reset of the child's `$tb` generators gets an id too,
    // but the testbench fires its events itself, so no edge monitor.
    let generators: HashMap<air::VarId, StrId> = child_module
        .tb_handles
        .generators
        .iter()
        .map(|(name, id)| (*id, *name))
        .collect();
    let prefixed = |name: StrId| nested_tb::hierarchical_name(&src.hierarchy, src.name, name);
    let prefixed_path = |path: &air::VarPath| {
        air::VarPath::new(prefixed(resource_table::insert_str(&path.to_string())))
    };
    let tb_variable = |meta: &VariableMeta, id: air::VarId, handle: Option<StrId>| {
        let mut meta = meta.clone();
        std::sync::Arc::make_mut(&mut meta.shape).path = prefixed_path(&meta.path);
        TbVariable {
            id,
            meta,
            handle: handle.map(prefixed),
        }
    };
    for x in &mut out.tb_variables {
        std::sync::Arc::make_mut(&mut x.meta.shape).path = prefixed_path(&x.meta.path);
        x.handle = x.handle.map(prefixed);
    }
    // The id each clock and reset is re-keyed to, for the component
    // connections that fire on it.
    let mut rekeyed: HashMap<(air::VarId, u32), air::VarId> = HashMap::default();
    // A component may hear a reset that fires nothing in the child, when
    // it copies one that does; give it an id and record its storage so
    // the top can follow the copy.
    let track_component_resets = !out.external_components.is_empty();
    for (vid, var) in &child_module.variables {
        let is_clock = var.r#type.is_clock();
        let is_reset = var.r#type.is_reset();
        if !is_clock && !is_reset {
            continue;
        }
        if child_port_var_set.contains(vid) {
            continue;
        }
        // Inside the child the element told the nets apart; the monitor
        // below keys on the id alone, so each takes one of its own here.
        let Some(meta) = child_variable_meta.get(vid) else {
            continue;
        };
        let handle = generators.get(vid).copied();
        if is_reset {
            let mut reset_kind = None;
            for (elem_idx, elem) in meta.elements.iter().enumerate() {
                let key = (*vid, elem_idx as u32);
                let stmts = out.event_statements.remove(&Event::Reset(key.0, key.1));
                let has_event = stmts.is_some() || handle.is_some();
                if !has_event && !track_component_resets {
                    continue;
                }
                let unique_id = context.alloc_internal_event_id();
                rekeyed.insert(key, unique_id);
                if track_component_resets {
                    out.tb_reset_nets.push(ResetNet {
                        id: unique_id,
                        offset: elem.current,
                        kind: var.r#type.kind.clone(),
                    });
                }
                if !has_event {
                    continue;
                }
                if let Some(stmts) = stmts {
                    out.event_statements.insert(Event::reset(unique_id), stmts);
                }
                if handle.is_some() {
                    out.tb_variables.push(tb_variable(meta, unique_id, handle));
                    continue;
                }
                let (active_low, is_async) = *reset_kind.get_or_insert_with(|| {
                    let inst_kinds = child_inst_reset_kinds.get_or_insert_with(|| {
                        crate::ir::analysis::reset::collect_inst_reset_kinds(
                            &child_module.declarations,
                        )
                    });
                    crate::ir::analysis::reset::resolved_reset_kind(
                        &var.r#type.kind,
                        inst_kinds.get(vid).copied().flatten(),
                        &context.config,
                    )
                });
                if is_async {
                    out.derived_clock_candidates.push((
                        unique_id,
                        elem.current,
                        elem.native_bytes,
                        Some(active_low),
                        false,
                    ));
                }
            }
            continue;
        }
        for (elem_idx, elem) in meta.elements.iter().enumerate() {
            let unique_id = context.alloc_internal_event_id();
            if let Some(stmts) = out
                .event_statements
                .remove(&Event::Clock(*vid, elem_idx as u32))
            {
                out.event_statements.insert(Event::clock(unique_id), stmts);
            }
            rekeyed.insert((*vid, elem_idx as u32), unique_id);
            if handle.is_some() {
                out.tb_variables.push(tb_variable(meta, unique_id, handle));
                continue;
            }
            out.derived_clock_candidates.push((
                unique_id,
                elem.current,
                elem.native_bytes,
                None,
                matches!(var.r#type.kind, air::TypeKind::ClockNegedge),
            ));
        }
    }

    nested_tb::rename_handles(&mut out.event_statements, &src.hierarchy, src.name);
    // A re-keyed id passes through every boundary unchanged.
    let mut returns: HashMap<air::VarId, air::VarId> = HashMap::default();
    nested_tb::remap_returns(&mut out.event_statements, |id| {
        if Context::is_internal_event_id(id) {
            return id;
        }
        *returns.entry(id).or_insert_with(|| {
            let new_id = context.alloc_internal_event_id();
            if let Some(meta) = child_variable_meta.get(&id) {
                out.tb_variables.push(tb_variable(meta, new_id, None));
            }
            new_id
        })
    });
    for component in &mut out.external_components {
        component.name = nested_tb::hierarchical_name(&src.hierarchy, src.name, component.name);
        for connect in &mut component.connects {
            if let Some(output) = &mut connect.output {
                output.name = nested_tb::hierarchical_name(&src.hierarchy, src.name, output.name);
            }
            // Left unset, the event source is recovered from the
            // connected storage at the top.
            connect.event_var = connect.event_var.and_then(|(id, element)| {
                if let Some(&(parent, base)) = child_to_parent_var.get(&id) {
                    Some((parent, base + element))
                } else if let Some(&id) = rekeyed.get(&(id, element)) {
                    Some((id, 0))
                } else {
                    Context::is_internal_event_id(id).then_some((id, element))
                }
            });
        }
    }
}

/// Room for what an edit adds before the storage of the next instance, which
/// then stays where it is, as does the code reading it.
pub(crate) fn leave_room(context: &mut Context) {
    if !context.last.is_kept() {
        return;
    }
    let up = |x: usize, least: usize, to: usize| (x + least).next_multiple_of(to);
    context.ff_total_bytes = up(context.ff_total_bytes, 32, 64);
    // Packed later, except in a template.
    let packed =
        context.hier_open.is_empty() && crate::ir::comb::layout::enabled(context.config.use_4state);
    let (least, to) = if packed { (64, 512) } else { (32, 64) };
    context.comb_total_bytes = up(context.comb_total_bytes, least, to);
}
