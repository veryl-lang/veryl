//! A module converted from the analyzer's IR, nothing ordered yet.

pub(crate) mod call;
pub(crate) mod comb_list;
pub(crate) mod context;
pub(crate) mod declaration;
pub(crate) mod expression;
pub(crate) mod external;
pub(crate) mod hier_ref;
pub(crate) mod instance;
pub(crate) mod interface;
pub(crate) mod nested_tb;
pub(crate) mod partial_index;
pub(crate) mod ports;
pub(crate) mod reuse;
pub(crate) mod select;
pub(crate) mod statement;
pub(crate) mod string;

use crate::ir::analysis::big_array::BigArrayFold;
use crate::ir::analysis::event_access::merge_event_statements;
use crate::ir::analysis::reset::collect_inst_reset_kinds;
use crate::ir::convert::comb_list::CombList;
use crate::ir::convert::context::{Context, Conv, ScopeContext};
use crate::ir::convert::nested_tb::ResetNet;
use crate::ir::hier::HierInstance;
use crate::ir::opt::multi_write_analysis::{analyze_multi_write, collect_dyn_indexed_vars};
use crate::ir::plan::derived_clock::EdgeCandidate;
use crate::ir::variable::{
    ModuleVariableMeta, VarOffset, VariableMeta, collect_string_widths, create_variable_meta,
    test_module_storage,
};
use crate::ir::{Event, VarId, sir};
use crate::simulator_error::SimulatorError;
use crate::{HashMap, HashSet};
use std::sync::Arc;
use veryl_analyzer::ir as air;
use veryl_analyzer::ir::peel::is_test_module;
use veryl_parser::resource_table::StrId;

/// The statements and nets of a module and of the instances under it.
pub(crate) struct Converted {
    pub is_test: bool,
    pub variable_meta: HashMap<VarId, VariableMeta>,
    pub children: Vec<ModuleVariableMeta>,
    pub events: HashMap<Event, Vec<sir::Statement>>,
    /// Kept as its parts, which a reused subtree shares with the cache.
    pub comb: CombList,
    pub hier_instances: Vec<HierInstance>,
    pub clock_candidates: Vec<EdgeCandidate>,
    pub reset_nets: Vec<ResetNet>,
    /// See `collect_inst_reset_kinds`.
    pub inst_reset_kinds: HashMap<VarId, Option<(bool, bool)>>,
    pub components: Vec<sir::ExternalComponent>,
    pub tb_variables: HashMap<VarId, VariableMeta>,
    pub tb_events: HashMap<StrId, Event>,
}

impl Converted {
    pub fn new(context: &mut Context, src: &air::Module) -> Result<Self, SimulatorError> {
        let mut analyzer_context = veryl_analyzer::conv::Context::default();
        analyzer_context.variables = src.variables.clone();
        analyzer_context.functions = src.functions.clone();
        lower_function_loops(src, &mut analyzer_context);

        let peeled = peeled_declarations(src, &mut analyzer_context);
        let (hoisted_declarations, ff_table) = simulated_declarations(
            src,
            &mut analyzer_context,
            context.config.disable_ff_opt,
            peeled,
            &[],
        );
        let declarations: &[air::Declaration] = &hoisted_declarations;

        let ff_start = context.ff_total_bytes as isize;
        let comb_start = context.comb_total_bytes as isize;

        // Analyzer-IR pre-pass to identify multi-RMW FFs.  Result drives
        // packed-aware allocation in `create_variable_meta` — FFs that
        // receive ≥2 writes per event need dual-slot storage (multi-RMW
        // chain forwarding), all others use packed single-slot layout
        // (dead next bytes eliminated, ff_values shrunk).
        let multi_rmw_set = analyze_multi_write(
            declarations,
            &mut analyzer_context,
            context.config.disable_ff_opt,
        );

        let dyn_indexed = collect_dyn_indexed_vars(declarations);

        let (variable_meta, ff_bytes, comb_bytes) = create_variable_meta(
            &src.variables,
            &collect_string_widths(&src.variables, &analyzer_context.functions, declarations)?,
            &ff_table,
            &multi_rmw_set,
            &dyn_indexed,
            context.config.use_4state,
            ff_start,
            comb_start,
        )?;

        context.ff_total_bytes += ff_bytes;
        context.comb_total_bytes += comb_bytes;

        let inst_reset_kinds = collect_inst_reset_kinds(declarations);
        let scope = ScopeContext {
            variable_meta: variable_meta.clone(),
            analyzer_context,
            ff_table: Arc::new(ff_table.clone()),
            inst_reset_kind: inst_reset_kinds.clone(),
            func_offset_index: None,
            ff_shadow_offsets: None,
        };
        context.scope_contexts.push(scope);

        let mut events: HashMap<Event, Vec<sir::Statement>> = HashMap::default();
        let mut comb = crate::ir::convert::comb_list::CombList::default();
        let mut children: Vec<ModuleVariableMeta> = vec![];
        let mut clock_candidates: Vec<crate::ir::EdgeCandidate> = vec![];
        let mut components: Vec<sir::ExternalComponent> = vec![];
        let mut tb_variables: HashMap<VarId, VariableMeta> = HashMap::default();
        let mut reset_nets = vec![];
        let mut hier_instances: Vec<crate::ir::hier::HierInstance> = vec![];
        let mut tb_events: HashMap<StrId, Event> = src
            .tb_handles
            .generators
            .iter()
            .filter_map(|(name, id)| {
                let r#type = &src.variables.get(id)?.r#type;
                Some((
                    *name,
                    crate::ir::convert::nested_tb::handle_event(*id, r#type),
                ))
            })
            .collect();

        for decl in declarations {
            let mut sir_decl: crate::ir::convert::declaration::Declaration =
                Conv::conv(context, decl)?;

            for (event, stmts) in sir_decl.event_statements {
                merge_event_statements(&mut events, event, stmts);
            }
            // Move (not clone): `sir_decl` is dropped after this iteration, so
            // draining its comb list avoids a full deep-copy of the child subtree
            // — the DUT's bulk — on every test.
            comb.append(&mut sir_decl.comb_statements);
            children.extend(sir_decl.child_modules);
            clock_candidates.extend(sir_decl.derived_clock_candidates);
            reset_nets.extend(sir_decl.tb_reset_nets);
            components.extend(sir_decl.external_components);
            hier_instances.extend(sir_decl.hier_instances);
            for x in sir_decl.tb_variables {
                if let Some(handle) = x.handle {
                    tb_events.insert(
                        handle,
                        crate::ir::convert::nested_tb::handle_event(x.id, &x.meta.r#type),
                    );
                }
                tb_variables.insert(x.id, x.meta);
            }
        }

        crate::ir::convert::external::bind_component_refs(&mut events, &mut components)?;
        // Hierarchical testbench references need the complete child meta
        // tree; resolve them before any optimization or backend runs.
        crate::ir::convert::hier_ref::resolve_hier_refs(context, &mut events, &children)?;
        crate::ir::convert::interface::propagate_interface_initialization(
            src,
            &variable_meta,
            &children,
            &mut events,
        )?;

        crate::ir::convert::hier_ref::resolve_component_connects(
            context,
            &mut components,
            &children,
            &clock_candidates,
            &crate::ir::convert::nested_tb::signal_offsets(&tb_variables),
        )?;

        context.scope_contexts.pop();

        let is_test = is_test_module(src);
        Ok(Self {
            is_test,
            variable_meta,
            children,
            events,
            comb,
            hier_instances,
            clock_candidates,
            reset_nets,
            inst_reset_kinds,
            components,
            tb_variables,
            tb_events,
        })
    }

    /// Storage a testbench reads or writes outside its statements.
    pub fn test_storage(&self) -> HashSet<VarOffset> {
        test_module_storage(self.is_test, &self.variable_meta, &self.children)
    }

    /// The comb storage the components read.
    pub fn component_reads(&self) -> Vec<VarOffset> {
        component_comb_offsets(&self.components)
    }
}

/// A call expands its function's body inline, so a loop kept in a function
/// is kept in every caller.  Returns whether any body changed.
pub(crate) fn lower_function_loops(
    src: &air::Module,
    analyzer_context: &mut veryl_analyzer::conv::Context,
) -> bool {
    if is_test_module(src) {
        return false;
    }
    let mut functions = analyzer_context.functions.clone();
    let changed =
        veryl_analyzer::ir::peel::lower_function_loops(analyzer_context, &mut functions, true);
    analyzer_context.functions = functions;
    changed
}

/// A private native-simulator copy with bounded constant loops lowered and
/// decided `break` loops peeled. Returns `None` when no loop changes;
/// `analyzer_context` holds `src`'s variables.
pub(crate) fn peeled_declarations(
    src: &air::Module,
    analyzer_context: &mut veryl_analyzer::conv::Context,
) -> Option<Vec<air::Declaration>> {
    if !veryl_analyzer::ir::peel::has_for_loop(&src.declarations) {
        return None;
    }
    let mut declarations = src.declarations.clone();
    let lowered = veryl_analyzer::ir::peel::lower_constant_loops(
        analyzer_context,
        src,
        &mut declarations,
        4096,
        true,
        true,
    );
    let peeled =
        veryl_analyzer::ir::peel::peel_decided_loops(analyzer_context, src, &mut declarations);
    (lowered || peeled).then_some(declarations)
}

/// The declarations of `src` the simulator builds from, and the `FfTable`
/// gathered on them; `analyzer_context` holds `src`'s variables and `peeled`
/// is what `peeled_declarations` returns for `src`. Comb-side `let` writes
/// are moved into the FF block consuming them, so everything downstream
/// classifies and runs this form, while the analyzer's own checks and the
/// emitted SystemVerilog keep the declarations as converted.  A test module
/// keeps them too: a moved write would store only on the clock edge.
pub(crate) fn simulated_declarations(
    src: &air::Module,
    analyzer_context: &mut veryl_analyzer::conv::Context,
    disable_ff_opt: bool,
    peeled: Option<Vec<air::Declaration>>,
    aliases: &[Vec<(VarId, usize)>],
) -> (Vec<air::Declaration>, air::FfTable) {
    let retain_aliases = |table: &mut air::FfTable| {
        for group in aliases {
            if group
                .iter()
                .any(|(id, index)| table.writers(*id, *index).0.is_some())
            {
                for (id, index) in group {
                    table.force_ff(*id, *index);
                }
            }
        }
    };
    let gather = |decls: &[air::Declaration], context: &mut veryl_analyzer::conv::Context| {
        let mut table = air::FfTable::default();
        for (i, x) in decls.iter().enumerate() {
            x.gather_ff(context, &mut table, i);
        }
        table.update_is_ff(decls, context);
        retain_aliases(&mut table);
        if disable_ff_opt {
            table.force_all_ff();
        }
        table
    };

    let (mut declarations, ff_table) = match peeled {
        Some(declarations) => {
            let table = gather(&declarations, analyzer_context);
            (declarations, table)
        }
        None => {
            let mut table = src.ff_table.clone();
            retain_aliases(&mut table);
            if disable_ff_opt {
                table.force_all_ff();
            }
            (src.declarations.clone(), table)
        }
    };

    if is_test_module(src) {
        return (declarations, ff_table);
    }

    let plans =
        veryl_analyzer::ir::comb_to_ff_hoist::plan_hoists(&declarations, &ff_table, &src.variables);
    veryl_analyzer::ir::comb_to_ff_hoist::apply_hoists(&mut declarations, &plans, &src.variables);
    let ff_table = gather(&declarations, analyzer_context);
    (declarations, ff_table)
}

/// Comb storage components reach from Rust, outside any statement list.
fn component_comb_offsets(components: &[sir::ExternalComponent]) -> Vec<VarOffset> {
    let unfolded = BigArrayFold::default();
    let mut out = Vec::new();
    for c in components {
        for connect in &c.connects {
            connect
                .expr
                .gather_variable_offsets_expanded(&unfolded, &mut out);
        }
    }
    out.retain(|o| !o.is_ff());
    out
}
