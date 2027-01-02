//! Declarations of the analyzer's IR.

use crate::HashMap;
use crate::ir::Event;
use crate::ir::comb::order::self_reads::order_comb_block;
use crate::ir::convert::comb_list::CombList;
use crate::ir::convert::context::{Context, Conv};
use crate::ir::convert::nested_tb::{ResetNet, TbVariable};
use crate::ir::hier::HierInstance;
use crate::ir::opt::version_split;
use crate::ir::plan::derived_clock::EdgeCandidate;
use crate::ir::sir::{self, ExternalOutput};
use crate::ir::variable::ModuleVariableMeta;
use crate::simulator_error::SimulatorError;
use veryl_analyzer::ir as air;
use veryl_parser::resource_table::{self};
use veryl_parser::token_range::TokenRange;

#[derive(Default)]
pub struct Declaration {
    pub event_statements: HashMap<Event, Vec<sir::Statement>>,
    pub comb_statements: CombList,
    pub child_modules: Vec<ModuleVariableMeta>,
    /// Clock-typed and async-reset-typed non-port variables discovered
    /// inside child instances.  Bubbled up through `Inst` declarations so
    /// the top module sees every derived clock and internally produced
    /// reset across the hierarchy, not just its own locals.
    pub derived_clock_candidates: Vec<EdgeCandidate>,
    /// User-defined component instances declared at this level, and those
    /// of nested test modules under their hierarchical names.
    pub external_components: Vec<sir::ExternalComponent>,
    /// Testbench-facing variables of nested test modules.
    pub tb_variables: Vec<TbVariable>,
    /// Nested testbench reset nets used to resolve component reference events.
    pub tb_reset_nets: Vec<ResetNet>,
    /// Template instances whose comb logic the top schedules (see `ir::hier`).
    pub(crate) hier_instances: Vec<HierInstance>,
}

/// Read of an `always_ff` reset net, as the `if_reset` condition.  Built as a
/// plain factor so port aliasing and selects are applied like any other read.
fn build_reset_condition(
    context: &mut Context,
    reset: &air::FfReset,
) -> Result<sir::Expression, SimulatorError> {
    let factor = air::Factor::Variable(
        reset.id,
        reset.index.clone(),
        reset.select.clone(),
        reset.comptime.clone(),
    );
    Conv::conv(context, &air::Expression::Term(Box::new(factor)))
}

/// The declared type kind of a reset net.
pub(crate) fn reset_kind(context: &mut Context, id: air::VarId) -> Option<air::TypeKind> {
    context
        .scope()
        .analyzer_context
        .variables
        .get(&id)
        .map(|x| x.r#type.kind.clone())
}

/// `(active low, synchronous)` a polarity-agnostic `reset` net takes from the
/// instance ports it is wired to.
///
/// Those ports were lowered against their own declarations, so a block reading
/// the same net has to match them or the two ends of one wire run at opposite
/// polarities.  A port of THIS module is excluded: the emitted SystemVerilog
/// resolves it from `reset_type`, and so must the simulator.
fn inst_declared_reset_kind(context: &mut Context, id: air::VarId) -> Option<(bool, bool)> {
    let scope = context.scope();
    let is_port = scope
        .analyzer_context
        .variables
        .get(&id)
        .is_some_and(|v| scope.analyzer_context.port_types.contains_key(&v.path));
    if is_port {
        return None;
    }
    scope.inst_reset_kind.get(&id).copied().flatten()
}

/// True when the reset net asserts LOW.
fn reset_active_low(context: &mut Context, id: air::VarId) -> bool {
    match reset_kind(context, id) {
        Some(air::TypeKind::ResetAsyncHigh) | Some(air::TypeKind::ResetSyncHigh) => false,
        Some(air::TypeKind::ResetAsyncLow) | Some(air::TypeKind::ResetSyncLow) => true,
        _ => inst_declared_reset_kind(context, id)
            .map(|(active_low, _)| active_low)
            .unwrap_or(!context.config.abstract_reset_active_high),
    }
}

/// Which element of a `clock [N]` / `reset [N]` an `always_ff` sits on.
/// A scalar indexes nothing and is element 0.
fn edge_element(
    context: &mut Context,
    id: air::VarId,
    index: &air::VarIndex,
    token: &TokenRange,
) -> Result<u32, SimulatorError> {
    if index.dimension() == 0 {
        return Ok(0);
    }
    let scope = context.scope();
    let Some(values) = index
        .is_const()
        .then(|| index.eval_value(&mut scope.analyzer_context))
        .flatten()
    else {
        return Err(SimulatorError::unsupported_description(token));
    };
    let Some(meta) = scope.variable_meta.get(&id) else {
        return Ok(0);
    };
    let Some(elem) = meta.r#type.array.calc_index(&values) else {
        return Err(SimulatorError::unsupported_description(token));
    };
    Ok(elem as u32)
}

/// True when the reset asserts as an event of its own rather than being
/// sampled at a clock edge.
fn reset_is_async(context: &mut Context, id: air::VarId) -> bool {
    match reset_kind(context, id) {
        Some(air::TypeKind::ResetAsyncHigh) | Some(air::TypeKind::ResetAsyncLow) => true,
        Some(air::TypeKind::ResetSyncHigh) | Some(air::TypeKind::ResetSyncLow) => false,
        _ => inst_declared_reset_kind(context, id)
            .map(|(_, sync)| !sync)
            .unwrap_or(!context.config.abstract_reset_sync),
    }
}

impl Conv<&air::Declaration> for crate::ir::convert::declaration::Declaration {
    fn conv(context: &mut Context, src: &air::Declaration) -> Result<Self, SimulatorError> {
        match src {
            air::Declaration::Comb(x) => {
                let mut comb_statements = vec![];
                let prev_in_comb = context.in_comb;
                context.in_comb = true;
                let mut conv_err = None;
                for stmt in &x.statements {
                    match Conv::conv(context, stmt) {
                        Ok(stmts) => {
                            let stmts: Vec<sir::Statement> = stmts;
                            comb_statements.extend(stmts);
                        }
                        Err(e) => {
                            conv_err = Some(e);
                            break;
                        }
                    }
                }
                context.in_comb = prev_in_comb;
                if let Some(e) = conv_err {
                    return Err(e);
                }
                #[allow(unused_mut)]
                let mut comb_statements = order_comb_block(comb_statements);
                // Version-split runs here, before the
                // cross-test caches, so every module's always_comb is seen
                // while still a flat SequentialBlock (at top level the DUT's
                // blocks end up nested inside TemplateCalls).
                // Skipped when a statement in the block reads a whole memory:
                // the pass's select chains over such reads buy nothing.
                #[cfg(not(target_family = "wasm"))]
                if version_split::pass_enabled(context.config.use_4state)
                    && !crate::ir::analysis::deps::stmts_infeasible(&comb_statements)
                {
                    // Fresh comb offsets for rename temps come from the same
                    // allocator as function locals; instance-reuse records
                    // the post-conv size, so cache replay stays consistent.
                    // A temp has no `VariableMeta`; recording it as a
                    // relocation of the variable it serves lets the owner
                    // tables adopt it (see `Context::comb_reloc`).
                    let use_4state = context.config.use_4state;
                    let comb_total = &mut context.comb_total_bytes;
                    let comb_reloc = &mut context.comb_reloc;
                    let mut alloc = |width: usize, from: isize| -> isize {
                        let nb = crate::ir::variable::native_bytes(width);
                        let vs = crate::ir::variable::value_size(nb, use_4state);
                        let off = *comb_total as isize;
                        *comb_total += vs;
                        comb_reloc.push((from, off, vs));
                        off
                    };
                    let stats = version_split::run(&mut comb_statements, &mut alloc);
                    version_split::accumulate(&stats);
                }
                Ok(crate::ir::convert::declaration::Declaration {
                    event_statements: HashMap::default(),
                    comb_statements: comb_statements.into(),
                    child_modules: vec![],
                    derived_clock_candidates: vec![],
                    external_components: vec![],
                    tb_variables: vec![],
                    tb_reset_nets: vec![],
                    hier_instances: vec![],
                })
            }
            air::Declaration::Ff(x) => {
                // Converted before the body so statements its own conversion
                // defers (an inlined function inside an index) stay separable
                // from the body's.
                let reset_cond = match &x.reset {
                    Some(reset) => {
                        let cond = build_reset_condition(context, reset)?;
                        let pending = std::mem::take(&mut context.pending_statements);
                        Some((cond, pending))
                    }
                    None => None,
                };

                let mut statements = vec![];
                for stmt in &x.statements {
                    let stmts: Vec<sir::Statement> = Conv::conv(context, stmt)?;
                    statements.extend(stmts);
                }

                let clock_elem =
                    edge_element(context, x.clock.id, &x.clock.index, &x.clock.comptime.token)?;
                let clock_event = Event::Clock(x.clock.id, clock_elem);
                let mut event_statements: HashMap<Event, Vec<sir::Statement>> = HashMap::default();

                if let Some(reset) = &x.reset {
                    let (mut cond, mut clock_stmts) = reset_cond.unwrap();
                    let head = statements.remove(0);
                    let (mut true_side, mut false_side) = head.split_if_reset().unwrap();
                    // Statements after `if_reset` run on both reset and clock
                    // edges, so append to both branches instead of dropping them.
                    true_side.extend(statements.iter().cloned());
                    false_side.extend(statements);

                    // The `negedge rst_n` arm of the sensitivity list: an async
                    // reset must also reach a block whose clock is stopped, and
                    // no clock-edge test can express that.  Reaching a block
                    // through both arms in one step runs its reset branch twice,
                    // as it does in SystemVerilog.  A sync reset has no such arm.
                    if reset_is_async(context, reset.id) {
                        let elem =
                            edge_element(context, reset.id, &reset.index, &reset.comptime.token)?;
                        event_statements.insert(Event::Reset(reset.id, elem), true_side.clone());
                    }

                    // The `if (rst)` of the emitted body: a reset produced by
                    // `assign`, by a cast, or by another `always_ff` has no
                    // assertion event and is reached only this way.
                    //
                    // An unknown reset takes the data branch for either polarity.
                    // Swapping the branches for active-low is equivalent to !rst
                    // only in two-state simulation.
                    if reset_active_low(context, reset.id) {
                        if context.config.use_4state {
                            cond = sir::Expression::Unary {
                                op: air::Op::LogicNot,
                                x: Box::new(cond),
                                width: 1,
                                expr_context: sir::ExpressionContext {
                                    width: 1,
                                    signed: false,
                                },
                            };
                        } else {
                            std::mem::swap(&mut true_side, &mut false_side);
                        }
                    }
                    clock_stmts.push(sir::Statement::If(sir::IfStatement {
                        cond: Some(cond),
                        true_side,
                        false_side,
                    }));
                    event_statements.insert(clock_event, clock_stmts);
                } else {
                    event_statements.insert(clock_event, statements);
                }

                Ok(crate::ir::convert::declaration::Declaration {
                    event_statements,
                    comb_statements: CombList::default(),
                    child_modules: vec![],
                    derived_clock_candidates: vec![],
                    external_components: vec![],
                    tb_variables: vec![],
                    tb_reset_nets: vec![],
                    hier_instances: vec![],
                })
            }
            air::Declaration::Inst(x) => Conv::conv(context, x.as_ref()),
            air::Declaration::Initial(x) => {
                context.in_initial = true;
                let mut initial_statements = vec![];
                let mut conv_err = None;
                for stmt in &x.statements {
                    match Conv::conv(context, stmt) {
                        Ok(stmts) => {
                            let stmts: Vec<sir::Statement> = stmts;
                            initial_statements.extend(stmts);
                        }
                        Err(e) => {
                            conv_err = Some(e);
                            break;
                        }
                    }
                }
                context.in_initial = false;
                if let Some(e) = conv_err {
                    return Err(e);
                }
                let mut event_statements = HashMap::default();
                event_statements.insert(Event::Initial, initial_statements);
                Ok(crate::ir::convert::declaration::Declaration {
                    event_statements,
                    comb_statements: CombList::default(),
                    child_modules: vec![],
                    derived_clock_candidates: vec![],
                    external_components: vec![],
                    tb_variables: vec![],
                    tb_reset_nets: vec![],
                    hier_instances: vec![],
                })
            }
            air::Declaration::Final(x) => {
                let mut final_statements = vec![];
                for stmt in &x.statements {
                    let stmts: Vec<sir::Statement> = Conv::conv(context, stmt)?;
                    final_statements.extend(stmts);
                }
                let mut event_statements = HashMap::default();
                event_statements.insert(Event::Final, final_statements);
                Ok(crate::ir::convert::declaration::Declaration {
                    event_statements,
                    comb_statements: CombList::default(),
                    child_modules: vec![],
                    derived_clock_candidates: vec![],
                    external_components: vec![],
                    tb_variables: vec![],
                    tb_reset_nets: vec![],
                    hier_instances: vec![],
                })
            }
            air::Declaration::Unsupported(token) => {
                Err(SimulatorError::unsupported_description(token))
            }
            air::Declaration::External(x) => {
                let mut connects = vec![];
                for c in &x.connects {
                    let expr: sir::Expression = Conv::conv(context, &c.expr)?;
                    // Only a plain (unindexed, unselected) variable
                    // connection can serve as a component output.
                    let output_id = c.output.as_ref().and_then(|dst| {
                        (dst.index.indices.is_empty()
                            && dst.select.0.is_empty()
                            && dst.select.1.is_none())
                        .then_some(dst.id)
                    });
                    let output = match output_id {
                        Some(id) => {
                            let meta = context.scope().variable_meta.get(&id);
                            let Some((meta, element)) =
                                meta.and_then(|x| Some((x, x.elements.first()?)))
                            else {
                                return Err(SimulatorError::unsupported_description(&c.token));
                            };
                            Some(ExternalOutput {
                                offset: element.current,
                                native_bytes: meta.native_bytes,
                                width: meta.width,
                                name: resource_table::insert_str(&meta.path.to_string()),
                            })
                        }
                        None => None,
                    };
                    // Clock/reset events fire on the connected variable;
                    // input-only (modport) connections carry it in the
                    // expression rather than `output`. Hierarchical
                    // references have no VarId here; their event key is
                    // recovered after hier resolution in module conv.
                    let event_var = output_id.or_else(|| {
                        if !(c.is_clock || c.is_reset) {
                            return None;
                        }
                        if let air::Expression::Term(term) = &c.expr
                            && let air::Factor::Variable(var_id, _, _, _) = term.as_ref()
                        {
                            Some(*var_id)
                        } else {
                            None
                        }
                    });
                    connects.push(sir::ExternalConnect {
                        port: c.port,
                        expr,
                        output,
                        input: c.input,
                        group: c.group,
                        member: c.member,
                        event_var: event_var.map(|id| (id, 0)),
                        is_clock: c.is_clock,
                        is_reset: c.is_reset,
                        width: c.width,
                        deferred: None,
                        token: c.token,
                    });
                }
                Ok(crate::ir::convert::declaration::Declaration {
                    event_statements: HashMap::default(),
                    comb_statements: CombList::default(),
                    child_modules: vec![],
                    derived_clock_candidates: vec![],
                    external_components: vec![sir::ExternalComponent {
                        name: x.name,
                        component: x.component,
                        params: x.params.clone(),
                        connects,
                        is_var_form: x.is_var_form,
                        token: x.token,
                    }],
                    tb_variables: vec![],
                    tb_reset_nets: vec![],
                    hier_instances: vec![],
                })
            }
            air::Declaration::Null => Ok(crate::ir::convert::declaration::Declaration {
                event_statements: HashMap::default(),
                comb_statements: CombList::default(),
                child_modules: vec![],
                derived_clock_candidates: vec![],
                external_components: vec![],
                tb_variables: vec![],
                tb_reset_nets: vec![],
                hier_instances: vec![],
            }),
        }
    }
}
