//! A plan compiled into a module ready to run.

use crate::backend::cells::DataflowRt;
#[cfg(not(target_family = "wasm"))]
use crate::backend::events::{EventBlock, Piece, Waiting};
#[cfg(not(target_family = "wasm"))]
use crate::ir::Config;
use crate::ir::analysis::reset::interprets_reset_event;
use crate::ir::build::built::{BuiltBlock, BuiltComb, BuiltStatements};
use crate::ir::build::module::BuiltModule;
#[cfg(not(target_family = "wasm"))]
use crate::ir::build::module::statement_count;
#[cfg(not(target_family = "wasm"))]
use crate::ir::build::tb_code::precompile_tb_bodies;
use crate::ir::convert::context::Context;
#[cfg(not(target_family = "wasm"))]
use crate::ir::hier::cells::HierCells;
use crate::ir::plan::planned::Planned;
#[cfg(not(target_family = "wasm"))]
use crate::ir::plan::planned::{PlannedCells, cells_key};
use crate::ir::stage_time::StageTimer;
use crate::ir::{Event, sir};
#[cfg(not(target_family = "wasm"))]
use crate::parallel::{parallelism, spread};
use crate::simulator_error::SimulatorError;
use crate::{HashMap, HashSet};
use std::sync::Arc;

impl Planned {
    /// Compiles what the files do not hold and puts the code in its place.
    /// `ready` are the cells of the settle where an earlier build in this
    /// process has compiled them.
    pub fn finish(
        self,
        context: &mut Context,
        #[cfg_attr(target_family = "wasm", allow(unused_variables))] ready: Option<Arc<DataflowRt>>,
        mut stage: StageTimer,
    ) -> Result<BuiltModule, SimulatorError> {
        #[cfg_attr(target_family = "wasm", allow(unused_variables))]
        let Planned {
            name,
            token: _,
            ports,
            ff_bytes,
            comb_bytes,
            module_variable_meta,
            events: mut all_event_statements,
            tb_private,
            comb_stmts,
            hier_blocks,
            #[cfg_attr(target_family = "wasm", allow(unused_variables))]
            templates,
            #[cfg(not(target_family = "wasm"))]
            cells,
            required_comb_passes,
            site_table,
            inst_layout,
            derived_clock_schedule,
            nontrivial_comb_scc,
            hier_shared_blocks,
            master_cone,
            external_components,
            tb_variables,
            tb_events,
            rtl_driven,
            fused_comb_offsets,
            comb_touched_offsets,
            event_comb_writes,
            event_access,
            gate_state_base,
            gate_numbers,
        } = self;
        #[cfg(not(target_family = "wasm"))]
        let PlannedCells {
            wanted: dataflow_wanted,
            declined: mut dataflow_declined,
            plan: dataflow_plan,
            known: _,
            layout: dataflow_layout,
            inputs,
            localize: localize_info,
            gates: gate_reads,
            key: dataflow_key,
        } = cells;
        // A template's events are compiled once and called per instance where
        // they can be; everything else runs them laid out.
        let mut hier_nodes: HashMap<Event, Vec<sir::Statement>> = HashMap::default();
        for (event, stmts) in all_event_statements.iter_mut() {
            if stmts
                .iter()
                .any(|s| matches!(s, sir::Statement::HierEvents(_)))
            {
                hier_nodes.insert(event.clone(), stmts.clone());
            }
            crate::ir::hier::expand_unless(stmts, |_| false);
        }
        // Event code marks the dataflow readers of what it stores.
        #[cfg(not(target_family = "wasm"))]
        {
            context.df_event_marks = dataflow_layout.as_ref().map(|l| {
                crate::backend::runtime::hold_dirty_sink(l.words);
                l.event_marks()
            });
        }
        // Event statements preserve source order (no topological sorting).
        // NBA semantics: reads come from current, writes go to next, then
        // ff_commit copies next → current. Source order must be preserved
        // for sequential writes to the same variable.
        #[cfg_attr(target_family = "wasm", allow(unused_mut))]
        let mut marking_events: HashSet<Event> = HashSet::default();
        #[cfg(not(target_family = "wasm"))]
        let shared_events = crate::backend::shared_events::SharedEvents::new(
            hier_nodes.values().flatten(),
            context.config.use_4state,
            context.df_event_marks.as_ref(),
        );
        let reference = context.config.validate.then(|| {
            crate::ir::run::reference::ReferenceSource::new(&comb_stmts, &all_event_statements)
        });
        #[cfg(not(target_family = "wasm"))]
        let slow_resets: HashSet<Event> = all_event_statements
            .iter()
            .filter(|(event, stmts)| interprets_reset_event(event, stmts))
            .map(|(event, _)| event.clone())
            .collect();
        #[cfg(not(target_family = "wasm"))]
        let mut event_pieces: Vec<(Event, Vec<Piece>)> = Vec::new();
        let mut event_statements: HashMap<Event, BuiltStatements> = HashMap::default();
        for (event, stmts) in all_event_statements {
            // precompile_tb_bodies is the only safe way to compile an initial block:
            // it preserves a settle boundary after a DUT-visible write.
            // An event's code can recombine that write with a following
            // guard, which then polls stale comb state.  And an FF store
            // of a testbench writes its slot directly, which only the
            // interpreter does (`make_ff_stores_direct`).
            let interpreted = cfg!(target_family = "wasm")
                || event.is_initial()
                || event == Event::Final
                || interprets_reset_event(&event, &stmts)
                || !context.compiler.compiles();
            if interpreted {
                #[cfg(not(target_family = "wasm"))]
                let blocks = match event.is_initial() {
                    true => precompile_tb_bodies(context, stmts, &tb_private),
                    false => vec![BuiltBlock::Interpreted(stmts)],
                };
                #[cfg(target_family = "wasm")]
                let blocks = vec![BuiltBlock::Interpreted(stmts)];
                event_statements.insert(event, BuiltStatements(blocks));
                continue;
            }
            #[cfg(not(target_family = "wasm"))]
            {
                let pieces = crate::backend::events::prepare_event(
                    stmts,
                    context.df_event_marks.as_ref(),
                    hier_nodes
                        .get(&event)
                        .map(|nodes| (&nodes[..], &shared_events)),
                    context.config.use_4state,
                );
                event_pieces.push((event, pieces));
            }
        }
        stage.mark("event code");
        #[cfg(not(target_family = "wasm"))]
        let compile_cells = || -> Option<Arc<DataflowRt>> {
            ready.or_else(|| {
                let plan = Arc::unwrap_or_clone(dataflow_plan?);
                let last = inputs.as_ref().map(|i| i.last.part("code"));
                let from = crate::backend::cells::Source {
                    stmts: comb_stmts.clone(),
                    last: last.unwrap_or_default(),
                    // Only read to plan other cells.
                    inputs: inputs.filter(|_| plan.regroup.is_some()),
                    localize: localize_info,
                    gates: gate_reads,
                    config: context.config.clone(),
                    key: dataflow_key,
                    by_word: false,
                };
                let limits = crate::backend::cells::Limits::default();
                let runs = crate::backend::cells::CellRuns::Unknown;
                let (rt, _) = crate::backend::cells::compile(Arc::new(from), plan, &limits, runs)?;
                let rt = Arc::new(rt);
                crate::backend::cells::cache_put(dataflow_key, Arc::clone(&rt));
                Some(rt)
            })
        };
        #[cfg(not(target_family = "wasm"))]
        let compile_cells = || {
            let made = templates
                .iter()
                .map(|t| template_cells_for(t, &context.config));
            let made: Option<Vec<_>> = made.collect();
            (
                compile_cells(),
                made.expect("nothing stops the compile of a template"),
            )
        };
        // The cells and the events the files did not hold compile side by
        // side.  The events are placed after, in one order.
        #[cfg(not(target_family = "wasm"))]
        let (dataflow_rt, template_cells) = {
            let marks = context.df_event_marks.as_ref();
            let mut waiting: Vec<&mut Waiting> = event_pieces
                .iter_mut()
                .flat_map(|(_, pieces)| pieces)
                .filter_map(|p| match p {
                    Piece::Waiting(w) if !w.is_made() => Some(&mut **w),
                    _ => None,
                })
                .collect();
            waiting.sort_by_cached_key(|w| std::cmp::Reverse(w.mass()));
            let rt = if waiting.is_empty() {
                compile_cells()
            } else {
                std::thread::scope(|s| {
                    let threads = parallelism().clamp(1, 8).min(waiting.len());
                    let events = std::thread::Builder::new()
                        .stack_size(crate::IR_WALK_STACK_BYTES)
                        .spawn_scoped(s, move || spread(waiting, threads, |w| w.make(marks)))
                        .expect("spawn event compiler");
                    let rt = compile_cells();
                    if let Err(panic) = events.join() {
                        std::panic::resume_unwind(panic);
                    }
                    rt
                })
            };
            for (event, pieces) in event_pieces {
                let blocks = crate::backend::events::place_event(pieces, marks);
                // Interpreted code stores and pushes without marking.
                let marks_all = |b: &EventBlock| match (b, marks) {
                    (EventBlock::Interpreted(v), Some((m, _))) => !v
                        .iter()
                        .any(|s| crate::ir::opt::dataflow::changes_unmarked(s, m)),
                    _ => true,
                };
                if marks.is_some() && blocks.iter().all(marks_all) {
                    marking_events.insert(event.clone());
                }
                let blocks = blocks.into_iter().map(BuiltBlock::from).collect();
                event_statements.insert(event, BuiltStatements(blocks));
            }
            rt
        };
        if context.df_event_marks.is_some() && crate::ir::opt::dataflow::diag() {
            eprintln!(
                "[dataflow] events marking their readers: {}/{}",
                marking_events.len(),
                event_statements.len(),
            );
            for (event, stmts) in &event_statements {
                if marking_events.contains(event) {
                    continue;
                }
                let interpreted: usize = stmts
                    .0
                    .iter()
                    .map(|b| match b {
                        BuiltBlock::Interpreted(v) => v.len(),
                        _ => 0,
                    })
                    .sum();
                eprintln!(
                    "[dataflow]   unmarked event {event:?}: blocks={} interpreted_stmts={interpreted}",
                    stmts.0.len(),
                );
            }
        }
        context.df_event_marks = None;

        #[cfg(not(target_family = "wasm"))]
        // Template instances read their marks with or without a root set.
        let dataflow = dataflow_layout
            .filter(|_| dataflow_rt.is_some() || !templates.is_empty())
            .map(|layout| {
                Arc::new(crate::backend::cells::CellSpace {
                    root: dataflow_rt,
                    templates: template_cells,
                    layout,
                })
            });
        #[cfg(not(target_family = "wasm"))]
        if dataflow_wanted && dataflow.is_none() && dataflow_declined.is_none() {
            dataflow_declined = Some("the cells did not compile".into());
        }
        #[cfg(not(target_family = "wasm"))]
        if let Some(why) = dataflow_declined {
            let name = name.to_string();
            if crate::ir::opt::dataflow::diag() {
                eprintln!("[dataflow] declined {name}: {why}");
            }
            crate::residency::record_fallback("dataflow_declined", &name);
        }
        #[cfg(target_family = "wasm")]
        let dataflow: Option<Arc<crate::backend::cells::CellSpace>> = None;

        #[cfg(not(target_family = "wasm"))]
        let has_hier_cells = hier_blocks.is_some();
        let comb_statements = if let Some(blocks) = hier_blocks {
            BuiltComb::Ready(blocks)
        } else {
            BuiltComb::Lazy(comb_stmts.clone())
        };

        #[cfg(not(target_family = "wasm"))]
        if context.compiler.compiles() {
            let count = |blocks: &[BuiltBlock]| -> usize {
                let left = blocks.iter().map(|b| match b {
                    BuiltBlock::Interpreted(v) => statement_count(v),
                    _ => 0,
                });
                left.sum()
            };
            let root = dataflow.as_ref().and_then(|d| d.root.as_ref());
            let comb = match root {
                Some(rt) => {
                    let left = rt.jit.interp.iter().map(|(_, v)| statement_count(v));
                    left.sum()
                }
                None if has_hier_cells => 0,
                None => statement_count(&comb_stmts),
            };
            let templates = dataflow.iter().flat_map(|d| &d.templates);
            let templates = templates.flat_map(|rt| &rt.jit.interp);
            let comb = comb + templates.map(|(_, v)| statement_count(v)).sum::<usize>();
            let events = event_statements.iter().filter(|(event, stmts)| {
                !(event.is_initial()
                    || **event == Event::Final
                    || slow_resets.contains(event)
                    || stmts.0.is_empty())
            });
            let events: usize = events.map(|(_, s)| count(&s.0)).sum();
            crate::residency::record_interpreted(&name.to_string(), comb + events);
        }

        stage.mark("post-event");

        Ok(BuiltModule {
            name,
            ports,
            ff_bytes,
            comb_bytes,
            use_4state: context.config.use_4state,
            module_variable_meta,
            event_statements,
            comb_statements,
            required_comb_passes,
            site_table,
            inst_layout,
            derived_clock_schedule,
            nontrivial_comb_scc,
            hier_shared_blocks,
            master_cone,
            dataflow,
            external_components,
            tb_variables,
            tb_events,
            rtl_driven,
            fused_comb_offsets,
            comb_touched_offsets,
            event_comb_writes,
            event_access,
            gate_state_base,
            event_gates: gate_numbers,
            marking_events,
            settle_info: Default::default(),
            reference,
        })
    }
}

/// The cells of `template`, compiled or as another build left them.
#[cfg(not(target_family = "wasm"))]
fn template_cells_for(template: &HierCells, config: &Config) -> Option<Arc<DataflowRt>> {
    use crate::backend::cells::{self, CellRuns, Limits, Source};
    let mut h = crate::fingerprint::Fp128::new();
    std::hash::Hash::hash(&template.plan, &mut h);
    let stmts = &template.source.stmts;
    let key = cells_key(h.finish_128(), stmts, config, None, &[]);
    let _claim = match cells::cache_get(key) {
        Ok(rt) => return Some(rt),
        Err(claim) => claim,
    };
    let source = Source {
        stmts: Arc::clone(stmts),
        inputs: None,
        localize: None,
        gates: Vec::new(),
        config: config.clone(),
        last: template.source.inputs.last.part("code"),
        key,
        by_word: true,
    };
    let plan = template.plan.clone();
    let limits = Limits::default();
    let (rt, _) = cells::compile(Arc::new(source), plan, &limits, CellRuns::Unknown)?;
    let rt = Arc::new(rt);
    cells::cache_put(key, Arc::clone(&rt));
    Some(rt)
}
