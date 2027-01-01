//! The simulation IR (SIR) and what is made of it.
//!
//! The analyzer's IR is converted to SIR (`sir::Statement`, `sir::Expression`),
//! whose operands are offsets into the storage of a module.  All passes work
//! on it, and compiled code is made from it.  A `BuiltModule` holds the result
//! for one design; an [`Ir`] is that bound to storage of its own, with the
//! statements the interpreter runs.

pub mod analysis;
pub(crate) mod build;
pub(crate) mod comb;
pub(crate) mod convert;
mod event;
pub(crate) mod hier;
pub mod interp;
pub(crate) mod keep;
pub(crate) mod opt;
pub mod plan;
pub mod run;
pub mod sir;
pub(crate) mod stage_time;
pub(crate) mod variable;

use crate::switches::{Check, Diag};
pub use crate::write_log::{WriteLogBuffer, ff_commit_from_log, ff_commit_from_log_marking};
pub use analysis::big_array::BigArrayFold;
pub use build::built::{BuiltBlock, BuiltStatements};
#[cfg(not(target_family = "wasm"))]
pub use build::kept::KeptPlans;
pub use build::module::{BuiltModule, Module};
pub use build::session::{BuildSession, ModuleCache};
pub use convert::context::{Context, Conv};
pub use event::Event;
pub use interp::{ExternalComponentInst, ExternalConnectInst};
pub use opt::comb_fusion::force_disable as force_disable_comb_fusion;
pub use opt::dead_var_dce::force_disable as force_disable_dead_var_dce;
pub use opt::field_unfuse::force_disable as force_disable_field_unfuse;
pub use plan::derived_clock::{DerivedClock, DerivedClockSchedule, DerivedReset, EdgeCandidate};
pub use variable::{
    ModuleVariableMeta, ModuleVariables, VarOffset, Variable, VariableElement, VariableMeta,
    create_variable_meta, native_bytes, read_native_value, read_payload, strided_span, value_size,
    write_native_value, write_payload,
};
pub use veryl_analyzer::ir::{Op, Type, VarId, VarPath};
pub use veryl_analyzer::value::Value;

use crate::backend::CompiledEvent;
use crate::sim_status::SimStatus;
use crate::simulator::SimProfile;
use crate::simulator_error::SimulatorError;
use crate::{HashMap, HashSet};
use std::env;
use std::path::PathBuf;
use std::rc::Rc;
use std::sync::Arc;
#[cfg(not(target_family = "wasm"))]
use std::sync::atomic::Ordering;

use veryl_analyzer::ir as air;
use veryl_analyzer::value::MaskCache;
use veryl_parser::resource_table::StrId;
use veryl_parser::token_range::TokenRange;

pub struct Ir {
    pub name: StrId,
    pub token: TokenRange,
    pub ports: HashMap<VarPath, VarId>,
    pub ff_values: Box<[u8]>,
    pub comb_values: Box<[u8]>,
    pub use_4state: bool,
    /// See `Config::abstract_reset_active_high`.
    pub abstract_reset_active_high: bool,
    pub module_variables: ModuleVariables,
    /// See `Module::tb_variables`.
    pub tb_variables: HashMap<VarId, Variable>,
    /// See `Module::tb_events`.
    pub tb_events: HashMap<StrId, Event>,
    pub event_statements: HashMap<Event, Vec<interp::Statement>>,
    /// See `Module::marking_events`.
    pub(crate) marking_events: HashSet<Event>,
    /// Unified comb statements: all port connections, child comb, and internal
    /// comb combined into a single dependency-sorted list.
    pub comb_statements: crate::ir::build::built::CombStatements,
    /// Number of eval_comb passes needed for full convergence.
    /// Pre-computed from backward edges in the sorted comb statement list.
    pub required_comb_passes: usize,
    /// See [`Ir::skip_settle_converge_check`].
    settle_converge_check_skipped: bool,
    /// FF write site table: compile-time metadata for each FF write site,
    /// built at BuiltModule conv time.  Consumed by phases that need to
    /// reason about FF writes statically (write-log buffer sizing, NBA
    /// invariant checks, per-Inst metadata for MT-ready commit).
    pub site_table: plan::site_table::SiteTable,
    /// Per-top-level-Inst FF byte range metadata.  Foundation for
    /// cache-line aligned padding and per-Inst independent commit.
    pub inst_layout: plan::inst_layout::InstLayout,
    /// FF write log buffer.  Sized at Ir construction time from
    /// `site_table.len()`; FF writes (compiled + interpreted) push entries
    /// during event evaluation and `ff_commit_from_log` applies them
    /// at cycle end.
    ///
    /// Heap-allocated (`Box`) so the buffer's address is stable across
    /// moves of the surrounding `Ir`/`Simulator`: compiled code holds a raw
    /// pointer baked into each `Statement::Compiled` at construction.
    pub write_log_buffer: Box<crate::write_log::WriteLogBuffer>,
    /// Whether FF classification optimization is disabled.
    pub disable_ff_opt: bool,
    /// Derived (gated / FF-divided) clocks in this module; empty when none.
    pub derived_clock_schedule: DerivedClockSchedule,
    /// Diagnostic: number of nontrivial SCCs found in the comb
    /// graph.  Real combinational loops are rejected by `analyze_dependency`,
    /// so any non-zero value here indicates duplicate BuiltStatements in
    /// the simulator IR assembly.  See `Module::nontrivial_comb_scc`.
    pub nontrivial_comb_scc: usize,
    /// See `Module::hier_shared_blocks`.
    pub hier_shared_blocks: usize,
    /// Hierarchy template instances run in this design: only then does a
    /// settle touch their per-thread state and partitions.
    has_hier_templates: bool,
    /// See `Module::master_cone`.
    pub master_cone: Option<Vec<interp::Statement>>,
    /// See `Module::master_cone_marks`, as absolute dirty bits.
    pub master_cone_marks: Vec<u32>,
    /// See `Module::dataflow`.
    pub dataflow: Option<Arc<crate::backend::cells::CellSpace>>,
    /// See `Module::dataflow_interp`.
    dataflow_interp: HashMap<(usize, usize), Vec<interp::Statement>>,
    /// The hierarchy class runs the root cells call, by run number.
    pub(crate) hier_runs: crate::ir::run::hier::Runs,
    /// Cells whose inputs changed since they last ran.
    pub(crate) dataflow_dirty: std::cell::RefCell<Vec<u64>>,
    /// Whether the dirty words record everything that moved since the last
    /// dataflow settle.  Cleared when they cannot: a settle on the regular
    /// path, `dataflow_mark_all`, new cells, a CHECK mismatch.  The next
    /// dataflow settle then runs every cell.
    pub(crate) dataflow_live: std::cell::Cell<bool>,
    /// Notes what the settles would run, for better cells.
    #[cfg(not(target_family = "wasm"))]
    dataflow_record: std::cell::RefCell<Option<opt::regroup::Recorder>>,
    /// New cells being made from what the recorder saw.
    #[cfg(not(target_family = "wasm"))]
    dataflow_next: crate::backend::cell_swap::Stage,
    /// The same record of each template's cells.
    #[cfg(not(target_family = "wasm"))]
    hier_records: std::cell::RefCell<Vec<run::hier::Record>>,
    /// Compare every Nth dataflow settle against a full rerun (0: never);
    /// from `VERYL_SIM_CHECK=dataflow`.
    pub(crate) dataflow_check: std::cell::Cell<u64>,
    dataflow_check_settles: std::cell::Cell<u64>,
    /// Panic on a mismatching check; from `VERYL_SIM_CHECK=panic`.
    pub(crate) dataflow_check_panic: std::cell::Cell<bool>,
    /// Variables the checks found different, summed over checks.
    pub(crate) dataflow_check_mismatches: std::cell::Cell<u64>,
    /// See `Module::reference`.
    pub(crate) reference: Option<run::reference::Reference>,
    /// See `Config::validate_stride`.
    pub validate_stride: u64,
    /// User-defined component instances (`$comp::<name>`), fired by
    /// the simulator around event evaluation.
    pub external_components: Vec<ExternalComponentInst>,
    /// Base seed for per-instance component seeds (from `[test] seed` or
    /// `--seed`).
    pub seed: u64,
    /// Resolved component libraries, keyed by export name. Missing
    /// entries fall back to the in-process static registry.
    pub component_libraries: std::collections::HashMap<String, ComponentLibrary>,
    /// Base directory for component file I/O (the project root). Relative
    /// reads resolve against it; relative writes go to a per-test output
    /// directory beneath it. `None` leaves paths process-CWD relative.
    pub component_file_base: Option<PathBuf>,
    /// Runtime arguments (`veryl test --runtime-arg`), read by
    /// `$tb::runtime_args` and components.
    pub runtime_args: crate::runtime_arg::RuntimeArgs,
    /// See `Module::rtl_driven`.
    pub rtl_driven: HashSet<VarOffset>,
    /// See `Module::comb_touched_offsets`.  Consumed by the testbench's
    /// comb-dirty filter (`tb_dirty::TbDirtyFilter`).
    pub comb_touched_offsets: std::sync::Arc<crate::HashSet<crate::ir::VarOffset>>,
    /// See `Module::event_comb_writes`.
    pub event_comb_writes: HashMap<Event, Option<Vec<(isize, isize)>>>,
    /// See `Module::event_access`.
    pub event_access: HashMap<Event, Option<analysis::event_access::EventAccess>>,
    /// See `Module::gate_state_base`.
    pub gate_state_base: u32,
    /// See `Module::event_gates`.
    pub event_gates: HashMap<Event, (u32, u32)>,
    /// Whether anything but cells has bits in the dirty words: event gates or
    /// watched clock and reset nets.
    pub(crate) gated: bool,
    /// See `Module::settle_info`.
    pub(crate) settle_info: crate::tb_dirty::SettleInfoCache,
    /// `declared_reset_polarity` by storage address, gathered in one walk of
    /// the hierarchy the first time a testbench drives a reset.
    declared_reset_polarities: std::sync::OnceLock<HashMap<usize, Option<bool>>>,
    /// See `Module::fused_comb_offsets` (diagnostic; consumed by the
    /// dual-run checker to skip storage the fusion pass retired).
    pub fused_comb_offsets: Vec<isize>,
}

/// A built component library on disk and the type name to look up in it.
#[derive(Clone, Debug)]
pub struct ComponentLibrary {
    pub path: PathBuf,
    pub type_name: String,
}

/// The storage of an `Ir` at one point, and how full its write log was.
pub(crate) struct Snapshot {
    pub(crate) ff: Vec<u8>,
    pub(crate) comb: Vec<u8>,
    pub(crate) log: run::reference::LogMark,
}

impl Ir {
    pub fn from_module(module: Module, config: &Config, token: TokenRange) -> Ir {
        // A cone mark the layout has no partition for would leave its cell's
        // readers unmarked, so the cone gives way to full settles instead.
        let cone_marks: Option<Vec<u32>> = match module.dataflow.as_ref() {
            None => Some(Vec::new()),
            Some(d) => module
                .master_cone_marks
                .iter()
                .map(|&(p, cell)| Some(d.layout.hier_partition(p as usize)?.word_base * 64 + cell))
                .collect(),
        };
        let (master_cone, master_cone_marks) = match cone_marks {
            Some(marks) => (module.master_cone, marks),
            None => (None, Vec::new()),
        };
        let gated = !module.event_gates.is_empty() || !module.derived_clock_schedule.is_empty();
        let mut ir = Ir {
            name: module.name,
            token,
            ports: module.ports,
            ff_values: module.ff_values,
            comb_values: module.comb_values,
            use_4state: config.use_4state,
            abstract_reset_active_high: config.abstract_reset_active_high,
            module_variables: module.module_variables,
            tb_variables: module.tb_variables,
            tb_events: module.tb_events,
            event_statements: module.event_statements,
            marking_events: module.marking_events,
            comb_statements: module.comb_statements,
            required_comb_passes: module.required_comb_passes,
            settle_converge_check_skipped: false,
            write_log_buffer: {
                let (narrow_cap, wide_cap) = write_log_capacity(&module.site_table);
                Box::new(crate::write_log::WriteLogBuffer::with_capacity(
                    narrow_cap, wide_cap,
                ))
            },
            site_table: module.site_table,
            inst_layout: module.inst_layout,
            disable_ff_opt: config.disable_ff_opt,
            derived_clock_schedule: module.derived_clock_schedule,
            nontrivial_comb_scc: module.nontrivial_comb_scc,
            hier_shared_blocks: module.hier_shared_blocks,
            has_hier_templates: module.hier_shared_blocks > 0
                || module
                    .dataflow
                    .as_ref()
                    .is_some_and(|d| d.layout.partitions.iter().any(|p| p.template.is_some())),
            master_cone,
            master_cone_marks,
            dataflow_dirty: std::cell::RefCell::new(vec![
                0;
                module
                    .dataflow
                    .as_ref()
                    .map_or(0, |d| d.layout.words)
            ]),
            dataflow_live: std::cell::Cell::new(false),
            #[cfg(not(target_family = "wasm"))]
            dataflow_record: std::cell::RefCell::new(
                module
                    .dataflow
                    .as_ref()
                    .and_then(|d| d.root_set())
                    .and_then(|rt| {
                        let to = rt.plan.regroup.clone()?;
                        Some(opt::regroup::Recorder::new(to, vec![(0, 0)], &rt.localized))
                    }),
            ),
            #[cfg(not(target_family = "wasm"))]
            dataflow_next: Default::default(),
            #[cfg(not(target_family = "wasm"))]
            hier_records: Default::default(),
            dataflow_check: std::cell::Cell::new(if config.validate {
                config.validate_stride.max(1)
            } else {
                dataflow_check_stride()
            }),
            dataflow_check_settles: std::cell::Cell::new(0),
            dataflow_check_panic: std::cell::Cell::new(config.validate || dataflow_check_panic()),
            dataflow_check_mismatches: std::cell::Cell::new(0),
            dataflow: module.dataflow,
            dataflow_interp: module.dataflow_interp.into_iter().collect(),
            hier_runs: Vec::new(),
            reference: module.reference,
            validate_stride: config.validate_stride,
            external_components: module.external_components,
            seed: config.seed,
            component_libraries: config.component_libraries.clone(),
            component_file_base: config.component_file_base.clone(),
            runtime_args: config.runtime_args.clone(),
            rtl_driven: module.rtl_driven,
            fused_comb_offsets: module.fused_comb_offsets,
            comb_touched_offsets: module.comb_touched_offsets,
            event_comb_writes: module.event_comb_writes,
            event_access: module.event_access,
            gate_state_base: module.gate_state_base,
            gated,
            event_gates: module.event_gates,
            settle_info: module.settle_info,
            declared_reset_polarities: Default::default(),
        };
        // Hand every compiled statement the WriteLogBuffer's heap-stable
        // address, so its code pushes without a TLS lookup.
        ir.install_write_log_ptr();
        ir.run_every_gate();
        if let Some(space) = ir.dataflow.clone() {
            let base = ir.dataflow_dirty.borrow_mut().as_mut_ptr();
            ir.write_log_buffer.df_dirty = base;
            // The interpreted cells come from statements numbered before the
            // partitions were, so they take theirs from the comb list's.
            let mut partitions = HashMap::default();
            // Unbuilt statements hold no template instance.
            for s in ir.comb_statements.built().unwrap_or_default() {
                collect_partitions(s, ir.comb_values.as_ptr(), &mut partitions);
            }
            let mut interp: HashMap<usize, HashMap<usize, Vec<interp::Statement>>> =
                HashMap::default();
            for ((p, k), v) in std::mem::take(&mut ir.dataflow_interp) {
                if space.layout.partitions[p].template.is_some() {
                    interp.entry(p).or_default().insert(k, v);
                } else {
                    ir.dataflow_interp.insert((p, k), v);
                }
            }
            let patch = HierPatch {
                space: &space,
                interp: interp.into_iter().map(|(p, v)| (p, Rc::new(v))).collect(),
                partitions,
                bits: base,
                comb: ir.comb_values.as_ptr(),
                log_buf: (&*ir.write_log_buffer) as *const _
                    as *mut crate::write_log::WriteLogBuffer as *mut u8,
                compare_inputs: space.root_set().is_none(),
            };
            for s in ir.comb_statements.built_mut() {
                patch.apply(s);
            }
            for v in ir.dataflow_interp.values_mut() {
                for s in v {
                    patch.apply(s);
                }
            }
            let mut runs = Vec::new();
            for s in ir.comb_statements.built().unwrap_or_default() {
                collect_hier_runs(s, &mut runs);
            }
            ir.hier_runs = runs;
            #[cfg(not(target_family = "wasm"))]
            {
                let records = run::hier::records(&ir.hier_runs, &space.layout);
                ir.hier_records = records.into();
            }
        }
        ir.backend_diag();
        if Diag::Varmap.on() {
            ir.dump_varmap();
        }
        ir
    }

    /// A top-level variable, or a testbench-facing variable of a nested test
    /// module.
    pub fn variable(&self, id: &VarId) -> Option<&Variable> {
        self.module_variables
            .variables
            .get(id)
            .or_else(|| self.tb_variables.get(id))
    }

    /// True when the reset net `id` asserts LOW.  The polarity-agnostic
    /// `reset` type carries none of its own, so a declaration on the ports the
    /// net reaches decides — their `if_reset` blocks were lowered against it —
    /// and `[build] reset_type` is the fallback when none does.
    pub fn reset_active_low(&self, id: &VarId) -> bool {
        let var = self.variable(id);
        match var.map(|x| &x.r#type.kind) {
            Some(air::TypeKind::ResetAsyncHigh) | Some(air::TypeKind::ResetSyncHigh) => false,
            Some(air::TypeKind::ResetAsyncLow) | Some(air::TypeKind::ResetSyncLow) => true,
            _ => var
                .and_then(|v| self.declared_reset_polarity(v))
                .unwrap_or(!self.abstract_reset_active_high),
        }
    }

    /// The polarity declared for the net `var` denotes, found through the
    /// storage it shares with connected ports.  `None` when nothing declares
    /// one or the declarations disagree — neither leaves a level to pick.
    fn declared_reset_polarity(&self, var: &Variable) -> Option<bool> {
        let &ptr = var.current_values.first()?;
        let polarities = self.declared_reset_polarities.get_or_init(|| {
            let mut polarities: HashMap<usize, Option<bool>> = HashMap::default();
            self.module_variables
                .for_each_first_storage(|r#type, first| {
                    let active_low = match r#type.kind {
                        air::TypeKind::ResetAsyncHigh | air::TypeKind::ResetSyncHigh => false,
                        air::TypeKind::ResetAsyncLow | air::TypeKind::ResetSyncLow => true,
                        _ => return,
                    };
                    polarities
                        .entry(first as usize)
                        .and_modify(|p| {
                            if *p != Some(active_low) {
                                *p = None;
                            }
                        })
                        .or_insert(Some(active_low));
                });
            polarities
        });
        polarities.get(&(ptr as usize)).copied().flatten()
    }

    /// Reset-typed ports of the top module — the nets an external driver
    /// supplies.  Sorted by path so a caller picking one is deterministic.
    pub fn reset_ports(&self) -> Vec<VarId> {
        let mut ports: Vec<(&VarPath, &VarId)> = self
            .ports
            .iter()
            .filter(|(_, id)| {
                self.module_variables
                    .variables
                    .get(*id)
                    .is_some_and(|x| x.r#type.is_reset())
            })
            .collect();
        ports.sort_by(|a, b| a.0.cmp(b.0));
        ports.into_iter().map(|(_, id)| *id).collect()
    }

    /// `VERYL_SIM_DIAG=varmap`: every variable element's storage offset with its
    /// hierarchical path — the table an emitted-code offset is joined against
    /// to name the signal behind it.
    fn dump_varmap(&self) {
        // Millions of lines on a large design, and stderr is unbuffered: hold
        // one buffer for the whole dump.
        use std::io::Write;
        let stderr = std::io::stderr();
        let mut out = std::io::BufWriter::new(stderr.lock());
        let comb_base = self.comb_values.as_ptr() as usize;
        let comb_end = comb_base + self.comb_values.len();
        let ff_base = self.ff_values.as_ptr() as usize;
        let ff_end = ff_base + self.ff_values.len();
        let mut stack = vec![(String::new(), self.module_variables.clone())];
        while let Some((prefix, m)) = stack.pop() {
            let here = if prefix.is_empty() {
                m.name.to_string()
            } else {
                format!("{prefix}.{}", m.qualified_name())
            };
            for var in m.variables.values() {
                for (i, &p) in var.current_values.iter().enumerate() {
                    let p = p as usize;
                    let (kind, off) = if (comb_base..comb_end).contains(&p) {
                        ("comb", p - comb_base)
                    } else if (ff_base..ff_end).contains(&p) {
                        ("ff", p - ff_base)
                    } else {
                        continue; // external component storage
                    };
                    let _ = writeln!(
                        out,
                        "[varmap] {kind} {off:#x} w={} {here}.{}[{i}]",
                        var.width, var.path
                    );
                }
            }
            stack.extend(m.children().map(|c| (here.clone(), c)));
        }
    }

    /// `VERYL_SIM_DIAG=backend`: report per-event/comb compiled vs interpreted counts
    /// and whether a dataflow comb backend is dispatched.
    fn backend_diag(&self) {
        if !Diag::Backend.on() {
            return;
        }
        fn classify(s: &interp::Statement) -> String {
            match s {
                interp::Statement::HierClass(_) => "HierClass".to_string(),
                interp::Statement::Assign(a) => format!(
                    "Assign dst_width={}{}{}",
                    a.dst_width,
                    if a.select.is_some() { " select" } else { "" },
                    a.dynamic_select
                        .as_ref()
                        .map(|d| format!(
                            " dynsel(elem={} win={} n={} full={})",
                            d.elem_width,
                            d.window,
                            d.num_elements,
                            d.elem_width * d.num_elements
                        ))
                        .unwrap_or_default(),
                ),
                interp::Statement::AssignDynamic(a) => format!(
                    "AssignDynamic dst_width={} n_elem={} full={}{}{}",
                    a.dst_width,
                    a.dst_num_elements,
                    a.dst_width * a.dst_num_elements,
                    if a.select.is_some() { " select" } else { "" },
                    a.dynamic_select
                        .as_ref()
                        .map(|d| format!(
                            " dynsel(elem={} win={} n={} full={})",
                            d.elem_width,
                            d.window,
                            d.num_elements,
                            d.elem_width * d.num_elements
                        ))
                        .unwrap_or_default(),
                ),
                interp::Statement::If(i) => {
                    // Recurse into the bodies so the leaf store that forced the
                    // whole If onto the interpreter is visible.
                    let kids: Vec<String> = i
                        .true_side
                        .iter()
                        .chain(i.false_side.iter())
                        .map(classify)
                        .collect();
                    format!("If{{ {} }}", kids.join("; "))
                }
                interp::Statement::Case(c) => {
                    let kids: Vec<String> = c
                        .arms
                        .iter()
                        .flat_map(|arm| arm.body.iter())
                        .chain(c.default.iter())
                        .map(classify)
                        .collect();
                    format!("Case{{ {} }}", kids.join("; "))
                }
                interp::Statement::For(f) => {
                    let const_range = matches!(f.range.start, interp::RuntimeForBound::Const(..))
                        && matches!(f.range.end, interp::RuntimeForBound::Const(..));
                    let kids: Vec<String> = f.body.iter().map(classify).collect();
                    format!(
                        "For(const_range={}, body_len={}){{ {} }}",
                        const_range,
                        f.body.len(),
                        kids.join("; ")
                    )
                }
                interp::Statement::SystemFunctionCall(_) => "SysFn".to_string(),
                interp::Statement::SequentialBlock(b) => {
                    let kids: Vec<String> = b.iter().map(classify).collect();
                    format!("Seq{{ {} }}", kids.join("; "))
                }
                interp::Statement::TbMethodCall { .. } => "TbMethodCall".to_string(),
                interp::Statement::Break => "Break".to_string(),
                interp::Statement::Event(_) => "Event".to_string(),
            }
        }
        let report = |label: &str, stmts: &[interp::Statement]| {
            let (mut jit, mut interp) = (0usize, 0usize);
            for s in stmts {
                if s.is_compiled() {
                    jit += 1;
                } else if !matches!(s, interp::Statement::Break) {
                    interp += 1;
                }
            }
            eprintln!("  {label}: total={} jit={jit} interp={interp}", stmts.len());
            for s in stmts {
                if !s.is_compiled() && !matches!(s, interp::Statement::Break) {
                    eprintln!("      interp: {}", classify(s));
                }
            }
        };
        eprintln!("=== BackendDiag for {} ===", self.name);
        eprintln!("  dataflow={}", self.dataflow.is_some());
        match self.comb_statements.built() {
            Some(stmts) => report("comb", stmts),
            None => eprintln!("  comb: {:?}", self.comb_stmt_count()),
        }
        let mut events: Vec<_> = self.event_statements.iter().collect();
        events.sort_by_key(|(e, _)| format!("{e:?}"));
        for (event, stmts) in events {
            report(&format!("event {event:?}"), stmts);
        }
        eprintln!("==========================");
    }

    /// The one function that is all of `event`, if there is one.
    pub(crate) fn event_code(&self, event: &Event) -> Option<&Arc<dyn CompiledEvent>> {
        match self.event_statements.get(event)?.as_slice() {
            [interp::Statement::Event(x)] => Some(&x.code),
            _ => None,
        }
    }

    /// Walk every event/comb statement tree and overwrite the placeholder
    /// `log_buf` field in `Statement::Compiled` / `Statement::CompiledBatch`
    /// with the actual heap address of `self.write_log_buffer`.
    ///
    /// Called once at the end of `from_module`.  The address is stable
    /// for `self`'s lifetime because the buffer lives on the heap
    /// inside a `Box`.
    fn install_write_log_ptr(&mut self) {
        let log_buf = (&*self.write_log_buffer) as *const _ as *mut crate::write_log::WriteLogBuffer
            as *mut u8;
        for stmts in self.event_statements.values_mut() {
            for s in stmts {
                interp::patch_stmt_log_buf(s, log_buf);
            }
        }
        for s in self.master_cone.iter_mut().flatten() {
            interp::patch_stmt_log_buf(s, log_buf);
        }
        if let Some(r) = &mut self.reference {
            r.set_log_buf(log_buf);
        }
    }

    pub(crate) fn snapshot(&self) -> Snapshot {
        Snapshot {
            ff: self.ff_values.to_vec(),
            comb: self.comb_values.to_vec(),
            log: run::reference::LogMark::of(&self.write_log_buffer),
        }
    }

    /// Put the storage and the write log back to `at`.
    pub(crate) fn restore(&self, at: &Snapshot) {
        // SAFETY: the snapshot came from these buffers, which nothing
        // borrows between dispatches, and the log is heap-stable.
        unsafe {
            let (ff, comb) = (self.ff_values.as_ptr(), self.comb_values.as_ptr());
            std::ptr::copy_nonoverlapping(at.ff.as_ptr(), ff as *mut u8, at.ff.len());
            std::ptr::copy_nonoverlapping(at.comb.as_ptr(), comb as *mut u8, at.comb.len());
            let log =
                (&*self.write_log_buffer) as *const _ as *mut crate::write_log::WriteLogBuffer;
            at.log.rewind(log);
        }
    }

    /// The comb bytes that hold variables: past them the event gates keep
    /// state only compiled code has.
    pub(crate) fn logic_len(&self) -> usize {
        (self.gate_state_base as usize).min(self.comb_values.len())
    }

    /// Settle the comb again from `before` through the interpreter and panic
    /// when the code that just settled it came out different.
    fn check_whole_settle(&self, before: &Snapshot) {
        let Some(reference) = &self.reference else {
            return;
        };
        let compiled = self.snapshot();
        self.restore(before);
        for _ in 0..self.required_comb_passes {
            reference.run_comb();
        }
        let logic = self.logic_len();
        let differ = self.report_bytes(
            "settle",
            &compiled.comb[..logic],
            &self.comb_values[..logic],
        );
        self.restore(&compiled);
        if differ {
            panic!("the compiled settle differs from the interpreter (see above)");
        }
    }

    /// Print where `compiled` and `reference`, two states of the comb
    /// storage, differ; `false` when they do not.
    pub(crate) fn report_bytes(&self, what: &str, compiled: &[u8], reference: &[u8]) -> bool {
        let differ = compiled
            .iter()
            .zip(reference)
            .enumerate()
            .filter(|(_, (a, b))| a != b);
        let mut count = 0;
        for (i, (a, b)) in differ {
            if count < 32 {
                let name = self.var_name_at(VarOffset::Comb(i as isize));
                eprintln!(
                    "[validate] {what}: comb {i:#x} {} compiled={a:#04x} interpreter={b:#04x}",
                    name.unwrap_or_default(),
                );
            }
            count += 1;
        }
        if count > 32 {
            eprintln!("[validate] {what}: {count} bytes differ");
        }
        count != 0
    }

    /// Leaves this design out of `VERYL_SIM_CHECK=settle`, for a design
    /// known to read in an `always_comb` what a later statement of it writes:
    /// such a read sees the value from before the block ran (IEEE 1800
    /// 9.2.2.2), so another pass may legitimately change it.
    #[doc(hidden)]
    pub fn skip_settle_converge_check(&mut self) {
        self.settle_converge_check_skipped = true;
    }

    /// Hierarchical name of the variable element whose storage holds `off`
    /// (diagnostics).
    pub fn var_name_at(&self, off: VarOffset) -> Option<String> {
        let raw = off.raw();
        if raw < 0 {
            return None;
        }
        let base = if off.is_ff() {
            self.ff_values.as_ptr()
        } else {
            self.comb_values.as_ptr()
        } as usize
            + raw as usize;
        fn find(module: &ModuleVariables, addr: usize, prefix: &str) -> Option<String> {
            for v in module.variables.values() {
                for (k, &p) in v.current_values.iter().enumerate() {
                    let p = p as usize;
                    if (p..p + v.native_bytes.max(1)).contains(&addr) {
                        return Some(format!("{prefix}{}[{k}]", v.path));
                    }
                }
            }
            for child in module.children() {
                if let Some(n) = find(
                    &child,
                    addr,
                    &format!("{prefix}{}.", child.qualified_name()),
                ) {
                    return Some(n);
                }
            }
            None
        }
        find(&self.module_variables, base, "")
    }

    /// The compiled cells and interpreted statements of the settle:
    /// `(all, compiled, interpreted)`.
    pub fn comb_stmt_count(&self) -> (usize, usize, usize) {
        let mut binary = 0;
        let mut interp = 0;
        let mut total = 0;
        #[cfg(not(target_family = "wasm"))]
        if let Some(rt) = self.dataflow.as_ref().and_then(|d| d.root.as_ref()) {
            let of = rt.jit.funcs.iter().zip(&rt.plan.cells);
            for (f, cell) in of {
                if f.is_some() {
                    total += 1;
                    binary += 1;
                } else {
                    total += cell.len();
                    interp += cell.len();
                }
            }
            return (total, binary, interp);
        }
        for s in &self.comb_statements {
            total += 1;
            if s.is_compiled() {
                binary += 1;
            } else {
                interp += 1;
            }
        }
        (total, binary, interp)
    }

    pub fn dump_variables(&self) -> String {
        format!("{}", self.module_variables)
    }

    /// Returns (jit_count, total_count) of top-level statements across all events and comb.
    pub fn jit_stats(&self) -> (usize, usize) {
        let mut jit = 0;
        let mut total = 0;
        for stmts in self.event_statements.values() {
            for s in stmts {
                total += 1;
                if s.is_compiled() {
                    jit += 1;
                }
            }
        }
        let (all, compiled, _) = self.comb_stmt_count();
        (jit + compiled, total + all)
    }

    /// Returns detailed stats: (comb_jit, comb_interp, event_jit, event_interp)
    pub fn detailed_stats(&self) -> (usize, usize, usize, usize) {
        let (_, comb_jit, comb_interp) = self.comb_stmt_count();
        let mut event_jit = 0;
        let mut event_interp = 0;
        for stmts in self.event_statements.values() {
            for s in stmts {
                if s.is_compiled() {
                    event_jit += 1;
                } else {
                    event_interp += 1;
                }
            }
        }
        (comb_jit, comb_interp, event_jit, event_interp)
    }
}

#[inline(always)]
pub fn dispatch_stmt_fast(
    s: &interp::Statement,
    mask_cache: &mut MaskCache,
    status: &mut SimStatus,
) {
    match s {
        interp::Statement::Event(c) => c.run(status),
        _ => {
            s.eval_step(mask_cache, status);
        }
    }
}

// SAFETY: Each Ir exclusively owns its ff_values/comb_values buffers.
// Raw pointers in Statements point into these buffers — no cross-Ir aliasing.
// What a statement calls keeps its code alive.
// NOTE: Ir is intentionally NOT Sync. Sharing &Ir across threads would allow
// concurrent mutation of ff_values/comb_values via interior raw pointers.
unsafe impl Send for Ir {}

/// Initial WriteLogBuffer capacities derived from the FF write site table.
/// Returns `(narrow_cap, wide_cap)`.  Narrow FFs (`native_bytes ≤ 8`) emit
/// at most 2 entries per cycle (payload + 4-state mask); wide FFs emit at
/// most 2 wide entries per cycle (one per payload/mask).  Each contributes
/// to its respective pool, with a ×2 over-provisioning headroom for
/// initial dual-writes and multi-RMW chains.  This is only a starting
/// size: all push paths grow the pools on overflow.
fn write_log_capacity(site_table: &plan::site_table::SiteTable) -> (usize, usize) {
    let mut narrow: usize = 0;
    let mut wide: usize = 0;
    let mut any_wide = false;
    for s in &site_table.sites {
        let nb = s.native_bytes as usize;
        if nb <= 8 {
            narrow += 2 * 2;
        } else {
            any_wide = true;
            // Number of wide entries needed (≤56 byte payload per entry).
            let chunks = nb.div_ceil(crate::write_log::WRITE_LOG_WIDE_ENTRY_PAYLOAD_BYTES);
            wide += 2 * chunks * 2;
        }
    }
    // Narrow floor avoids tiny designs ending up with zero capacity; the
    // wide pool stays empty when no wide sites exist so designs that only
    // use narrow FFs skip the 64-byte-aligned wide allocation altogether.
    let narrow_cap = narrow.max(4096);
    let wide_cap = if any_wide { wide.max(64) } else { 0 };
    (narrow_cap, wide_cap)
}

const READ_AHEAD_HINT: &str = " (or an always_comb reads a variable before a later statement of it \
     writes it, which another pass legitimately changes)";

/// `VERYL_SIM_CHECK=settle` — see [`Ir::check_settled`].  Read once:
/// `settle_comb` runs every cycle.
fn settle_converge_check() -> bool {
    Check::Settle.on()
}

/// `VERYL_SIM_CHECK=dataflow[:N]`: every Nth settle, every 64th without a number.
fn dataflow_check_stride() -> u64 {
    if !Check::Dataflow.on() {
        return 0;
    }
    let n = Check::Dataflow.value();
    n.and_then(|n| n.parse().ok()).unwrap_or(64)
}

fn dataflow_check_panic() -> bool {
    Check::Panic.on()
}

/// Build a single top in an isolated session. Use `BuildSession` to share DUT
/// conversion across multiple tops from the same analysis IR.
pub fn build_ir(ir: &air::Ir, top: StrId, config: &Config) -> Result<Ir, SimulatorError> {
    BuildSession::new(ir, config, &[top]).build_ir(top)
}

/// Build using a cache already bound to its session's IR and configuration.
/// Forget the dataflow settles kept across build sessions, so the next build
/// compiles them again: benchmarks measure a cold build with it.
#[doc(hidden)]
pub fn clear_dataflow_cache() {
    #[cfg(not(target_family = "wasm"))]
    crate::backend::cells::cache_clear();
}

pub fn build_ir_cached(top: StrId, cache: &mut ModuleCache<'_>) -> Result<Ir, SimulatorError> {
    cache.build_ir(top)
}

#[derive(Clone, Debug, Default)]
pub struct Config {
    pub use_4state: bool,
    /// Polarity the polarity-agnostic `reset` type falls back to, from the
    /// project's `[build] reset_type`.  Declared types carry their own and
    /// ignore this.  Default false = active low, as `ResetType` defaults.
    pub abstract_reset_active_high: bool,
    /// Whether that fallback is SYNCHRONOUS.  Default false = asynchronous.
    pub abstract_reset_sync: bool,
    pub use_jit: bool,
    /// Force all always_ff variables to FF (disable is_ff refinement).
    pub disable_ff_opt: bool,
    /// Settle a comb list that has no one-pass order in as many passes as it
    /// takes, instead of rejecting it.  A synthesisable design has such an
    /// order bit by bit; the analysis works per statement and may not find
    /// it, and this trades the error for extra settle passes.
    /// `VERYL_ALLOW_MULTI_PASS=1` or `=0` overrides it, including where no
    /// flag reaches.
    pub allow_multi_pass: bool,
    /// Check the compiled code against the interpreter: every settle and every
    /// event runs through both on the same state, and the first difference
    /// panics.
    pub validate: bool,
    /// Check only every Nth settle and event under `validate`; 0 or 1 checks
    /// them all.
    pub validate_stride: u64,
    /// Cache a converted DUT and relocate it into later builds in the same
    /// `BuildSession`. Different sessions never share these caches. Default
    /// off; `apply_env` enables it for the CLI unless explicitly disabled.
    pub dut_reuse: bool,
    /// Schedule and compile each hierarchy template once (see `ir::hier`):
    /// the declaration count (own plus descendants') a component needs to
    /// become one.  Default off; `VERYL_HIER=1` enables it for the CLI.
    pub hier_templates: Option<usize>,
    /// Modules made hierarchy templates by name (`[test] shared_modules`).
    pub shared_modules: Vec<String>,
    /// Base seed for user-defined component instances (from `[test] seed`
    /// or `--seed`).
    pub seed: u64,
    /// Component libraries built by `veryl test`, keyed by export name
    /// name. Missing entries fall back to the static registry.
    pub component_libraries: std::collections::HashMap<String, ComponentLibrary>,
    /// See `Ir::component_file_base`.
    pub component_file_base: Option<PathBuf>,
    /// See `Ir::runtime_args`.
    pub runtime_args: crate::runtime_arg::RuntimeArgs,
}

impl Config {
    pub(crate) fn has_hier_templates(&self) -> bool {
        self.hier_templates.is_some() || !self.shared_modules.is_empty()
    }

    /// Apply environment-variable overrides on top of an existing config.
    pub fn apply_env(&mut self) {
        // `=1` enables, `=0` disables; anything else leaves the value
        // untouched.
        let env_bool = |k: &str| match env::var(k).ok().as_deref() {
            Some("1") => Some(true),
            Some("0") => Some(false),
            _ => None,
        };
        if let Some(v) = env_bool("VERYL_ALLOW_MULTI_PASS") {
            self.allow_multi_pass = v;
        }
        // On by default for the CLI; `VERYL_DUT_REUSE=0` opts out.  Off in the
        // unit-test harness, which never calls `apply_env` (see `Config::dut_reuse`).
        self.dut_reuse = env::var("VERYL_DUT_REUSE").ok().as_deref() != Some("0");
        if let Some(v) = env_bool("VERYL_HIER") {
            self.hier_templates = v.then(|| {
                env::var("VERYL_HIER_MIN_DECLS")
                    .ok()
                    .and_then(|s| s.parse().ok())
                    .unwrap_or(2000)
            });
        }
    }
}

impl Config {
    pub fn all() -> Vec<Config> {
        let mut ret = vec![];

        // `use_jit = true` is meaningful only when the native backend
        // is built in; wasm has none, so dropping the `true`
        // arm is purely an optimization (Config::default() already sets
        // use_jit = false).
        let jit_options: &[bool] = if cfg!(target_family = "wasm") {
            &[false]
        } else {
            &[false, true]
        };

        for use_4state in [false, true] {
            for &use_jit in jit_options {
                for disable_ff_opt in [false, true] {
                    ret.push(Config {
                        use_4state,
                        use_jit,
                        disable_ff_opt,
                        validate: use_jit,
                        ..Default::default()
                    });
                }
            }
        }

        ret
    }
}

/// What every hierarchy class block needs from the `Ir`: its partition of
/// the dirty buffer, which the `Ir` owns and never resizes, and the log.
struct HierPatch<'a> {
    space: &'a crate::backend::cells::CellSpace,
    /// The cells of each partition the interpreter runs.
    interp: HashMap<usize, Rc<HashMap<usize, Vec<interp::Statement>>>>,
    /// The partition of each `(template fingerprint, comb delta)`: the
    /// interpreted cells may come from another build of the same template.
    partitions: HashMap<(u64, isize), u32>,
    bits: *mut u64,
    comb: *const u8,
    log_buf: *mut u8,
    compare_inputs: bool,
}

impl HierPatch<'_> {
    fn apply(&self, s: &mut interp::Statement) {
        match s {
            interp::Statement::HierClass(c) => {
                if c.partition == u32::MAX {
                    let delta = (c.comb as isize).wrapping_sub(self.comb as isize);
                    c.partition = *self
                        .partitions
                        .get(&(c.cells.fingerprint, delta))
                        .expect("an interpreted template class run without a comb list copy");
                }
                let at = self.space.layout.hier_index(c.partition as usize);
                let p = self.space.layout.partitions.get(at);
                let p = p.expect("a hierarchy instance outside the cell layout");
                c.code = self.space.cells_of(p).cloned();
                c.interp = self.interp.get(&at).cloned().unwrap_or_default();
                // SAFETY: the partition lies inside the buffer the layout sized.
                c.bits = unsafe { self.bits.add(p.word_base as usize) };
                c.log_buf = self.log_buf;
                c.compare_inputs = self.compare_inputs;
            }
            interp::Statement::SequentialBlock(body) => {
                for s in body {
                    self.apply(s);
                }
            }
            _ => {}
        }
    }
}

fn collect_partitions(
    s: &interp::Statement,
    comb: *const u8,
    out: &mut HashMap<(u64, isize), u32>,
) {
    match s {
        interp::Statement::HierClass(c) => {
            let delta = (c.comb as isize).wrapping_sub(comb as isize);
            assert_ne!(
                c.partition,
                u32::MAX,
                "a template class run left unnumbered"
            );
            out.insert((c.cells.fingerprint, delta), c.partition);
        }
        interp::Statement::SequentialBlock(body) => {
            for s in body {
                collect_partitions(s, comb, out);
            }
        }
        _ => {}
    }
}

fn collect_hier_runs(s: &interp::Statement, out: &mut crate::ir::run::hier::Runs) {
    match s {
        interp::Statement::HierClass(c) => {
            let at = c.run as usize;
            if out.len() <= at {
                out.resize_with(at + 1, || None);
            }
            assert!(
                out[at].replace((**c).clone()).is_none(),
                "two template class runs share the number {at}"
            );
        }
        interp::Statement::SequentialBlock(body) => {
            for s in body {
                collect_hier_runs(s, out);
            }
        }
        _ => {}
    }
}
