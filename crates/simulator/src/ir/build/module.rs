use crate::ir::analysis::event_access::EventAccess;
use crate::ir::build::built::{BuiltComb, BuiltStatements, bind_all};
use crate::ir::comb::build;
use crate::ir::convert::Converted;
use crate::ir::convert::context::{Context, Conv};
use crate::ir::convert::instance::leave_room;
use crate::ir::interp::{self, ExternalComponentInst};
use crate::ir::plan::derived_clock::DerivedClockSchedule;
use crate::ir::plan::inst_layout::InstLayout;
use crate::ir::plan::site_table::SiteTable;
use crate::ir::stage_time::StageTimer;
use crate::ir::variable::{
    ModuleVariableMeta, ModuleVariables, VarOffset, Variable, VariableMeta, value_size,
    write_native_value,
};
use crate::ir::{Event, VarId, VarPath, plan, sir};
use crate::simulator_error::SimulatorError;
use crate::switches::Diag;
use crate::{HashMap, HashSet};
use std::sync::Arc;
use veryl_analyzer::ir as air;
use veryl_parser::resource_table::StrId;

pub struct Module {
    pub name: StrId,
    pub ports: HashMap<VarPath, VarId>,
    pub ff_values: Box<[u8]>,
    pub comb_values: Box<[u8]>,
    pub module_variables: ModuleVariables,

    pub event_statements: HashMap<Event, Vec<interp::Statement>>,
    /// Events whose own code marks the dataflow readers of everything it
    /// changes, comb and FF.
    pub marking_events: HashSet<Event>,
    /// Unified comb statements: all port connections, child comb, and internal
    /// comb combined into a single dependency-sorted list.
    pub comb_statements: crate::ir::build::built::CombStatements,
    /// Number of eval_comb passes needed for full convergence.
    /// Pre-computed from backward edges in the sorted comb statement list.
    pub required_comb_passes: usize,
    /// FF write site table: compile-time metadata for each FF write site
    /// reachable from the event BuiltStatements.  Consumed for
    /// log buffer sizing and NBA invariant checks.
    pub site_table: SiteTable,
    /// Per-top-level-Inst FF byte range metadata.  Foundation for
    /// cache-line aligned padding between Inst FF blocks and per-Inst
    /// independent commit.
    pub inst_layout: InstLayout,
    /// Derived (gated / FF-divided) clocks in this module; empty when none.
    pub derived_clock_schedule: DerivedClockSchedule,
    /// Diagnostic: number of non-trivial strongly-connected components in
    /// the `unified_sorted` dataflow graph.  Real RTL combinational
    /// loops are rejected up-front by `analyze_dependency`, so any non-zero
    /// value here is a duplication artifact in the simulator IR assembly.
    /// Exposed for regression tests.
    pub nontrivial_comb_scc: usize,
    /// Comb blocks running code shared by a hierarchy template's instances.
    pub hier_shared_blocks: usize,
    /// See `derived_clock::master_cone`; run instead of a full settle when
    /// only the master clocks changed.
    pub master_cone: Option<Vec<interp::Statement>>,
    /// `(partition, cell)` of each hierarchy cell the cone rewrites.
    pub master_cone_marks: Vec<(u32, u32)>,
    /// Dataflow settle (off under `VERYL_SIM_OFF=dataflow`); see `opt::dataflow`.
    /// `None` leaves the settle to the interpreter.
    pub dataflow: Option<Arc<crate::backend::cells::CellSpace>>,
    /// The dataflow cells that did not compile, lowered onto this
    /// module's buffers at their partition's bases for the dispatcher to
    /// interpret, by `(partition, cell)`.
    pub dataflow_interp: Vec<((usize, usize), Vec<interp::Statement>)>,
    /// What the interpreter runs to check the compiled code, under
    /// `Config::validate`.
    pub reference: Option<crate::ir::run::reference::Reference>,
    /// User-defined component instances (`$comp::<name>`), driven by
    /// the simulator around event evaluation.
    pub external_components: Vec<ExternalComponentInst>,
    /// Testbench-facing variables of nested test modules, named by their
    /// instance path; see `nested_tb::TbVariable`.
    pub tb_variables: HashMap<VarId, Variable>,
    /// The event of every `$tb` clock and reset, by the name testbench
    /// statements address it by: an instance path in a nested test module.
    pub tb_events: HashMap<StrId, Event>,
    /// Top-level variables written by RTL statements; component outputs
    /// must not overlap them (sole-driver check at load time).
    pub rtl_driven: crate::HashSet<VarOffset>,
    /// Comb offsets whose defs the fusion pass consumed
    ///: their storage is never written, so raw-buffer
    /// comparisons (the dual-run checker) must skip them.  Diagnostic only.
    pub fused_comb_offsets: Vec<isize>,
    /// Superset of every variable offset the comb list can touch
    /// (`collect_comb_touched_offsets`).  `Arc` so instantiating a `Module`
    /// per test does not deep-clone the whole set.  The testbench uses it to
    /// decide which of its own statements really invalidate the comb.
    pub comb_touched_offsets: Arc<HashSet<VarOffset>>,
    /// Per event, the comb byte offsets its statements can write, or `None`
    /// when unboundable (`event_comb_write_offsets`).  The dataflow settle
    /// marks the comb readers of those writes on each fire.
    pub event_comb_writes: HashMap<Event, Option<Vec<(isize, isize)>>>,
    /// Per event, what it touches that the other events of its edge could
    /// see, or `None` when that cannot be bounded (`collect_event_access`).
    pub event_access: HashMap<Event, Option<EventAccess>>,
    /// First byte of the gate state region at the comb buffer's tail;
    /// logic storage ends here.
    pub gate_state_base: u32,
    /// Per event, the number of its first gate and the one past its last; see
    /// `statement_gate`.
    pub event_gates: HashMap<Event, (u32, u32)>,
    /// Lazily built dataflow-settle layout info, shared (`Arc::clone`) by
    /// every `Module`/`Ir` from one `BuiltModule`: the products are
    /// offset-based and instantiation-invariant.
    pub(crate) settle_info: crate::tb_dirty::SettleInfoCache,
}

pub struct BuiltModule {
    pub name: StrId,
    pub ports: HashMap<VarPath, VarId>,
    pub ff_bytes: usize,
    pub comb_bytes: usize,
    pub use_4state: bool,
    pub module_variable_meta: ModuleVariableMeta,

    pub event_statements: HashMap<Event, BuiltStatements>,
    /// See `Module::marking_events`.
    pub marking_events: HashSet<Event>,
    /// Unified comb statements: all port connections, child comb, and internal
    /// comb combined into a single dependency-sorted list.
    pub comb_statements: BuiltComb,
    /// Number of eval_comb passes needed for full convergence.
    pub required_comb_passes: usize,
    /// See `Module::site_table`.
    pub site_table: SiteTable,
    /// See `Module::inst_layout`.
    pub inst_layout: InstLayout,
    /// See `Module::derived_clock_schedule`.
    pub derived_clock_schedule: DerivedClockSchedule,
    /// See `Module::nontrivial_comb_scc`.
    pub nontrivial_comb_scc: usize,
    /// See `Module::hier_shared_blocks`.
    pub hier_shared_blocks: usize,
    /// See `Module::master_cone`, with the hierarchy cells it rewrites as
    /// `(partition, cell)`.
    pub master_cone: Option<plan::planned::PlannedCone>,
    /// See `Module::dataflow`.
    pub dataflow: Option<Arc<crate::backend::cells::CellSpace>>,
    /// See `Module::external_components` (pre-pointer-binding form).
    pub external_components: Vec<sir::ExternalComponent>,
    /// See `Module::tb_variables`, keyed the same way.
    pub tb_variables: HashMap<VarId, VariableMeta>,
    /// See `Module::tb_events`.
    pub tb_events: HashMap<StrId, Event>,
    /// See `Module::rtl_driven`.
    pub rtl_driven: crate::HashSet<VarOffset>,
    /// See `Module::fused_comb_offsets`.
    pub fused_comb_offsets: Vec<isize>,
    /// See `Module::comb_touched_offsets`.
    pub comb_touched_offsets: Arc<HashSet<VarOffset>>,
    /// See `Module::event_comb_writes`.
    pub event_comb_writes: HashMap<Event, Option<Vec<(isize, isize)>>>,
    /// See `Module::event_access`.
    pub event_access: HashMap<Event, Option<EventAccess>>,
    /// See `Module::gate_state_base`.
    pub gate_state_base: u32,
    /// Per event, the number of its first gate and the one past its last; see
    /// `statement_gate`.
    pub event_gates: HashMap<Event, (u32, u32)>,
    /// See `Module::settle_info`.
    pub(crate) settle_info: crate::tb_dirty::SettleInfoCache,
    /// See `Module::reference`.
    pub reference: Option<Arc<crate::ir::run::reference::ReferenceSource>>,
}

fn create_buffers(
    module_variable_meta: &ModuleVariableMeta,
    ff_bytes: usize,
    comb_bytes: usize,
    use_4state: bool,
) -> (Box<[u8]>, Box<[u8]>) {
    let mut ff_values = vec![0u8; ff_bytes];
    let mut comb_values = vec![0u8; comb_bytes];

    fill_buffers_recursive(
        module_variable_meta,
        &mut ff_values,
        &mut comb_values,
        use_4state,
    );

    (ff_values.into_boxed_slice(), comb_values.into_boxed_slice())
}

/// Fill byte buffers with initial values, writing at the offsets stored in VariableElement.
fn fill_buffers_recursive(
    module_meta: &ModuleVariableMeta,
    ff_values: &mut [u8],
    comb_values: &mut [u8],
    use_4state: bool,
) {
    let mut sorted: Vec<_> = module_meta.variable_meta.iter().collect();
    sorted.sort_by_key(|(k, _)| **k);

    for (_, meta) in &sorted {
        // Single-entry initial_values on a multi-element variable is the
        // compact template form used for large arrays.
        let template_mode = meta.initial_values.len() == 1 && meta.elements.len() > 1;
        for (i, element) in meta.elements.iter().enumerate() {
            let initial = if template_mode {
                &meta.initial_values[0]
            } else {
                match meta.initial_values.get(i) {
                    Some(v) => v,
                    None => continue,
                }
            };
            let nb = element.native_bytes;
            let _vs = value_size(nb, use_4state);
            if element.is_ff() {
                #[cfg(debug_assertions)]
                {
                    let off = element.current_offset() as usize;
                    debug_assert!(
                        off + _vs <= ff_values.len(),
                        "FF current_offset out of bounds"
                    );
                    debug_assert!(
                        element.next_offset as usize + _vs <= ff_values.len(),
                        "FF next_offset out of bounds"
                    );
                }
                let cur =
                    &mut ff_values[element.current_offset() as usize..] as *mut [u8] as *mut u8;
                let nxt = &mut ff_values[element.next_offset as usize..] as *mut [u8] as *mut u8;
                unsafe {
                    write_native_value(cur, nb, use_4state, initial);
                    write_native_value(nxt, nb, use_4state, initial);
                }
            } else {
                #[cfg(debug_assertions)]
                debug_assert!(
                    element.current_offset() as usize + _vs <= comb_values.len(),
                    "Comb current_offset out of bounds"
                );
                let cur =
                    &mut comb_values[element.current_offset() as usize..] as *mut [u8] as *mut u8;
                unsafe {
                    write_native_value(cur, nb, use_4state, initial);
                }
            }
        }
    }

    for child in module_meta.children.iter() {
        fill_buffers_recursive(child, ff_values, comb_values, use_4state);
    }
}

impl BuiltModule {
    pub fn instantiate(&self) -> Module {
        let mut stage = StageTimer::new(self.name);
        log::trace!(
            "instantiate: module={}, ff_bytes={}, comb_bytes={}",
            self.name,
            self.ff_bytes,
            self.comb_bytes,
        );
        let (mut ff_values, mut comb_values) = create_buffers(
            &self.module_variable_meta,
            self.ff_bytes,
            self.comb_bytes,
            self.use_4state,
        );

        let ff_base = ff_values.as_mut_ptr();
        let comb_base = comb_values.as_mut_ptr();

        let module_variables = ModuleVariables::new(&self.module_variable_meta, ff_base, comb_base);

        let storage = interp::Storage {
            ff: ff_values.as_mut_ptr(),
            ff_len: self.ff_bytes,
            comb: comb_values.as_mut_ptr(),
            comb_len: self.comb_bytes,
            use_4state: self.use_4state,
        };

        let event_statements = self
            .event_statements
            .iter()
            .map(|(event, stmts)| {
                let mut s = stmts.bind(&storage);
                // Testbench blocks store into FF slots directly; see
                // `make_ff_stores_direct`.
                if event.is_initial() || *event == Event::Final {
                    interp::make_ff_stores_direct(&mut s);
                }
                (event.clone(), s)
            })
            .collect();

        // Temporary diagnostic: histogram the statements that stay
        // interpreted in the settle loop (VERYL_SIM_DIAG=interp).
        #[cfg(not(target_family = "wasm"))]
        if Diag::Interp.on() {
            let mut hist: HashMap<String, usize> = HashMap::default();
            let interp = self.comb_statements.built().into_iter().flatten();
            for s in interp {
                let kind = match s {
                    sir::Statement::Assign(x) => {
                        let loc = x
                            .token
                            .beg
                            .source
                            .to_string()
                            .rsplit('/')
                            .next()
                            .map(|f| format!("{f}:{}", x.token.beg.line))
                            .unwrap_or_default();
                        format!("Assign w={} {loc}", x.dst_width)
                    }
                    sir::Statement::AssignDynamic(_) => "AssignDynamic".to_string(),
                    sir::Statement::If(_) => "If".to_string(),
                    sir::Statement::Case(_) => "Case".to_string(),
                    sir::Statement::For(_) => "For".to_string(),
                    sir::Statement::SequentialBlock(_) | sir::Statement::Gated(_, _) => {
                        "SeqBlock".to_string()
                    }
                    sir::Statement::SystemFunctionCall(_) => "SysFn".to_string(),
                    sir::Statement::TbMethodCall { .. } => "TbMethod".to_string(),
                    sir::Statement::Break => "Break".to_string(),
                    sir::Statement::TemplateCall(_) => "TemplateCall".to_string(),
                    &sir::Statement::HierAssign(_) => {
                        unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
                    }
                    &sir::Statement::HierEvents(_) => {
                        unreachable!("template events are expanded by expand_hier_events")
                    }
                };
                *hist.entry(kind).or_insert(0) += 1;
            }
            let mut v: Vec<_> = hist.into_iter().collect();
            v.sort_by_key(|(_, c)| std::cmp::Reverse(*c));
            for (k, c) in v.iter().take(30) {
                eprintln!("[InterpDiag] {c:5}  {k}");
            }
        }

        let comb_statements = self.comb_statements.bind(&storage);

        stage.mark("instantiate");

        #[cfg(debug_assertions)]
        self.validate_offsets();

        Module {
            name: self.name,
            ports: self.ports.clone(),
            ff_values,
            comb_values,
            module_variables,
            event_statements,
            marking_events: self.marking_events.clone(),
            comb_statements,
            required_comb_passes: self.required_comb_passes,
            site_table: self.site_table.clone(),
            inst_layout: self.inst_layout.clone(),
            derived_clock_schedule: self.derived_clock_schedule.clone(),
            nontrivial_comb_scc: self.nontrivial_comb_scc,
            hier_shared_blocks: self.hier_shared_blocks,
            master_cone_marks: self
                .master_cone
                .as_ref()
                .map(|(_, m)| m.clone())
                .unwrap_or_default(),
            master_cone: self
                .master_cone
                .as_ref()
                .map(|(c, _)| bind_all(c, &storage)),
            dataflow: self.dataflow.clone(),
            #[cfg(not(target_family = "wasm"))]
            dataflow_interp: self
                .dataflow
                .iter()
                .flat_map(|d| {
                    d.layout.partitions.iter().enumerate().flat_map(|(pi, p)| {
                        // The layout keeps the root partition when the root's
                        // cells did not compile, for the template instances.
                        let interp = d.cells_of(p).map_or(&[][..], |rt| rt.jit.interp.as_slice());
                        interp.iter().map(move |(k, ss)| {
                            let lower = |s: &sir::Statement| {
                                let mut s = s.clone();
                                s.adjust_offsets(p.ff_base, p.comb_base);
                                // SAFETY: the partition's storage lies inside
                                // the buffers.
                                unsafe { s.bind(&storage) }
                            };
                            let lowered = ss.iter().map(lower).collect();
                            ((pi, *k), lowered)
                        })
                    })
                })
                .collect(),
            #[cfg(target_family = "wasm")]
            dataflow_interp: Vec::new(),
            external_components: self
                .external_components
                .iter()
                .map(|x| unsafe { x.bind(&storage) })
                .collect(),
            tb_variables: ModuleVariables::new(
                &ModuleVariableMeta {
                    name: self.name,
                    hierarchy: vec![],
                    is_test: false,
                    variable_meta: self.tb_variables.clone(),
                    children: Default::default(),
                    nodump: false,
                },
                ff_base,
                comb_base,
            )
            .variables,
            tb_events: self.tb_events.clone(),
            rtl_driven: self.rtl_driven.clone(),
            fused_comb_offsets: self.fused_comb_offsets.clone(),
            comb_touched_offsets: Arc::clone(&self.comb_touched_offsets),
            event_comb_writes: self.event_comb_writes.clone(),
            event_access: self.event_access.clone(),
            gate_state_base: self.gate_state_base,
            event_gates: self.event_gates.clone(),
            settle_info: Arc::clone(&self.settle_info),
            reference: self.reference.as_ref().map(|r| r.bind(&storage)),
        }
    }

    /// Validate that all variable offsets in statements are within buffer bounds.
    #[cfg(debug_assertions)]
    fn validate_offsets(&self) {
        let ff_bytes = self.ff_bytes;
        let comb_bytes = self.comb_bytes;
        let use_4state = self.use_4state;

        let check = |off: &VarOffset, context: &str| {
            let raw = off.raw() as usize;
            if off.is_ff() {
                assert!(
                    raw < ff_bytes || ff_bytes == 0,
                    "validate_offsets [{}]: ff offset {} >= ff_bytes {} (module={})",
                    context,
                    raw,
                    ff_bytes,
                    self.name,
                );
            } else {
                assert!(
                    raw < comb_bytes || comb_bytes == 0,
                    "validate_offsets [{}]: comb offset {} >= comb_bytes {} (module={})",
                    context,
                    raw,
                    comb_bytes,
                    self.name,
                );
            }
        };

        for (event, stmts) in &self.event_statements {
            let mut used = Vec::new();
            stmts.0.iter().for_each(|b| b.offsets(&mut used));
            let label = format!("event {event:?}");
            used.iter().for_each(|off| check(off, &label));
        }
        if let Some(stmts) = self.comb_statements.built() {
            let (mut ins, mut outs) = (vec![], vec![]);
            for s in stmts {
                s.gather_variable_offsets(&mut ins, &mut outs);
            }
            ins.iter().chain(&outs).for_each(|off| check(off, "comb"));
        }

        // Validate variable metadata offsets
        validate_meta_offsets(&self.module_variable_meta, ff_bytes, comb_bytes, use_4state);
    }
}

#[cfg(debug_assertions)]
fn validate_meta_offsets(
    meta: &ModuleVariableMeta,
    ff_bytes: usize,
    comb_bytes: usize,
    use_4state: bool,
) {
    for (id, var_meta) in &meta.variable_meta {
        let vs = value_size(var_meta.native_bytes, use_4state);
        for (i, elem) in var_meta.elements.iter().enumerate() {
            let off = elem.current_offset() as usize;
            if elem.is_ff() {
                // Packed FFs have `next_offset == current_offset`
                // (sentinel) and occupy only `vs` bytes; unpacked
                // (multi-RMW) FFs have `next_offset == current_offset + vs`
                // and need `vs * 2` bytes total.
                let packed = elem.next_offset == elem.current_offset();
                let span = if packed { vs } else { vs * 2 };
                assert!(
                    off + span <= ff_bytes,
                    "validate_meta: ff var {:?}[{}] offset {} + span {} > ff_bytes {} (packed={})",
                    id,
                    i,
                    off,
                    span,
                    ff_bytes,
                    packed,
                );
            } else {
                assert!(
                    off + vs <= comb_bytes,
                    "validate_meta: comb var {:?}[{}] offset {} + vs {} > comb_bytes {}",
                    id,
                    i,
                    off,
                    vs,
                    comb_bytes,
                );
            }
        }
    }
    for child in meta.children.iter() {
        validate_meta_offsets(child, ff_bytes, comb_bytes, use_4state);
    }
}

/// `stmts` and the statements inside them.
#[cfg(not(target_family = "wasm"))]
pub(crate) fn statement_count(stmts: &[sir::Statement]) -> usize {
    stmts.iter().map(sir::Statement::statement_mass).sum()
}

impl Conv<&air::Module> for BuiltModule {
    fn conv(context: &mut Context, src: &air::Module) -> Result<Self, SimulatorError> {
        let mut stage = StageTimer::new(src.name);
        let mut module = Converted::new(context, src)?;
        // The passes take their storage after all of this.
        leave_room(context);
        stage.mark("declarations");
        let (key, comb) = build::build(context, src, &mut module, &mut stage)?;
        // The cells another test's build has compiled are used as they are. The
        // claim lives to the end of the build, past `cache_put`, so a test
        // building the same DUT meanwhile waits for this settle.
        #[cfg(not(target_family = "wasm"))]
        let (mut ready, mut _claim) = (None, None);
        #[cfg(not(target_family = "wasm"))]
        let mut known = |key| match crate::backend::cells::cache_get(key) {
            Ok(rt) => Some(Arc::clone(&ready.insert(rt).plan)),
            Err(claim) => {
                _claim = claim;
                None
            }
        };
        #[cfg(target_family = "wasm")]
        let (ready, mut known) = (None, |_| None);
        let planned = plan::plan(context, src, module, key, &comb, &mut known, &mut stage)?;
        #[cfg(not(target_family = "wasm"))]
        if let Some(key) = context.keep_as.take()
            && context.hier_fell_back.is_none()
        {
            crate::ir::build::kept::save(key, &planned);
            let plans = context.last.part(("plans", planned.name.to_string()));
            plans.keep_recent(key, crate::ir::build::kept::PLANS);
            stage.mark("keep");
        }
        #[cfg(all(test, not(target_family = "wasm")))]
        let planned = crate::ir::build::kept::round_trip(planned, &context.config);
        planned.finish(context, ready, stage)
    }
}
