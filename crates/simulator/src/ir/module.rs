use crate::backend::{
    ChunkOutput, ChunkPlan, CompileCtx, CompiledWhole, compile_plans_budgeted,
    compile_plans_parallel,
};
use crate::ir::big_array::BigArrayFold;
use crate::ir::comb_layout;
use crate::ir::comb_pipeline_cache;
use crate::ir::context::{Context, Conv, ScopeContext};
use crate::ir::declaration::{
    branch_tag, stable_topo_sort_with_blocks, stable_topo_sort_with_blocks_on_cycle,
    stable_topo_sort_with_pieces,
};
use crate::ir::derived_clock::{
    DerivedClockSchedule, build_schedule as build_derived_clock_schedule,
};
use crate::ir::expression::dynamic_ranges_contain;
use crate::ir::external::{ExternalComponentInst, ProtoExternalComponent};
use crate::ir::inst_layout::InstLayout;
use crate::ir::opt::comb_fusion;
use crate::ir::opt::cone_order;
use crate::ir::opt::dead_var_dce;
use crate::ir::opt::dup_assign_dce::dce_aggressive;
use crate::ir::opt::field_unfuse;
use crate::ir::opt::multi_write_analysis::analyze_multi_write;
use crate::ir::opt::multi_write_analysis::collect_dyn_indexed_vars;
use crate::ir::opt::owners;
use crate::ir::opt::version_split;
use crate::ir::site_table::{SiteInfo, SiteKind, SiteTable};
#[cfg(not(target_family = "wasm"))]
use crate::ir::statement::CompiledBlockStatement;
use crate::ir::statement::ProtoAssignStatement;
use crate::ir::variable::{
    ModuleVariableMeta, ModuleVariables, VarOffset, Variable, VariableMeta, align_up_64,
    collect_string_widths, create_variable_meta, ff_cacheline_pad_enabled, native_bytes,
    test_module_storage, value_size, write_native_value,
};
use crate::ir::{
    CompiledBatchStmt, Event, Op, ProtoCaseArm, ProtoCaseStatement, ProtoDeclaration,
    ProtoExpression, ProtoIfStatement, ProtoStatement, ProtoStatementBlock, ProtoStatements,
    Statement, VarId, VarPath,
};
use crate::simulator_error::SimulatorError;
use crate::{HashMap, HashSet};
use daggy::Dag;
use daggy::petgraph::Direction::Outgoing;
use daggy::petgraph::algo;
use std::cmp::Reverse;
use std::collections::{BTreeSet, BinaryHeap, VecDeque};
use std::sync::Arc;
use veryl_analyzer::ir as air;
use veryl_analyzer::ir::peel::is_test_module;
use veryl_analyzer::symbol::Affiliation;
use veryl_parser::resource_table::StrId;

pub struct Module {
    pub name: StrId,
    pub ports: HashMap<VarPath, VarId>,
    pub ff_values: Box<[u8]>,
    pub comb_values: Box<[u8]>,
    pub module_variables: ModuleVariables,

    pub event_statements: HashMap<Event, Vec<Statement>>,
    /// The idle-subtree gates over each event's statements (`event_gate`),
    /// for the per-statement path.
    pub event_gates: HashMap<Event, crate::ir::opt::event_gate::RtEventGates>,
    /// Events whose Cranelift code marks the dataflow readers of every comb
    /// store it makes.
    pub event_jit_marked: HashSet<Event>,
    /// Events whose Cranelift code marks the dataflow readers of every FF
    /// push that changes a value.
    pub event_jit_ff_marked: HashSet<Event>,
    /// Unified comb statements: all port connections, child comb, and internal
    /// comb combined into a single dependency-sorted list.
    pub comb_statements: Vec<Statement>,
    /// Number of eval_comb passes needed for full convergence.
    /// Pre-computed from backward edges in the sorted comb statement list.
    pub required_comb_passes: usize,
    /// FF write site table: compile-time metadata for each FF write site
    /// reachable from the pre-JIT event ProtoStatements.  Consumed for
    /// log buffer sizing and NBA invariant checks.
    pub site_table: SiteTable,
    /// Per-top-level-Inst FF byte range metadata.  Foundation for
    /// cache-line aligned padding between Inst FF blocks and per-Inst
    /// independent commit.
    pub inst_layout: InstLayout,
    /// Derived (gated / FF-divided) clocks in this module; empty when none.
    pub derived_clock_schedule: DerivedClockSchedule,
    /// Diagnostic: number of non-trivial strongly-connected components in
    /// the pre-JIT `unified_sorted` dataflow graph.  Real RTL combinational
    /// loops are rejected up-front by `analyze_dependency`, so any non-zero
    /// value here is a duplication artifact in the simulator IR assembly.
    /// Exposed for regression tests.
    pub nontrivial_comb_scc: usize,
    /// Comb blocks running code shared by a hierarchy template's instances.
    pub hier_shared_blocks: usize,
    /// See `derived_clock::master_cone`; run instead of a full settle when
    /// only the master clocks changed.
    pub master_cone: Option<Vec<Statement>>,
    /// `(partition, cell)` of each hierarchy cell the cone rewrites.
    pub master_cone_marks: Vec<(u32, u32)>,
    /// Dataflow settle (off under `VERYL_DATAFLOW=0`); see `opt::dataflow`.
    /// `None` keeps `settle_comb` on the per-chunk Cranelift loop.
    pub dataflow: Option<Arc<crate::ir::opt::dataflow::CellSpace>>,
    /// The dataflow cells Cranelift could not compile, lowered onto this
    /// module's buffers at their partition's bases for the dispatcher to
    /// interpret, by `(partition, cell)`.
    pub dataflow_interp: Vec<((usize, usize), Vec<Statement>)>,
    /// Per-event whole-event dispatch handles (today populated by AOT-C
    /// when `Config::aot_c_event` is set).  Empty when no backend
    /// covered the event.
    pub whole_events: HashMap<Event, Arc<dyn CompiledWhole>>,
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
    /// (`VERYL_COMB_FUSION`): their storage is never written, so raw-buffer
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
    /// Comb-buffer offsets of the event gates' idle flags (`event_gate`),
    /// cleared by writes the gates cannot see.
    pub event_gate_flags: Vec<u32>,
    /// Lazily built dataflow-settle layout info, shared (`Arc::clone`) by
    /// every `Module`/`Ir` from one `ProtoModule`: the products are
    /// offset-based and instantiation-invariant.
    pub(crate) settle_info: crate::tb_dirty::SettleInfoCache,
}

pub struct ProtoModule {
    pub name: StrId,
    pub ports: HashMap<VarPath, VarId>,
    pub ff_bytes: usize,
    pub comb_bytes: usize,
    pub use_4state: bool,
    pub module_variable_meta: ModuleVariableMeta,

    pub event_statements: HashMap<Event, ProtoStatements>,
    /// See `Module::event_gates`; the gates with the block ranges they chunk to.
    pub event_gates: HashMap<Event, Vec<crate::ir::opt::event_gate::ChunkedGate>>,
    /// See `Module::event_jit_marked`.
    pub event_jit_marked: HashSet<Event>,
    /// See `Module::event_jit_ff_marked`.
    pub event_jit_ff_marked: HashSet<Event>,
    /// Unified comb statements: all port connections, child comb, and internal
    /// comb combined into a single dependency-sorted list.
    pub comb_statements: ProtoStatements,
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
    pub master_cone: Option<(ProtoStatements, Vec<(u32, u32)>)>,
    /// See `Module::dataflow`.
    pub dataflow: Option<Arc<crate::ir::opt::dataflow::CellSpace>>,
    /// See `Module::whole_events`.  Built in `conv()`, shared
    /// (`Arc::clone`) with every `Module` from `instantiate()`.
    pub whole_events: HashMap<Event, Arc<dyn CompiledWhole>>,
    /// See `Module::external_components` (pre-pointer-binding form).
    pub external_components: Vec<ProtoExternalComponent>,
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
    /// Comb-buffer offsets of the event gates' idle flags (`event_gate`),
    /// cleared by writes the gates cannot see.
    pub event_gate_flags: Vec<u32>,
    /// See `Module::settle_info`.
    pub(crate) settle_info: crate::tb_dirty::SettleInfoCache,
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

impl ProtoModule {
    pub fn instantiate(&self) -> Module {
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

        let ff_ptr = ff_values.as_mut_ptr();
        let comb_ptr = comb_values.as_mut_ptr();

        let ff_len = self.ff_bytes;
        let comb_len = self.comb_bytes;

        let mut event_gates: HashMap<Event, crate::ir::opt::event_gate::RtEventGates> =
            HashMap::default();
        let event_statements = self
            .event_statements
            .iter()
            .map(|(event, stmts)| {
                let s = match self.event_gates.get(event) {
                    Some(chunked) if !chunked.is_empty() => {
                        let (s, gates) = lower_gated_event(
                            stmts,
                            chunked,
                            ff_ptr,
                            ff_len,
                            comb_ptr,
                            comb_len,
                            self.use_4state,
                        );
                        event_gates.insert(event.clone(), gates);
                        s
                    }
                    _ => {
                        let mut s = stmts.to_statements(
                            ff_ptr,
                            ff_len,
                            comb_ptr,
                            comb_len,
                            self.use_4state,
                        );
                        // Testbench blocks store into FF slots directly; see
                        // `make_ff_stores_direct`.  Gates are planned for clock
                        // events only, so an initial/final block always lands
                        // here.  `is_initial` covers every `initial` block, not
                        // just the first.
                        if event.is_initial() || *event == Event::Final {
                            crate::ir::statement::make_ff_stores_direct(&mut s);
                        }
                        batch_compiled_statements(s)
                    }
                };
                (event.clone(), s)
            })
            .collect();

        // Temporary diagnostic: histogram the statements that stay
        // interpreted in the settle loop (VERYL_INTERP_DIAG=1).
        #[cfg(not(target_family = "wasm"))]
        if std::env::var("VERYL_INTERP_DIAG").ok().as_deref() == Some("1") {
            let mut hist: HashMap<String, usize> = HashMap::default();
            let interp = self
                .comb_statements
                .0
                .iter()
                .filter_map(|b| match b {
                    crate::ir::statement::ProtoStatementBlock::Interpreted(v) => Some(v),
                    _ => None,
                })
                .flatten();
            for s in interp {
                let kind = match s {
                    ProtoStatement::Assign(x) => {
                        let loc = x
                            .token
                            .beg
                            .source
                            .to_string()
                            .rsplit('/')
                            .next()
                            .map(|f| format!("{f}:{}", x.token.beg.line))
                            .unwrap_or_default();
                        format!(
                            "Assign jit={} w={} {loc}",
                            x.expr.can_build_binary(),
                            x.dst_width
                        )
                    }
                    ProtoStatement::AssignDynamic(_) => "AssignDynamic".to_string(),
                    ProtoStatement::If(_) => "If".to_string(),
                    ProtoStatement::Case(_) => "Case".to_string(),
                    ProtoStatement::For(_) => "For".to_string(),
                    ProtoStatement::SequentialBlock(_) => "SeqBlock".to_string(),
                    ProtoStatement::SystemFunctionCall(_) => "SysFn".to_string(),
                    ProtoStatement::TbMethodCall { .. } => "TbMethod".to_string(),
                    ProtoStatement::Break => "Break".to_string(),
                    ProtoStatement::CompiledBlock(_) => "NestedCB".to_string(),
                    &ProtoStatement::HierAssign(_) => {
                        unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
                    }
                    &ProtoStatement::HierEvents(_) => {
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

        let comb_flat =
            self.comb_statements
                .to_statements(ff_ptr, ff_len, comb_ptr, comb_len, self.use_4state);
        let comb_statements = batch_compiled_statements(comb_flat);

        #[cfg(debug_assertions)]
        self.validate_offsets();

        Module {
            name: self.name,
            ports: self.ports.clone(),
            ff_values,
            comb_values,
            module_variables,
            event_statements,
            event_gates,
            event_jit_marked: self.event_jit_marked.clone(),
            event_jit_ff_marked: self.event_jit_ff_marked.clone(),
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
            master_cone: self.master_cone.as_ref().map(|(c, _)| {
                batch_compiled_statements(c.to_statements(
                    ff_ptr,
                    ff_len,
                    comb_ptr,
                    comb_len,
                    self.use_4state,
                ))
            }),
            dataflow: self.dataflow.clone(),
            #[cfg(not(target_family = "wasm"))]
            dataflow_interp: self
                .dataflow
                .iter()
                .flat_map(|d| {
                    d.layout.set_partitions().flat_map(|(pi, p, set)| {
                        // The layout keeps the root partition when the root's
                        // cells did not compile, for the template instances.
                        let interp = d
                            .sets
                            .get(set as usize)
                            .and_then(|s| s.jit.as_ref())
                            .map_or(&[][..], |j| j.interp.as_slice());
                        let (ffb, combb) = (p.ff_base as usize, p.comb_base as usize);
                        interp.iter().map(move |(k, ss)| {
                            let lowered = ss
                                .iter()
                                .map(|s| unsafe {
                                    s.apply_values_ptr(
                                        ff_ptr.add(ffb),
                                        ff_len - ffb,
                                        comb_ptr.add(combb),
                                        comb_len - combb,
                                        self.use_4state,
                                    )
                                })
                                .collect();
                            ((pi, *k), lowered)
                        })
                    })
                })
                .collect(),
            #[cfg(target_family = "wasm")]
            dataflow_interp: Vec::new(),
            whole_events: self.whole_events.clone(),
            external_components: self
                .external_components
                .iter()
                .map(|x| unsafe {
                    x.instantiate(ff_ptr, ff_len, comb_ptr, comb_len, self.use_4state)
                })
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
            event_gate_flags: self.event_gate_flags.clone(),
            settle_info: Arc::clone(&self.settle_info),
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

        let validate_stmts = |stmts: &ProtoStatements, label: &str| {
            for block in &stmts.0 {
                if let ProtoStatementBlock::Interpreted(proto) = block {
                    for s in proto {
                        let mut ins = vec![];
                        let mut outs = vec![];
                        s.gather_variable_offsets(&mut ins, &mut outs);
                        for off in ins.iter().chain(outs.iter()) {
                            check(off, label);
                        }
                    }
                }
            }
        };

        for (event, stmts) in &self.event_statements {
            validate_stmts(stmts, &format!("event {event:?}"));
        }
        validate_stmts(&self.comb_statements, "comb");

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

/// Maximum number of statements per JIT function, COUNTING NESTED ones
/// (`ProtoStatement::statement_mass`) rather than top-level entries.
/// Keeps regalloc2 cost manageable (O(N^2) in SSA variable count).
/// Sweet spot around 1024-2048: per-step enum-match dispatch overhead
/// grows as chunks shrink below ~256, while Cranelift regalloc spill
/// cascade / load_cache eviction churn grows as chunks exceed ~4096.
/// Those figures were calibrated on flat comb lists, where an entry IS a
/// statement and the two units coincide; nested counting only changes what
/// happens where they do not.
/// On the comb side these chunks serve the per-chunk settle only: the
/// fallback before a dataflow settle is ready, the reference the dataflow
/// CHECK reruns, and `VERYL_DATAFLOW=0`.  Dataflow cells are compiled one
/// function per cell and do not use it.
/// Overridable via `VERYL_JIT_CHUNK_SIZE` env var for sweeps.
const JIT_CHUNK_SIZE_DEFAULT: usize = 1024;

pub(crate) fn jit_chunk_size() -> usize {
    std::env::var("VERYL_JIT_CHUNK_SIZE")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(JIT_CHUNK_SIZE_DEFAULT)
}

/// Per-event JIT path: load_cache CSE enabled, no nested CompiledBlocks
/// expected.  `VERYL_EVENT_CHUNK_SIZE=N` is diagnostic: splitting here gives
/// each chunk its own perf-map entry, attributing event-side samples per
/// module, and leaves the comb side's chunking alone.
fn try_jit(context: &mut Context, proto: Vec<ProtoStatement>) -> ProtoStatements {
    let event_split: Option<usize> = std::env::var("VERYL_EVENT_CHUNK_SIZE")
        .ok()
        .and_then(|s| s.parse().ok());
    if let Some(n) = event_split.filter(|&n| n > 0 && n < proto.len()) {
        let mut blocks = Vec::new();
        for piece in proto.chunks(n) {
            blocks.extend(build_chunked_via_registry(context, piece.to_vec(), false).0);
        }
        return ProtoStatements(blocks);
    }
    let mut pieces = jit_pieces(context, vec![proto], false, false);
    ProtoStatements(pieces.pop().unwrap_or_default())
}

/// Chunking cut at every gate boundary, so each gate's statements are whole
/// blocks.
fn try_jit_gated(
    context: &mut Context,
    proto: Vec<ProtoStatement>,
    gates: Vec<crate::ir::opt::event_gate::EventGate>,
) -> (
    ProtoStatements,
    Vec<crate::ir::opt::event_gate::ChunkedGate>,
) {
    let mut bounds: Vec<usize> = gates.iter().flat_map(|g| [g.lo, g.hi]).collect();
    bounds.sort_unstable();
    bounds.dedup();
    let stmt_count = proto.len();
    let (stmts, pieces) = try_jit_with_boundaries(context, proto, &bounds);
    // A piece is named by the statement it starts at; the list's end closes
    // the last gate's range.
    let mut block_at: HashMap<usize, usize> = HashMap::default();
    for &(start, lo, _) in &pieces {
        block_at.insert(start, lo);
    }
    block_at.insert(stmt_count, stmts.0.len());
    let chunked = gates
        .into_iter()
        .map(|gate| crate::ir::opt::event_gate::ChunkedGate {
            blocks: (block_at[&gate.lo], block_at[&gate.hi]),
            gate,
        })
        .collect();
    (stmts, chunked)
}

/// Lower an event's blocks with the batching cut at every gate boundary, so
/// each gate maps to a range of the runtime statements.
fn lower_gated_event(
    stmts: &ProtoStatements,
    chunked: &[crate::ir::opt::event_gate::ChunkedGate],
    ff_ptr: *mut u8,
    ff_len: usize,
    comb_ptr: *mut u8,
    comb_len: usize,
    use_4state: bool,
) -> (Vec<Statement>, crate::ir::opt::event_gate::RtEventGates) {
    let mut bounds: Vec<usize> = chunked
        .iter()
        .flat_map(|g| [g.blocks.0, g.blocks.1])
        .chain([0, stmts.0.len()])
        .collect();
    bounds.sort_unstable();
    bounds.dedup();
    let mut out = Vec::new();
    let mut stmt_at: HashMap<usize, usize> = HashMap::default();
    for w in bounds.windows(2) {
        stmt_at.insert(w[0], out.len());
        let segment = crate::ir::statement::blocks_to_statements(
            &stmts.0[w[0]..w[1]],
            ff_ptr,
            ff_len,
            comb_ptr,
            comb_len,
            use_4state,
        );
        out.extend(batch_compiled_statements(segment));
    }
    stmt_at.insert(stmts.0.len(), out.len());
    let gates = crate::ir::opt::event_gate::RtEventGates::new(
        chunked
            .iter()
            .map(|g| (&g.gate, (stmt_at[&g.blocks.0], stmt_at[&g.blocks.1]))),
    );
    (out, gates)
}
/// Appends a declaration's statements for `event`.  `initial` blocks, a
/// nested instance's included, are not concatenated but keyed apart so the
/// testbench can run each as its own process.
pub(crate) fn merge_event_statements(
    all: &mut HashMap<Event, Vec<ProtoStatement>>,
    event: Event,
    mut stmts: Vec<ProtoStatement>,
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

/// Offsets a testbench-body chunk may write: those of the testbench's own
/// variables that the design's comb does not read.  A comb-touched element
/// disqualifies its whole variable, which is the granularity `tb_dirty`'s
/// spans use; this test has to be at least as strict as that filter, since
/// the filter only gets to judge the chunk once it exists.
#[cfg(not(target_family = "wasm"))]
fn tb_private_offsets(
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

/// A statement a testbench-body chunk may contain: buildable by the chunk
/// backends, writes comb storage only (an FF write would push the write log,
/// whose pointer testbench statements do not carry), and free of control the
/// testbench runner must interpret (`$tb` method calls advance simulation,
/// system calls buffer output, `break` exits the testbench loop).
///
/// It must also write nothing the design's comb reads.  The runner settles
/// comb before EVERY testbench statement and a chunk collapses those into one
/// settle ahead of the run, so a write the design can see would leave a later
/// statement in the same run reading a stale comb value.
#[cfg(not(target_family = "wasm"))]
fn tb_chunkable(s: &ProtoStatement, private: &HashSet<VarOffset>) -> bool {
    fn pure(s: &ProtoStatement) -> bool {
        match s {
            ProtoStatement::Assign(a) => !a.dst.is_ff(),
            ProtoStatement::AssignDynamic(a) => !a.dst_base.is_ff(),
            ProtoStatement::If(x) => x.true_side.iter().all(pure) && x.false_side.iter().all(pure),
            ProtoStatement::Case(c) => {
                c.arms.iter().all(|a| a.body.iter().all(pure)) && c.default.iter().all(pure)
            }
            ProtoStatement::For(f) => !f.var_offset.is_ff() && f.body.iter().all(pure),
            ProtoStatement::SequentialBlock(b) => b.iter().all(pure),
            _ => false,
        }
    }
    if !pure(s) || !s.can_build_binary() {
        return false;
    }
    let (mut ins, mut outs) = (Vec::new(), Vec::new());
    // `private` is keyed on unfolded offsets, so this side must expand too.
    s.gather_variable_offsets_expanded(&BigArrayFold::default(), &mut ins, &mut outs);
    outs.iter().all(|o| private.contains(o))
}

/// Testbench-body pre-chunking (`Event::Initial` only).  A `#[test]` module's
/// initial block is a control skeleton — a cycle loop around `$tb` clock
/// calls — whose bodies the testbench runner walks statement-by-statement
/// through the interpreter EVERY cycle.  The skeleton cannot compile, but
/// maximal runs of plain statements inside its `for`/`if` bodies can: each
/// run becomes one `CompiledBlock` (executed as a single native dispatch),
/// with its write set recorded so `tb_dirty` can still classify it
/// comb-clean.  Non-chunkable control statements keep their shape and are
/// descended into.
#[cfg(not(target_family = "wasm"))]
fn precompile_tb_bodies(
    context: &mut Context,
    stmts: Vec<ProtoStatement>,
    private: &HashSet<VarOffset>,
) -> Vec<ProtoStatement> {
    fn descend(
        context: &mut Context,
        s: ProtoStatement,
        private: &HashSet<VarOffset>,
    ) -> ProtoStatement {
        match s {
            ProtoStatement::For(mut f) => {
                f.body = walk(context, std::mem::take(&mut f.body), private);
                ProtoStatement::For(f)
            }
            ProtoStatement::If(mut x) => {
                x.true_side = walk(context, std::mem::take(&mut x.true_side), private);
                x.false_side = walk(context, std::mem::take(&mut x.false_side), private);
                ProtoStatement::If(x)
            }
            ProtoStatement::Case(mut c) => {
                for arm in &mut c.arms {
                    arm.body = walk(context, std::mem::take(&mut arm.body), private);
                }
                c.default = walk(context, std::mem::take(&mut c.default), private);
                ProtoStatement::Case(c)
            }
            ProtoStatement::SequentialBlock(b) => {
                ProtoStatement::SequentialBlock(walk(context, b, private))
            }
            other => other,
        }
    }
    fn flush(context: &mut Context, run: &mut Vec<ProtoStatement>, out: &mut Vec<ProtoStatement>) {
        if run.is_empty() {
            return;
        }
        // A lone plain assign interprets about as fast as it dispatches.
        if run.len() == 1 && matches!(run[0], ProtoStatement::Assign(_)) {
            out.append(run);
            return;
        }
        let originals = std::mem::take(run);
        let (mut inputs, mut outputs) = (Vec::new(), Vec::new());
        // The output count below is the expansion itself, so nothing folds.
        let unfolded = BigArrayFold::default();
        for s in &originals {
            s.gather_variable_offsets_expanded(&unfolded, &mut inputs, &mut outputs);
        }
        for v in [&mut inputs, &mut outputs] {
            v.sort_unstable_by_key(|o: &VarOffset| (o.is_ff(), o.raw()));
            v.dedup();
        }
        // A dynamic write into a large array expands to one output per
        // element; such runs are not worth a chunk's bookkeeping.
        if outputs.len() > 4096 {
            out.extend(originals);
            return;
        }
        let blocks = build_chunked_via_registry(context, originals.clone(), false);
        for block in blocks.0 {
            match block {
                ProtoStatementBlock::Compiled(artifact) => {
                    out.push(ProtoStatement::CompiledBlock(CompiledBlockStatement {
                        artifact,
                        ff_delta_bytes: 0,
                        comb_delta_bytes: 0,
                        input_offsets: inputs.clone(),
                        output_offsets: outputs.clone(),
                        ff_canonical_offsets: Vec::new(),
                        stmt_deps: std::sync::Arc::new(Vec::new()),
                        original_stmts: std::sync::Arc::new(originals.clone()),
                        shared: false,
                        hier: None,
                    }));
                }
                ProtoStatementBlock::Interpreted(stmts) => out.extend(stmts),
            }
        }
    }
    fn walk(
        context: &mut Context,
        body: Vec<ProtoStatement>,
        private: &HashSet<VarOffset>,
    ) -> Vec<ProtoStatement> {
        let mut out = Vec::new();
        let mut run: Vec<ProtoStatement> = Vec::new();
        for s in body {
            if tb_chunkable(&s, private) {
                run.push(s);
            } else {
                flush(context, &mut run, &mut out);
                out.push(descend(context, s, private));
            }
        }
        flush(context, &mut run, &mut out);
        out
    }
    // Top level stays with `try_jit` (its runs already chunk); only the
    // bodies of the interpreted control skeleton need this pass.
    stmts
        .into_iter()
        .map(|s| descend(context, s, private))
        .collect()
}

/// Unified-comb JIT path: nested CompiledBlocks may mutate comb storage
/// between loads, so load_cache CSE is disabled in the emitted chunks.
/// `helpers` as in `jit_pieces`.
fn try_jit_no_cache(
    context: &mut Context,
    proto: Vec<ProtoStatement>,
    helpers: bool,
) -> ProtoStatements {
    let mut pieces = jit_pieces(context, vec![proto], true, helpers);
    ProtoStatements(pieces.pop().unwrap_or_default())
}

/// An async reset event fires on assertion only, while its body is every
/// block the net resets, laid out per instance: past this mass, compiling it
/// costs far more than interpreting its few fires.
const RESET_EVENT_INTERPRET_MASS: usize = 1 << 12;

fn interprets_reset_event(event: &Event, stmts: &[ProtoStatement]) -> bool {
    event.is_reset()
        && stmts
            .iter()
            .map(ProtoStatement::statement_mass)
            .sum::<usize>()
            >= RESET_EVENT_INTERPRET_MASS
}

/// Statement mass past which helper threads pay off even without a
/// comb-pipeline claim: their spawn and `mmap_lock` cost is fixed, the
/// compile grows with the mass.  They come from a process-wide budget, so
/// workers compiling at once share the cores rather than each taking them all.
const PARALLEL_JIT_MIN_MASS: usize = 1 << 15;

/// Chunks every piece and compiles the lot.  Planning is per piece, so a
/// piece maps to whole blocks; the compiles pool across pieces.
/// `contains_compiled_block` as in `CompileCtx`.  `helpers` asks for
/// `compile_plans_parallel`, which only a caller holding a comb-pipeline
/// claim may do (see it for why), unless the plans are big enough to repay
/// the helpers anyway.
fn jit_pieces(
    context: &mut Context,
    pieces: Vec<Vec<ProtoStatement>>,
    contains_compiled_block: bool,
    helpers: bool,
) -> Vec<Vec<ProtoStatementBlock>> {
    if context.backends.is_empty() {
        return pieces
            .into_iter()
            .map(|p| {
                if p.is_empty() {
                    Vec::new()
                } else {
                    vec![ProtoStatementBlock::Interpreted(p)]
                }
            })
            .collect();
    }
    let max_chunk_size = jit_chunk_size();
    let mut plans: Vec<ChunkPlan> = Vec::new();
    // Plans per piece, so the flat output list can be cut back apart.
    let mut counts: Vec<usize> = Vec::with_capacity(pieces.len());
    for piece in pieces {
        let planned = context.backends.plan_chunked(piece, max_chunk_size);
        counts.push(planned.len());
        plans.extend(planned);
    }
    let outputs = {
        let ctx = CompileCtx {
            config: &context.config,
            use_4state: context.config.use_4state,
            contains_compiled_block,
            df_marks: context.df_event_marks.as_ref(),
        };
        let compile_mass = || {
            plans
                .iter()
                .filter_map(|p| match p {
                    ChunkPlan::Compile(stmts) => Some(stmts),
                    ChunkPlan::Interpreted(_) => None,
                })
                .flatten()
                .map(ProtoStatement::statement_mass)
                .sum::<usize>()
        };
        if helpers {
            compile_plans_parallel(&mut context.backends, &ctx, plans)
        } else if compile_mass() >= PARALLEL_JIT_MIN_MASS {
            compile_plans_budgeted(&mut context.backends, &ctx, plans)
        } else {
            context.backends.compile_plans(&ctx, plans)
        }
    };
    let mut outputs = outputs.into_iter();
    counts
        .into_iter()
        .map(|n| {
            let mut blocks = Vec::new();
            for out in outputs.by_ref().take(n).flatten() {
                blocks.push(match out {
                    ChunkOutput::Compiled(artifact) => ProtoStatementBlock::Compiled(artifact),
                    ChunkOutput::Interpreted(stmts) => ProtoStatementBlock::Interpreted(stmts),
                });
            }
            blocks
        })
        .collect()
}

/// Chunking of an event list with the splits forced at `boundaries` (sorted
/// statement indices), so an event-gate range maps to a whole number of
/// blocks.  Returns, per boundary-delimited piece, its starting statement and
/// its `[lo, hi)` block range in the produced `ProtoStatements`.
fn try_jit_with_boundaries(
    context: &mut Context,
    mut proto: Vec<ProtoStatement>,
    boundaries: &[usize],
) -> (
    ProtoStatements,
    Vec<(usize, usize, usize)>, // (piece_start_stmt, block_lo, block_hi)
) {
    let mut blocks: Vec<ProtoStatementBlock> = Vec::new();
    let mut pieces: Vec<(usize, usize, usize)> = Vec::new();
    // Split back to front so indices stay valid.
    let mut cuts: Vec<usize> = boundaries.to_vec();
    cuts.push(proto.len());
    cuts.push(0);
    cuts.sort_unstable();
    cuts.dedup();
    let mut tails: Vec<(usize, Vec<ProtoStatement>)> = Vec::new();
    for w in cuts.windows(2).rev() {
        let (s, e) = (w[0], w[1]);
        tails.push((s, proto.split_off(s.min(proto.len()))));
        debug_assert!(e >= s);
    }
    tails.reverse();
    let (starts, bodies): (Vec<usize>, Vec<Vec<ProtoStatement>>) = tails.into_iter().unzip();
    for (start, piece_blocks) in starts
        .into_iter()
        .zip(jit_pieces(context, bodies, false, false))
    {
        let lo = blocks.len();
        blocks.extend(piece_blocks);
        pieces.push((start, lo, blocks.len()));
    }
    (ProtoStatements(blocks), pieces)
}

/// Shared chunk-building helper.  Asks `context.backends` to group
/// `proto` into chunks; jittable groups become `Compiled`, others stay
/// `Interpreted`.  Empty registry → fully interpreted (wasm /
/// `use_jit=false` paths arrive here with zero backends registered).
fn build_chunked_via_registry(
    context: &mut Context,
    proto: Vec<ProtoStatement>,
    contains_compiled_block: bool,
) -> ProtoStatements {
    if context.backends.is_empty() {
        return ProtoStatements(vec![ProtoStatementBlock::Interpreted(proto)]);
    }

    // CompileCtx borrows from `context.config` (shared), while
    // `build_chunked` also needs `&mut context.backends` — distinct fields,
    // so Rust's split borrow permits both.
    let max_chunk_size = jit_chunk_size();
    let outputs = {
        let ctx = CompileCtx {
            config: &context.config,
            use_4state: context.config.use_4state,
            contains_compiled_block,
            df_marks: context.df_event_marks.as_ref(),
        };
        context.backends.build_chunked(&ctx, proto, max_chunk_size)
    };

    let mut blocks = Vec::with_capacity(outputs.len());
    for out in outputs {
        match out {
            ChunkOutput::Compiled(artifact) => blocks.push(ProtoStatementBlock::Compiled(artifact)),
            ChunkOutput::Interpreted(stmts) => blocks.push(ProtoStatementBlock::Interpreted(stmts)),
        }
    }
    ProtoStatements(blocks)
}

fn pass_diag_phase(phase: &str) {
    if std::env::var("VERYL_PASS_DIAG").is_ok() {
        log::info!("pass_diag: analyze_dependency exit = {phase}");
    }
}

/// Structural key for the whole comb pipeline: the comb list's fingerprint
/// folded with a digest of the event statements and DCE protect set. Those two
/// are the only inputs, besides the comb list, that dead-var DCE reads, so a key
/// match guarantees the memoised pipeline reproduces the exact result. Token-
/// and pointer-agnostic (see `ProtoAssignStatement`/`ChunkArtifact` `Debug`).
///
/// `unified_fp` fingerprints the comb list before `expand_compiled_blocks` and
/// `field_unfuse`, where a reused child is still one `CompiledBlock` hashed by
/// its content fingerprint instead of a walk of its tree.  Both transforms are
/// deterministic in that list and in what `unfuse_inputs_digest` covers (the
/// blocklist, the census of the event statements, the allocator's start), so
/// the pair pins the pipeline's input as tightly as hashing the transformed
/// list did, and is known before the pass runs.
fn comb_pipeline_key(
    unified_fp: u128,
    unfuse_inputs_digest: u128,
    events: &HashMap<Event, Vec<ProtoStatement>>,
    protect: &HashSet<VarOffset>,
) -> u128 {
    use crate::backend::registry::comb_list_fingerprint_from;
    use std::collections::hash_map::DefaultHasher;
    use std::hash::{Hash, Hasher};

    // Event digest: only the liveness the dead-var DCE actually reads, not the
    // full event content — otherwise per-test constants / `$readmemh` paths /
    // `$display` strings (which don't change deadness) would make every test a
    // miss. Pooled across all events (DCE sees them as one joint census).
    let event_slices: Vec<&[ProtoStatement]> = events.values().map(|v| v.as_slice()).collect();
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

/// Run the comb pipeline: `analyze_dependency` → `reorder_by_level` →
/// `dce_aggressive` → dead-var DCE → `try_jit_no_cache`. Mutates
/// Temporary diagnostic (VERYL_STMT_ORDER_DUMP=1): dump the stmt
/// order at a pipeline stage to localize run-to-run nondeterminism.
pub(crate) fn dump_stmt_order(tag: &str, module_name: StrId, stmts: &[ProtoStatement]) {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    if !*ON.get_or_init(|| std::env::var("VERYL_STMT_ORDER_DUMP").as_deref() == Ok("1")) {
        return;
    }
    fn dump_one(module_name: StrId, tag: &str, path: &str, s: &ProtoStatement) {
        let mut ins = vec![];
        let mut outs = vec![];
        s.gather_variable_offsets(&mut ins, &mut outs);
        let tok = s
            .token()
            .map(|t| format!("{}:{}", t.beg.source, t.beg.line))
            .unwrap_or_default();
        let kind = match s {
            ProtoStatement::Assign(_) => "Assign",
            ProtoStatement::AssignDynamic(_) => "AssignDyn",
            ProtoStatement::If(_) => "If",
            ProtoStatement::Case(_) => "Case",
            ProtoStatement::For(_) => "For",
            ProtoStatement::Break => "Break",
            ProtoStatement::SystemFunctionCall(_) => "SysFn",
            ProtoStatement::CompiledBlock(_) => "CB",
            ProtoStatement::SequentialBlock(_) => "SeqBlock",
            ProtoStatement::TbMethodCall { .. } => "TbMethod",
            &ProtoStatement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            &ProtoStatement::HierEvents(_) => {
                unreachable!("template events are expanded by expand_hier_events")
            }
        };
        eprintln!("[stmtord] {module_name} {tag} {path} {kind} tok={tok} out={outs:?} in={ins:?}");
        match s {
            ProtoStatement::SequentialBlock(inner) => {
                for (j, t) in inner.iter().enumerate() {
                    dump_one(module_name, tag, &format!("{path}.{j}"), t);
                }
            }
            ProtoStatement::If(x) => {
                for (j, t) in x.true_side.iter().enumerate() {
                    dump_one(module_name, tag, &format!("{path}.t{j}"), t);
                }
                for (j, t) in x.false_side.iter().enumerate() {
                    dump_one(module_name, tag, &format!("{path}.f{j}"), t);
                }
            }
            ProtoStatement::Case(x) => {
                for (a, arm) in x.arms.iter().enumerate() {
                    for (j, t) in arm.body.iter().enumerate() {
                        dump_one(module_name, tag, &format!("{path}.a{a}.{j}"), t);
                    }
                }
                for (j, t) in x.default.iter().enumerate() {
                    dump_one(module_name, tag, &format!("{path}.d{j}"), t);
                }
            }
            _ => {}
        }
    }
    for (i, s) in stmts.iter().enumerate() {
        dump_one(module_name, tag, &format!("{i}"), s);
    }
}

/// Narrowest storage an element can occupy, turning an element count into a
/// lower bound on the bytes the owner tables' fold weighs.
const MIN_ELEMENT_BYTES: usize = 4;

/// Comb offsets written anywhere in the event statement lists
/// (misclassified-FF: ICG enables and other event-written comb): no comb
/// statement writes them, but their value changes across settles.
/// Dynamic writes taint their whole element range.
/// `None` when an event contains writes this walker cannot bound (a
/// CompiledBlock without original statements, a tb-method call whose
/// return destination is an unresolved `VarId`).
pub(crate) fn collect_event_written_comb(
    events: &HashMap<Event, Vec<ProtoStatement>>,
) -> Option<HashSet<isize>> {
    use crate::ir::statement::ProtoTbMethodKind;
    fn walk(s: &ProtoStatement, out: &mut HashSet<isize>) -> bool {
        match s {
            ProtoStatement::Assign(a) => {
                if !a.dst.is_ff() {
                    out.insert(a.dst.raw());
                }
                true
            }
            ProtoStatement::AssignDynamic(a) => {
                if !a.dst_base.is_ff() && a.dst_stride != 0 {
                    // Past the compare budget the run owns one folded span, so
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
            ProtoStatement::If(x) => x
                .true_side
                .iter()
                .chain(x.false_side.iter())
                .all(|s| walk(s, out)),
            ProtoStatement::Case(x) => x
                .arms
                .iter()
                .flat_map(|a| a.body.iter())
                .chain(x.default.iter())
                .all(|s| walk(s, out)),
            ProtoStatement::SequentialBlock(inner) => inner.iter().all(|s| walk(s, out)),
            ProtoStatement::CompiledBlock(cb) => {
                // `output_offsets` compresses a dynamic array write to
                // base + last element, hiding interior elements — walk the
                // original statements.  No originals = unboundable.
                if !cb.has_originals() {
                    return false;
                }
                cb.originals().iter().all(|s| walk(s, out))
            }
            // The loop counter itself is an event-written comb variable;
            // every body write is either a fixed offset or an AssignDynamic
            // whose whole element range is tainted — both bounded.
            ProtoStatement::For(f) => {
                if !f.var_offset.is_ff() {
                    out.insert(f.var_offset.raw());
                }
                f.body.iter().all(|s| walk(s, out))
            }
            ProtoStatement::SystemFunctionCall(c) => {
                // Readmemh writes are boundable: one offset per element, or
                // just the ends once the image owns a folded span (see
                // `AssignDynamic` above).
                if let crate::ir::ProtoSystemFunctionCall::Readmemh { elements, .. } = c {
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
            ProtoStatement::TbMethodCall { method, .. } => !matches!(
                method,
                ProtoTbMethodKind::Component { ret: Some(_), .. }
                    | ProtoTbMethodKind::RandomGet { ret: Some(_), .. }
                    | ProtoTbMethodKind::RandomGetRange { ret: Some(_), .. }
                    | ProtoTbMethodKind::RandomGetSeed { ret: Some(_) }
                    | ProtoTbMethodKind::Queue { ret: Some(_), .. }
                    | ProtoTbMethodKind::RuntimeArg { ret: Some(_), .. }
            ),
            // No comb writes.
            ProtoStatement::Break => true,
            &ProtoStatement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            &ProtoStatement::HierEvents(_) => {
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
/// land outside the FF write log, and a compiled block without originals
/// hides its interior): the event must then mark the comb on every fire.
/// `Some` lets the simulator value-compare exactly the ranges the comb can
/// read (an always_ff's comb-scoped scratch is invisible to the settle).
///
/// Unlike [`collect_event_written_comb`], a zero-stride dynamic write still
/// records its base — a missed offset here would skip a required settle.
fn event_comb_write_offsets(stmts: &[ProtoStatement]) -> Option<Vec<(isize, isize)>> {
    use crate::ir::statement::ProtoTbMethodKind;
    fn walk(s: &ProtoStatement, out: &mut Vec<(isize, isize)>) -> bool {
        match s {
            ProtoStatement::Assign(a) => {
                if !a.dst.is_ff() {
                    let w = native_bytes(a.dst_width).max(1) as isize;
                    out.push((a.dst.raw(), a.dst.raw() + w - 1));
                }
                true
            }
            ProtoStatement::AssignDynamic(a) => {
                if !a.dst_base.is_ff() {
                    let last = a.dst_num_elements.saturating_sub(1) as isize;
                    let end = a.dst_base.raw() + a.dst_stride * last;
                    let w = native_bytes(a.dst_width).max(1) as isize;
                    out.push((a.dst_base.raw().min(end), a.dst_base.raw().max(end) + w - 1));
                }
                true
            }
            ProtoStatement::If(x) => x
                .true_side
                .iter()
                .chain(x.false_side.iter())
                .all(|s| walk(s, out)),
            ProtoStatement::Case(x) => x
                .arms
                .iter()
                .flat_map(|a| a.body.iter())
                .chain(x.default.iter())
                .all(|s| walk(s, out)),
            ProtoStatement::For(f) => {
                if !f.var_offset.is_ff() {
                    out.push((f.var_offset.raw(), f.var_offset.raw()));
                }
                f.body.iter().all(|s| walk(s, out))
            }
            ProtoStatement::SequentialBlock(b) => b.iter().all(|s| walk(s, out)),
            ProtoStatement::CompiledBlock(cb) => {
                cb.has_originals() && cb.originals().iter().all(|s| walk(s, out))
            }
            // Positive enumeration on purpose: a future variant must be
            // classified here or fail to compile — defaulting it to "writes
            // nothing" would silently skip required settles.
            ProtoStatement::SystemFunctionCall(c) => {
                use crate::ir::ProtoSystemFunctionCall as F;
                match c {
                    // Readmemh writes elements directly — FF ones bypass
                    // the log too.
                    F::Readmemh { .. } => false,
                    F::Display { .. } | F::Write { .. } | F::Assert { .. } | F::Finish => true,
                }
            }
            // A return value lands via a `VarId` outside the log.
            ProtoStatement::TbMethodCall { method, .. } => {
                use ProtoTbMethodKind as K;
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
            ProtoStatement::Break => true,
            ProtoStatement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            ProtoStatement::HierEvents(_) => {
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
#[derive(Clone, Debug, Default)]
pub struct EventAccess {
    pub ff_writes: Vec<(isize, isize)>,
    pub comb_writes: Vec<(isize, isize)>,
    pub comb_reads: Vec<(isize, isize)>,
    pub effects: bool,
}

/// `None` when an access cannot be bounded (`$readmemh` stores in place).
fn collect_event_access(stmts: &[ProtoStatement], use_4state: bool) -> Option<EventAccess> {
    fn walk(s: &ProtoStatement, out: &mut EventAccess) -> bool {
        match s {
            // The log names the current slot, which the destination may not
            // be; a direct store bypasses the log.
            ProtoStatement::Assign(a) => {
                if !a.dst.is_ff() {
                    return true;
                }
                if a.comb_direct || a.dst_ff_current_offset < 0 {
                    return false;
                }
                let w = native_bytes(a.dst_width).max(1) as isize;
                for at in [a.dst.raw(), a.dst_ff_current_offset] {
                    out.ff_writes.push((at, at + w - 1));
                }
                true
            }
            ProtoStatement::AssignDynamic(a) => {
                if !a.dst_base.is_ff() {
                    // The comb store's span comes from its deps, which skip
                    // one they cannot model.
                    return a.dst_stride >= 0 && a.dst_num_elements > 0;
                }
                if a.comb_direct || a.dst_ff_current_base_offset < 0 {
                    return false;
                }
                let last = a.dst_num_elements.saturating_sub(1) as isize;
                let w = native_bytes(a.dst_width).max(1) as isize;
                for base in [a.dst_base.raw(), a.dst_ff_current_base_offset] {
                    let end = base + a.dst_stride * last;
                    out.ff_writes.push((base.min(end), base.max(end) + w - 1));
                }
                true
            }
            ProtoStatement::If(x) => x
                .true_side
                .iter()
                .chain(x.false_side.iter())
                .all(|s| walk(s, out)),
            ProtoStatement::Case(x) => x
                .arms
                .iter()
                .flat_map(|a| a.body.iter())
                .chain(x.default.iter())
                .all(|s| walk(s, out)),
            ProtoStatement::For(f) => !f.var_offset.is_ff() && f.body.iter().all(|s| walk(s, out)),
            ProtoStatement::SequentialBlock(b) => b.iter().all(|s| walk(s, out)),
            ProtoStatement::CompiledBlock(cb) => {
                cb.has_originals() && cb.originals().iter().all(|s| walk(s, out))
            }
            ProtoStatement::SystemFunctionCall(c) => {
                use crate::ir::ProtoSystemFunctionCall as F;
                match c {
                    F::Readmemh { .. } => false,
                    F::Display { .. } | F::Write { .. } | F::Assert { .. } | F::Finish => {
                        out.effects = true;
                        true
                    }
                }
            }
            ProtoStatement::TbMethodCall { .. } => {
                out.effects = true;
                true
            }
            ProtoStatement::Break => true,
            ProtoStatement::HierAssign(_) => {
                unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
            }
            ProtoStatement::HierEvents(_) => {
                unreachable!("template events are expanded by expand_hier_events")
            }
        }
    }
    let mut out = EventAccess::default();
    for s in stmts {
        if !walk(s, &mut out) {
            return None;
        }
        let mut deps = crate::ir::deps::StmtDeps::default();
        crate::ir::deps::collect_stmt_deps(s, &mut deps);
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

/// `VERYL_STAGE_TIME=1`: wall time per elaboration stage.
///
/// On a large design the build dwarfs the simulation, and nothing else measures
/// it: the log lines between stages say what ran, never how long it took, so
/// the only way to find the expensive one was to timestamp the log from outside
/// and match lines up by eye.
struct StageTimer {
    last: Option<std::time::Instant>,
    scope: String,
}

/// Whether `VERYL_STAGE_TIME` asked for stage timings.  Read once: the sort
/// consults it per call, and there are thousands of calls on a large design.
///
/// `Instant::now` panics on wasm, where the playground elaborates the same IR,
/// so the clock must stay behind this gate.
pub(crate) fn stage_time_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("VERYL_STAGE_TIME").is_ok())
}

impl StageTimer {
    fn new(scope: impl std::fmt::Display) -> Self {
        Self {
            last: stage_time_enabled().then(std::time::Instant::now),
            scope: scope.to_string(),
        }
    }

    fn mark(&mut self, stage: &str) {
        if let Some(last) = &mut self.last {
            log::info!(
                "stage_time ({}): {stage} {:.3}s",
                self.scope,
                last.elapsed().as_secs_f64()
            );
            *last = std::time::Instant::now();
        }
    }
}

/// `all_event_statements` in place with the dead-var drop (mirroring the miss
/// path); the returned `dead_offsets` let a cache hit reproduce that drop.
#[allow(clippy::too_many_arguments)]
fn run_comb_pipeline(
    context: &mut Context,
    unified: Vec<ProtoStatement>,
    all_event_statements: &mut HashMap<Event, Vec<ProtoStatement>>,
    protect: &HashSet<VarOffset>,
    layout_inputs: Option<&comb_layout::LayoutInputs>,
    fusion_extra: Option<&[VarOffset]>,
    cone_inputs: Option<&owners::OwnerInputs>,
    module_name: StrId,
    helpers: bool,
) -> Result<comb_pipeline_cache::CombPipeline, SimulatorError> {
    let mut stage = StageTimer::new(module_name);
    dump_stmt_order("conv", module_name, &unified);
    // Version-split: fuse multi-write (versioned) comb chains into single
    // writers.  Module-level always_combs were already handled during conv
    // (see `ProtoDeclaration::conv`); this covers testbench-level blocks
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
    dump_stmt_order("post-vsplit", module_name, &unified);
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
        analyze_dependency(unified, &mut alloc)?
    };
    stage.mark("analyze_dependency");
    let vsplit_temp_bytes = context.comb_total_bytes - temps_before;
    dump_stmt_order("post-topo", module_name, &unified_sorted);
    // No DCE/inlining: unified list includes internal child comb that would be incorrectly removed.
    // reorder_by_level preserves the sort's dependency relations (readers
    // stay relative to their version writers via the RAW/WAR leveling), so
    // an exact pass hint derived from the schedule remains valid.
    let unified_sorted = reorder_by_level(unified_sorted);
    dump_stmt_order("post-level", module_name, &unified_sorted);
    let required_comb_passes =
        passes_hint.unwrap_or_else(|| compute_required_passes("comb", &unified_sorted));
    if passes_hint.is_some() && std::env::var("VERYL_PASS_DIAG").is_ok() {
        log::info!(
            "pass_diag: exact hint {} passes (positional metric would give {})",
            required_comb_passes,
            compute_required_passes("comb", &unified_sorted)
        );
    }

    // A non-trivial SCC in the expanded dataflow view is either
    // structurally-cyclic-but-logically-false feedback (the multi-pass
    // settle resolves it) or duplicate ProtoStatements from an IR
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
        "ProtoModule {:?}: {} nontrivial SCC(s) in unified_sorted but a \
         single-pass schedule — this indicates duplicate ProtoStatements \
         in the simulator IR.",
        module_name,
        nontrivial_comb_scc,
    );

    stage.mark("required_passes");
    let unified_sorted = dce_aggressive(unified_sorted);
    stage.mark("dce");

    // Dead Variable DCE: drop full-width `Assign`s whose dst has zero
    // consumers anywhere in this module's pre-JIT comb stmts and every
    // event stmt set.  Complements `dup_assign_dce` (which handles the
    // overwriting-store case) by killing writes that nobody reads in
    // the first place — typical residue of `comb_to_ff_hoist` leaving
    // the original comb-side Variable dead once the FF consumes the
    // hoisted expression.  Env-gated by `VERYL_DEAD_VAR_DCE`, default
    // ON; opt out with `VERYL_DEAD_VAR_DCE=0`.  `protect` is built by the
    // caller (it feeds the cache key too).  The union of every pass's dead
    // set is returned so a cache hit can re-apply it to another test's events.
    let mut dead_union: HashSet<VarOffset> = HashSet::default();
    let unified_sorted = if dead_var_dce::enabled() {
        // Cascaded drops (a dst becomes dead once its only consumer was
        // itself dropped) are taken in the same census.  Opt out of the
        // cascade via `VERYL_DEAD_VAR_DCE_MULTI=0`.
        let multi_pass = std::env::var("VERYL_DEAD_VAR_DCE_MULTI").ok().as_deref() != Some("0");
        let mut unified_sorted = unified_sorted;
        let flat = crate::ir::statement::flat_events(all_event_statements);
        let mut slices: Vec<&[ProtoStatement]> = Vec::with_capacity(1 + flat.len());
        slices.push(unified_sorted.as_slice());
        for stmts in flat.values() {
            slices.push(stmts.as_slice());
        }
        let mut dead = if multi_pass {
            dead_var_dce::collect_dead_closure(&slices, protect)
        } else {
            dead_var_dce::collect_dead_offsets(&slices)
        };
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
            if std::env::var("VERYL_DEAD_VAR_DCE_DIAG").ok().as_deref() == Some("1") {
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

    // Comb fusion (`VERYL_COMB_FUSION`, P1): fold single-reader comb defs
    // into their reader's expression.  Runs before the
    // relayout so the freed storage is already unreferenced when the
    // schedule is built (it parks as a cold unit; DCE cannot see it earlier
    // because the def only loses its reader here).
    // The field-def inliner's list is judged against the baseline's by their
    // cone plans (see `adopt_field_defs`); without a plan it is kept.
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
    let events_view = crate::ir::statement::flat_events(all_event_statements);
    let mut fusion_alt: Option<(Vec<ProtoStatement>, Vec<isize>)> = None;
    let (mut unified_sorted, mut fused_offsets) = if comb_fusion::enabled(context.config.use_4state)
    {
        let mut externals: HashSet<VarOffset> = protect.clone();
        if let Some(extra) = fusion_extra {
            externals.extend(extra.iter().copied());
        }
        let sel = comb_fusion::sel_enabled();
        let events: &HashMap<Event, Vec<ProtoStatement>> = &events_view;
        if sel && cone_reorder && cone_inputs.is_some() && cfg!(test) {
            // Test knobs live in this thread's locals.
            fusion_alt = Some(comb_fusion::inline_single_readers(
                unified_sorted.clone(),
                events,
                &externals,
                false,
            ));
            comb_fusion::inline_single_readers(unified_sorted, events, &externals, sel)
        } else if sel && cone_reorder && cone_inputs.is_some() {
            // The two candidates are independent; the slower one sets the pace.
            let base = unified_sorted.clone();
            let (alt, main) = std::thread::scope(|sc| {
                let alt = std::thread::Builder::new()
                    .stack_size(crate::IR_WALK_STACK_BYTES)
                    .spawn_scoped(sc, || {
                        comb_fusion::inline_single_readers(base, events, &externals, false)
                    })
                    .expect("spawn fusion");
                let main =
                    comb_fusion::inline_single_readers(unified_sorted, events, &externals, sel);
                (alt.join().expect("fusion thread"), main)
            });
            fusion_alt = Some(alt);
            main
        } else {
            comb_fusion::inline_single_readers(unified_sorted, events, &externals, sel)
        }
    } else {
        (unified_sorted, Vec::new())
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
    let adopted_inputs = cone_inputs.filter(|_| !temp_reloc.is_empty()).map(|ci| {
        let mut ci = ci.clone();
        ci.adopt_relocations(&temp_reloc);
        ci
    });
    let cone_inputs = adopted_inputs.as_ref().or(cone_inputs);
    // The outer `Option` is whether the rule ran at all; a decision whose plan
    // is `None` is still a decision, and re-planning it would be a third plan.
    let mut chosen_plan: Option<Option<cone_order::ConeOrder>> = None;
    if let (Some(ci), Some((base_stmts, base_off))) = (cone_inputs, fusion_alt.take()) {
        let segs = |p: &Option<cone_order::ConeOrder>| p.as_ref().map(|o| o.segments);
        let (p_sel, p_base) = std::thread::scope(|sc| {
            let base = std::thread::Builder::new()
                .stack_size(crate::IR_WALK_STACK_BYTES)
                .spawn_scoped(sc, || cone_order::cone_order(&base_stmts, ci))
                .expect("spawn cone order");
            let sel = cone_order::cone_order(&unified_sorted, ci);
            (sel, base.join().expect("cone order thread"))
        });
        let retired = base_stmts.len().saturating_sub(unified_sorted.len());
        let retired_frac = retired as f64 / base_stmts.len().max(1) as f64;
        let keep_sel = comb_fusion::adopt_field_defs(segs(&p_sel), segs(&p_base), retired_frac);
        if keep_sel {
            chosen_plan = Some(p_sel);
        } else {
            unified_sorted = base_stmts;
            fused_offsets = base_off;
            chosen_plan = Some(p_base);
        }
    }
    let (unified_sorted, reordered) = match cone_inputs.filter(|_| cone_reorder) {
        Some(ci) => match chosen_plan
            .take()
            .unwrap_or_else(|| cone_order::cone_order(&unified_sorted, ci))
        {
            Some(plan) => {
                let plan_order = &plan.order;
                let mut new_of = vec![0usize; plan_order.len()];
                for (new, &old) in plan_order.iter().enumerate() {
                    new_of[old as usize] = new;
                }
                cone_kept_edge_directions = preserves_edge_directions(&unified_sorted, &new_of);
                let order: Vec<usize> = plan_order.iter().map(|&oi| oi as usize).collect();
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
                if std::env::var("VERYL_PASS_DIAG").is_ok() {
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
    let pass_witness = (required_comb_passes > 1).then(|| comb_pipeline_cache::MultiPass {
        linearized,
        participants: backward_edge_tokens(&unified_sorted),
    });

    // Settle-order relayout (`VERYL_COMB_LAYOUT`): derive the storage
    // permutation from the final execution order and rewrite the comb
    // statements through it before the JIT bakes their offsets in.  The
    // event statements are only READ here (rank + orphan detection, in the
    // old offset space); the caller replays the schedule on them and on
    // every other offset-bearing structure the pipeline does not own.
    let layout = layout_inputs.and_then(|li| {
        comb_layout::build_schedule(
            &li.meta_units,
            &unified_sorted,
            &events_view,
            &li.extra_offsets,
            // The live total, not the Conv-time one: version_split just
            // bump-allocated its rename temps above it, and they need units too.
            context.comb_total_bytes,
        )
        .map(Arc::new)
    });
    let mut unified_sorted = unified_sorted;
    if let Some(sched) = layout.as_deref() {
        comb_layout::apply_to_stmts(&mut unified_sorted, sched);
    }

    stage.mark("cone_order+layout");

    // Snapshot before JIT consumes it: the dataflow plan needs the
    // pre-JIT stmts (JIT CompiledBlocks hide stmt-level I/O).
    let pre_jit_stmts = Arc::new(unified_sorted.clone());
    let comb_touched_offsets = Arc::new(collect_comb_touched_offsets(&pre_jit_stmts));
    #[cfg(target_family = "wasm")]
    let localize_comb_ranges = Vec::new();
    #[cfg(not(target_family = "wasm"))]
    let localize_comb_ranges = if crate::backend::aot_c::emit::localize_enabled() {
        dead_var_dce::localize_comb_ranges(&pre_jit_stmts)
    } else {
        Vec::new()
    };
    let comb_statements = try_jit_no_cache(context, unified_sorted, helpers);
    stage.mark("jit+aot_c");
    Ok(comb_pipeline_cache::CombPipeline {
        cone_inputs: cone_inputs.map(|ci| {
            let mut ci = ci.clone();
            if let Some(sched) = layout.as_deref() {
                ci.relayout(sched);
            }
            Arc::new(ci)
        }),
        comb_touched_offsets,
        localize_comb_ranges,
        // Filled in by the caller, which owns the unfuse it ran before this.
        unfuse_comb_bytes: 0,
        unfuse_comb_reloc: Vec::new(),
        pre_jit_stmts,
        required_comb_passes,
        multi_pass: pass_witness,
        comb_statements,
        dead_offsets: dead_union.into_iter().collect(),
        // Fused (retired) offsets in the FINAL storage space: the checker
        // compares element addresses derived from the replayed meta, so a
        // pre-layout offset would name the wrong storage.
        fused_offsets: match layout.as_deref() {
            Some(sched) => fused_offsets.iter().map(|&o| sched.translate(o)).collect(),
            None => fused_offsets,
        },
        layout,
        nontrivial_comb_scc,
        vsplit_temp_bytes,
        gate_comb: Default::default(),
        master_cone: Default::default(),
        layout_meta: Default::default(),
    })
}

/// Rearrange `v` in place so position `k` holds what was at `order[k]`.
/// Panics unless `order` is a permutation of `0..v.len()`.
pub(crate) fn permute_in_place<T>(v: &mut [T], order: &[usize]) {
    assert_eq!(v.len(), order.len(), "permutation length");
    let mut pending = vec![false; v.len()];
    for &from in order {
        assert!(!pending[from], "index {from} repeated in permutation");
        pending[from] = true;
    }
    for start in 0..v.len() {
        let mut at = start;
        while pending[at] {
            pending[at] = false;
            let from = order[at];
            if from == start {
                break;
            }
            v.swap(at, from);
            at = from;
        }
    }
}

/// Replace each element of `v`, in order, by what `f` pushes for it.  The
/// output fills the slots the input vacates in `v`'s buffer, which is
/// reallocated only when unconsumed input and output together outgrow it; the
/// final conversion back to a `Vec` may move elements to make them contiguous.
fn expand_in_place<T>(v: &mut Vec<T>, mut f: impl FnMut(T, &mut Vec<T>)) {
    let n = v.len();
    let mut ring = VecDeque::from(std::mem::take(v));
    let mut piece = Vec::new();
    for _ in 0..n {
        let x = ring.pop_front().unwrap();
        f(x, &mut piece);
        ring.extend(piece.drain(..));
    }
    *v = Vec::from(ring);
}

/// Returns the scheduled statements plus an exact required-pass hint when the
/// block-aware sort could derive one (see `stable_topo_sort_with_blocks`);
/// `None` means the caller must fall back to `compute_required_passes`.
/// The flag says whether some granularity found an order honouring every
/// edge.  An order needing more than one pass is rejected by
/// `check_multi_pass` either way, as unordered logic when the flag is false
/// and as an internal error when it is true, unless multi-pass settling is
/// allowed.
/// `alloc(width, from)` reserves a version-rename temp standing in for the
/// comb variable at offset `from` (see `rename_versions`).
pub(crate) fn analyze_dependency(
    statements: Vec<ProtoStatement>,
    alloc: &mut dyn FnMut(usize, isize) -> isize,
) -> Result<(Vec<ProtoStatement>, Option<usize>, bool), SimulatorError> {
    analyze_dependency_at(statements, alloc, false)
}

/// `analyze_dependency` starting at the nested split, so every returned
/// statement is a single-write-set piece: a hierarchy template's parent
/// orders its pieces, and a whole block would conflate their I/O.
pub(crate) fn analyze_dependency_split(
    statements: Vec<ProtoStatement>,
    alloc: &mut dyn FnMut(usize, isize) -> isize,
) -> Result<(Vec<ProtoStatement>, Option<usize>, bool), SimulatorError> {
    analyze_dependency_at(statements, alloc, true)
}

fn analyze_dependency_at(
    statements: Vec<ProtoStatement>,
    alloc: &mut dyn FnMut(usize, isize) -> isize,
    split: bool,
) -> Result<(Vec<ProtoStatement>, Option<usize>, bool), SimulatorError> {
    let statements = split_self_reads(statements);

    #[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
    enum Node {
        /// `(variable, bit atom)`. Atom 0 is the whole variable unless
        /// `self_referenced_bit_atoms` split it.
        Var(VarOffset, usize),
        Statement(usize),
    }

    // Helper: build DAG and attempt stable topological sort (Kahn's algorithm).
    // Returns the order as indices into `table`, or `None` on a cycle.  It
    // only reads the statements, so a caller can sort borrowed ones and
    // materialize the order only when it is kept.
    // Uses FIFO queue initialized in source order to preserve source ordering
    // for statements that have no explicit dependency between them.
    let try_topo_sort = |table: &[&ProtoStatement]| -> Option<Vec<usize>> {
        // A statement writing some bits of a variable and reading others
        // has that read dropped as a self-reference below. At variable
        // granularity there is no alternative — the edge would be a self
        // loop — but dropping it breaks the very invariant this phase
        // reports by returning `Some(1)`: nothing orders the reader after
        // its writer any more, and the schedule silently needs a second
        // pass. Split exactly those variables at their writers' bit
        // boundaries, so the dependency survives as an edge between
        // distinct atoms.
        let atoms = self_referenced_bit_atoms(table);
        // A runtime-indexed access names its first and last element only,
        // so nothing here would order the accesses of a MIDDLE element.
        // See `AccessOffsets`.
        let accesses = AccessOffsets::collect(table.iter().copied());

        let mut dag = Dag::<Node, ()>::new();
        let mut dag_nodes: HashMap<Node, _> = HashMap::default();

        let mut node_to_stmt: HashMap<daggy::NodeIndex, usize> = HashMap::default();

        let mut bit_reads = vec![];
        let mut bit_writes = vec![];
        // Insertion-ordered so the emitted DAG stays deterministic; the
        // set only suppresses the duplicates bit splitting introduces.
        let mut edges: Vec<(Node, Node)> = vec![];
        let mut edge_seen: HashSet<(Node, Node)> = HashSet::default();
        for (id, x) in table.iter().copied().enumerate() {
            let mut inputs = vec![];
            let mut outputs = vec![];
            x.gather_variable_offsets(&mut inputs, &mut outputs);
            let interior_from = outputs.len();
            accesses.interior_writes(x, &mut outputs);
            let interior_read_from = inputs.len();
            accesses.interior_reads(x, &mut inputs);
            let stmt_node = Node::Statement(id);
            let stmt = dag.add_node(stmt_node);
            dag_nodes.insert(stmt_node, stmt);
            node_to_stmt.insert(stmt, id);

            let output_set: HashSet<VarOffset> = outputs.iter().cloned().collect();
            let split_here = !atoms.is_empty()
                && (inputs.iter().any(|key| atoms.contains_key(key))
                    || output_set.iter().any(|key| atoms.contains_key(key)));
            bit_reads.clear();
            bit_writes.clear();
            if split_here {
                x.gather_reads_with_ranges(&mut bit_reads);
                gather_bit_aware_outputs(x, &mut bit_writes);
                // An interior element is written whole; `gather_bit_aware_outputs`
                // keeps the base+last encoding and would leave it out.
                bit_writes.extend(outputs[interior_from..].iter().map(|off| (*off, None)));
                bit_reads.extend(inputs[interior_read_from..].iter().map(|off| (*off, None)));
            }

            edges.clear();
            edge_seen.clear();
            let mut push = |edges: &mut Vec<(Node, Node)>, edge: (Node, Node)| {
                if edge_seen.insert(edge) {
                    edges.push(edge);
                }
            };
            for var_key in &inputs {
                let Some(starts) = atoms.get(var_key) else {
                    if !output_set.contains(var_key) {
                        push(&mut edges, (Node::Var(*var_key, 0), stmt_node));
                    }
                    continue;
                };
                for (read_key, read) in bit_reads.iter().filter(|(k, _)| k == var_key) {
                    for atom in atom_indices(starts, *read) {
                        let written = bit_writes
                            .iter()
                            .filter(|(k, _)| k == read_key)
                            .any(|(_, write)| atom_indices(starts, *write).contains(&atom));
                        if !written {
                            push(&mut edges, (Node::Var(*read_key, atom), stmt_node));
                        }
                    }
                }
            }
            for var_key in &outputs {
                let Some(starts) = atoms.get(var_key) else {
                    push(&mut edges, (stmt_node, Node::Var(*var_key, 0)));
                    continue;
                };
                for (write_key, write) in bit_writes.iter().filter(|(k, _)| k == var_key) {
                    for atom in atom_indices(starts, *write) {
                        push(&mut edges, (stmt_node, Node::Var(*write_key, atom)));
                    }
                }
            }

            for (source, destination) in edges.iter().copied() {
                let source = *dag_nodes
                    .entry(source)
                    .or_insert_with(|| dag.add_node(source));
                let destination = *dag_nodes
                    .entry(destination)
                    .or_insert_with(|| dag.add_node(destination));
                dag.add_edge(source, destination, ()).ok()?;
            }
        }

        let graph = dag.graph();
        let node_count = graph.node_count();
        let mut in_degree: HashMap<daggy::NodeIndex, usize> = HashMap::default();
        for idx in graph.node_indices() {
            in_degree.insert(idx, 0);
        }
        for edge in graph.edge_indices() {
            if let Some((_src, tgt)) = graph.edge_endpoints(edge) {
                *in_degree.entry(tgt).or_insert(0) += 1;
            }
        }

        let mut queue: VecDeque<daggy::NodeIndex> = VecDeque::new();
        let mut zero_nodes: Vec<daggy::NodeIndex> = in_degree
            .iter()
            .filter(|&(_, &deg)| deg == 0)
            .map(|(&idx, _)| idx)
            .collect();
        zero_nodes.sort_by_key(|&idx| node_to_stmt.get(&idx).copied().unwrap_or(usize::MAX));
        for idx in zero_nodes {
            queue.push_back(idx);
        }

        let mut ret = Vec::with_capacity(table.len());
        let mut visited = 0;
        while let Some(idx) = queue.pop_front() {
            visited += 1;
            if let Node::Statement(x) = graph[idx] {
                ret.push(x);
            }
            let mut successors: Vec<daggy::NodeIndex> =
                graph.neighbors_directed(idx, Outgoing).collect();
            successors.sort_by_key(|&s| node_to_stmt.get(&s).copied().unwrap_or(usize::MAX));
            for succ in successors {
                let deg = in_degree.get_mut(&succ).unwrap();
                *deg -= 1;
                if *deg == 0 {
                    queue.push_back(succ);
                }
            }
        }

        if visited != node_count {
            return None;
        }

        Some(ret)
    };

    let mut stage = StageTimer::new("analyze_dependency");

    // Phase 1: Try with CompiledBlocks as atomic nodes. The bipartite model
    // orders every reader after ALL writers of its inputs, so the schedule
    // settles in exactly one pass.
    let refs: Vec<&ProtoStatement> = statements.iter().collect();
    let phase1 = if split { None } else { try_topo_sort(&refs) };
    drop(refs);
    stage.mark("phase1");
    if let Some(order) = phase1 {
        pass_diag_phase("phase1: bipartite, CBs atomic");
        let mut statements = statements;
        permute_in_place(&mut statements, &order);
        return Ok((statements, Some(1), true));
    }

    // Phase 1 has already failed, so its cycle is either real or an artefact
    // of statement granularity.  Nothing below needs a BLOCK to expand — the
    // deep split reaches a concatenation too, which is all a module written
    // from `assign` alone has.
    //
    // Keeping hazard blocks atomic buys a one-pass order the full flatten
    // below does not reach for cross-block no-prior-writer reads.  On failure
    // fall through: an atomic block's conflated I/O can form a phantom cycle
    // that the per-statement flatten resolves.
    fn hazard_flatten<'a>(stmt: &'a ProtoStatement, out: &mut Vec<&'a ProtoStatement>) {
        match stmt {
            ProtoStatement::CompiledBlock(cb) if !cb.original_stmts.is_empty() && !cb.shared => {
                if block_has_reorder_hazard(&cb.original_stmts) {
                    out.push(stmt);
                } else {
                    for sub in cb.original_stmts.iter() {
                        hazard_flatten(sub, out);
                    }
                }
            }
            ProtoStatement::SequentialBlock(body) => {
                if block_has_reorder_hazard(body) {
                    out.push(stmt);
                } else {
                    for sub in body {
                        hazard_flatten(sub, out);
                    }
                }
            }
            _ => out.push(stmt),
        }
    }
    let mut fast: Vec<&ProtoStatement> = Vec::new();
    // An entry kept whole at top level is moved out of `statements` on
    // success; only the nested ones are cloned.
    let mut top_of: Vec<Option<usize>> = Vec::new();
    for (i, stmt) in statements.iter().enumerate() {
        let from = fast.len();
        hazard_flatten(stmt, &mut fast);
        let whole = fast.len() == from + 1 && std::ptr::eq(fast[from], stmt);
        top_of.resize(fast.len(), whole.then_some(i));
    }
    let phase2_fast = if split { None } else { try_topo_sort(&fast) };
    stage.mark("phase2-fast");
    if let Some(order) = phase2_fast {
        pass_diag_phase("phase2-fast: hazard-flatten + bipartite");
        let nested: Vec<Option<ProtoStatement>> = order
            .iter()
            .map(|&i| top_of[i].is_none().then(|| fast[i].clone()))
            .collect();
        drop(fast);
        let mut statements: Vec<Option<ProtoStatement>> =
            statements.into_iter().map(Some).collect();
        let sorted = order
            .iter()
            .zip(nested)
            .map(|(&i, nested)| {
                nested.unwrap_or_else(|| statements[top_of[i].unwrap()].take().unwrap())
            })
            .collect();
        return Ok((sorted, Some(1), true));
    }

    // Flatten only the hazard blocks on a cycle.  The full flatten below
    // exposes every block's sequential reassignment to the statement-level
    // sort, whose pass proof is weaker than keeping a block atomic, so one
    // block on a false cycle would otherwise cost the proof for all of them.
    let on_cycle = entries_on_cycle(&fast);
    if on_cycle.iter().any(|&c| c) {
        let mut mid: Vec<ProtoStatement> = Vec::new();
        let mut mid_block_of: Vec<usize> = Vec::new();
        for (i, stmt) in fast.iter().enumerate() {
            let block = matches!(
                stmt,
                ProtoStatement::SequentialBlock(_) | ProtoStatement::CompiledBlock(_)
            );
            if on_cycle[i] && block {
                flatten(stmt, &mut mid);
            } else {
                mid.push((*stmt).clone());
            }
            mid_block_of.resize(mid.len(), i);
        }
        let (sorted, passes_hint, fell_back) = stable_topo_sort_with_blocks(mid, &mid_block_of);
        stage.mark("phase2-cycle");
        if !fell_back && passes_hint == Some(1) {
            pass_diag_phase("phase2-cycle: hazard-flatten, cyclic blocks split");
            return Ok((sorted, passes_hint, true));
        }
    }
    drop(fast);

    // Recursive: SequentialBlock's gather conflates per-stmt I/O, so
    // nested SeqBlocks (e.g. inside a CompiledBlock's original_stmts)
    // must be unwrapped too or they manufacture phantom edges.
    //
    // The per-branch phase below re-splits from the unsplit blocks, so this
    // copies the leaves rather than taking them; only this already-failing
    // path pays for it.
    fn flatten(stmt: &ProtoStatement, out: &mut Vec<ProtoStatement>) {
        match stmt {
            ProtoStatement::CompiledBlock(cb) if !cb.original_stmts.is_empty() && !cb.shared => {
                for sub in cb.original_stmts.iter() {
                    flatten(sub, out);
                }
            }
            ProtoStatement::SequentialBlock(body) => {
                for sub in body {
                    flatten(sub, out);
                }
            }
            other => split_nested(other.clone(), out, false, false),
        }
    }

    let mut flat: Vec<ProtoStatement> = Vec::new();
    // Flattened stmt id → source block (index into `unsplit`).
    let mut block_of: Vec<usize> = Vec::new();
    for (key, stmt) in statements.iter().enumerate() {
        flatten(stmt, &mut flat);
        block_of.resize(flat.len(), key);
    }
    let unsplit = statements;

    // Sort the flattened (program-order) statements with the block-aware
    // `stable_topo_sort`, NOT the bipartite `try_topo_sort`: the bipartite
    // model makes a reader wait for EVERY writer of a var, reordering
    // sequential reassignment — flattened `x=a; y=x; x=b` would become
    // `x=a; x=b; y=x`, so `y` wrongly reads `b`. `stable_topo_sort` links
    // `y` to its most recent PRIOR writer only. (reorder_by_level applies
    // the matching WAR/WAW leveling downstream.)
    let mut on_cycle = Vec::new();
    let (sorted, passes_hint, fell_back) = if split {
        on_cycle = vec![false; flat.len()];
        (flat, None, true)
    } else {
        stable_topo_sort_with_blocks_on_cycle(flat, &block_of, &mut on_cycle)
    };
    stage.mark("phase2-full");
    if !fell_back {
        pass_diag_phase("phase2-full: flatten + stable_topo_sort");
        return Ok((sorted, passes_hint, true));
    }
    // A reported cycle hands the statements back in program order.
    let flat = sorted;
    // The sort reports a cycle rather than answering with a degraded order:
    // a synthesisable design has a one-pass order, so the cycle is in the
    // SCHEDULE, not in the circuit.  The usual source is a `Case`/`If` kept
    // whole, whose reads and writes are the union over its arms, so two of
    // them cross through variables no single arm pairs.  Splitting inside
    // the arms is exactly what resolves that.

    // Still cyclic: the loop may run through a conditional several levels
    // down, which the flat split cannot reach.  Splitting in place keeps the
    // flattened program order, and only a design that would otherwise fail to
    // schedule pays for the re-evaluated guards.

    // Only copies on a reported cycle are cut, since every part is one more
    // statement each settle evaluates; an off-cycle copy still lends the cuts
    // it would take to one that is.
    let cycle_blocks: HashSet<usize> = block_of
        .iter()
        .zip(&on_cycle)
        .filter_map(|(&b, &c)| c.then_some(b))
        .collect();
    let mut deep_stmts = flat;
    let mut deep_block_of: Vec<usize> = Vec::with_capacity(deep_stmts.len());
    let mut deep_on_cycle: Vec<bool> = Vec::with_capacity(deep_stmts.len());
    let mut blocks = block_of.into_iter().zip(on_cycle);
    expand_in_place(&mut deep_stmts, |stmt, out| {
        split_nested(stmt, out, true, false);
        let (block, cyclic) = blocks.next().unwrap();
        deep_block_of.resize(deep_block_of.len() + out.len(), block);
        deep_on_cycle.resize(deep_on_cycle.len() + out.len(), cyclic);
    });
    let mut deep_group_of = vec![0usize; deep_stmts.len()];
    split_copies_by_source_writes(
        &mut deep_stmts,
        &mut deep_block_of,
        &mut deep_group_of,
        Some(&mut deep_on_cycle),
        SPECULATIVE_MAX_PARTS,
        SPECULATIVE_MAX_ROUNDS,
    );
    // Versions before scheduling: each write is its own statement now, so
    // a reader between two of them can be given the earlier version's
    // storage and stop forcing a WAR edge to the later write.
    let mut groups = vec![0usize; deep_stmts.len()];
    let renamed = rename_versions(&mut deep_stmts, &mut deep_block_of, &mut groups, alloc);
    if renamed > 0 {
        pass_diag_phase(&format!("phase2-deep: {renamed} version(s) renamed"));
    }
    let block_of = deep_block_of;

    stage.mark("phase2-deep split");
    let (sorted, passes_hint, fell_back) = stable_topo_sort_with_blocks(deep_stmts, &block_of);
    stage.mark("phase2-deep sort");
    if !fell_back {
        pass_diag_phase("phase2-deep: nested split + stable_topo_sort");
        return Ok((sorted, passes_hint, true));
    }
    let deep_stmts = sorted;

    // Phase 2-branch: a group's reads are the UNION over its branches, which
    // pairs one arm's read with another arm's write.  Split from the UNSPLIT
    // blocks so one branch's pieces stay adjacent.
    {
        let mut branch_stmts: Vec<ProtoStatement> = Vec::new();
        let mut branch_block_of: Vec<usize> = Vec::new();
        let mut split_any = false;
        // A dynamic write names only its first and last element, so this phase
        // must emit the block that makes such a write whole; the hazard is one
        // block's, not the scope's.
        let mut branch_group_of: Vec<usize> = Vec::new();
        let mut group_seq = 0usize;
        if let Some(whole) = blocks_to_keep_in_source_order(&unsplit) {
            for (key, stmt) in unsplit.into_iter().enumerate() {
                if whole.contains(&key) {
                    branch_stmts.push(stmt);
                } else {
                    let mut flat = Vec::new();
                    flatten_blocks(stmt, &mut flat);
                    for stmt in flat {
                        let split = split_by_branch(stmt, &mut branch_stmts);
                        split_any |= split;
                        let group = if split {
                            group_seq += 1;
                            group_seq
                        } else {
                            0
                        };
                        branch_group_of.resize(branch_stmts.len(), group);
                    }
                }
                branch_block_of.resize(branch_stmts.len(), key);
                branch_group_of.resize(branch_stmts.len(), 0);
            }
        }
        if split_any {
            let mut branch_on_cycle: Vec<bool> = branch_block_of
                .iter()
                .map(|b| cycle_blocks.contains(b))
                .collect();
            split_copies_by_source_writes(
                &mut branch_stmts,
                &mut branch_block_of,
                &mut branch_group_of,
                Some(&mut branch_on_cycle),
                SPECULATIVE_MAX_PARTS,
                SPECULATIVE_MAX_ROUNDS,
            );
            let renamed = rename_versions(
                &mut branch_stmts,
                &mut branch_block_of,
                &mut branch_group_of,
                alloc,
            );
            let (sorted, passes_hint, fell_back) =
                stable_topo_sort_with_pieces(branch_stmts, &branch_block_of, &branch_group_of);
            if !fell_back {
                pass_diag_phase(&format!(
                    "phase2-branch: per-branch split ({renamed} version(s) renamed)"
                ));
                return Ok((sorted, passes_hint, true));
            }
        }
    }

    // No granularity linearized it, so no order here honours every edge.
    // Phase 3 below still produces one, but it is not the one-pass order a
    // synthesisable design has, so the returns below report that nothing
    // linearized it, which the comb pipeline turns into an error unless
    // multi-pass settling is allowed.

    // Phase 3: Check for genuine combinational loop vs false positive
    // from non-expandable CompiledBlocks (shared JIT cache).
    let table = deep_stmts;
    let has_non_expandable_cb = table
        .iter()
        .any(|x| matches!(x, ProtoStatement::CompiledBlock(cb) if !cb.has_originals()));
    let has_any_cb = table
        .iter()
        .any(|x| matches!(x, ProtoStatement::CompiledBlock(_)));

    if !has_any_cb || !has_non_expandable_cb {
        // DAG-based sort failed (false cycle from inlined function bodies).
        // Fall back to the block-aware statement-level sort over what Phase 2
        // flattened.
        // An order the verification accepts may still be known to need extra
        // passes, so the cuts below get their chance at a better one before
        // the first acyclic order is taken.
        let multi_pass = |sorted: &[ProtoStatement], hint: Option<usize>| match hint {
            Some(n) => n > 1,
            None => compute_required_passes("phase3", sorted) > 1,
        };
        let mut fallback = None;
        match sort_and_verify_acyclic(table.clone(), &block_of) {
            Ok((sorted, passes_hint)) if !multi_pass(&sorted, passes_hint) => {
                pass_diag_phase("phase3: stable_topo_sort (no non-expandable CB)");
                return Ok((sorted, passes_hint, false));
            }
            Ok(ordered) => fallback = Some(ordered),
            Err(_) => {}
        }
        // Every part costs each settle, so concatenations, then conditional
        // arms, are cut only where the cuts before them do not order it.
        let attempt = |mut stmts: Vec<ProtoStatement>, split_concats: bool, cut_arms: bool| {
            let mut blocks = Vec::with_capacity(stmts.len());
            let mut by_block = block_of.iter().copied();
            expand_in_place(&mut stmts, |stmt, out| {
                match stmt {
                    ProtoStatement::Assign(a) if split_concats => {
                        split_assign_by_concat(a, out, LAST_RESORT_MAX_PARTS)
                    }
                    stmt @ (ProtoStatement::If(_) | ProtoStatement::Case(_)) if cut_arms => {
                        split_nested(stmt, out, true, true)
                    }
                    other => out.push(other),
                }
                blocks.resize(blocks.len() + out.len(), by_block.next().unwrap());
            });
            // `groups` tags branches for `stable_topo_sort_with_pieces`; this
            // phase sorts by block and never reads them.
            let mut groups = vec![0usize; stmts.len()];
            split_copies_by_source_writes(
                &mut stmts,
                &mut blocks,
                &mut groups,
                None,
                LAST_RESORT_MAX_PARTS,
                LAST_RESORT_MAX_ROUNDS,
            );
            sort_and_verify_acyclic(stmts, &blocks)
        };
        let mut rejected = None;
        for (split_concats, cut_arms, phase) in [
            (
                false,
                false,
                "phase3: stable_topo_sort after the copy split",
            ),
            (
                true,
                false,
                "phase3: stable_topo_sort after the concatenation and copy split",
            ),
            (
                true,
                true,
                "phase3: stable_topo_sort after cutting conditional arms",
            ),
        ] {
            match attempt(table.clone(), split_concats, cut_arms) {
                Ok((sorted, passes_hint)) if !multi_pass(&sorted, passes_hint) => {
                    pass_diag_phase(phase);
                    return Ok((sorted, passes_hint, false));
                }
                Ok(ordered) => {
                    fallback.get_or_insert(ordered);
                }
                Err(x) => rejected = Some(x),
            }
        }
        if let Some((sorted, passes_hint)) = fallback {
            pass_diag_phase("phase3: stable_topo_sort, more than one pass");
            return Ok((sorted, passes_hint, false));
        }
        let (sorted, cycle_indices) = rejected.expect("every attempt was rejected");
        // The split turns one assign into a part per written range, each
        // carrying its token, so a ring through a widely split copy would
        // name one line once per part.  First of each keeps program order.
        let mut tokens: Vec<_> = Vec::new();
        for token in cycle_indices
            .iter()
            .filter_map(|&i| sorted[i].token())
            .filter(|t| *t != Default::default())
        {
            if !tokens.contains(&token) {
                tokens.push(token);
            }
        }
        let trigger = tokens.pop().unwrap_or_default();
        return Err(SimulatorError::combinational_loop(&trigger, &tokens));
    }

    // Relaxed ordering: skip edges that would create cycles when at least
    // one endpoint is a non-expandable CompiledBlock.
    // NOTE: With original_stmts now stored in shared JIT cache, all CBs
    // should be expandable. This path should be unreachable in practice.
    log::warn!(
        "analyze_dependency: falling back to relaxed ordering for {} stmts with non-expandable CompiledBlocks",
        table.len()
    );
    let mut dag_relaxed = Dag::<Node, ()>::new();
    let mut dag_nodes_relaxed: HashMap<Node, _> = HashMap::default();
    let cb_ids: HashSet<usize> = table
        .iter()
        .enumerate()
        .filter_map(|(id, x)| {
            if matches!(x, ProtoStatement::CompiledBlock(_)) {
                Some(id)
            } else {
                None
            }
        })
        .collect();

    for (id, x) in table.iter().enumerate() {
        let mut inputs = vec![];
        let mut outputs = vec![];
        x.gather_variable_offsets(&mut inputs, &mut outputs);
        let stmt_node = Node::Statement(id);
        let stmt = dag_relaxed.add_node(stmt_node);
        dag_nodes_relaxed.insert(stmt_node, stmt);

        let output_set: HashSet<VarOffset> = outputs.iter().cloned().collect();
        for var_key in &inputs {
            if output_set.contains(var_key) {
                continue;
            }
            let var_node = Node::Var(*var_key, 0);
            let var = *dag_nodes_relaxed
                .entry(var_node)
                .or_insert_with(|| dag_relaxed.add_node(var_node));
            if dag_relaxed.add_edge(var, stmt, ()).is_err() {
                if cb_ids.contains(&id) {
                    continue;
                }
                let written_by_cb = table.iter().enumerate().any(|(oid, ox)| {
                    cb_ids.contains(&oid) && {
                        let mut o_outs = vec![];
                        let mut o_ins = vec![];
                        ox.gather_variable_offsets(&mut o_ins, &mut o_outs);
                        o_outs.contains(var_key)
                    }
                });
                if written_by_cb {
                    continue;
                }
            }
        }
        for var_key in &outputs {
            let var_node = Node::Var(*var_key, 0);
            let var = *dag_nodes_relaxed
                .entry(var_node)
                .or_insert_with(|| dag_relaxed.add_node(var_node));
            if dag_relaxed.add_edge(stmt, var, ()).is_err() {
                if cb_ids.contains(&id) {
                    continue;
                }
                let read_by_cb = table.iter().enumerate().any(|(oid, ox)| {
                    cb_ids.contains(&oid) && {
                        let mut o_outs = vec![];
                        let mut o_ins = vec![];
                        ox.gather_variable_offsets(&mut o_ins, &mut o_outs);
                        o_ins.contains(var_key)
                    }
                });
                if read_by_cb {
                    continue;
                }
            }
        }
    }

    let order: Vec<usize> = algo::toposort(dag_relaxed.graph(), None)
        .unwrap()
        .into_iter()
        .filter_map(|i| match dag_relaxed[i] {
            Node::Statement(x) => Some(x),
            Node::Var(..) => None,
        })
        .collect();
    let mut ret = table;
    permute_in_place(&mut ret, &order);
    Ok((ret, None, false))
}

/// Bit range for a partial comb assignment. `None` = full-width write/read.
/// Pair is (high_bit_inclusive, low_bit_inclusive) matching Veryl's
/// `Assign.select` convention. Overlap: two ranges overlap if their
/// bit intervals intersect.
pub(crate) type BitRange = Option<(usize, usize)>;

/// Whether each entry sits on a cycle of the bipartite writer-to-reader graph
/// `analyze_dependency`'s `try_topo_sort` builds, at whole-variable grain.
fn entries_on_cycle(table: &[&ProtoStatement]) -> Vec<bool> {
    use daggy::petgraph::Graph;
    use daggy::petgraph::algo::tarjan_scc;

    let n = table.len();
    let accesses = AccessOffsets::collect(table.iter().copied());
    let mut graph: Graph<(), ()> = Graph::new();
    let stmt_nodes: Vec<_> = (0..n).map(|_| graph.add_node(())).collect();
    let mut var_nodes: HashMap<VarOffset, daggy::petgraph::graph::NodeIndex> = HashMap::default();
    let mut ins = vec![];
    let mut outs = vec![];
    for (i, stmt) in table.iter().enumerate() {
        ins.clear();
        outs.clear();
        stmt.gather_variable_offsets(&mut ins, &mut outs);
        accesses.interior_writes(stmt, &mut outs);
        accesses.interior_reads(stmt, &mut ins);
        let out_set: HashSet<VarOffset> = outs.iter().copied().collect();
        let in_set: HashSet<VarOffset> = ins
            .iter()
            .copied()
            .filter(|key| !out_set.contains(key))
            .collect();
        for key in in_set {
            let v = *var_nodes.entry(key).or_insert_with(|| graph.add_node(()));
            graph.add_edge(v, stmt_nodes[i], ());
        }
        for &key in &out_set {
            let v = *var_nodes.entry(key).or_insert_with(|| graph.add_node(()));
            graph.add_edge(stmt_nodes[i], v, ());
        }
    }
    let mut on_cycle = vec![false; n];
    for scc in tarjan_scc(&graph) {
        if scc.len() > 1 {
            for node in scc {
                if node.index() < n {
                    on_cycle[node.index()] = true;
                }
            }
        }
    }
    on_cycle
}

/// A write to a comb var an earlier statement of the block read or wrote
/// (WAR/WAW/reassignment): those statements need their program order.
fn block_has_reorder_hazard(stmts: &[ProtoStatement]) -> bool {
    let accesses = AccessOffsets::collect(stmts);
    let mut seen: HashSet<VarOffset> = HashSet::default();
    for s in stmts {
        let mut ins = vec![];
        let mut outs = vec![];
        s.gather_variable_offsets(&mut ins, &mut outs);
        accesses.interior_reads(s, &mut ins);
        accesses.interior_writes(s, &mut outs);
        ins.retain(|o| !o.is_ff());
        outs.retain(|o| !o.is_ff());
        if outs.iter().any(|o| seen.contains(o)) {
            return true;
        }
        seen.extend(ins);
        seen.extend(outs);
    }
    false
}

/// Partition guarded statements so any two writing a variable in common stay
/// together.  Returns each statement's group, numbered in first-appearance
/// order so the emitted schedule is stable, and the group count.
fn group_by_write_set<'a>(
    stmts: impl Iterator<Item = &'a ProtoStatement>,
    by_range: bool,
) -> (Vec<usize>, usize) {
    // Bit ranges, not just variables: two arms of one `case` writing disjoint
    // slices of the same vector are independent nodes, and welding them makes
    // every bit of the result depend on every input the block reads.  A write
    // whose bits are unknown (`None`) still conflicts with every write of that
    // variable, so the conservative case is unchanged.
    let stmts: Vec<&ProtoStatement> = stmts.collect();
    let accesses = AccessOffsets::collect(stmts.iter().copied());
    let mut writes: Vec<Vec<(VarOffset, BitRange)>> = Vec::new();
    let mut interior = vec![];
    for stmt in stmts {
        let mut outs = vec![];
        gather_bit_aware_outputs(stmt, &mut outs);
        accesses.interior_writes(stmt, &mut interior);
        outs.extend(interior.drain(..).map(|off| (off, None)));
        outs.sort_unstable_by_key(|(o, r)| (o.is_ff(), o.raw(), *r));
        outs.dedup();
        writes.push(outs);
    }
    let n = writes.len();
    let conflict = |a: &[(VarOffset, BitRange)], b: &[(VarOffset, BitRange)]| {
        a.iter().any(|(ao, ar)| {
            b.iter()
                .any(|(bo, br)| ao == bo && (!by_range || ranges_overlap(*ar, *br)))
        })
    };

    // Union statements that write any bit in common.
    let mut parent: Vec<usize> = (0..n).collect();
    fn find(parent: &mut [usize], mut i: usize) -> usize {
        while parent[i] != i {
            parent[i] = parent[parent[i]];
            i = parent[i];
        }
        i
    }
    for i in 0..n {
        for j in (i + 1)..n {
            if !conflict(&writes[i], &writes[j]) {
                continue;
            }
            let (a, b) = (find(&mut parent, i), find(&mut parent, j));
            if a != b {
                parent[a] = b;
            }
        }
    }

    let mut renumber: HashMap<usize, usize> = HashMap::default();
    let mut ids = Vec::with_capacity(n);
    for i in 0..n {
        let root = find(&mut parent, i);
        let next = renumber.len();
        ids.push(*renumber.entry(root).or_insert(next));
    }
    let count = renumber.len();
    (ids, count)
}

/// The order to emit the groups in so every ordering the bodies impose
/// survives the split, or `None` when no such order exists.
///
/// Groups run in emission order, so a RAW pair keeps the writer's group
/// first and a WAR pair the reader's.  Every group re-evaluates the guard,
/// so a body writing a variable a guard reads has no valid order at all.
fn group_emission_order(
    guards: &[&ProtoExpression],
    bodies: &[&[ProtoStatement]],
    ids: &[usize],
    count: usize,
) -> Option<Vec<usize>> {
    let accesses =
        AccessOffsets::collect_guarded(guards, bodies.iter().flat_map(|body| body.iter()));
    let mut guard_reads: HashSet<VarOffset> = HashSet::default();
    let mut ins = vec![];
    let mut outs = vec![];
    let mut interior = vec![];
    for g in guards {
        ins.clear();
        g.gather_variable_offsets(&mut ins);
        accesses.interior_guard_reads(g, &mut ins);
        guard_reads.extend(ins.iter().copied().filter(|o| !o.is_ff()));
    }

    let mut succ: Vec<HashSet<usize>> = vec![HashSet::default(); count];
    let mut i = 0;
    for body in bodies {
        // Bodies are mutually exclusive, so each starts with a clean history.
        // A reader follows the last writer of the variable and every earlier
        // one writing bits it reads: a write cut into parts leaves its other
        // parts in other groups.
        let mut writers: HashMap<VarOffset, Vec<(usize, BitRange)>> = HashMap::default();
        let mut read_ranges = vec![];
        let mut write_ranges = vec![];
        let mut readers: HashMap<VarOffset, Vec<usize>> = HashMap::default();
        for stmt in *body {
            ins.clear();
            outs.clear();
            stmt.gather_variable_offsets(&mut ins, &mut outs);
            interior.clear();
            accesses.interior_reads(stmt, &mut interior);
            ins.extend_from_slice(&interior);
            read_ranges.clear();
            stmt.gather_reads_with_ranges(&mut read_ranges);
            read_ranges.extend(interior.iter().map(|off| (*off, None)));
            interior.clear();
            accesses.interior_writes(stmt, &mut interior);
            outs.extend_from_slice(&interior);
            for o in outs.iter().filter(|o| !o.is_ff()) {
                if guard_reads.contains(o) {
                    return None;
                }
                for &r in readers.get(o).into_iter().flatten() {
                    succ[r].insert(ids[i]);
                }
            }
            for o in ins.iter().filter(|o| !o.is_ff()) {
                let Some(ws) = writers.get(o) else { continue };
                if let Some(&(w, _)) = ws.last() {
                    succ[w].insert(ids[i]);
                }
                for &(w, wr) in ws {
                    if read_ranges
                        .iter()
                        .any(|&(ro, rr)| ro == *o && ranges_overlap(rr, wr))
                    {
                        succ[w].insert(ids[i]);
                    }
                }
            }
            write_ranges.clear();
            gather_bit_aware_outputs(stmt, &mut write_ranges);
            write_ranges.extend(interior.iter().map(|off| (*off, None)));
            for &(o, wr) in write_ranges.iter().filter(|(o, _)| !o.is_ff()) {
                writers.entry(o).or_default().push((ids[i], wr));
            }
            for o in ins.iter().filter(|o| !o.is_ff()) {
                readers.entry(*o).or_default().push(ids[i]);
            }
            i += 1;
        }
    }

    // Kahn over the groups, lowest group id first so the emitted order stays
    // the statements' own order whenever nothing constrains it.
    let mut indeg = vec![0usize; count];
    for (g, ss) in succ.iter().enumerate() {
        for &s in ss {
            if s != g {
                indeg[s] += 1;
            }
        }
    }
    let mut ready: BinaryHeap<Reverse<usize>> =
        (0..count).filter(|&g| indeg[g] == 0).map(Reverse).collect();
    let mut order = Vec::with_capacity(count);
    while let Some(Reverse(g)) = ready.pop() {
        order.push(g);
        for &s in &succ[g] {
            if s == g {
                continue;
            }
            indeg[s] -= 1;
            if indeg[s] == 0 {
                ready.push(Reverse(s));
            }
        }
    }
    (order.len() == count).then_some(order)
}

/// The statements as the dependency analysis's deep phase cuts them: blocks
/// unwrapped and conditionals split by write set.  Each piece is a valid
/// statement on its own.
pub(crate) fn split_for_analysis(stmts: Vec<ProtoStatement>) -> Vec<ProtoStatement> {
    let mut flat = Vec::with_capacity(stmts.len());
    for s in stmts {
        flatten_blocks(s, &mut flat);
    }
    let mut out = Vec::with_capacity(flat.len());
    for s in flat {
        split_nested(s, &mut out, true, false);
    }
    out
}

/// Reach a conditional nested inside a body, which the flat split does not.
///
/// Off unless the flat split already failed: every group re-evaluates the
/// guards it sits under, so the extra code is only worth emitting where it
/// buys a schedule.
fn split_body(body: Vec<ProtoStatement>, deep: bool, cut: bool) -> Vec<ProtoStatement> {
    if !deep {
        return body;
    }
    let mut out = Vec::with_capacity(body.len());
    for stmt in body {
        split_nested(stmt, &mut out, deep, cut);
    }
    out
}

/// One statement of a body, split by write set when it is a conditional, or
/// by concatenation element when it assigns a whole variable or a static
/// select.
///
/// `cut` also cuts the assigns of a conditional's arms at shared bounds (see
/// [`cut_at_shared_bounds`]).
fn split_nested(stmt: ProtoStatement, out: &mut Vec<ProtoStatement>, deep: bool, cut: bool) {
    match stmt {
        ProtoStatement::If(x) => split_if_by_write_set(x, out, deep, cut),
        ProtoStatement::Case(x) => split_case_by_write_set(x, out, deep, cut),
        ProtoStatement::Assign(a) if deep => split_assign_by_concat(a, out, SPECULATIVE_MAX_PARTS),
        other => out.push(other),
    }
}

/// `v = {a, b, c}` is one node, so every bit of `v` reads as depending on all
/// three — false per element, and enough to weld a control vector to every
/// producer its block reads.  The per-element values are identical by
/// construction, so only the dependency model changes.
///
/// Only exact covers: the elements must tile the written window, so no
/// extension or truncation rule changes.  The window may be a static select:
/// `v[W-1:0] = {a, b}` is how Verilog spells a whole-port assign, and keeping
/// it whole welds a flop-driven element to a combinational one.
///
/// Lifting [`SPECULATIVE_MAX_PARTS`] to 256 for the 109..132-element
/// concatenations of real designs costs 0.2-0.9% of the run, and those
/// schedule without the split anyway.
fn split_assign_by_concat(
    a: ProtoAssignStatement,
    out: &mut Vec<ProtoStatement>,
    max_elements: usize,
) {
    let ProtoExpression::Concatenation { elements, .. } = &a.expr else {
        out.push(ProtoStatement::Assign(a));
        return;
    };
    let parts: usize = elements.iter().map(|(_, repeat, _)| *repeat).sum();
    let total: usize = elements
        .iter()
        .map(|(_, repeat, width)| repeat * width)
        .sum();
    let (base, width) = match a.select {
        None => (0, a.dst_width),
        Some((hi, lo)) if hi >= lo && hi < a.dst_width => (lo, hi - lo + 1),
        Some(_) => (0, 0),
    };
    if a.dynamic_select.is_some()
        || a.rhs_select.is_some()
        || width == 0
        || total != width
        || !(2..=max_elements).contains(&parts)
        || elements.iter().any(|(_, _, width)| *width == 0)
        || reads_written_window(&a, base, base + width - 1)
    {
        // Say when the bound is what stopped it: a design that needs this
        // split to schedule would otherwise fail with no trace of why.
        if parts > max_elements && std::env::var("VERYL_PASS_DIAG").is_ok() {
            log::info!(
                "pass_diag: concatenation of {parts} elements left unsplit (bound {max_elements})"
            );
        }
        out.push(ProtoStatement::Assign(a));
        return;
    }
    // Elements are most-significant first (the evaluator concatenates left
    // to right), so walk `hi` downwards.
    let mut hi = base + total;
    for (expr, repeat, width) in elements {
        for _ in 0..*repeat {
            let lo = hi - width;
            out.push(ProtoStatement::Assign(ProtoAssignStatement {
                dst: a.dst,
                dst_width: a.dst_width,
                select: Some((hi - 1, lo)),
                dynamic_select: None,
                rhs_select: None,
                expr: (**expr).clone(),
                dst_ff_current_offset: a.dst_ff_current_offset,
                comb_direct: a.comb_direct,
                token: a.token,
            }));
            hi = lo;
        }
    }
}

/// Most parts a copy or a concatenation is cut into while a later phase
/// remains: each part is a statement every settle evaluates.
const SPECULATIVE_MAX_PARTS: usize = 64;

/// The same cap for the last phase, where refusing to cut costs the whole
/// design rather than granularity.  It is capped at all only because each part
/// read-modify-writes the full destination, making the split O(parts * width)
/// per settle.  Clears a real register bundle (~100 boundaries) by enough to
/// rule out only a bus assembled a bit at a time.
const LAST_RESORT_MAX_PARTS: usize = 4096;

/// Most rounds of [`split_copies_by_source_writes`] while a later phase
/// remains: each round rescans every statement.
const SPECULATIVE_MAX_ROUNDS: usize = 4;

/// The same for the last phase, where it keeps a ring of shifted copies, which
/// gains one cut per lap, from taking a round per bit.
const LAST_RESORT_MAX_ROUNDS: usize = 64;

/// A verified order and its pass count, or that order plus the statements the
/// surviving cycle runs through.
type SortOutcome = Result<(Vec<ProtoStatement>, Option<usize>), (Vec<ProtoStatement>, Vec<usize>)>;

/// Sort `stmts`, then verify no cycle survives a bit- and branch-aware
/// reading of the result.
fn sort_and_verify_acyclic(stmts: Vec<ProtoStatement>, blocks: &[usize]) -> SortOutcome {
    let (sorted, passes_hint, _) = stable_topo_sort_with_blocks(stmts, blocks);
    // Verify no genuine combinational loop remains.  One `VarOffset` is a
    // whole struct and a conditional's reads are the union over its
    // branches, so key by bits AND by per-branch piece; `sorted` still runs.
    let mut pieces: Vec<ProtoStatement> = Vec::new();
    let mut piece_stmt: Vec<usize> = Vec::new();
    let mut piece_branch: Vec<usize> = Vec::new();
    for (si, s) in sorted.iter().enumerate() {
        let first = pieces.len();
        split_tagged_by_branch(s, &mut pieces, &mut piece_branch);
        piece_stmt.resize(pieces.len(), si);
        debug_assert!(pieces.len() > first);
    }
    let n = pieces.len();
    let mut s_inputs: Vec<Vec<VarOffset>> = Vec::with_capacity(n);
    let mut s_outputs: Vec<Vec<VarOffset>> = Vec::with_capacity(n);
    let mut read_bits: Vec<HashMap<VarOffset, BitRange>> = Vec::with_capacity(n);
    let mut write_bits: Vec<HashMap<VarOffset, BitRange>> = Vec::with_capacity(n);
    let mut bit_ranges = vec![];
    for s in &pieces {
        let mut ins = vec![];
        let mut outs = vec![];
        s.gather_variable_offsets(&mut ins, &mut outs);
        // FF reads/writes don't participate in comb cycles, and
        // `packed_ff` collapses next_offset onto current_offset so they'd
        // share a VarOffset and form phantom edges otherwise.
        ins.retain(|o| !o.is_ff());
        outs.retain(|o| !o.is_ff());
        s_inputs.push(ins);
        s_outputs.push(outs);
        bit_ranges.clear();
        s.gather_reads_with_ranges(&mut bit_ranges);
        read_bits.push(union_bit_ranges(std::mem::take(&mut bit_ranges)));
        gather_bit_aware_outputs(s, &mut bit_ranges);
        write_bits.push(union_bit_ranges(std::mem::take(&mut bit_ranges)));
    }
    // Ascending piece order, and pieces of one statement are contiguous:
    // the rules below read both off the list.
    let mut w: HashMap<VarOffset, Vec<(usize, BitRange)>> = HashMap::default();
    for (i, outs) in s_outputs.iter().enumerate() {
        for &key in outs {
            let wbr = write_bits[i].get(&key).copied().flatten();
            w.entry(key).or_default().push((i, wbr));
        }
    }
    // Variables whose every bit has one writing statement, so no write can
    // overwrite another.  One statement names a range once per branch that
    // writes it, which is still one writer.
    let split_driver: HashSet<VarOffset> = w
        .iter()
        .filter(|(_, wis)| {
            let mut spans: Vec<(usize, usize, usize)> = Vec::with_capacity(wis.len());
            for &(p, wbr) in wis.iter() {
                let Some((hi, lo)) = wbr else { return false };
                spans.push((lo, hi, piece_stmt[p]));
            }
            spans.sort_unstable();
            // In `lo` order a span overlapping an earlier one also overlaps
            // the earlier one reaching furthest, and if those two share a
            // statement, that one overlapped the other and was caught then.
            let mut reach: Option<(usize, usize)> = None;
            for (lo, hi, st) in spans {
                if let Some((rhi, rst)) = reach {
                    if lo <= rhi && rst != st {
                        return false;
                    }
                    if hi > rhi {
                        reach = Some((hi, st));
                    }
                } else {
                    reach = Some((hi, st));
                }
            }
            true
        })
        .map(|(key, _)| *key)
        .collect();
    let mut a: Vec<HashSet<usize>> = vec![HashSet::default(); n];
    let mut deg: Vec<usize> = vec![0; n];
    let mut bound: Vec<usize> = vec![];
    for (ri, ins) in s_inputs.iter().enumerate() {
        let rs = piece_stmt[ri];
        for key in ins {
            let Some(wis) = w.get(key) else { continue };
            let rbr = read_bits[ri].get(key).copied().flatten();
            bound.clear();
            // WHICH writer binds stays a statement's decision: pieces of
            // one statement never overwrite each other.
            let sole = piece_stmt[wis[0].0] == piece_stmt[wis[wis.len() - 1].0];
            let overlapping = |from: Option<usize>, bound: &mut Vec<usize>| {
                bound.extend(
                    wis.iter()
                        .filter(|&&(p, wbr)| {
                            from.is_none_or(|s| piece_stmt[p] == s) && ranges_overlap(wbr, rbr)
                        })
                        .map(|&(p, _)| p),
                )
            };
            if sole || split_driver.contains(key) {
                // A sole writer binds the read even when it sits later:
                // that backward edge is what a loop looks like here.  With
                // one writer per bit nothing is overwritten either, so the
                // bits read come from their writers whatever the order.
                overlapping(None, &mut bound);
            } else if let Some(ws) = wis
                .iter()
                .rev()
                .find(|&&(p, wbr)| piece_stmt[p] < rs && ranges_overlap(wbr, rbr))
                .map(|&(p, _)| piece_stmt[p])
            {
                overlapping(Some(ws), &mut bound);
            } else if wis.iter().any(|&(p, _)| piece_stmt[p] < rs) {
                // Something ran before the read but wrote other bits, so
                // the value comes from a LATER writer of the bits read.
                // Without binding those, a ring closed this way is missed.
                overlapping(None, &mut bound);
            }
            for &wi in &bound {
                // Two pieces of one statement that keep different branches
                // never both run, so no value passes from one to the other.
                let exclusive = piece_stmt[wi] == rs
                    && piece_branch[wi] != piece_branch[ri]
                    && piece_branch[wi] != 0
                    && piece_branch[ri] != 0;
                if wi != ri && !exclusive && a[wi].insert(ri) {
                    deg[ri] += 1;
                }
            }
        }
    }
    let mut q: VecDeque<usize> = VecDeque::new();
    for (i, &d) in deg.iter().enumerate() {
        if d == 0 {
            q.push_back(i);
        }
    }
    let mut cnt = 0;
    while let Some(idx) = q.pop_front() {
        cnt += 1;
        for &succ in &a[idx] {
            deg[succ] -= 1;
            if deg[succ] == 0 {
                q.push_back(succ);
            }
        }
    }
    if cnt == n {
        // Where the sort refused to linearize, `sorted` is the unsorted input
        // and may settle in several passes; `check_multi_pass` decides.
        return Ok((sorted, passes_hint));
    }
    // `deg > 0` includes the cycle's downstream cone; isolate just the
    // cycle (SCC size >= 2) so the diagnostic focuses on the real loop.
    let cycle_indices: Vec<usize> = {
        use daggy::petgraph::Graph;
        use daggy::petgraph::algo::tarjan_scc;
        let mut g: Graph<usize, ()> = Graph::new();
        let nodes: Vec<_> = (0..n).map(|i| g.add_node(i)).collect();
        for (u, succs) in a.iter().enumerate() {
            for &v in succs {
                g.add_edge(nodes[u], nodes[v], ());
            }
        }
        let mut cycle: Vec<usize> = tarjan_scc(&g)
            .into_iter()
            .filter(|c| c.len() >= 2)
            .flat_map(|c| c.into_iter().map(|ni| piece_stmt[g[ni]]))
            .collect();
        cycle.sort();
        // Several pieces of one statement can sit on the cycle; the
        // diagnostic names source lines, so report each line once.
        cycle.dedup();
        cycle
    };
    Err((sorted, cycle_indices))
}

/// `dst = src` is one node, so every bit of `dst` reads as depending on every
/// bit of `src` — enough to weld a vector written field by field on one side
/// to one read field by field on the other, closing a cycle no bit takes.
///
/// Runs after the splits above, so a concatenation already counts per element;
/// a source written with unknown bits is left alone, no cut being finer.
///
/// `eligible`, when given, marks the statements that may be split; a part
/// inherits its statement's mark.  An ineligible copy stays whole but still
/// lends the cuts it would be split at, so a chain of copies keeps carrying
/// boundaries to an eligible one further down.
///
/// For `max_parts` see [`SPECULATIVE_MAX_PARTS`] and [`LAST_RESORT_MAX_PARTS`].
/// A copy chain carries boundaries one link per round.
fn split_copies_by_source_writes(
    stmts: &mut Vec<ProtoStatement>,
    blocks: &mut Vec<usize>,
    groups: &mut Vec<usize>,
    mut eligible: Option<&mut Vec<bool>>,
    max_parts: usize,
    max_rounds: usize,
) {
    type Bounds = HashMap<VarOffset, Option<Vec<usize>>>;
    // Only a copy's sources are looked up, and only a top-level copy is split
    // or lends parts, so the rest is gathered once, for those sources alone:
    // a template instance's block writes its whole instance.
    let mut sources = Vec::new();
    let mut read: HashSet<VarOffset> = HashSet::default();
    for stmt in stmts.iter() {
        if let ProtoStatement::Assign(a) = stmt {
            sources.clear();
            if bit_parallel_sources(&a.expr, 0, &mut sources) {
                read.extend(sources.iter().map(|s| s.var));
            }
        }
    }
    let add = |bounds: &mut Bounds, outs: &[(VarOffset, BitRange)]| {
        for (off, range) in outs {
            if !read.contains(off) {
                continue;
            }
            let entry = bounds.entry(*off).or_insert_with(|| Some(Vec::new()));
            match range {
                Some((hi, lo)) => {
                    if let Some(cuts) = entry {
                        cuts.push(*lo);
                        cuts.push(hi + 1);
                    }
                }
                None => *entry = None,
            }
        }
    };
    let mut fixed: Bounds = HashMap::default();
    let mut outs = Vec::new();
    for stmt in stmts.iter() {
        if !matches!(stmt, ProtoStatement::Assign(_)) {
            outs.clear();
            gather_bit_aware_outputs(stmt, &mut outs);
            add(&mut fixed, &outs);
        }
    }
    // The parts an ineligible copy would split into, aligned with `stmts`.
    let mut lent: Vec<Option<Vec<ProtoStatement>>> = vec![None; stmts.len()];
    for _ in 0..max_rounds {
        let mut bounds = fixed.clone();
        for (stmt, lent) in stmts.iter().zip(&lent) {
            if !matches!(stmt, ProtoStatement::Assign(_)) {
                continue;
            }
            outs.clear();
            match lent {
                Some(parts) => parts
                    .iter()
                    .for_each(|p| gather_bit_aware_outputs(p, &mut outs)),
                None => gather_bit_aware_outputs(stmt, &mut outs),
            }
            add(&mut bounds, &outs);
        }

        // Decided on borrowed statements: a round that splits nothing ends the
        // loop without moving a statement, and the rebuild is sized exactly.
        let splits: Vec<(usize, Vec<ProtoStatement>)> = stmts
            .iter()
            .enumerate()
            .filter(|(i, _)| eligible.as_ref().is_none_or(|e| e[*i]))
            .filter_map(|(i, stmt)| Some((i, split_one_copy(stmt, &bounds, max_parts)?)))
            .collect();
        let mut lent_more = false;
        if let Some(e) = &eligible {
            for (i, stmt) in stmts.iter().enumerate().filter(|(i, _)| !e[*i]) {
                let parts = split_one_copy(stmt, &bounds, max_parts);
                lent_more |= parts.as_ref().map(Vec::len) != lent[i].as_ref().map(Vec::len);
                lent[i] = parts;
            }
        }
        if splits.is_empty() {
            if lent_more {
                continue;
            }
            break;
        }
        let len = stmts.len() + splits.iter().map(|(_, p)| p.len() - 1).sum::<usize>();
        let mut out_blocks: Vec<usize> = Vec::with_capacity(len);
        let mut out_groups: Vec<usize> = Vec::with_capacity(len);
        let mut out_eligible: Vec<bool> = Vec::with_capacity(len);
        let mut out_lent: Vec<Option<Vec<ProtoStatement>>> = Vec::with_capacity(len);
        let mut splits = splits.into_iter().peekable();
        let mut i = 0;
        expand_in_place(stmts, |stmt, out| {
            match splits.next_if(|(at, _)| *at == i) {
                Some((_, parts)) => out.extend(parts),
                None => out.push(stmt),
            }
            out_lent.push(lent[i].take());
            out_lent.resize_with(out_lent.len() + out.len() - 1, || None);
            out_blocks.resize(out_blocks.len() + out.len(), blocks[i]);
            // A part of a split piece is still that piece's branch.
            out_groups.resize(out_groups.len() + out.len(), groups[i]);
            if let Some(e) = &eligible {
                out_eligible.resize(out_eligible.len() + out.len(), e[i]);
            }
            i += 1;
        });
        *blocks = out_blocks;
        *groups = out_groups;
        lent = out_lent;
        if let Some(e) = eligible.as_mut() {
            **e = out_eligible;
        }
    }
}

/// Whether `a` reads its destination within `[lo, hi]`: split, a later part
/// would read what an earlier one just wrote.
fn reads_written_window(a: &ProtoAssignStatement, lo: usize, hi: usize) -> bool {
    let mut reads = Vec::new();
    a.expr.gather_reads_with_ranges(&mut reads);
    let mut ranges = Vec::new();
    a.expr.gather_dynamic_read_ranges(&mut ranges);
    dynamic_ranges_contain(&ranges, a.dst)
        || reads.iter().any(|&(off, range)| {
            off == a.dst && range.is_none_or(|(rhi, rlo)| rlo <= hi && lo <= rhi)
        })
}

/// The comb bits an assign writes, if they are static.
fn static_comb_window(a: &ProtoAssignStatement) -> Option<(usize, usize)> {
    if a.dst.is_ff() || a.dynamic_select.is_some() || a.rhs_select.is_some() {
        return None;
    }
    let (hi, lo) = a.select.unwrap_or((a.dst_width.checked_sub(1)?, 0));
    (lo <= hi).then_some((hi, lo))
}

/// The assigns one source statement became: an array literal is one per
/// element.
fn assigns_of_one_source(x: &ProtoStatement) -> Option<Vec<&ProtoAssignStatement>> {
    let body = match x {
        ProtoStatement::SequentialBlock(body) => body.as_slice(),
        _ => std::slice::from_ref(x),
    };
    let assigns: Option<Vec<_>> = body
        .iter()
        .map(|x| match x {
            ProtoStatement::Assign(a) => static_comb_window(a).map(|_| a),
            _ => None,
        })
        .collect();
    assigns.filter(|x| x.windows(2).all(|x| x[0].token == x[1].token))
}

/// Cut each assign that reads bits it writes itself, as a ripple carry
/// `c = g | (p & {c[6:0], ci})` does, into parts that read only what earlier
/// parts wrote: one evaluation of the whole would read stale bits.
///
/// Only where nothing else writes those bits. Otherwise the read can mean the
/// value a statement before it left.
pub(crate) fn split_self_reads(statements: Vec<ProtoStatement>) -> Vec<ProtoStatement> {
    let late: Vec<bool> = statements
        .iter()
        .map(|x| assigns_of_one_source(x).is_some_and(|x| reads_later_write(&x)))
        .collect();
    if !late.contains(&true) {
        return statements;
    }
    let mut writes: HashMap<VarOffset, WrittenWindows> = HashMap::default();
    let mut written = SortedOffsets::default();
    for (x, _) in statements.iter().zip(&late).filter(|(_, late)| **late) {
        for a in assigns_of_one_source(x).into_iter().flatten() {
            writes.insert(a.dst, WrittenWindows::default());
            written.push(a.dst);
        }
    }
    written.finish();
    let mut ranges = vec![];
    let mut spans = vec![];
    let mut interior = vec![];
    for x in &statements {
        ranges.clear();
        gather_bit_aware_outputs(x, &mut ranges);
        spans.clear();
        x.gather_dynamic_write_spans(&mut spans);
        interior.clear();
        for &(base, stride, num) in &spans {
            written.interior_of(base, stride, num, &mut interior);
        }
        ranges.extend(interior.iter().map(|x| (*x, None)));
        for (dst, range) in &ranges {
            if let Some(x) = writes.get_mut(dst) {
                x.push(*range);
            }
        }
    }
    for x in writes.values_mut() {
        x.finish();
    }
    let mut ret = Vec::with_capacity(statements.len());
    for (x, late) in statements.into_iter().zip(late) {
        let assigns = assigns_of_one_source(&x).filter(|_| late);
        let parts = assigns
            .filter(|x| x.iter().all(|a| writes[&a.dst].is_sole(a.select)))
            .and_then(|x| {
                let parts = x.into_iter().map(cut_self_read);
                let parts: Option<Vec<_>> = parts.collect();
                order_by_reads(parts?.concat())
            });
        match parts {
            Some(parts) => ret.extend(parts.into_iter().map(ProtoStatement::Assign)),
            None => ret.push(x),
        }
    }
    ret
}

/// Whether one of `assigns`, which write no bit twice, reads what itself or a
/// later one writes.
fn reads_later_write(assigns: &[&ProtoAssignStatement]) -> bool {
    let mut writes: HashMap<VarOffset, Vec<(usize, usize, usize)>> = HashMap::default();
    for (i, a) in assigns.iter().enumerate() {
        let (lo, hi) = bit_window(a.select);
        writes.entry(a.dst).or_default().push((lo, hi, i));
    }
    for x in writes.values_mut() {
        x.sort_unstable();
        if x.windows(2).any(|x| x[1].0 <= x[0].1) {
            return false;
        }
    }
    let mut reads = vec![];
    assigns.iter().enumerate().any(|(i, a)| {
        reads.clear();
        a.expr.gather_reads_with_ranges(&mut reads);
        reads.iter().any(|(var, range)| {
            let Some(writes) = writes.get(var) else {
                return false;
            };
            let (low, high) = bit_window(*range);
            let first = writes.partition_point(|(_, hi, _)| *hi < low);
            let mut read = writes[first..].iter().take_while(|(lo, ..)| *lo <= high);
            read.any(|(_, _, writer)| *writer >= i)
        })
    })
}

/// `(low, high)` of a range, the whole variable being unbounded.
fn bit_window(range: BitRange) -> (usize, usize) {
    range.map_or((0, usize::MAX), |(hi, lo)| (lo, hi))
}

/// The windows of one variable that statements write.
#[derive(Default)]
struct WrittenWindows {
    /// `(low, high)`, sorted by `finish`.
    windows: Vec<(usize, usize)>,
    /// Whether no other window overlaps the one at the same index.
    sole: Vec<bool>,
}

impl WrittenWindows {
    fn push(&mut self, range: BitRange) {
        self.windows.push(bit_window(range));
    }

    fn finish(&mut self) {
        self.windows.sort_unstable();
        let mut end = None;
        for (i, (low, high)) in self.windows.iter().enumerate() {
            let next = self.windows.get(i + 1);
            self.sole
                .push(end.is_none_or(|x| x < *low) && next.is_none_or(|x| *high < x.0));
            end = end.max(Some(*high));
        }
    }

    fn is_sole(&self, range: BitRange) -> bool {
        self.windows
            .binary_search(&bit_window(range))
            .is_ok_and(|x| self.sole[x])
    }
}

/// The statements of one comb block, with each assign that reads its own bits
/// cut into parts that settle in one run.
pub(crate) fn order_comb_block(body: Vec<ProtoStatement>) -> Vec<ProtoStatement> {
    let one_statement = body.len() == 1;
    let body = order_self_reads(body);
    // The parts of a lone assign need no order but that of their reads, and
    // taking them for versions of one variable costs a copy of it for each.
    if body.len() < 2 || one_statement && writes_each_bit_once(&body) {
        body
    } else {
        vec![ProtoStatement::SequentialBlock(body)]
    }
}

fn writes_each_bit_once(body: &[ProtoStatement]) -> bool {
    let mut writes: HashMap<VarOffset, WrittenWindows> = HashMap::default();
    for x in body {
        let ProtoStatement::Assign(a) = x else {
            return false;
        };
        if a.dynamic_select.is_some() {
            return false;
        }
        writes.entry(a.dst).or_default().push(a.select);
    }
    writes.values_mut().all(|x| {
        x.finish();
        x.sole.iter().all(|x| *x)
    })
}

/// `split_self_reads` within the body of one comb block: each source statement
/// keeps its place among the others.
fn order_self_reads(body: Vec<ProtoStatement>) -> Vec<ProtoStatement> {
    let token = |x: &ProtoStatement| match x {
        ProtoStatement::Assign(a) => Some(a.token),
        _ => None,
    };
    let mut groups: Vec<Vec<ProtoStatement>> = vec![];
    for x in body {
        match groups.last_mut() {
            Some(group) if token(&x).is_some() && token(&group[0]) == token(&x) => group.push(x),
            _ => groups.push(vec![x]),
        }
    }
    let groups = groups.into_iter().map(|mut x| match x.len() {
        1 => x.remove(0),
        _ => ProtoStatement::SequentialBlock(x),
    });
    let mut ret = vec![];
    for x in split_self_reads(groups.collect()) {
        match x {
            ProtoStatement::SequentialBlock(x) => ret.extend(x),
            x => ret.push(x),
        }
    }
    ret
}

/// The parts `a` has to be cut into so that none reads the bits it writes, as
/// far as its expression allows. `None` if it cannot be cut.
fn cut_self_read(a: &ProtoAssignStatement) -> Option<Vec<ProtoAssignStatement>> {
    /// Bits `[at + width - 1:at]` of the value.
    struct Element<'a> {
        expr: &'a ProtoExpression,
        at: usize,
        width: usize,
        bit_parallel: bool,
    }

    let (hi, lo) = static_comb_window(a)?;
    if !reads_written_window(a, lo, hi) {
        return Some(vec![a.clone()]);
    }
    let width = hi - lo + 1;
    if a.expr.width() != width {
        return None;
    }
    let mut sources = vec![];
    let mut elements = vec![];
    if bit_parallel_sources(&a.expr, 0, &mut sources) {
        elements.push(Element {
            expr: &a.expr,
            at: 0,
            width,
            bit_parallel: true,
        });
    } else {
        let ProtoExpression::Concatenation { elements: x, .. } = &a.expr else {
            return None;
        };
        sources.clear();
        // Elements are most-significant first.
        let mut at = width;
        for (expr, repeat, width) in x {
            for _ in 0..*repeat {
                at = at.checked_sub(*width)?;
                if *width == 0 || expr.width() != *width {
                    return None;
                }
                let mut inner = vec![];
                let bit_parallel = bit_parallel_sources(expr, at, &mut inner);
                if bit_parallel {
                    sources.append(&mut inner);
                }
                elements.push(Element {
                    expr,
                    at,
                    width: *width,
                    bit_parallel,
                });
            }
        }
        if at != 0 {
            return None;
        }
    }
    sources.retain(|x| x.var == a.dst);

    // A cut of the destination is a cut of every part that reads it there.
    let mut cuts: BTreeSet<usize> = elements.iter().map(|x| x.at).collect();
    for x in &sources {
        cuts.extend([x.at, x.at + x.width]);
        // Where the window starts and ends within the bits read.
        for bound in [lo, hi + 1] {
            if (x.base..x.base + x.width).contains(&bound) {
                cuts.insert(bound - x.base + x.at);
            }
        }
    }
    let mut work: Vec<usize> = cuts.iter().copied().collect();
    while let Some(cut) = work.pop() {
        for x in &sources {
            let Some(bit) = (lo + cut).checked_sub(x.base).filter(|b| *b < x.width) else {
                continue;
            };
            if cuts.insert(x.at + bit) {
                work.push(x.at + bit);
            }
        }
    }
    cuts.insert(width);

    elements.sort_by_key(|x| x.at);
    let cuts: Vec<usize> = cuts.into_iter().collect();
    let mut parts = vec![];
    for x in &elements {
        let end = x.at + x.width;
        let first = cuts.partition_point(|c| *c < x.at);
        let bounds: &[usize] = if x.bit_parallel {
            &cuts[first..=cuts.partition_point(|c| *c < end)]
        } else {
            &[x.at, end]
        };
        for w in bounds.windows(2) {
            let (low, high) = (w[0], w[1] - 1);
            let expr = if x.bit_parallel {
                x.expr.bit_parallel_window(high - x.at, low - x.at)?
            } else {
                x.expr.clone()
            };
            parts.push(ProtoAssignStatement {
                select: Some((lo + high, lo + low)),
                expr,
                ..a.clone()
            });
        }
    }
    Some(parts)
}

/// `parts` in an order that evaluates each after the ones it reads, or `None`
/// if there is none. No two write the same bit.
fn order_by_reads(mut parts: Vec<ProtoAssignStatement>) -> Option<Vec<ProtoAssignStatement>> {
    let mut writers: HashMap<VarOffset, Vec<(usize, usize, usize)>> = HashMap::default();
    for (i, x) in parts.iter().enumerate() {
        let (hi, lo) = static_comb_window(x)?;
        writers.entry(x.dst).or_default().push((lo, hi, i));
    }
    for x in writers.values_mut() {
        x.sort_unstable();
    }
    let mut readers: Vec<Vec<usize>> = vec![vec![]; parts.len()];
    let mut pending = vec![0usize; parts.len()];
    let mut reads = vec![];
    for (i, x) in parts.iter().enumerate() {
        reads.clear();
        x.expr.gather_reads_with_ranges(&mut reads);
        for (var, range) in &reads {
            let Some(writers) = writers.get(var) else {
                continue;
            };
            let (high, low) = range.unwrap_or((usize::MAX, 0));
            let first = writers.partition_point(|(_, hi, _)| *hi < low);
            for (_, _, writer) in writers[first..].iter().take_while(|(lo, ..)| *lo <= high) {
                readers[*writer].push(i);
                pending[i] += 1;
            }
        }
    }
    let mut ready: VecDeque<usize> = (0..parts.len()).filter(|i| pending[*i] == 0).collect();
    let mut order = Vec::with_capacity(parts.len());
    while let Some(i) = ready.pop_front() {
        order.push(i);
        for &reader in &readers[i] {
            pending[reader] -= 1;
            if pending[reader] == 0 {
                ready.push_back(reader);
            }
        }
    }
    if order.len() != parts.len() {
        return None;
    }
    permute_in_place(&mut parts, &order);
    Some(parts)
}

/// A variable leaf of a bit-parallel expression.
struct BitParallelSource {
    var: VarOffset,
    /// Where bit 0 of the leaf sits in `var`: a leaf may be a SLICE.
    base: usize,
    /// Where bit 0 of the leaf sits in the value: a leaf may be one element
    /// of a concatenation.
    at: usize,
    width: usize,
}

/// Every variable a bit-parallel expression reads, with where it sits in both
/// the variable and the value: its cuts need translating into the
/// expression's coordinates before they can be used.  Reading the same
/// windows [`ProtoExpression::bit_parallel_window`] uses keeps the two in
/// step.
fn bit_parallel_sources(
    expr: &ProtoExpression,
    at: usize,
    out: &mut Vec<BitParallelSource>,
) -> bool {
    let width = expr.width();
    match expr {
        ProtoExpression::Variable {
            var_offset,
            select,
            dynamic_select: None,
            width: w,
            var_full_width,
            ..
        } => {
            let base = match select {
                None if w == var_full_width => 0,
                Some((shi, slo)) if shi >= slo && *w == shi - slo + 1 => *slo,
                _ => return false,
            };
            out.push(BitParallelSource {
                var: *var_offset,
                base,
                at,
                width,
            });
            true
        }
        // A constant reads nothing, so it offers no cut and imposes none.
        ProtoExpression::Value { value, .. } => value.width() == width,
        ProtoExpression::Unary {
            op: Op::BitNot, x, ..
        } => x.width() == width && bit_parallel_sources(x, at, out),
        ProtoExpression::Binary {
            x,
            op: Op::BitAnd | Op::BitOr | Op::BitXor | Op::BitXnor,
            y,
            ..
        } => {
            x.width() == width
                && y.width() == width
                && bit_parallel_sources(x, at, out)
                && bit_parallel_sources(y, at, out)
        }
        // A cast keeps the bits of its operand in place: a truncation drops
        // the ones above the result, a zero extension reads nothing above the
        // operand.  A sign extension reads the top bit of the operand into
        // every bit above it, so it is not bit-parallel.
        ProtoExpression::Resize { x, sign_extend, .. } => {
            if *sign_extend && width > x.width() {
                return false;
            }
            let mut inner = Vec::new();
            if !bit_parallel_sources(x, at, &mut inner) {
                return false;
            }
            let top = at + width;
            out.extend(inner.into_iter().filter(|s| s.at < top).map(|mut s| {
                s.width = s.width.min(top - s.at);
                s
            }));
            true
        }
        // A child instance reads a variable split into parts as the
        // concatenation of them, so an operator over it sees one.
        ProtoExpression::Concatenation { elements, .. } => {
            let total: usize = elements.iter().map(|(_, r, w)| r * w).sum();
            if total != width {
                return false;
            }
            // Elements are most-significant first.
            let mut hi = at + width;
            for (expr, repeat, w) in elements {
                for _ in 0..*repeat {
                    hi -= w;
                    if expr.width() != *w || !bit_parallel_sources(expr, hi, out) {
                        return false;
                    }
                }
            }
            true
        }
        // The condition is scalar: every window reads it whole, so it offers no
        // cut and imposes none.  Only the arms carry bits across.
        ProtoExpression::Ternary {
            true_expr,
            false_expr,
            ..
        } => {
            true_expr.width() == width
                && false_expr.width() == width
                && bit_parallel_sources(true_expr, at, out)
                && bit_parallel_sources(false_expr, at, out)
        }
        _ => false,
    }
}

/// The parts one statement splits into per source write when it copies
/// bit-parallel data, or `None` to keep it whole: the parts tile the
/// destination window and each names the matching window of every operand, so
/// the value is identical.
///
/// The window need not be the whole variable on either side.  An instance in a
/// generate loop drives one ELEMENT of a bundle array, so its boundary copy is
/// a slice; refusing those left every bit of one bundle reading as if it
/// depended on every bit of the other, which closes a ring through a
/// request/response pair no wire connects.
fn split_one_copy(
    stmt: &ProtoStatement,
    bounds: &HashMap<VarOffset, Option<Vec<usize>>>,
    max_parts: usize,
) -> Option<Vec<ProtoStatement>> {
    let ProtoStatement::Assign(a) = stmt else {
        return None;
    };
    // Where bit 0 of the value sits in the destination, and how wide it is.
    let (dst_base, width) = match a.select {
        None => (0, a.dst_width),
        Some((hi, lo)) if hi >= lo => (lo, hi - lo + 1),
        Some(_) => return None,
    };
    if a.dynamic_select.is_some() || a.rhs_select.is_some() || a.expr.width() != width {
        return None;
    }
    let mut sources: Vec<BitParallelSource> = Vec::new();
    if !bit_parallel_sources(&a.expr, 0, &mut sources) {
        return None;
    }
    // A move between disjoint parts of one variable welds them like any copy.
    if reads_written_window(a, dst_base, dst_base + width - 1) {
        return None;
    }
    // A written source cuts the value where it starts and ends, which is where
    // an element of a concatenation does.  One written with unknown bits
    // contributes no cut inside it, but it does not stop the others from
    // cutting: each part still reads it whole, so the dependency it carries
    // is unchanged.
    let mut cuts: Vec<usize> = vec![0, width];
    for src in &sources {
        let Some(known) = bounds.get(&src.var) else {
            continue;
        };
        cuts.push(src.at);
        cuts.push(src.at + src.width);
        if let Some(known) = known {
            // Boundaries are in the source variable's coordinates; a boundary
            // outside the window read is not a cut of this copy.
            cuts.extend(
                known
                    .iter()
                    .filter_map(|b| b.checked_sub(src.base))
                    .filter(|b| *b <= src.width)
                    .map(|b| b + src.at),
            );
        }
    }
    cuts.sort_unstable();
    cuts.dedup();
    if !(3..=max_parts.saturating_add(1)).contains(&cuts.len()) {
        return None;
    }
    let mut parts: Vec<ProtoStatement> = Vec::with_capacity(cuts.len() - 1);
    for w in cuts.windows(2) {
        let (lo, hi) = (w[0], w[1] - 1);
        let Some(expr) = a.expr.bit_parallel_window(hi, lo) else {
            // `bit_parallel_sources` accepted it, so this cannot happen; keep
            // the statement whole rather than emit a partial tiling.
            return None;
        };
        parts.push(ProtoStatement::Assign(ProtoAssignStatement {
            dst: a.dst,
            dst_width: a.dst_width,
            select: Some((dst_base + hi, dst_base + lo)),
            dynamic_select: None,
            rhs_select: None,
            expr,
            dst_ff_current_offset: a.dst_ff_current_offset,
            comb_direct: a.comb_direct,
            token: a.token,
        }));
    }
    Some(parts)
}

/// Split one `if` into an `if` per independently-written variable set.
///
/// One node here, two independently scheduled assignments in SV: a feedback
/// through either closes a cycle the design does not have.  Write sets that
/// intersect stay together, and a split a read would be reordered across is
/// not taken.
fn split_if_by_write_set(
    x: ProtoIfStatement,
    out: &mut Vec<ProtoStatement>,
    deep: bool,
    cut: bool,
) {
    let mut x = ProtoIfStatement {
        cond: x.cond,
        true_side: split_body(x.true_side, deep, cut),
        false_side: split_body(x.false_side, deep, cut),
    };
    let uncut = cut.then(|| (x.true_side.clone(), x.false_side.clone()));
    if cut {
        cut_at_shared_bounds(&mut [&mut x.true_side, &mut x.false_side]);
    }
    let arm_count = x.true_side.len() + x.false_side.len();
    if arm_count < 2 {
        out.push(ProtoStatement::If(x));
        return;
    }
    let (ids, count) = group_by_write_set(x.true_side.iter().chain(x.false_side.iter()), deep);
    let guards: Vec<&ProtoExpression> = x.cond.iter().collect();
    let order = (count > 1)
        .then(|| group_emission_order(&guards, &[&x.true_side, &x.false_side], &ids, count))
        .flatten();
    drop(guards);
    let Some(order) = order else {
        // One group: splitting would only duplicate the condition, and the
        // cut parts would only cost settles.
        if let Some((true_side, false_side)) = uncut {
            x.true_side = true_side;
            x.false_side = false_side;
        }
        out.push(ProtoStatement::If(x));
        return;
    };

    let mut sides: Vec<(Vec<ProtoStatement>, Vec<ProtoStatement>)> =
        vec![Default::default(); count];
    let true_count = x.true_side.len();
    for (i, stmt) in x.true_side.into_iter().chain(x.false_side).enumerate() {
        if i < true_count {
            sides[ids[i]].0.push(stmt);
        } else {
            sides[ids[i]].1.push(stmt);
        }
    }
    for g in order {
        let (true_side, false_side) = std::mem::take(&mut sides[g]);
        out.push(ProtoStatement::If(ProtoIfStatement {
            cond: x.cond.clone(),
            true_side,
            false_side,
        }));
    }
}

/// Cut each top-level assign in `bodies` at the bounds of every other write of
/// its destination there: an arm writing a variable whole would otherwise put
/// the parts another arm writes into one write set.  A nested conditional is
/// not cut, so one writing the variable whole still welds them.
fn cut_at_shared_bounds(bodies: &mut [&mut Vec<ProtoStatement>]) {
    let mut cuts: HashMap<VarOffset, Vec<usize>> = HashMap::default();
    let mut outs = Vec::new();
    for stmt in bodies.iter().flat_map(|b| b.iter()) {
        outs.clear();
        gather_bit_aware_outputs(stmt, &mut outs);
        for &(off, range) in &outs {
            if let Some((hi, lo)) = range {
                let c = cuts.entry(off).or_default();
                c.push(lo);
                c.push(hi + 1);
            }
        }
    }
    if cuts.is_empty() {
        return;
    }
    for c in cuts.values_mut() {
        c.sort_unstable();
        c.dedup();
    }
    for body in bodies.iter_mut() {
        expand_in_place(body, |stmt, out| match stmt {
            ProtoStatement::Assign(a) => cut_assign(a, &cuts, out),
            other => out.push(other),
        });
    }
}

fn cut_assign(
    a: ProtoAssignStatement,
    cuts: &HashMap<VarOffset, Vec<usize>>,
    out: &mut Vec<ProtoStatement>,
) {
    let (base, width) = match a.select {
        None => (0, a.dst_width),
        Some((hi, lo)) if hi >= lo => (lo, hi - lo + 1),
        Some(_) => (0, 0),
    };
    let at: &[usize] = match cuts.get(&a.dst) {
        Some(c) if width > 0 => {
            let from = c.partition_point(|&x| x <= base);
            let to = c.partition_point(|&x| x < base + width);
            &c[from..to]
        }
        _ => &[],
    };
    if at.is_empty()
        || at.len() >= SPECULATIVE_MAX_PARTS
        || a.dynamic_select.is_some()
        || a.rhs_select.is_some()
        || reads_written_window(&a, base, base + width - 1)
    {
        out.push(ProtoStatement::Assign(a));
        return;
    }
    // Only the store fits a literal to the destination; fit it here to slice
    // it, where the result is certain: the store keeps the low bits of a
    // wider literal and zero-extends an unsigned narrower one.
    let mut expr = a.expr.clone();
    crate::ir::statement::size_literal_rhs(&mut expr, a.select, None, a.dst_width);
    if let ProtoExpression::Value {
        value,
        width: w,
        expr_context,
    } = &mut expr
        && (*w > width || (*w < width && !value.signed()))
        && value.width() == *w
    {
        *value = if *w > width {
            value.select(width - 1, 0)
        } else {
            value.expand(width, false).into_owned()
        };
        *w = width;
        *expr_context = crate::ir::expression::ExpressionContext {
            width,
            signed: false,
        };
    }
    if expr.width() != width {
        out.push(ProtoStatement::Assign(a));
        return;
    }
    let bounds: Vec<usize> = std::iter::once(base)
        .chain(at.iter().copied())
        .chain(std::iter::once(base + width))
        .collect();
    let mut parts = Vec::with_capacity(bounds.len() - 1);
    for w in bounds.windows(2) {
        let (lo, hi) = (w[0], w[1] - 1);
        let Some(part) = expr.bit_parallel_window(hi - base, lo - base) else {
            out.push(ProtoStatement::Assign(a));
            return;
        };
        parts.push(ProtoStatement::Assign(ProtoAssignStatement {
            select: Some((hi, lo)),
            expr: part,
            ..a.clone()
        }));
    }
    out.extend(parts);
}

/// `split_if_by_write_set` for a `case`; a whole `always_comb` lowered to one
/// of these is a single node, so the cycle it closes is per BLOCK.
///
/// Only the bodies are partitioned — every group keeps every arm and its
/// condition — so which arm fires and what an unwritten variable holds are
/// unchanged.
fn split_case_by_write_set(
    x: ProtoCaseStatement,
    out: &mut Vec<ProtoStatement>,
    deep: bool,
    cut: bool,
) {
    let mut x = ProtoCaseStatement {
        arms: x
            .arms
            .into_iter()
            .map(|a| ProtoCaseArm {
                cond: a.cond,
                body: split_body(a.body, deep, cut),
            })
            .collect(),
        default: split_body(x.default, deep, cut),
    };
    let uncut = cut.then(|| {
        (
            x.arms.iter().map(|a| a.body.clone()).collect::<Vec<_>>(),
            x.default.clone(),
        )
    });
    if cut {
        let mut bodies: Vec<&mut Vec<ProtoStatement>> =
            x.arms.iter_mut().map(|a| &mut a.body).collect();
        bodies.push(&mut x.default);
        cut_at_shared_bounds(&mut bodies);
    }
    let stmt_count: usize = x.arms.iter().map(|a| a.body.len()).sum::<usize>() + x.default.len();
    if stmt_count < 2 {
        out.push(ProtoStatement::Case(x));
        return;
    }
    let (ids, count) = group_by_write_set(
        x.arms
            .iter()
            .flat_map(|a| a.body.iter())
            .chain(x.default.iter()),
        deep,
    );
    let guards: Vec<&ProtoExpression> = x.arms.iter().map(|a| &a.cond).collect();
    let bodies: Vec<&[ProtoStatement]> = x
        .arms
        .iter()
        .map(|a| a.body.as_slice())
        .chain(std::iter::once(x.default.as_slice()))
        .collect();
    let order = (count > 1)
        .then(|| group_emission_order(&guards, &bodies, &ids, count))
        .flatten();
    drop((guards, bodies));
    let Some(order) = order else {
        if let Some((arms, default)) = uncut {
            for (arm, body) in x.arms.iter_mut().zip(arms) {
                arm.body = body;
            }
            x.default = default;
        }
        out.push(ProtoStatement::Case(x));
        return;
    };

    let empty_arms: Vec<ProtoCaseArm> = x
        .arms
        .iter()
        .map(|a| ProtoCaseArm {
            cond: a.cond.clone(),
            body: Vec::new(),
        })
        .collect();
    let mut split: Vec<ProtoCaseStatement> = (0..count)
        .map(|_| ProtoCaseStatement {
            arms: empty_arms.clone(),
            default: Vec::new(),
        })
        .collect();
    let mut i = 0;
    for (a, arm) in x.arms.into_iter().enumerate() {
        for stmt in arm.body {
            split[ids[i]].arms[a].body.push(stmt);
            i += 1;
        }
    }
    for stmt in x.default {
        split[ids[i]].default.push(stmt);
        i += 1;
    }
    for g in order {
        out.push(ProtoStatement::Case(std::mem::replace(
            &mut split[g],
            ProtoCaseStatement {
                arms: Vec::new(),
                default: Vec::new(),
            },
        )));
    }
}

/// The elements a dynamic write covers but does not name: the dependency
/// model reports the first and last only, so an access to anything else in
/// `(lo, hi)` is invisible to every edge rule.
struct UnmodelledSpan {
    ff: bool,
    lo: isize,
    hi: isize,
    first: isize,
    last: isize,
}

impl UnmodelledSpan {
    fn covers(&self, key: &VarOffset) -> bool {
        let raw = key.raw();
        key.is_ff() == self.ff
            && self.lo < raw
            && raw < self.hi
            && raw != self.first
            && raw != self.last
    }
}

/// Every span in `stmt` a dynamic write covers over more elements than the two
/// the dependency model names.
fn unmodelled_spans(stmt: &ProtoStatement, out: &mut Vec<UnmodelledSpan>) {
    match stmt {
        ProtoStatement::AssignDynamic(x) if x.dst_num_elements > 2 => {
            let first = x.dst_base.raw();
            let last = first + x.dst_stride * (x.dst_num_elements as isize - 1);
            // The last element reaches past the offset that names it, and a
            // field inside it is an offset of its own; cover all of it.
            let width = x.dst_stride.unsigned_abs().max(x.dst_width.div_ceil(8)) as isize;
            out.push(UnmodelledSpan {
                ff: x.dst_base.is_ff(),
                lo: first.min(last),
                hi: first.max(last) + width,
                first,
                last,
            });
        }
        ProtoStatement::If(x) => {
            for s in x.true_side.iter().chain(&x.false_side) {
                unmodelled_spans(s, out);
            }
        }
        ProtoStatement::Case(x) => {
            for s in x
                .arms
                .iter()
                .flat_map(|arm| arm.body.iter())
                .chain(&x.default)
            {
                unmodelled_spans(s, out);
            }
        }
        ProtoStatement::For(x) => {
            for s in &x.body {
                unmodelled_spans(s, out);
            }
        }
        ProtoStatement::SequentialBlock(body) => {
            for s in body {
                unmodelled_spans(s, out);
            }
        }
        ProtoStatement::CompiledBlock(cb) => {
            for s in cb.originals().iter() {
                unmodelled_spans(s, out);
            }
        }
        _ => {}
    }
}

/// The blocks the per-branch phase must emit whole, or `None` when no set of
/// blocks covers the hazard.  A write from another block has nothing to bind
/// to -- hence `None`.
fn blocks_to_keep_in_source_order(unsplit: &[ProtoStatement]) -> Option<HashSet<usize>> {
    // Sorted by `lo` with the running maximum of `hi`, so an offset visits
    // only the spans that can still reach it: one array with a dynamic write
    // must not make every offset in the scope walk the whole list.
    let mut spans: Vec<(usize, UnmodelledSpan)> = Vec::new();
    for (key, stmt) in unsplit.iter().enumerate() {
        let mut found = Vec::new();
        unmodelled_spans(stmt, &mut found);
        spans.extend(found.into_iter().map(|span| (key, span)));
    }
    if spans.is_empty() {
        return Some(HashSet::default());
    }
    spans.sort_unstable_by_key(|(_, span)| span.lo);
    let mut max_hi: Vec<isize> = Vec::with_capacity(spans.len());
    let mut running = isize::MIN;
    for (_, span) in &spans {
        running = running.max(span.hi);
        max_hi.push(running);
    }
    let covering = |key: &VarOffset, out: &mut Vec<usize>| {
        out.clear();
        let raw = key.raw();
        let mut i = spans.partition_point(|(_, span)| span.lo < raw);
        while i > 0 && max_hi[i - 1] > raw {
            i -= 1;
            if spans[i].1.covers(key) {
                out.push(i);
            }
        }
    };

    let mut whole: HashSet<usize> = HashSet::default();
    let mut covered_writes: HashSet<VarOffset> = HashSet::default();
    let mut inputs = vec![];
    let mut outputs = vec![];
    let mut hits = vec![];
    for (key, stmt) in unsplit.iter().enumerate() {
        inputs.clear();
        outputs.clear();
        stmt.gather_variable_offsets(&mut inputs, &mut outputs);
        for off in &outputs {
            covering(off, &mut hits);
            for &i in &hits {
                if spans[i].0 != key {
                    pass_diag_unmodelled_decline(off, "written outside the covering block");
                    return None;
                }
                whole.insert(spans[i].0);
                covered_writes.insert(*off);
            }
        }
    }
    for (key, stmt) in unsplit.iter().enumerate() {
        inputs.clear();
        outputs.clear();
        stmt.gather_variable_offsets(&mut inputs, &mut outputs);
        for off in &inputs {
            covering(off, &mut hits);
            for &i in &hits {
                if spans[i].0 != key && !covered_writes.contains(off) {
                    pass_diag_unmodelled_decline(off, "read with no writer to bind to");
                    return None;
                }
                whole.insert(spans[i].0);
            }
        }
    }
    Some(whole)
}

fn pass_diag_unmodelled_decline(key: &VarOffset, why: &str) {
    if std::env::var("VERYL_PASS_DIAG").is_ok() {
        log::info!(
            "pass_diag: per-branch split declined: {key:?} sits between the elements a dynamic write names, {why}"
        );
    }
}

/// Unwrap compiled and sequential blocks into their own statements, leaving
/// the conditionals whole for [`split_by_branch`] to take apart per branch.
fn flatten_blocks(stmt: ProtoStatement, out: &mut Vec<ProtoStatement>) {
    match stmt {
        ProtoStatement::CompiledBlock(cb) if !cb.original_stmts.is_empty() && !cb.shared => {
            for sub in
                std::sync::Arc::try_unwrap(cb.original_stmts).unwrap_or_else(|a| (*a).clone())
            {
                flatten_blocks(sub, out);
            }
        }
        ProtoStatement::SequentialBlock(body) => {
            for sub in body {
                flatten_blocks(sub, out);
            }
        }
        other => out.push(other),
    }
}

/// One node per branch (and per write set inside it).  Returns whether
/// anything split.  Each piece re-evaluates the guards it sits under, so
/// `guards_are_stable` must hold.
fn split_by_branch(stmt: ProtoStatement, out: &mut Vec<ProtoStatement>) -> bool {
    /// A piece keeps one guard per arm it sits behind, so the guards copied
    /// grow with the arm count times the statement count.  Bounded for the
    /// wide decoders where that product runs away; they schedule without this
    /// split anyway.
    const MAX_GUARD_COPIES: usize = 16384;

    // Whether the guards read the same values at every piece: absence from the
    // offset lists degrades to full width, so they are the coverage authority.
    fn guards_are_stable(guards: &[&ProtoExpression], bodies: &[&[ProtoStatement]]) -> bool {
        let accesses =
            AccessOffsets::collect_guarded(guards, bodies.iter().flat_map(|body| body.iter()));
        let mut guard_reads: HashSet<VarOffset> = HashSet::default();
        let mut ins = vec![];
        for guard in guards {
            ins.clear();
            guard.gather_variable_offsets(&mut ins);
            accesses.interior_guard_reads(guard, &mut ins);
            guard_reads.extend(ins.iter().copied().filter(|o| !o.is_ff()));
        }
        if guard_reads.is_empty() {
            return true;
        }
        let mut outs = vec![];
        for body in bodies {
            for stmt in *body {
                ins.clear();
                outs.clear();
                stmt.gather_variable_offsets(&mut ins, &mut outs);
                accesses.interior_writes(stmt, &mut outs);
                if outs.iter().any(|o| !o.is_ff() && guard_reads.contains(o)) {
                    return false;
                }
            }
        }
        true
    }

    // `stmts` grouped by write set and ordered by `group_emission_order`, or
    // `None` when no order over the groups honours the branch's own reads and
    // writes.
    fn grouped(
        guards: &[&ProtoExpression],
        stmts: &[ProtoStatement],
    ) -> Option<Vec<Vec<ProtoStatement>>> {
        let (ids, count) = group_by_write_set(stmts.iter(), true);
        let order = (count > 1).then(|| group_emission_order(guards, &[stmts], &ids, count))??;
        let mut groups: Vec<Vec<ProtoStatement>> = vec![Vec::new(); count];
        for (i, stmt) in stmts.iter().enumerate() {
            groups[ids[i]].push(stmt.clone());
        }
        Some(
            order
                .into_iter()
                .map(|g| std::mem::take(&mut groups[g]))
                .collect(),
        )
    }

    // One branch's statements as the pieces to emit for it: split further
    // where that is sound, otherwise the branch whole.
    fn branch_pieces(
        guards: &[&ProtoExpression],
        body: &[ProtoStatement],
    ) -> Vec<Vec<ProtoStatement>> {
        if body.is_empty() {
            return Vec::new();
        }
        // Nested conditionals are pieces of their own before grouping, so a
        // loop running through one is reached too.
        let mut expanded: Vec<ProtoStatement> = Vec::new();
        for stmt in body {
            split_by_branch(stmt.clone(), &mut expanded);
        }
        grouped(guards, &expanded).unwrap_or_else(|| vec![expanded])
    }

    match stmt {
        ProtoStatement::Case(x) => {
            let guards: Vec<&ProtoExpression> = x.arms.iter().map(|a| &a.cond).collect();
            let bodies: Vec<&[ProtoStatement]> = x
                .arms
                .iter()
                .map(|a| a.body.as_slice())
                .chain(std::iter::once(x.default.as_slice()))
                .collect();
            if !guards_are_stable(&guards, &bodies) {
                drop((guards, bodies));
                out.push(ProtoStatement::Case(x));
                return false;
            }
            drop(bodies);
            // Branch index `arms.len()` is the default.
            let pieces: Vec<(usize, Vec<ProtoStatement>)> = x
                .arms
                .iter()
                .map(|a| a.body.as_slice())
                .chain(std::iter::once(x.default.as_slice()))
                .enumerate()
                .flat_map(|(b, body)| {
                    branch_pieces(&guards, body)
                        .into_iter()
                        .map(move |piece| (b, piece))
                })
                .collect();
            drop(guards);
            let guard_copies: usize = pieces.iter().map(|(b, _)| (*b + 1).min(x.arms.len())).sum();
            if pieces.len() < 2 || guard_copies > MAX_GUARD_COPIES {
                if guard_copies > MAX_GUARD_COPIES && std::env::var("VERYL_PASS_DIAG").is_ok() {
                    log::info!(
                        "pass_diag: case of {} arms left unsplit ({guard_copies} guard copies, bound {MAX_GUARD_COPIES})",
                        x.arms.len()
                    );
                }
                out.push(ProtoStatement::Case(x));
                return false;
            }
            for (b, body) in pieces {
                let is_default = b == x.arms.len();
                let kept = if is_default { x.arms.len() } else { b + 1 };
                let mut arms: Vec<ProtoCaseArm> = x.arms[..kept]
                    .iter()
                    .map(|a| ProtoCaseArm {
                        cond: a.cond.clone(),
                        body: Vec::new(),
                    })
                    .collect();
                let default = if is_default {
                    body
                } else {
                    arms[b].body = body;
                    Vec::new()
                };
                out.push(ProtoStatement::Case(ProtoCaseStatement { arms, default }));
            }
            true
        }
        ProtoStatement::If(x) if x.cond.is_some() => {
            let guards: Vec<&ProtoExpression> = x.cond.iter().collect();
            if !guards_are_stable(&guards, &[&x.true_side, &x.false_side]) {
                drop(guards);
                out.push(ProtoStatement::If(x));
                return false;
            }
            let true_pieces = branch_pieces(&guards, &x.true_side);
            let false_pieces = branch_pieces(&guards, &x.false_side);
            drop(guards);
            if true_pieces.len() + false_pieces.len() < 2 {
                out.push(ProtoStatement::If(x));
                return false;
            }
            for (true_side, false_side) in true_pieces
                .into_iter()
                .map(|piece| (piece, Vec::new()))
                .chain(false_pieces.into_iter().map(|piece| (Vec::new(), piece)))
            {
                out.push(ProtoStatement::If(ProtoIfStatement {
                    cond: x.cond.clone(),
                    true_side,
                    false_side,
                }));
            }
            true
        }
        // Not a conditional: apply the deep split anyway, since this phase
        // starts from the unsplit blocks.
        other => {
            split_nested(other, out, true, false);
            false
        }
    }
}

/// [`split_by_branch`] pieces of `stmt`, tagged with the branch each keeps
/// (`0` = not a branch).  Only tagged where the split really was per-branch.
fn split_tagged_by_branch(
    stmt: &ProtoStatement,
    out: &mut Vec<ProtoStatement>,
    tags: &mut Vec<usize>,
) {
    let first = out.len();
    let conditional = match stmt {
        ProtoStatement::Case(_) => true,
        ProtoStatement::If(x) => x.cond.is_some(),
        _ => false,
    };
    let split = split_by_branch(stmt.clone(), out);
    for piece in &out[first..] {
        tags.push(match piece {
            _ if !split || !conditional => 0,
            // Branch `arms.len()` is the default, as in `split_by_branch`.
            ProtoStatement::Case(x) if !x.default.is_empty() => x.arms.len() + 1,
            ProtoStatement::Case(x) => x
                .arms
                .iter()
                .position(|arm| !arm.body.is_empty())
                .map_or(0, |b| b + 1),
            ProtoStatement::If(x) if !x.true_side.is_empty() => 1,
            ProtoStatement::If(x) if !x.false_side.is_empty() => 2,
            _ => 0,
        });
    }
}

/// Bit boundaries for the variables some single statement both writes and
/// reads. `starts[i]` opens atom `i`; the last atom is unbounded above, so the
/// atoms tile the whole variable however wide it turns out to be.
///
/// Only those variables are split: everywhere else the variable-granular
/// bipartite model is already exact, and splitting would cost nodes and edges
/// for nothing.
fn self_referenced_bit_atoms(table: &[&ProtoStatement]) -> HashMap<VarOffset, Vec<usize>> {
    let mut candidates: HashSet<VarOffset> = HashSet::default();
    let mut inputs = vec![];
    let mut outputs = vec![];
    for &x in table {
        inputs.clear();
        outputs.clear();
        x.gather_variable_offsets(&mut inputs, &mut outputs);
        let output_set: HashSet<VarOffset> = outputs.iter().copied().collect();
        for key in inputs.iter().filter(|key| output_set.contains(key)) {
            candidates.insert(*key);
        }
    }
    // The overwhelmingly common case: nothing to split, and the bit-level
    // scans below never run.
    if candidates.is_empty() {
        return HashMap::default();
    }

    // A variable whose writes or reads some statement cannot describe in bits
    // must stay whole: a missing edge here is a lost ordering constraint.
    let mut opaque: HashSet<VarOffset> = HashSet::default();
    let mut bit_reads = vec![];
    let mut bit_writes = vec![];
    for &x in table {
        inputs.clear();
        outputs.clear();
        x.gather_variable_offsets(&mut inputs, &mut outputs);
        if !inputs
            .iter()
            .chain(outputs.iter())
            .any(|key| candidates.contains(key))
        {
            continue;
        }
        bit_reads.clear();
        bit_writes.clear();
        x.gather_reads_with_ranges(&mut bit_reads);
        gather_bit_aware_outputs(x, &mut bit_writes);

        for key in outputs.iter().filter(|key| candidates.contains(key)) {
            if !bit_writes.iter().any(|(written, _)| written == key) {
                opaque.insert(*key);
            }
        }
        for key in inputs.iter().filter(|key| candidates.contains(key)) {
            if !bit_reads.iter().any(|(read, _)| read == key) {
                opaque.insert(*key);
            }
        }
    }

    let mut bounds: HashMap<VarOffset, HashSet<usize>> = HashMap::default();
    for &x in table {
        bit_writes.clear();
        gather_bit_aware_outputs(x, &mut bit_writes);
        for (key, write) in bit_writes.iter() {
            if !candidates.contains(key) || opaque.contains(key) {
                continue;
            }
            let entry = bounds.entry(*key).or_default();
            entry.insert(0);
            // A full-width write covers every atom, so it adds no boundary.
            if let Some((high, low)) = write {
                entry.insert(*low);
                entry.insert(high + 1);
            }
        }
    }

    bounds
        .into_iter()
        .filter_map(|(key, positions)| {
            // A single atom is the unsplit variable; keep it off the map so
            // the plain path stays plain.
            (positions.len() > 1).then(|| {
                let mut starts: Vec<usize> = positions.into_iter().collect();
                starts.sort_unstable();
                (key, starts)
            })
        })
        .collect()
}

/// Atoms a bit range touches. `None` (full width or runtime-selected) touches
/// every atom.
fn atom_indices(starts: &[usize], range: BitRange) -> std::ops::Range<usize> {
    match range {
        None => 0..starts.len(),
        Some((high, low)) => {
            let first = starts
                .partition_point(|start| *start <= low)
                .saturating_sub(1);
            let last = starts
                .partition_point(|start| *start <= high)
                .saturating_sub(1);
            first..last + 1
        }
    }
}

pub(crate) fn ranges_overlap(a: BitRange, b: BitRange) -> bool {
    match (a, b) {
        (None, _) | (_, None) => true,
        (Some((a_hi, a_lo)), Some((b_hi, b_lo))) => a_lo <= b_hi && b_lo <= a_hi,
    }
}

/// The offsets the statements of a scope access, and those they write,
/// indexed for span lookup.
///
/// A runtime-indexed access reports only its FIRST and LAST element
/// (`gather_variable_offsets`), so an ordering pass that binds readers to
/// writers by exact offset never binds an access to a middle element: a
/// reader of one runs BEFORE the loop that fills it, and a runtime-indexed
/// read runs before the constant-indexed write of one.
///
/// Materializing every element would be the O(N²) expansion the base+last
/// encoding exists to avoid, so only the middle elements another access
/// names are materialized, plus one element for two runtime indexes that
/// meet only between their ends, such as a row and a column of a matrix.
#[derive(Default)]
pub(crate) struct AccessOffsets {
    any: SortedOffsets,
    writes: SortedOffsets,
}

#[derive(Default)]
struct SortedOffsets {
    comb: Vec<isize>,
    ff: Vec<isize>,
}

impl SortedOffsets {
    fn push(&mut self, off: VarOffset) {
        if off.is_ff() {
            &mut self.ff
        } else {
            &mut self.comb
        }
        .push(off.raw());
    }

    fn finish(&mut self) {
        for v in [&mut self.comb, &mut self.ff] {
            v.sort_unstable();
            v.dedup();
        }
    }

    /// The elements of `(base, stride, num)` BETWEEN its endpoints that are
    /// in the set. The endpoints themselves are already reported by
    /// `gather_variable_offsets`.
    fn interior_of(&self, base: VarOffset, stride: isize, num: usize, out: &mut Vec<VarOffset>) {
        if num <= 2 || stride == 0 {
            return;
        }
        let sorted = if base.is_ff() { &self.ff } else { &self.comb };
        let last = base.raw() + stride * (num as isize - 1);
        let (lo, hi) = (base.raw().min(last), base.raw().max(last));
        let from = sorted.partition_point(|o| *o < lo);
        for &o in sorted[from..].iter().take_while(|o| **o <= hi) {
            // Strided, so an offset inside the range is not necessarily an
            // element of it.
            if o == base.raw() || o == last || (o - base.raw()) % stride != 0 {
                continue;
            }
            out.push(VarOffset::new(base.is_ff(), o));
        }
    }
}

impl AccessOffsets {
    pub(crate) fn collect<'a>(statements: impl IntoIterator<Item = &'a ProtoStatement>) -> Self {
        Self::collect_guarded(&[], statements)
    }

    /// As [`Self::collect`], for statements that run under `guards`.
    pub(crate) fn collect_guarded<'a>(
        guards: &[&ProtoExpression],
        statements: impl IntoIterator<Item = &'a ProtoStatement>,
    ) -> Self {
        let statements: Vec<_> = statements.into_iter().collect();
        let mut ranges = Vec::new();
        let mut spans = Vec::new();
        for g in guards {
            g.gather_dynamic_read_ranges(&mut ranges);
        }
        for s in &statements {
            s.gather_dynamic_read_ranges(&mut ranges);
            s.gather_dynamic_write_spans(&mut spans);
        }
        if ranges.is_empty() && spans.is_empty() {
            return Self::default();
        }

        let mut ret = Self::default();
        let mut ins = Vec::new();
        let mut outs = Vec::new();
        let mut ranged = Vec::new();
        for g in guards {
            g.gather_variable_offsets(&mut ins);
        }
        for s in statements {
            s.gather_variable_offsets(&mut ins, &mut outs);
            s.gather_reads_with_ranges(&mut ranged);
            for off in ins.drain(..).chain(ranged.drain(..).map(|(o, _)| o)) {
                ret.any.push(off);
            }
            for off in outs.drain(..) {
                ret.any.push(off);
                ret.writes.push(off);
            }
        }
        for off in ins {
            ret.any.push(off);
        }
        let reads = ranges
            .into_iter()
            .map(|(is_ff, base, stride, num)| (RuntimeSpan::new(is_ff, base, stride, num), false));
        let writes = spans.into_iter().map(|(base, stride, num)| {
            let span = RuntimeSpan::new(base.is_ff(), base.raw(), stride, num);
            (span, true)
        });
        for off in hidden_meetings(reads.chain(writes).collect()) {
            ret.any.push(off);
            ret.writes.push(off);
        }
        ret.any.finish();
        ret.writes.finish();
        ret
    }

    /// Every interior element `stmt` writes through a runtime index that
    /// something else accesses. Appends; the caller clears.
    pub(crate) fn interior_writes(&self, stmt: &ProtoStatement, out: &mut Vec<VarOffset>) {
        let mut spans = Vec::new();
        stmt.gather_dynamic_write_spans(&mut spans);
        for (base, stride, num) in spans {
            self.any.interior_of(base, stride, num, out);
        }
    }

    /// Every interior element `stmt` reads through a runtime index that
    /// something writes. Appends; the caller clears.
    pub(crate) fn interior_reads(&self, stmt: &ProtoStatement, out: &mut Vec<VarOffset>) {
        let mut ranges = Vec::new();
        stmt.gather_dynamic_read_ranges(&mut ranges);
        self.written_interior(&ranges, out);
    }

    /// As [`Self::interior_reads`], for a guard.
    pub(crate) fn interior_guard_reads(&self, guard: &ProtoExpression, out: &mut Vec<VarOffset>) {
        let mut ranges = Vec::new();
        guard.gather_dynamic_read_ranges(&mut ranges);
        self.written_interior(&ranges, out);
    }

    fn written_interior(&self, ranges: &[(bool, isize, isize, usize)], out: &mut Vec<VarOffset>) {
        for &(is_ff, base, stride, num) in ranges {
            let base = VarOffset::new(is_ff, base);
            self.writes.interior_of(base, stride, num, out);
        }
    }
}

/// The elements one runtime index reaches: every `stride` bytes from `lo` to
/// `hi`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct RuntimeSpan {
    is_ff: bool,
    lo: isize,
    hi: isize,
    stride: isize,
}

impl RuntimeSpan {
    fn new(is_ff: bool, base: isize, stride: isize, num: usize) -> Self {
        let last = base + stride * (num.max(1) as isize - 1);
        Self {
            is_ff,
            lo: base.min(last),
            hi: base.max(last),
            stride: stride.abs().max(1),
        }
    }

    fn contains(&self, raw: isize) -> bool {
        self.lo <= raw && raw <= self.hi && (raw - self.lo) % self.stride == 0
    }

    /// An element both reach, when neither reaches an end of the other.
    fn hidden_meeting(&self, other: &Self) -> Option<isize> {
        if [other.lo, other.hi].iter().any(|x| self.contains(*x))
            || [self.lo, self.hi].iter().any(|x| other.contains(*x))
        {
            return None;
        }
        let (wide, narrow) = if self.stride < other.stride {
            (other, self)
        } else {
            (self, other)
        };
        let from = wide.lo.max(narrow.lo);
        let first = from + (wide.lo - from).rem_euclid(wide.stride);
        // The distances to the narrow span's elements repeat after as many
        // steps as its stride.
        (0..narrow.stride)
            .map(|i| first + i * wide.stride)
            .take_while(|x| *x <= wide.hi.min(narrow.hi))
            .find(|x| narrow.contains(*x))
    }
}

/// One shared element for each written span and another one that meet where
/// the ends of neither show it. `true` marks a write.
fn hidden_meetings(mut spans: Vec<(RuntimeSpan, bool)>) -> Vec<VarOffset> {
    spans.sort_unstable();
    spans.dedup();
    let mut ret = Vec::new();
    for (i, (a, a_written)) in spans.iter().enumerate() {
        for (b, b_written) in spans[i + 1..]
            .iter()
            .take_while(|(b, _)| b.is_ff == a.is_ff && b.lo <= a.hi)
        {
            if (*a_written || *b_written)
                && let Some(raw) = a.hidden_meeting(b)
            {
                ret.push(VarOffset::new(a.is_ff, raw));
            }
        }
    }
    ret
}

/// Collect (offset, bit_range) outputs for bit-aware SCC analysis.
/// Only captures writes that are precisely bit-ranged (via Assign.select);
/// everything else falls back to full-width (None).
pub(crate) fn gather_bit_aware_outputs(
    stmt: &ProtoStatement,
    out: &mut Vec<(VarOffset, BitRange)>,
) {
    match stmt {
        ProtoStatement::Assign(x) => out.push((x.dst, x.select)),
        ProtoStatement::AssignDynamic(x) => {
            out.push((x.dst_base, None));
            if x.dst_num_elements > 1 {
                let last = VarOffset::new(
                    x.dst_base.is_ff(),
                    x.dst_base.raw() + x.dst_stride * (x.dst_num_elements as isize - 1),
                );
                out.push((last, None));
            }
        }
        ProtoStatement::If(x) => {
            for s in &x.true_side {
                gather_bit_aware_outputs(s, out);
            }
            for s in &x.false_side {
                gather_bit_aware_outputs(s, out);
            }
        }
        ProtoStatement::Case(x) => {
            for arm in &x.arms {
                for s in &arm.body {
                    gather_bit_aware_outputs(s, out);
                }
            }
            for s in &x.default {
                gather_bit_aware_outputs(s, out);
            }
        }
        ProtoStatement::For(x) => {
            out.push((x.var_offset, None));
            for s in &x.body {
                gather_bit_aware_outputs(s, out);
            }
        }
        ProtoStatement::SequentialBlock(body) => {
            for s in body {
                gather_bit_aware_outputs(s, out);
            }
        }
        ProtoStatement::CompiledBlock(x) => {
            if x.has_originals() {
                // Match gather_variable_offsets: FF offsets written inside a
                // compiled block are event-time state, and keeping them here
                // would let `stable_topo_sort`'s RAW/WAR edges manufacture
                // false comb cycles through registers.
                let (stmts, ff_delta, comb_delta) = x.unshifted_originals();
                let mut inner = vec![];
                for s in stmts {
                    gather_bit_aware_outputs(s, &mut inner);
                }
                out.extend(
                    inner
                        .into_iter()
                        .filter(|(off, _)| !off.is_ff())
                        .map(|(off, range)| (off.adjust(ff_delta, comb_delta), range)),
                );
            } else {
                for &off in &x.output_offsets {
                    if !off.is_ff() {
                        out.push((VarOffset::Comb(off.raw()), None));
                    }
                }
            }
        }
        _ => {}
    }
}

/// Union the ranges reported for each offset.  `None` (full width) wins, and
/// two known ranges merge into the range that bounds them: both directions
/// keep an edge a finer answer might drop.
fn union_bit_ranges(items: Vec<(VarOffset, BitRange)>) -> HashMap<VarOffset, BitRange> {
    let mut out: HashMap<VarOffset, BitRange> = HashMap::default();
    for (off, br) in items {
        match out.entry(off) {
            std::collections::hash_map::Entry::Occupied(mut e) => {
                let merged = match (*e.get(), br) {
                    (None, _) | (_, None) => None,
                    (Some((ah, al)), Some((bh, bl))) => Some((ah.max(bh), al.min(bl))),
                };
                e.insert(merged);
            }
            std::collections::hash_map::Entry::Vacant(e) => {
                e.insert(br);
            }
        }
    }
    out
}

/// Collect (offset, bit_range) reads of one expression tree.
///
/// The reader side of the SCC graph: without it, the elements of a PACKED
/// array all share one `VarOffset`, so a chain that walks `a[0] -> a[1] ->
/// a[2]` reads as a cycle even though no bit ever reaches itself.  A dynamic
/// bit-select can land anywhere, so it reports full width.
fn gather_bit_aware_expr_reads(expr: &ProtoExpression, out: &mut Vec<(VarOffset, BitRange)>) {
    match expr {
        ProtoExpression::Value { .. } => {}
        ProtoExpression::HierVariable(_) => {}
        ProtoExpression::Variable {
            var_offset,
            select,
            dynamic_select,
            ..
        } => {
            if let Some(d) = dynamic_select {
                out.push((*var_offset, None));
                gather_bit_aware_expr_reads(&d.index_expr, out);
            } else {
                out.push((*var_offset, *select));
            }
        }
        ProtoExpression::DynamicVariable {
            base_offset,
            stride,
            num_elements,
            index_expr,
            dynamic_select,
            ..
        } => {
            for i in 0..*num_elements {
                let off = VarOffset::new(
                    base_offset.is_ff(),
                    base_offset.raw() + *stride * (i as isize),
                );
                out.push((off, None));
            }
            gather_bit_aware_expr_reads(index_expr, out);
            if let Some(d) = dynamic_select {
                gather_bit_aware_expr_reads(&d.index_expr, out);
            }
        }
        ProtoExpression::Unary { x, .. } | ProtoExpression::Resize { x, .. } => {
            gather_bit_aware_expr_reads(x, out)
        }
        ProtoExpression::StringBytes {
            x, dynamic_select, ..
        } => {
            gather_bit_aware_expr_reads(x, out);
            if let Some(d) = dynamic_select {
                gather_bit_aware_expr_reads(&d.index_expr, out);
            }
        }
        ProtoExpression::String { op, .. } => {
            for x in op.children() {
                gather_bit_aware_expr_reads(x, out);
            }
        }
        ProtoExpression::Binary { x, y, .. } => {
            gather_bit_aware_expr_reads(x, out);
            gather_bit_aware_expr_reads(y, out);
        }
        ProtoExpression::Ternary {
            cond,
            true_expr,
            false_expr,
            ..
        } => {
            gather_bit_aware_expr_reads(cond, out);
            gather_bit_aware_expr_reads(true_expr, out);
            gather_bit_aware_expr_reads(false_expr, out);
        }
        ProtoExpression::Concatenation { elements, .. } => {
            for (e, _, _) in elements {
                gather_bit_aware_expr_reads(e, out);
            }
        }
    }
}

/// Collect (offset, bit_range) reads for bit-aware SCC analysis.
///
/// Only the forms whose range is known precisely are narrowed; everything
/// else reports full width (`None`), which keeps an edge the precise answer
/// might have dropped.  Erring that way can only leave a false SCC standing,
/// never hide a real one.
pub(crate) fn gather_bit_aware_inputs(stmt: &ProtoStatement, out: &mut Vec<(VarOffset, BitRange)>) {
    match stmt {
        ProtoStatement::Assign(x) => {
            gather_bit_aware_expr_reads(&x.expr, out);
            if let Some(d) = &x.dynamic_select {
                gather_bit_aware_expr_reads(&d.index_expr, out);
            }
        }
        ProtoStatement::AssignDynamic(x) => {
            gather_bit_aware_expr_reads(&x.expr, out);
            gather_bit_aware_expr_reads(&x.dst_index_expr, out);
            if let Some(d) = &x.dynamic_select {
                gather_bit_aware_expr_reads(&d.index_expr, out);
            }
        }
        ProtoStatement::If(x) => {
            if let Some(cond) = &x.cond {
                gather_bit_aware_expr_reads(cond, out);
            }
            for s in x.true_side.iter().chain(&x.false_side) {
                gather_bit_aware_inputs(s, out);
            }
        }
        ProtoStatement::Case(x) => {
            for arm in &x.arms {
                gather_bit_aware_expr_reads(&arm.cond, out);
                for s in &arm.body {
                    gather_bit_aware_inputs(s, out);
                }
            }
            for s in &x.default {
                gather_bit_aware_inputs(s, out);
            }
        }
        ProtoStatement::For(x) => {
            for s in &x.body {
                gather_bit_aware_inputs(s, out);
            }
        }
        ProtoStatement::SequentialBlock(body) => {
            for s in body {
                gather_bit_aware_inputs(s, out);
            }
        }
        _ => {}
    }
}

/// Diagnostic: compute strongly-connected components of the stmt-level
/// dataflow graph (stmt A → stmt B when A writes a variable B reads).
/// Returns (num_nontrivial_sccs, max_scc_size, total_stmts_in_sccs).
/// Enabled by VERYL_SCC_DIAG=1.
///
/// When VERYL_SCC_NARROW=1, uses the conservative base+last array
/// dependency encoding so that cycles formed only by array-element
/// overlap are filtered out — what remains is scalar comb cycles
/// that would be flagged by a logic synthesis tool.
///
/// Edges are bit-aware on both sides: a write to x[7:4] does not reach a
/// reader of x[3:0].  Without that, the elements of a PACKED array — which
/// share one `VarOffset` — turn any chain through them into a cycle.  Ranges
/// are used only where they are known precisely; everything else is full
/// width, which can leave a false SCC standing but never hides a real one.
fn compute_scc_stats(sorted: &[ProtoStatement]) -> (usize, usize, usize) {
    use daggy::petgraph::Graph;
    use daggy::petgraph::algo::tarjan_scc;

    let n = sorted.len();
    if n == 0 {
        return (0, 0, 0);
    }

    // Gather per-stmt I/O. Expanded by default (captures per-element
    // array deps); narrow mode uses base+last (what synthesis tools see).
    let narrow = std::env::var("VERYL_SCC_NARROW").is_ok();
    let fold = BigArrayFold::from_statements(sorted.iter());
    let mut stmt_inputs: Vec<Vec<VarOffset>> = Vec::with_capacity(n);
    let mut stmt_outputs: Vec<Vec<VarOffset>> = Vec::with_capacity(n);
    // offset -> the bits this statement is known to touch, unioned.  The
    // offset lists above stay the coverage authority: a range appears here
    // only where it is known precisely, and anything absent is full width.
    let mut read_bits: Vec<HashMap<VarOffset, BitRange>> = Vec::with_capacity(n);
    let mut write_bits: Vec<HashMap<VarOffset, BitRange>> = Vec::with_capacity(n);
    for s in sorted {
        let mut ins = vec![];
        let mut outs = vec![];
        if narrow {
            s.gather_variable_offsets(&mut ins, &mut outs);
        } else {
            s.gather_variable_offsets_expanded(&fold, &mut ins, &mut outs);
        }
        stmt_inputs.push(ins);
        stmt_outputs.push(outs);

        let mut bit_ins = vec![];
        gather_bit_aware_inputs(s, &mut bit_ins);
        read_bits.push(union_bit_ranges(bit_ins));
        let mut bit_outs = vec![];
        gather_bit_aware_outputs(s, &mut bit_outs);
        write_bits.push(union_bit_ranges(bit_outs));
    }

    // var → list of (writer stmt index, the bits it writes there).
    let mut writers: HashMap<VarOffset, Vec<(usize, BitRange)>> = HashMap::default();
    for (i, outs) in stmt_outputs.iter().enumerate() {
        for &off in outs {
            if off.is_ff() {
                continue;
            }
            let br = write_bits[i].get(&off).copied().flatten();
            writers.entry(off).or_default().push((i, br));
        }
    }

    let mut graph: Graph<usize, ()> = Graph::new();
    let nodes: Vec<_> = (0..n).map(|i| graph.add_node(i)).collect();
    let mut edge_set: HashSet<(usize, usize)> = HashSet::default();
    // A → B only when the bits A writes are bits B reads.  Elements of a
    // PACKED array share one `VarOffset`, so without the ranges a chain
    // through `a[0] -> a[1] -> a[2]` closes into a cycle that no bit
    // actually takes.
    for (reader, ins) in stmt_inputs.iter().enumerate() {
        for &off in ins {
            if off.is_ff() {
                continue;
            }
            let rbr = read_bits[reader].get(&off).copied().flatten();
            if let Some(ws) = writers.get(&off) {
                for &(w, wbr) in ws {
                    if w == reader {
                        continue;
                    }
                    if !ranges_overlap(wbr, rbr) {
                        continue;
                    }
                    if edge_set.insert((w, reader)) {
                        graph.add_edge(nodes[w], nodes[reader], ());
                    }
                }
            }
        }
    }

    let sccs = tarjan_scc(&graph);
    let mut nontrivial = 0usize;
    let mut max_size = 0usize;
    let mut total = 0usize;
    let mut size_hist: Vec<usize> = Vec::new();
    for scc in &sccs {
        if scc.len() > 1 {
            nontrivial += 1;
            total += scc.len();
            if scc.len() > max_size {
                max_size = scc.len();
            }
            size_hist.push(scc.len());
        }
    }
    size_hist.sort_unstable();
    size_hist.reverse();
    if nontrivial > 0 && std::env::var("VERYL_SCC_DIAG").is_ok() {
        let top: Vec<String> = size_hist.iter().take(10).map(|s| s.to_string()).collect();
        log::info!(
            "SCC stats: {} nontrivial SCCs, max={}, total_stmts_in_SCCs={}, top sizes=[{}]",
            nontrivial,
            max_size,
            total,
            top.join(", ")
        );
        // Position ranges of the largest SCCs to verify contiguity.
        let mut sccs_sorted = sccs.clone();
        sccs_sorted.sort_by_key(|scc| std::cmp::Reverse(scc.len()));
        for (i, scc) in sccs_sorted.iter().take(5).enumerate() {
            if scc.len() <= 1 {
                break;
            }
            let mut positions: Vec<usize> = scc.iter().map(|&idx| idx.index()).collect();
            positions.sort_unstable();
            let min_pos = positions[0];
            let max_pos = positions[positions.len() - 1];
            let range_span = max_pos - min_pos + 1;
            let density = scc.len() as f64 / range_span as f64;
            log::info!(
                "  SCC[{}]: size={}, position range=[{}..{}], span={}, density={:.2}",
                i,
                scc.len(),
                min_pos,
                max_pos,
                range_span,
                density
            );
        }

        // Count unique comb-output offsets written by the SCC stmts.
        // This tells us how narrow a snapshot/compare scope for
        // SCC-only convergence would be.
        let mut all_scc_outs: HashSet<VarOffset> = HashSet::default();
        for scc in &sccs {
            if scc.len() > 1 {
                for node in scc {
                    let idx = node.index();
                    for &off in &stmt_outputs[idx] {
                        if !off.is_ff() {
                            all_scc_outs.insert(off);
                        }
                    }
                }
            }
        }
        log::info!(
            "SCC comb outputs: {} unique offsets ({} stmts in SCCs)",
            all_scc_outs.len(),
            total
        );

        // Kind histogram + in/out offset histogram for the largest SCC.
        let largest = sccs_sorted.first().filter(|s| s.len() > 1);
        if let Some(scc) = largest {
            let mut kind_hist: HashMap<&'static str, usize> = HashMap::default();
            let mut out_counts: HashMap<VarOffset, usize> = HashMap::default();
            let mut in_counts: HashMap<VarOffset, usize> = HashMap::default();
            let mut source_hist: HashMap<String, usize> = HashMap::default();
            let mut line_samples: Vec<(String, u32)> = Vec::new();
            for node in scc {
                let idx = node.index();
                if let ProtoStatement::Assign(x) = &sorted[idx] {
                    let src = x.token.beg.source.to_string();
                    let line = x.token.beg.line;
                    *source_hist.entry(src.clone()).or_insert(0) += 1;
                    line_samples.push((src, line));
                }
            }
            let mut sources: Vec<_> = source_hist.into_iter().collect();
            sources.sort_by_key(|(_, c)| std::cmp::Reverse(*c));
            let src_str: Vec<String> = sources
                .iter()
                .take(15)
                .map(|(s, c)| format!("{}={}", s, c))
                .collect();
            log::info!("SCC[0] source file distribution: {}", src_str.join(", "));
            line_samples.sort();
            let uniq: Vec<String> = line_samples
                .iter()
                .take(10)
                .map(|(s, l)| format!("{}:{}", s, l))
                .collect();
            log::info!("SCC[0] first 10 (src:line): {:?}", uniq);

            for node in scc {
                let idx = node.index();
                let kind = match &sorted[idx] {
                    ProtoStatement::Assign(_) => "Assign",
                    ProtoStatement::AssignDynamic(_) => "AssignDynamic",
                    ProtoStatement::If(_) => "If",
                    ProtoStatement::Case(_) => "Case",
                    ProtoStatement::For(_) => "For",
                    ProtoStatement::Break => "Break",
                    ProtoStatement::SystemFunctionCall(_) => "SystemFunctionCall",
                    ProtoStatement::CompiledBlock(_) => "CompiledBlock",
                    ProtoStatement::SequentialBlock(_) => "SequentialBlock",
                    ProtoStatement::TbMethodCall { .. } => "TbMethodCall",
                    &ProtoStatement::HierAssign(_) => {
                        unreachable!("hierarchical assignment is resolved by resolve_hier_refs")
                    }
                    &ProtoStatement::HierEvents(_) => {
                        unreachable!("template events are expanded by expand_hier_events")
                    }
                };
                *kind_hist.entry(kind).or_insert(0) += 1;
                for &off in &stmt_outputs[idx] {
                    if !off.is_ff() {
                        *out_counts.entry(off).or_insert(0) += 1;
                    }
                }
                for &off in &stmt_inputs[idx] {
                    if !off.is_ff() {
                        *in_counts.entry(off).or_insert(0) += 1;
                    }
                }
            }
            let mut kinds: Vec<_> = kind_hist.into_iter().collect();
            kinds.sort_by_key(|(_, c)| std::cmp::Reverse(*c));
            let kstr: Vec<String> = kinds.iter().map(|(k, c)| format!("{}={}", k, c)).collect();
            log::info!("SCC[0] kind histogram: {}", kstr.join(", "));

            // Find offsets that are BOTH written and read many times within
            // the SCC — these are the "pivots" forming the cycles.
            let mut pivots: Vec<(VarOffset, usize, usize)> = out_counts
                .iter()
                .filter_map(|(&off, &wc)| in_counts.get(&off).map(|&rc| (off, wc, rc)))
                .collect();
            pivots.sort_by_key(|(_, wc, rc)| std::cmp::Reverse(wc * rc));
            log::info!("SCC[0] top pivots (offset, writers, readers):");
            for (off, wc, rc) in pivots.iter().take(10) {
                // Collect the bit ranges of writers to this offset within the SCC.
                let mut bit_writers: Vec<BitRange> = Vec::new();
                for node in scc {
                    let idx = node.index();
                    let mut outs: Vec<(VarOffset, BitRange)> = Vec::new();
                    gather_bit_aware_outputs(&sorted[idx], &mut outs);
                    for (w_off, br) in &outs {
                        if w_off == off {
                            bit_writers.push(*br);
                        }
                    }
                }
                let full_count = bit_writers.iter().filter(|b| b.is_none()).count();
                let partial_count = bit_writers.len() - full_count;
                let ranges: Vec<String> = bit_writers
                    .iter()
                    .filter_map(|b| b.map(|(hi, lo)| format!("[{}:{}]", hi, lo)))
                    .take(8)
                    .collect();
                log::info!(
                    "    {:?}: {} writers ({} full, {} partial), {} readers; partial ranges: {:?}",
                    off,
                    wc,
                    full_count,
                    partial_count,
                    rc,
                    ranges
                );
            }
        }
    }
    (nontrivial, max_size, total)
}

/// Build a map from comb VarOffset → human-readable variable path.
/// Walks ModuleVariableMeta recursively and records the offset of each
/// VariableElement's `current` slot together with the module hierarchy
/// prefix.
pub(crate) fn build_offset_path_map(meta: &ModuleVariableMeta) -> HashMap<VarOffset, String> {
    let mut map = HashMap::default();
    fn walk(meta: &ModuleVariableMeta, prefix: &str, out: &mut HashMap<VarOffset, String>) {
        let name = meta.qualified_name();
        let mod_prefix = if prefix.is_empty() {
            name.clone()
        } else {
            format!("{}.{}", prefix, name)
        };
        for var_meta in meta.variable_meta.values() {
            let var_name = var_meta
                .path
                .0
                .iter()
                .map(|v| v.to_string())
                .collect::<Vec<_>>()
                .join(".");
            for (i, element) in var_meta.elements.iter().enumerate() {
                let display = if var_meta.elements.len() > 1 {
                    format!("{}.{}[{}]", mod_prefix, var_name, i)
                } else {
                    format!("{}.{}", mod_prefix, var_name)
                };
                out.insert(element.current, display);
            }
        }
        for child in meta.children.iter() {
            walk(child, &mod_prefix, out);
        }
    }
    walk(meta, "", &mut map);
    map
}

/// Diagnostic: trace a concrete cycle in the largest SCC of the comb
/// dataflow graph and print it as a sequence of variable names.
/// Helps pinpoint the exact combinational loop in source.
fn trace_scc_cycles(sorted: &[ProtoStatement], meta: &ModuleVariableMeta) {
    use daggy::petgraph::Graph;
    use daggy::petgraph::algo::tarjan_scc;

    let n = sorted.len();
    if n == 0 {
        return;
    }

    let path_map = build_offset_path_map(meta);

    // Build stmt-level dataflow graph (same as compute_scc_stats).
    let mut stmt_inputs: Vec<Vec<VarOffset>> = Vec::with_capacity(n);
    let mut stmt_outputs: Vec<Vec<VarOffset>> = Vec::with_capacity(n);
    for s in sorted {
        let mut ins = vec![];
        let mut outs = vec![];
        s.gather_variable_offsets(&mut ins, &mut outs);
        stmt_inputs.push(ins);
        stmt_outputs.push(outs);
    }

    let mut writers: HashMap<VarOffset, Vec<usize>> = HashMap::default();
    for (i, outs) in stmt_outputs.iter().enumerate() {
        for &off in outs {
            if off.is_ff() {
                continue;
            }
            writers.entry(off).or_default().push(i);
        }
    }

    // adj[reader] = list of writer-stmt indices whose outputs the reader reads.
    // (Edge direction in trace: reader ← writer, but for cycle finding we
    // walk writer → reader.)
    let mut adj: Vec<Vec<(usize, VarOffset)>> = vec![vec![]; n];
    let mut graph: Graph<usize, ()> = Graph::new();
    let nodes: Vec<_> = (0..n).map(|i| graph.add_node(i)).collect();
    let mut edge_set: HashSet<(usize, usize)> = HashSet::default();
    for (reader, ins) in stmt_inputs.iter().enumerate() {
        for &off in ins {
            if off.is_ff() {
                continue;
            }
            if let Some(ws) = writers.get(&off) {
                for &w in ws {
                    if w != reader && edge_set.insert((w, reader)) {
                        graph.add_edge(nodes[w], nodes[reader], ());
                        adj[w].push((reader, off));
                    }
                }
            }
        }
    }

    let sccs = tarjan_scc(&graph);
    let mut sccs_sorted = sccs.clone();
    sccs_sorted.sort_by_key(|s| std::cmp::Reverse(s.len()));

    for (scc_idx, scc) in sccs_sorted.iter().enumerate() {
        if scc.len() <= 1 {
            break;
        }
        let member_set: HashSet<usize> = scc.iter().map(|n| n.index()).collect();

        // Find a concrete cycle: BFS from the first member, through
        // edges confined to the SCC, find shortest path back to start.
        let start = scc[0].index();
        let mut parent: HashMap<usize, (usize, VarOffset)> = HashMap::default();
        let mut queue: std::collections::VecDeque<usize> = Default::default();
        queue.push_back(start);
        let mut found_back_to_start = None;
        while let Some(u) = queue.pop_front() {
            for &(v, off) in &adj[u] {
                if !member_set.contains(&v) {
                    continue;
                }
                if v == start {
                    // Found cycle: start → ... → u → (off) → start
                    found_back_to_start = Some((u, off));
                    break;
                }
                if let std::collections::hash_map::Entry::Vacant(e) = parent.entry(v) {
                    e.insert((u, off));
                    queue.push_back(v);
                }
            }
            if found_back_to_start.is_some() {
                break;
            }
        }

        log::info!("SCC[{}] cycle trace (size={}):", scc_idx, scc.len());
        if let Some((last, last_off)) = found_back_to_start {
            // Rebuild path from start → last.
            let mut path: Vec<(usize, VarOffset)> = vec![(last, last_off)];
            let mut cur = last;
            while cur != start {
                if let Some(&(p, off)) = parent.get(&cur) {
                    path.push((p, off));
                    cur = p;
                } else {
                    break;
                }
            }
            path.reverse();
            let describe_offset = |off: VarOffset| -> String {
                path_map
                    .get(&off)
                    .cloned()
                    .unwrap_or_else(|| format!("{:?}", off))
            };
            let describe_stmt = |idx: usize| -> String {
                let (tok_beg, kind) = match &sorted[idx] {
                    ProtoStatement::Assign(x) => (Some(x.token.beg), "Assign"),
                    _ => (
                        None,
                        match &sorted[idx] {
                            ProtoStatement::If(_) => "If",
                            ProtoStatement::Case(_) => "Case",
                            ProtoStatement::AssignDynamic(_) => "AssignDynamic",
                            ProtoStatement::For(_) => "For",
                            ProtoStatement::SequentialBlock(_) => "SeqBlock",
                            ProtoStatement::CompiledBlock(_) => "CompiledBlock",
                            ProtoStatement::SystemFunctionCall(_) => "SysFn",
                            ProtoStatement::TbMethodCall { .. } => "TbCall",
                            ProtoStatement::Break => "Break",
                            _ => "?",
                        },
                    ),
                };
                if let Some(tok) = tok_beg {
                    let src = tok.source.to_string();
                    let file = src.rsplit('/').next().unwrap_or(&src);
                    format!("[{}] {}:{}", kind, file, tok.line)
                } else {
                    format!("[{}] #{}", kind, idx)
                }
            };
            log::info!("  start at stmt {} ({})", start, describe_stmt(start));
            for (stmt_idx, via_off) in &path {
                log::info!(
                    "    ── writes {} ──→ stmt {} ({})",
                    describe_offset(*via_off),
                    stmt_idx,
                    describe_stmt(*stmt_idx)
                );
            }
            log::info!(
                "    ── writes {} ──→ back to start",
                describe_offset(last_off)
            );
        } else {
            log::info!("  (no cycle found from start; graph error?)");
        }

        // Also list the top pivot variables by name.
        let mut out_counts: HashMap<VarOffset, usize> = HashMap::default();
        let mut in_counts: HashMap<VarOffset, usize> = HashMap::default();
        for &idx in &member_set {
            for &off in &stmt_outputs[idx] {
                if !off.is_ff() {
                    *out_counts.entry(off).or_insert(0) += 1;
                }
            }
            for &off in &stmt_inputs[idx] {
                if !off.is_ff() {
                    *in_counts.entry(off).or_insert(0) += 1;
                }
            }
        }
        let mut pivots: Vec<(VarOffset, usize, usize)> = out_counts
            .iter()
            .filter_map(|(&off, &wc)| in_counts.get(&off).map(|&rc| (off, wc, rc)))
            .collect();
        pivots.sort_by_key(|(_, wc, rc)| std::cmp::Reverse(wc * rc));
        log::info!("  top pivot variables (by writers × readers):");
        for (off, wc, rc) in pivots.iter().take(10) {
            let name = path_map
                .get(off)
                .cloned()
                .unwrap_or_else(|| format!("{:?}", off));
            log::info!("    {}: {} writers, {} readers", name, wc, rc);
        }

        if scc_idx >= 3 {
            break; // Print at most a few SCCs.
        }
    }
}

/// Does `new_of` keep every overlapping (reader, writer) pair pointing the
/// same way?  Stronger than `compute_required_passes`' metric -- it skips that
/// metric's `covered` shortcut -- so passing it carries an exact hint.
fn preserves_edge_directions(sorted: &[ProtoStatement], new_of: &[usize]) -> bool {
    let accesses = AccessOffsets::collect(sorted);
    let mut interior = vec![];
    let mut writer_ranges: HashMap<VarOffset, Vec<(usize, BitRange)>> = HashMap::default();
    for (pos, stmt) in sorted.iter().enumerate() {
        let mut outs = vec![];
        gather_bit_aware_outputs(stmt, &mut outs);
        accesses.interior_writes(stmt, &mut interior);
        outs.extend(interior.drain(..).map(|off| (off, None)));
        for (key, br) in outs {
            writer_ranges.entry(key).or_default().push((pos, br));
        }
    }
    let mut ins = vec![];
    let mut outs = vec![];
    let mut reads = vec![];
    let mut output_set: HashSet<VarOffset> = HashSet::default();
    for (pos, stmt) in sorted.iter().enumerate() {
        ins.clear();
        outs.clear();
        stmt.gather_variable_offsets(&mut ins, &mut outs);
        accesses.interior_writes(stmt, &mut outs);
        output_set.clear();
        output_set.extend(outs.iter().cloned());
        reads.clear();
        stmt.gather_reads_with_ranges(&mut reads);
        accesses.interior_reads(stmt, &mut interior);
        reads.extend(interior.drain(..).map(|off| (off, None)));
        for (key, rr) in &reads {
            if output_set.contains(key) {
                continue;
            }
            let Some(wranges) = writer_ranges.get(key) else {
                continue;
            };
            for (writer_pos, wr) in wranges {
                if *writer_pos == pos || !ranges_overlap(*wr, *rr) {
                    continue;
                }
                if (*writer_pos < pos) != (new_of[*writer_pos] < new_of[pos]) {
                    if std::env::var("VERYL_PASS_DIAG").is_ok() {
                        log::info!(
                            "pass_diag: reorder moved a dataflow edge: writer #{writer_pos} -> #{} , reader #{pos} -> #{} on {key:?}",
                            new_of[*writer_pos],
                            new_of[pos]
                        );
                    }
                    return false;
                }
            }
        }
    }
    true
}

/// A comb list that settles in more than one pass is rejected unless the
/// configuration allows it: a synthesisable design always has a one-pass
/// order, so the extra passes mean the analysis failed somewhere.
fn check_multi_pass(
    context: &Context,
    src: &air::Module,
    multi: &comb_pipeline_cache::MultiPass,
    passes: usize,
) -> Result<(), SimulatorError> {
    if context.config.allow_multi_pass {
        if multi.linearized {
            log::warn!(
                "module \"{}\" was ordered but settles in {passes} passes, a simulator bug. \
                 Re-run with VERYL_PASS_DIAG=1 to see the backward edges.",
                src.name
            );
        } else {
            log::warn!(
                "module \"{}\" settles in {passes} passes: no one-pass order was found. \
                 Re-run with VERYL_PASS_DIAG=1 to see the backward edges.",
                src.name
            );
        }
        return Ok(());
    }
    if multi.linearized {
        return Err(SimulatorError::UnprovenPassCount {
            module_name: src.name.to_string(),
            passes,
        });
    }
    let (trigger, rest) = match multi.participants.split_first() {
        Some((first, rest)) => (*first, rest),
        None => (src.token, &[][..]),
    };
    Err(SimulatorError::unordered_combinational_logic(
        &trigger, rest,
    ))
}

/// The writer-to-reader edges [`compute_required_passes`] counts between the
/// statements of a sorted comb list, stored per reader (`in_edges[reader]`
/// lists its writers), plus the write maps the pass diagnostics use.
struct PassEdges {
    in_edges: Vec<Vec<usize>>,
    writer_ranges: HashMap<VarOffset, Vec<(usize, BitRange)>>,
    full_writers: HashMap<VarOffset, Vec<usize>>,
}

fn pass_edges(sorted: &[ProtoStatement]) -> PassEdges {
    // The sort binds the middle elements of runtime-indexed accesses, so the
    // count it is checked against has to see them too. See `AccessOffsets`.
    let accesses = AccessOffsets::collect(sorted);
    let mut interior = vec![];
    let mut writer_ranges: HashMap<VarOffset, Vec<(usize, BitRange)>> = HashMap::default();
    let mut full_writers: HashMap<VarOffset, Vec<usize>> = HashMap::default();
    for (pos, stmt) in sorted.iter().enumerate() {
        let mut outs = vec![];
        gather_bit_aware_outputs(stmt, &mut outs);
        interior.clear();
        accesses.interior_writes(stmt, &mut interior);
        outs.extend(interior.iter().map(|off| (*off, None)));
        for (key, br) in outs {
            writer_ranges.entry(key).or_default().push((pos, br));
        }
        if let ProtoStatement::Assign(a) = stmt
            && a.select.is_none()
            && a.dynamic_select.is_none()
        {
            full_writers.entry(a.dst).or_default().push(pos);
        }
    }

    // Statement dataflow edges writer→reader.  Self-references and
    // non-overlapping writers are skipped; a BACKWARD edge is also dropped
    // when an unconditional full-width write earlier in the pass already
    // produced the value (the read is stable on re-execution).  Forward
    // edges stay: the read inherits whatever extra passes its producer
    // needs.
    let mut in_edges: Vec<Vec<usize>> = vec![Vec::new(); sorted.len()];
    {
        let mut edge_set: HashSet<(usize, usize)> = HashSet::default();
        let mut ins = vec![];
        let mut outs = vec![];
        let mut reads = vec![];
        let mut output_set: HashSet<VarOffset> = HashSet::default();
        for (pos, stmt) in sorted.iter().enumerate() {
            ins.clear();
            outs.clear();
            stmt.gather_variable_offsets(&mut ins, &mut outs);
            accesses.interior_writes(stmt, &mut outs);
            output_set.clear();
            output_set.extend(outs.iter().cloned());
            reads.clear();
            stmt.gather_reads_with_ranges(&mut reads);
            interior.clear();
            accesses.interior_reads(stmt, &mut interior);
            reads.extend(interior.iter().map(|off| (*off, None)));

            for (key, rr) in &reads {
                if output_set.contains(key) {
                    continue;
                }
                let covered = full_writers
                    .get(key)
                    .is_some_and(|fw| fw.first().is_some_and(|&f| f < pos));
                if let Some(wranges) = writer_ranges.get(key) {
                    for (writer_pos, wr) in wranges {
                        if *writer_pos == pos
                            || (covered && *writer_pos > pos)
                            || !ranges_overlap(*wr, *rr)
                        {
                            continue;
                        }
                        if edge_set.insert((*writer_pos, pos)) {
                            in_edges[pos].push(*writer_pos);
                        }
                    }
                }
            }
        }
    }

    PassEdges {
        in_edges,
        writer_ranges,
        full_writers,
    }
}

/// Tokens of the statements on a backward edge, each once in program order:
/// what a pass count above one is made of.
fn backward_edge_tokens(sorted: &[ProtoStatement]) -> Vec<veryl_parser::token_range::TokenRange> {
    use veryl_parser::token_range::TokenRange;
    let edges = pass_edges(sorted);
    let mut on_edge = vec![false; sorted.len()];
    for (r, writers) in edges.in_edges.iter().enumerate() {
        for &w in writers {
            if w > r {
                on_edge[w] = true;
                on_edge[r] = true;
            }
        }
    }
    let mut tokens: Vec<TokenRange> = sorted
        .iter()
        .zip(&on_edge)
        .filter(|(_, on)| **on)
        .filter_map(|(s, _)| s.token())
        .filter(|t| *t != TokenRange::default())
        .collect();
    tokens.sort_by_key(|t| (t.beg.source, t.beg.pos, t.end.pos));
    tokens.dedup_by_key(|t| (t.beg.source, t.beg.pos, t.end.pos));
    // A large design can put thousands of statements on backward edges; a
    // diagnostic naming that many helps no one.
    tokens.truncate(MAX_REPORTED_PARTICIPANTS);
    tokens
}

const MAX_REPORTED_PARTICIPANTS: usize = 16;

/// Number of eval_comb passes needed for the comb list to converge.
///
/// A backward dataflow edge (a statement reads a value written later in
/// the sorted order) costs one extra pass; the result is the longest
/// backward-edge chain + 1 over the statement dependency graph.
pub(crate) fn compute_required_passes(scope: &str, sorted: &[ProtoStatement]) -> usize {
    use daggy::petgraph::Graph;
    use daggy::petgraph::algo::tarjan_scc;

    let n = sorted.len();
    if n == 0 {
        return 1;
    }

    if std::env::var("VERYL_SCC_DIAG").is_ok() {
        compute_scc_stats(sorted);
    }

    let PassEdges {
        in_edges,
        writer_ranges,
        full_writers,
    } = pass_edges(sorted);
    let mut graph: Graph<usize, ()> = Graph::new();
    let nodes: Vec<_> = (0..n).map(|i| graph.add_node(i)).collect();
    for (r, writers) in in_edges.iter().enumerate() {
        for &w in writers {
            graph.add_edge(nodes[w], nodes[r], ());
        }
    }

    // Delay D[stmt] = extra eval passes before its value settles: forward
    // in-edges cost 0, backward 1, and delay flows THROUGH forward edges
    // (a backward→forward→backward chain is depth 2, not 1).  Propagate
    // over the SCC condensation (tarjan_scc yields reverse topological
    // order, so the reversed walk visits writers first); within a
    // non-trivial SCC, seed from cross-SCC edges and scan backward edges
    // highest-position-first (positions strictly decrease along a backward
    // chain, so it terminates; intra-SCC forward hops stay uncounted).
    let sccs = tarjan_scc(&graph);
    let mut delay = vec![0usize; n];
    let mut members: HashSet<usize> = HashSet::default();
    let mut positions: Vec<usize> = Vec::new();
    for scc in sccs.iter().rev() {
        // Singleton SCCs (the common, acyclic case) stay allocation-free.
        if let [node] = scc.as_slice() {
            let r = node.index();
            let mut d = 0usize;
            for &w in &in_edges[r] {
                d = d.max(delay[w] + usize::from(w > r));
            }
            delay[r] = d;
            continue;
        }
        members.clear();
        members.extend(scc.iter().map(|nx| nx.index()));
        positions.clear();
        positions.extend(scc.iter().map(|nx| nx.index()));
        positions.sort_unstable();
        // Cross-SCC seeds.
        for &r in &positions {
            let mut d = 0usize;
            for &w in &in_edges[r] {
                if members.contains(&w) {
                    continue;
                }
                d = d.max(delay[w] + usize::from(w > r));
            }
            delay[r] = d;
        }
        // Intra-SCC backward chains, highest position first.
        for idx in (0..positions.len()).rev() {
            let r = positions[idx];
            for &w in &in_edges[r] {
                if members.contains(&w) && w > r {
                    delay[r] = delay[r].max(delay[w] + 1);
                }
            }
        }
    }

    let max_delay = delay.iter().copied().max().unwrap_or(0);
    // +1 safety margin when any backward chain exists: intra-SCC forward
    // hops stay uncounted (a terminating approximation, measured one pass
    // short on a real design), and no tight static bound exists for
    // value-dependent false-SCC convergence.  VERYL_MIN_PASSES_OVERRIDE is
    // the escape hatch on the per-chunk settle path.
    let passes = if max_delay == 0 { 1 } else { max_delay + 2 };
    if passes > 1 {
        log::debug!(
            "compute_required_passes ({scope}): {} passes needed ({} stmts, {} backward edge chain depth)",
            passes,
            n,
            max_delay
        );
    }
    if passes > 1 && std::env::var("VERYL_PASS_DIAG").is_ok() {
        dump_backward_edge_chain(
            sorted,
            &delay,
            &in_edges,
            &writer_ranges,
            &full_writers,
            max_delay,
        );
    }
    // SCC iteration depth is computed only as a diagnostic — `passes`
    // returned above uses DAG depth alone.  Counting backward edges into
    // the pass total would penalise every `settle_comb` call on designs
    // with false SCCs (e.g. multi-driver array writes the IR can't
    // disambiguate), and the regression is severe for large-memory
    // designs where each extra full pass walks every comb byte.
    if std::env::var("VERYL_SCC_DIAG").is_ok() {
        let scc_depth = compute_scc_iteration_depth(sorted);
        log::info!("  (diagnostic) SCC iteration depth: {}", scc_depth);
    }
    passes
}

/// `VERYL_PASS_DIAG=1` diagnostic: aggregate backward-edge stats
/// (classified by whether the reader also has a PRIOR writer of the same
/// var — sequential reassignment vs a read-before-producer the sort
/// failed to order) plus one max-delay chain walk.
fn dump_backward_edge_chain(
    sorted: &[ProtoStatement],
    delay: &[usize],
    in_edges: &[Vec<usize>],
    writer_ranges: &HashMap<VarOffset, Vec<(usize, BitRange)>>,
    full_writers: &HashMap<VarOffset, Vec<usize>>,
    max_delay: usize,
) {
    let covered_by_prior_full = |key: &VarOffset, pos: usize| -> bool {
        full_writers
            .get(key)
            .is_some_and(|fw| fw.first().is_some_and(|&f| f < pos))
    };
    // Latest writer past `pos` whose range overlaps the read.
    let later_writer = |key: &VarOffset, rr: BitRange, pos: usize| -> Option<usize> {
        writer_ranges.get(key).and_then(|ws| {
            ws.iter()
                .rev()
                .take_while(|(p, _)| *p > pos)
                .find(|(_, wr)| ranges_overlap(*wr, rr))
                .map(|(p, _)| *p)
        })
    };
    let n = sorted.len();
    let mut stmt_reads: Vec<Vec<(VarOffset, BitRange)>> = Vec::with_capacity(n);
    let mut stmt_outputs: Vec<Vec<VarOffset>> = Vec::with_capacity(n);
    for s in sorted {
        let mut ins = vec![];
        let mut outs = vec![];
        s.gather_variable_offsets(&mut ins, &mut outs);
        stmt_outputs.push(outs);
        let mut reads = vec![];
        s.gather_reads_with_ranges(&mut reads);
        stmt_reads.push(reads);
    }

    let describe_stmt = |idx: usize| -> String {
        let (tok_beg, kind) = match &sorted[idx] {
            ProtoStatement::Assign(x) => (Some(x.token.beg), "Assign"),
            _ => (
                None,
                match &sorted[idx] {
                    ProtoStatement::If(_) => "If",
                    ProtoStatement::Case(_) => "Case",
                    ProtoStatement::AssignDynamic(_) => "AssignDynamic",
                    ProtoStatement::For(_) => "For",
                    ProtoStatement::SequentialBlock(_) => "SeqBlock",
                    ProtoStatement::CompiledBlock(_) => "CompiledBlock",
                    ProtoStatement::SystemFunctionCall(_) => "SysFn",
                    ProtoStatement::TbMethodCall { .. } => "TbCall",
                    _ => "?",
                },
            ),
        };
        if let Some(tok) = tok_beg {
            let src = tok.source.to_string();
            let file = src.rsplit('/').next().unwrap_or(&src);
            format!("#{idx} [{kind}] {file}:{}", tok.line)
        } else {
            format!("#{idx} [{kind}]")
        }
    };

    // Aggregate: classify every backward edge.
    let mut total = 0usize;
    let mut with_prior = 0usize;
    // The read-before-producer ones by name: those are the class a schedule is
    // supposed to have none of, and a count alone does not say where they are.
    let mut without_prior: Vec<String> = Vec::new();
    for (pos, reads) in stmt_reads.iter().enumerate() {
        let output_set: HashSet<VarOffset> = stmt_outputs[pos].iter().cloned().collect();
        for (key, rr) in reads {
            if output_set.contains(key) || covered_by_prior_full(key, pos) {
                continue;
            }
            if let Some(w) = later_writer(key, *rr, pos) {
                total += 1;
                if writer_ranges[key].iter().any(|(w, _)| *w < pos) {
                    with_prior += 1;
                } else if without_prior.len() < 4 {
                    without_prior.push(format!(
                        "{} reads {key:?}{rr:?} <- {}",
                        describe_stmt(pos),
                        describe_stmt(w)
                    ));
                }
            }
        }
    }
    log::info!(
        "pass_diag: {} backward edges total, {} with a prior writer (reassignment), {} without",
        total,
        with_prior,
        total - with_prior
    );
    for e in &without_prior {
        log::info!("pass_diag:   read before its producer: {e}");
    }

    // Walk one max-delay chain over the metric's own edges: pick an
    // in-edge whose writer accounts for the current delay (a backward hop
    // costs one pass, a forward hop inherits).  Step-bounded — forward
    // sub-chains can be arbitrarily long.
    let Some(mut pos) = (0..n).find(|&p| delay[p] == max_delay) else {
        return;
    };
    log::info!("pass_diag: longest chain (depth {max_delay}):");
    for _ in 0..64 {
        if delay[pos] == 0 {
            break;
        }
        let Some(&w) = in_edges[pos]
            .iter()
            .find(|&&w| delay[w] + usize::from(w > pos) == delay[pos])
        else {
            log::info!("  (chain broken at {})", describe_stmt(pos));
            return;
        };
        if w > pos {
            log::info!(
                "  {} (delay {}) <- written later by {} (delay {})",
                describe_stmt(pos),
                delay[pos],
                describe_stmt(w),
                delay[w],
            );
        } else {
            log::info!(
                "  {} (delay {}) <- forward from {}",
                describe_stmt(pos),
                delay[pos],
                describe_stmt(w),
            );
        }
        pos = w;
    }
    log::info!("  chain tail: {}", describe_stmt(pos));
}

/// Compute the max backward-edge chain depth inside any non-trivial SCC
/// of the comb dataflow graph. Returns 0 if no non-trivial SCCs exist.
///
/// Intuition: within an SCC, some edges must run "backward" in any topo
/// order (that's what makes it an SCC). The longest chain of such
/// backward edges is how many extra full passes the design needs to
/// settle the cycle.
fn compute_scc_iteration_depth(sorted: &[ProtoStatement]) -> usize {
    use daggy::petgraph::Graph;
    use daggy::petgraph::algo::tarjan_scc;

    let n = sorted.len();
    if n == 0 {
        return 0;
    }

    let fold = BigArrayFold::from_statements(sorted.iter());
    let mut stmt_inputs: Vec<Vec<VarOffset>> = Vec::with_capacity(n);
    let mut stmt_outputs: Vec<Vec<VarOffset>> = Vec::with_capacity(n);
    for s in sorted {
        let mut ins = vec![];
        let mut outs = vec![];
        s.gather_variable_offsets_expanded(&fold, &mut ins, &mut outs);
        stmt_inputs.push(ins);
        stmt_outputs.push(outs);
    }

    // Build stmt-level DAG edges (comb writer → comb reader) and find
    // SCCs.
    let mut writers: HashMap<VarOffset, Vec<usize>> = HashMap::default();
    for (i, outs) in stmt_outputs.iter().enumerate() {
        for &off in outs {
            if !off.is_ff() {
                writers.entry(off).or_default().push(i);
            }
        }
    }

    let mut graph: Graph<usize, ()> = Graph::new();
    let nodes: Vec<_> = (0..n).map(|i| graph.add_node(i)).collect();
    let mut edge_set: HashSet<(usize, usize)> = HashSet::default();
    for (reader, ins) in stmt_inputs.iter().enumerate() {
        for &off in ins {
            if off.is_ff() {
                continue;
            }
            if let Some(ws) = writers.get(&off) {
                for &w in ws {
                    if w != reader && edge_set.insert((w, reader)) {
                        graph.add_edge(nodes[w], nodes[reader], ());
                    }
                }
            }
        }
    }

    let sccs = tarjan_scc(&graph);
    let mut max_depth = 0usize;

    for scc in &sccs {
        if scc.len() <= 1 {
            continue;
        }
        // SCC members and their original positions.
        let member_positions: Vec<usize> = scc.iter().map(|&idx| idx.index()).collect();
        let mut member_set: HashSet<usize> = HashSet::default();
        for &p in &member_positions {
            member_set.insert(p);
        }

        // Within the SCC subgraph (restricted to members and their
        // edges), compute backward-chain depth using the same algorithm
        // as the DAG case. Use original sorted position as the topo
        // order — this is a topo order of the whole graph but may
        // include many "backward" edges inside the SCC (which is
        // expected; that's what iteration resolves).
        let mut sorted_positions = member_positions.clone();
        sorted_positions.sort_unstable();

        // Build a writer map restricted to SCC members.
        let mut scc_writers: HashMap<VarOffset, Vec<usize>> = HashMap::default();
        for &p in &sorted_positions {
            for &off in &stmt_outputs[p] {
                if !off.is_ff() {
                    scc_writers.entry(off).or_default().push(p);
                }
            }
        }

        // Map original position → internal order (0, 1, 2, ...).
        let mut pos_to_ord: HashMap<usize, usize> = HashMap::default();
        for (ord, &p) in sorted_positions.iter().enumerate() {
            pos_to_ord.insert(p, ord);
        }

        let scc_n = sorted_positions.len();
        let mut delay = vec![0usize; scc_n];
        // Reverse scan by internal order.
        for ord in (0..scc_n).rev() {
            let p = sorted_positions[ord];
            let output_set: HashSet<VarOffset> = stmt_outputs[p].iter().cloned().collect();
            for key in &stmt_inputs[p] {
                if output_set.contains(key) {
                    continue;
                }
                if let Some(ws) = scc_writers.get(key) {
                    // A backward edge exists if any writer's internal
                    // order is strictly greater than this stmt's order.
                    for &wp in ws {
                        if wp == p {
                            continue;
                        }
                        if !member_set.contains(&wp) {
                            continue;
                        }
                        if let Some(&wo) = pos_to_ord.get(&wp)
                            && wo > ord
                        {
                            delay[ord] = delay[ord].max(delay[wo] + 1);
                        }
                    }
                }
            }
        }

        // Add 1 for the safety of propagation through the cycle head:
        // the reverse-scan counts "backward edges along longest path"
        // but the cycle head needs one extra iteration for its own
        // stale-input read to settle.  Empirically a real design needed
        // K_runtime = 4 where the marginless algo returns 3.
        let scc_max = delay.iter().copied().max().unwrap_or(0) + 1;
        if scc_max > max_depth {
            max_depth = scc_max;
        }
    }

    max_depth
}

/// Compute dependency levels for sorted ProtoStatements and reorder within
/// each level so that CompiledBlocks with the same func pointer are adjacent.
/// This enables batching of same-function JIT calls.
pub(crate) fn reorder_by_level(sorted: Vec<ProtoStatement>) -> Vec<ProtoStatement> {
    // Level = max(var_level[input]) + 1. For CBs, use all offsets
    // (including FF) since gather_variable_offsets filters FF for DAG.
    let mut var_level: HashMap<VarOffset, usize> = HashMap::default();
    // WAR/WAW guard: last level at which each comb var was read or written. A
    // re-writer must land strictly ABOVE it; otherwise pure-RAW leveling hoists
    // the re-write (`x=b`, reads only `b`) ahead of a reader of the old value
    // (`y=x`), re-introducing the reorder analyze_dependency just fixed. FF
    // offsets are excluded: written at event time, not the comb settle.
    let mut var_last_use: HashMap<VarOffset, usize> = HashMap::default();
    let mut levels: Vec<usize> = Vec::with_capacity(sorted.len());

    // The sort this pass reorders binds a runtime-indexed access to the other
    // accesses of its interior elements; leveling has to see the same edges
    // or it hoists the reader straight back above the write. See
    // `AccessOffsets`.
    let accesses = AccessOffsets::collect(&sorted);

    for stmt in &sorted {
        let mut inputs = vec![];
        let mut outputs = vec![];
        match stmt {
            ProtoStatement::CompiledBlock(x) => {
                if !x.stmt_deps.is_empty() {
                    for (ins, outs) in x.stmt_deps.iter() {
                        inputs.extend_from_slice(ins);
                        outputs.extend_from_slice(outs);
                    }
                } else {
                    inputs.extend_from_slice(&x.input_offsets);
                    outputs.extend_from_slice(&x.output_offsets);
                }
            }
            _ => {
                stmt.gather_variable_offsets(&mut inputs, &mut outputs);
            }
        }
        accesses.interior_writes(stmt, &mut outputs);
        accesses.interior_reads(stmt, &mut inputs);

        let raw_level = inputs
            .iter()
            .filter_map(|key| var_level.get(key))
            .copied()
            .max()
            .map(|l| l + 1)
            .unwrap_or(0);
        let hazard_level = outputs
            .iter()
            .filter(|key| !key.is_ff())
            .filter_map(|key| var_last_use.get(key))
            .copied()
            .max()
            .map(|l| l + 1)
            .unwrap_or(0);
        let level = raw_level.max(hazard_level);

        for key in &outputs {
            let e = var_level.entry(*key).or_insert(0);
            if level > *e {
                *e = level;
            }
            if !key.is_ff() {
                let u = var_last_use.entry(*key).or_insert(level);
                if level > *u {
                    *u = level;
                }
            }
        }
        // A read marks the var as used at this level so a LATER writer (WAR)
        // is ordered after it.
        for key in &inputs {
            if !key.is_ff() {
                let u = var_last_use.entry(*key).or_insert(level);
                if level > *u {
                    *u = level;
                }
            }
        }

        levels.push(level);
    }

    // Group statements by level
    let max_level = levels.iter().copied().max().unwrap_or(0);
    let mut groups: Vec<Vec<ProtoStatement>> = vec![vec![]; max_level + 1];
    for (stmt, level) in sorted.into_iter().zip(levels) {
        groups[level].push(stmt);
    }

    // Within each level, topological sort by actual variable dependencies.
    for group in groups.iter_mut() {
        if group.len() <= 1 {
            continue;
        }
        *group = topo_sort_within_level(std::mem::take(group));
    }

    groups.into_iter().flatten().collect()
}

/// Local topological sort within a single level group.
///
/// Builds RAW dependency edges among the statements in this group and
/// performs a stable Kahn's-algorithm sort.  Statements with no intra-group
/// dependencies retain their original order (stable).  On cycle detection
/// the original order is preserved as a safe fallback.
fn topo_sort_within_level(stmts: Vec<ProtoStatement>) -> Vec<ProtoStatement> {
    let n = stmts.len();

    // Type priority for tie-breaking: CBs before Assigns when unordered.
    let type_priority: Vec<u8> = stmts
        .iter()
        .map(|s| match s {
            ProtoStatement::CompiledBlock(_) => 0,
            ProtoStatement::Assign(_) => 1,
            ProtoStatement::AssignDynamic(_) => 2,
            ProtoStatement::If(_) => 3,
            ProtoStatement::SequentialBlock(_) => 1,
            _ => 4,
        })
        .collect();

    let mut stmt_inputs: Vec<Vec<VarOffset>> = Vec::with_capacity(n);
    let mut stmt_outputs: Vec<Vec<VarOffset>> = Vec::with_capacity(n);
    for s in &stmts {
        let mut ins = vec![];
        let mut outs = vec![];
        s.gather_variable_offsets(&mut ins, &mut outs);
        stmt_inputs.push(ins);
        stmt_outputs.push(outs);
    }

    let mut var_writers: HashMap<VarOffset, Vec<usize>> = HashMap::default();
    for (i, outs) in stmt_outputs.iter().enumerate() {
        for key in outs {
            var_writers.entry(*key).or_default().push(i);
        }
    }

    // RAW edges: writer → reader (skip self-edges).
    let mut adj: Vec<HashSet<usize>> = vec![HashSet::default(); n];
    let mut in_degree = vec![0usize; n];
    for (reader, ins) in stmt_inputs.iter().enumerate() {
        for key in ins {
            if let Some(writers) = var_writers.get(key) {
                for &writer in writers {
                    if writer == reader {
                        continue; // skip self-edge
                    }
                    if adj[writer].insert(reader) {
                        in_degree[reader] += 1;
                    }
                }
            }
        }
    }

    // Kahn's with BTreeSet<(priority, index)> for stable tie-breaking.
    let mut queue: std::collections::BTreeSet<(u8, usize)> = std::collections::BTreeSet::new();
    for i in 0..n {
        if in_degree[i] == 0 {
            queue.insert((type_priority[i], i));
        }
    }

    let mut order: Vec<usize> = Vec::with_capacity(n);
    while let Some(&key) = queue.iter().next() {
        queue.remove(&key);
        let idx = key.1;
        order.push(idx);
        for &next in &adj[idx] {
            in_degree[next] -= 1;
            if in_degree[next] == 0 {
                queue.insert((type_priority[next], next));
            }
        }
    }

    if order.len() != n {
        let mut result = stmts;
        result.sort_by_key(|s| match s {
            ProtoStatement::CompiledBlock(_) => 0,
            ProtoStatement::Assign(_) => 1,
            ProtoStatement::AssignDynamic(_) => 2,
            ProtoStatement::If(_) => 3,
            ProtoStatement::SequentialBlock(_) => 1,
            _ => 4,
        });
        return result;
    }

    let mut sorted = stmts;
    permute_in_place(&mut sorted, &order);
    sorted
}

/// Cond-hoist transform.  See call site for rationale.  Walks `stmts`, and for
/// every top-level `If` whose cond is jittable but whose body contains a
/// non-jittable stmt (e.g. `$display`/`$write`), allocates a comb byte and
/// rewrites to `[Assign(temp = cond), If(temp, body)]`.  The Assign joins the
/// JIT chunk; the If stays interpreted but its cond is now a single byte load.
#[cfg(not(target_family = "wasm"))]
fn cond_hoist_transform(stmts: &mut Vec<ProtoStatement>, context: &mut Context) {
    use crate::ir::expression::ExpressionContext;
    use crate::ir::expression::ProtoExpression as PE;
    use crate::ir::native_bytes;
    use crate::ir::statement::{ProtoAssignStatement, ProtoIfStatement};
    use veryl_parser::token_range::TokenRange;
    let verbose = std::env::var("VERYL_COND_HOIST_VERBOSE").ok().as_deref() == Some("1");
    let mut hoisted = 0usize;
    let mut skipped_cond_nonjit = 0usize;
    let mut skipped_body_jit = 0usize;
    let original = std::mem::take(stmts);
    let mut result: Vec<ProtoStatement> = Vec::with_capacity(original.len() * 2);
    for stmt in original {
        match stmt {
            ProtoStatement::If(if_stmt) => {
                let body_jit = if_stmt.true_side.iter().all(|s| s.can_build_binary())
                    && if_stmt.false_side.iter().all(|s| s.can_build_binary());
                // The temp holds one bit, so a wider condition would lose the rest.
                let cond_jit = match &if_stmt.cond {
                    Some(c) => c.width() == 1 && c.can_build_binary(),
                    None => false,
                };
                if !cond_jit {
                    skipped_cond_nonjit += 1;
                    result.push(ProtoStatement::If(if_stmt));
                    continue;
                }
                if body_jit {
                    skipped_body_jit += 1;
                    result.push(ProtoStatement::If(if_stmt));
                    continue;
                }
                // Hoist: allocate a comb temp and split into Assign + If.
                let cond_expr = if_stmt.cond.clone().unwrap();
                let nb = native_bytes(1);
                let temp_offset = context.comb_total_bytes as isize;
                context.comb_total_bytes += value_size(nb, context.config.use_4state);
                let temp_off = VarOffset::Comb(temp_offset);
                let ctx = ExpressionContext {
                    width: 1,
                    signed: false,
                };
                let assign = ProtoStatement::Assign(ProtoAssignStatement {
                    dst: temp_off,
                    dst_width: 1,
                    select: None,
                    dynamic_select: None,
                    rhs_select: None,
                    expr: cond_expr,
                    dst_ff_current_offset: 0,
                    comb_direct: false,
                    token: TokenRange::default(),
                });
                let new_cond = PE::Variable {
                    var_offset: temp_off,
                    select: None,
                    dynamic_select: None,
                    width: 1,
                    var_full_width: 1,
                    expr_context: ctx,
                };
                let new_if = ProtoStatement::If(ProtoIfStatement {
                    cond: Some(new_cond),
                    true_side: if_stmt.true_side,
                    false_side: if_stmt.false_side,
                });
                result.push(assign);
                result.push(new_if);
                hoisted += 1;
            }
            other => result.push(other),
        }
    }
    *stmts = result;
    if verbose && hoisted > 0 {
        eprintln!(
            "[CondHoist] hoisted={hoisted} skipped_cond_nonjit={skipped_cond_nonjit} \
             skipped_body_jit={skipped_body_jit}"
        );
    }
}

/// Merge consecutive Compiled statements with the same artifact into CompiledBatch.
fn batch_compiled_statements(stmts: Vec<Statement>) -> Vec<Statement> {
    let mut result: Vec<Statement> = Vec::with_capacity(stmts.len());

    for stmt in stmts {
        match stmt {
            Statement::Compiled(c) => match result.last_mut() {
                Some(Statement::CompiledBatch(batch))
                    if Arc::ptr_eq(&batch.artifact, &c.artifact) =>
                {
                    batch.args.push((c.ff, c.comb, c.ff_delta));
                }
                Some(Statement::Compiled(prev)) if Arc::ptr_eq(&prev.artifact, &c.artifact) => {
                    let batch = CompiledBatchStmt {
                        artifact: Arc::clone(&prev.artifact),
                        log_buf: prev.log_buf,
                        args: vec![
                            (prev.ff, prev.comb, prev.ff_delta),
                            (c.ff, c.comb, c.ff_delta),
                        ],
                    };
                    *result.last_mut().unwrap() = Statement::CompiledBatch(batch);
                }
                _ => {
                    result.push(Statement::Compiled(c));
                }
            },
            other => result.push(other),
        }
    }

    result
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
    let mut changed = false;
    for function in functions.values_mut() {
        for body in &mut function.functions {
            changed |= veryl_analyzer::ir::peel::lower_constant_loop_body(
                analyzer_context,
                &mut body.statements,
                usize::MAX,
                false,
                true,
            );
        }
    }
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

impl Conv<&air::Module> for ProtoModule {
    fn conv(context: &mut Context, src: &air::Module) -> Result<Self, SimulatorError> {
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

        if ff_cacheline_pad_enabled() {
            let aligned = align_up_64(context.ff_total_bytes as isize);
            context.ff_total_bytes = aligned as usize;
        }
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

        let (mut variable_meta, ff_bytes, comb_bytes) = create_variable_meta(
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

        let scope = ScopeContext {
            variable_meta: variable_meta.clone(),
            analyzer_context,
            ff_table: ff_table.clone(),
            inst_reset_kind: collect_inst_reset_kinds(declarations),
            func_offset_index: None,
            ff_shadow_offsets: None,
        };
        context.scope_contexts.push(scope);

        let mut all_event_statements: HashMap<Event, Vec<ProtoStatement>> = HashMap::default();
        let mut all_comb_statements = super::declaration::CombList::default();
        let mut all_post_comb_fns: Vec<ProtoStatement> = vec![];
        let mut all_child_modules: Vec<ModuleVariableMeta> = vec![];
        let mut nested_derived_clock_candidates: Vec<crate::ir::EdgeCandidate> = vec![];
        let mut all_external_components: Vec<ProtoExternalComponent> = vec![];
        let mut tb_variables: HashMap<VarId, VariableMeta> = HashMap::default();
        let mut nested_reset_nets = vec![];
        let mut hier_instances: Vec<crate::ir::hier::HierInstance> = vec![];
        let mut tb_events: HashMap<StrId, Event> = src
            .tb_handles
            .generators
            .iter()
            .filter_map(|(name, id)| {
                let r#type = &src.variables.get(id)?.r#type;
                Some((*name, crate::ir::nested_tb::handle_event(*id, r#type)))
            })
            .collect();

        for decl in declarations {
            let mut proto_decl: ProtoDeclaration = Conv::conv(context, decl)?;

            for (event, stmts) in proto_decl.event_statements {
                merge_event_statements(&mut all_event_statements, event, stmts);
            }
            // Move (not clone): `proto_decl` is dropped after this iteration, so
            // draining its comb list avoids a full deep-copy of the child subtree
            // — the DUT's bulk — on every test.
            all_comb_statements.append(&mut proto_decl.comb_statements);
            all_post_comb_fns.extend(proto_decl.post_comb_fns);
            all_child_modules.extend(proto_decl.child_modules);
            nested_derived_clock_candidates.extend(proto_decl.derived_clock_candidates);
            nested_reset_nets.extend(proto_decl.tb_reset_nets);
            all_external_components.extend(proto_decl.external_components);
            hier_instances.extend(proto_decl.hier_instances);
            for x in proto_decl.tb_variables {
                if let Some(handle) = x.handle {
                    tb_events.insert(
                        handle,
                        crate::ir::nested_tb::handle_event(x.id, &x.meta.r#type),
                    );
                }
                tb_variables.insert(x.id, x.meta);
            }
        }

        crate::ir::external::bind_component_refs(
            &mut all_event_statements,
            &mut all_external_components,
        )?;
        // Hierarchical testbench references need the complete child meta
        // tree; resolve them before any optimization or backend runs.
        crate::ir::hier_ref::resolve_hier_refs(
            context,
            &mut all_event_statements,
            &all_child_modules,
        )?;
        super::declaration::propagate_interface_initialization(
            src,
            &variable_meta,
            &all_child_modules,
            &mut all_event_statements,
        )?;

        crate::ir::hier_ref::resolve_component_connects(
            context,
            &mut all_external_components,
            &all_child_modules,
            &nested_derived_clock_candidates,
            &crate::ir::nested_tb::signal_offsets(&tb_variables),
        )?;

        context.scope_contexts.pop();

        let is_test = is_test_module(src);
        let test_storage = test_module_storage(is_test, &variable_meta, &all_child_modules);

        // Build unified comb list: execution-side only.
        // Merged-JIT children contribute their comb-only CB via `post_comb_fns`;
        // the originals are preserved inside each CB's `original_stmts` and
        // expanded on demand by `analyze_dependency` Phase 2 when fine-grained
        // ordering is needed.  This eliminates the false SCC artifact from
        // keeping both CB and its originals in the parent's `unified` list.
        // Kept as its parts, which a reused subtree shares with the cache,
        // until the miss path needs to own it.
        let mut unified_parts = all_comb_statements;
        unified_parts.extend(all_post_comb_fns);

        // Before the expansion below splices a reused child's tree in; see
        // `comb_pipeline_key` for why this still pins the pipeline's input.
        let unified_fp = crate::backend::registry::comb_list_fingerprint(
            context.config.use_4state,
            &unified_parts,
            0,
        ) ^ crate::ir::hier::fingerprint(&hier_instances);

        // Baked inst-chunk artifacts would freeze their spans into rigid
        // units (see `expand_compiled_blocks`) — expand them BEFORE the key
        // so the memoised pipeline and every hit see the same statements.
        // `unified` is expanded on the miss path only: a hit drops it unread.
        if comb_layout::enabled(context.config.use_4state) {
            for stmts in all_event_statements.values_mut() {
                comb_layout::expand_compiled_blocks(stmts);
            }
        }
        // Field unfuse (see `opt::field_unfuse`) runs on the miss path, but
        // its blocklist is built here, ahead of the key that pins the pass by
        // its inputs.  The field storage inherits its packed variable's cone
        // owner through `Context::comb_reloc`, and a hit replays the
        // allocation.
        let unfuse_blocklist: HashSet<isize> = if field_unfuse::enabled(context.config.use_4state) {
            // Offsets the statement census cannot see: the testbench-facing
            // top-level surface (`Simulator::set`/`get`, wavedrom), external
            // component connects, derived-clock candidates, and storage
            // whose initial value is not zero (a split field starts at
            // zero, so a conditionally-written non-zero-initial field
            // would read differently before its first write).
            let mut blocklist: HashSet<isize> = HashSet::default();
            let explain = field_unfuse::explain_offsets();
            let note_meta =
                |vars: &HashMap<VarId, VariableMeta>, top: bool, blocklist: &mut HashSet<isize>| {
                    for meta in vars.values() {
                        let nonzero_init = meta.initial_values.iter().any(|v| !v.is_zero());
                        if !(top || nonzero_init) {
                            continue;
                        }
                        for el in &meta.elements {
                            if let VarOffset::Comb(o) = el.current {
                                if explain.contains(&o) {
                                    eprintln!(
                                        "[field_unfuse] explain off={o}: blocklisted by meta \
                                     path={} top={top} nonzero_init={nonzero_init} \
                                     initial_values={:?}",
                                        meta.path,
                                        meta.initial_values.iter().take(4).collect::<Vec<_>>()
                                    );
                                }
                                blocklist.insert(o);
                            }
                        }
                    }
                };
            note_meta(&variable_meta, true, &mut blocklist);
            let mut stack: Vec<&ModuleVariableMeta> = all_child_modules.iter().collect();
            while let Some(m) = stack.pop() {
                note_meta(&m.variable_meta, false, &mut blocklist);
                stack.extend(m.children.iter());
            }
            for (_, off, _, _, _) in &nested_derived_clock_candidates {
                if let VarOffset::Comb(o) = off {
                    blocklist.insert(*o);
                }
            }
            for o in component_comb_offsets(&all_external_components) {
                blocklist.insert(o.raw());
            }
            blocklist.extend(test_storage.iter().filter(|x| !x.is_ff()).map(|x| x.raw()));
            blocklist
        } else {
            HashSet::default()
        };

        // Laying every template instance out copies the whole design's event
        // statements, so the readers below share one copy.
        let flat_event_view = crate::ir::statement::flat_events(&all_event_statements);
        // Pins the pass by its inputs; the statements go in through `unified_fp`.
        let unfuse_inputs_digest: u128 = if field_unfuse::enabled(context.config.use_4state) {
            use std::collections::hash_map::DefaultHasher;
            use std::hash::{Hash, Hasher};
            let mut offs: Vec<isize> = unfuse_blocklist.iter().copied().collect();
            offs.sort_unstable();
            let mut h = DefaultHasher::new();
            offs.hash(&mut h);
            context.comb_total_bytes.hash(&mut h);
            field_unfuse::event_census_digest(&flat_event_view).hash(&mut h);
            // The high bit keeps an enabled pass apart from the 0 of a disabled one.
            u128::from(h.finish()) | (1u128 << 64)
        } else {
            0
        };

        // Dead-var DCE protect set (also folded into the cache key): offsets
        // that must survive DCE.  `comb_to_ff_hoist` only rewrites `VarKind::Let`,
        // so the dead residue DCE targets is always Let-kind; user `var`s and
        // ports may have no in-module reader yet be live externally (parent port
        // wiring, or `Simulator::get_var` from a harness), and clock-typed lets
        // (derived clocks) are read only through `always_ff` sensitivity — both
        // are kept out of the candidate set.  Built here once so the key and the
        // miss-path pipeline share it.
        let dce_protect: HashSet<VarOffset> = if dead_var_dce::enabled() {
            use veryl_analyzer::ir::VarKind;
            let mut protect: HashSet<VarOffset> = HashSet::default();
            for (vid, var) in &src.variables {
                let is_let = matches!(var.kind, VarKind::Let);
                let is_clock = var.r#type.is_clock();
                if is_let && !is_clock {
                    continue;
                }
                if let Some(meta) = variable_meta.get(vid) {
                    for elem in &meta.elements {
                        protect.insert(elem.current);
                    }
                }
            }
            // Child-instance clock vars: only reader is `always_ff` sensitivity
            // (invisible to DCE); dropping the writer freezes the clock.
            for (_, off, _, _, _) in &nested_derived_clock_candidates {
                protect.insert(*off);
            }
            // Component input connections read these offsets but appear in no
            // statement list.
            protect.extend(component_comb_offsets(&all_external_components));
            protect.extend(test_storage.iter().copied());
            protect
        } else {
            HashSet::default()
        };

        // Comb relayout / fusion inputs: the offsets referenced outside any
        // statement list (external-component connects, nested derived-clock
        // candidates, test-module variables) — the relayout must not treat
        // them as dead space, and the fusion must not inline the defs they
        // read.  Gathered while the meta structures still hold the plain bump
        // layout.  Folded into the pipeline key below so a cache hit implies
        // the same transforms.
        // The unfused field defs join on the miss path, once the pass has run.
        let aux_extra_base: Option<Vec<VarOffset>> =
            if comb_layout::enabled(context.config.use_4state)
                || comb_fusion::enabled(context.config.use_4state)
            {
                let mut extra_offsets: Vec<VarOffset> =
                    Vec::with_capacity(nested_derived_clock_candidates.len());
                for (_, off, _, _, _) in &nested_derived_clock_candidates {
                    extra_offsets.push(*off);
                }
                extra_offsets.extend(component_comb_offsets(&all_external_components));
                let from = extra_offsets.len();
                extra_offsets.extend(test_storage);
                // The pipeline key hashes the list.
                extra_offsets[from..].sort_unstable_by_key(|x| (x.is_ff(), x.raw()));
                Some(extra_offsets)
            } else {
                None
            };
        let layout_meta_units: Option<Vec<(isize, isize)>> =
            if comb_layout::enabled(context.config.use_4state) {
                let mut meta_units: Vec<(isize, isize)> = Vec::new();
                comb_layout::collect_meta_units_map(
                    &variable_meta,
                    context.config.use_4state,
                    &mut meta_units,
                );
                for child in &all_child_modules {
                    comb_layout::collect_meta_units_tree(
                        child,
                        context.config.use_4state,
                        &mut meta_units,
                    );
                }
                // The maps iterate in their insertion order, which differs
                // between tests sharing a DUT; the key must not.
                meta_units.sort_unstable();
                Some(meta_units)
            } else {
                None
            };
        // Where the unfuse allocator will start; a hit reserves the same span.
        let comb_total_pre_unfuse = context.comb_total_bytes;

        // Whole comb pipeline (analyze_dependency + reorder + DCE + JIT),
        // memoised across tests that share a DUT.  A hit returns the pre-JIT
        // stmts, pass count, compiled comb, and the dead-var offset set — the
        // last re-applied to this test's events so they match the miss path
        // exactly (dead offsets are read nowhere, so the drop is value-neutral).
        // Single-flight (see `comb_pipeline_cache`); gated to `dut_reuse`.
        // Fusion and relayout rewrite offsets, so their inputs must flavor
        // the key: a shared base key would serve cached statements that
        // address a different comb layout.
        // Owner tables from the meta tree plus the event-writable comb set,
        // the input of the cone reorder, the dataflow plan and the event
        // gates.  `None` when the event writes cannot be bounded declines
        // all three.
        let cone_event_written: Option<HashSet<isize>> =
            collect_event_written_comb(&flat_event_view).map(|mut evt| {
                // External components write their output connects into comb
                // storage between settles, outside both the comb list and the
                // event statements.  Add every connect's variable offsets
                // (conservatively: inputs too) so a component write counts
                // as an event write.
                let mut ins: Vec<VarOffset> = Vec::new();
                // The owner tables are keyed on unfolded offsets.
                let unfolded = BigArrayFold::default();
                for ext in &all_external_components {
                    for c in &ext.connects {
                        ins.clear();
                        c.expr.gather_variable_offsets_expanded(&unfolded, &mut ins);
                        for o in &ins {
                            if let VarOffset::Comb(x) = o {
                                evt.insert(*x);
                            }
                        }
                    }
                }
                evt
            });
        let key = {
            let base = comb_pipeline_key(
                unified_fp,
                unfuse_inputs_digest,
                &flat_event_view,
                &dce_protect,
            );
            if layout_meta_units.is_some()
                || comb_fusion::enabled(context.config.use_4state)
                || cone_event_written.is_some()
            {
                use std::collections::hash_map::DefaultHasher;
                use std::hash::{Hash, Hasher};
                let mut h = DefaultHasher::new();
                comb_fusion::enabled(context.config.use_4state).hash(&mut h);
                cone_event_written.is_some().hash(&mut h);
                if let Some(extra) = &aux_extra_base {
                    extra.hash(&mut h);
                }
                if let Some(units) = &layout_meta_units {
                    units.hash(&mut h);
                    comb_total_pre_unfuse.hash(&mut h);
                }
                base ^ (h.finish() as u128)
            } else {
                base
            }
        };
        drop(flat_event_view);
        let claimed = context
            .comb_cache
            .try_get_or_claim(key, context.config.dut_reuse);
        let cached: Arc<comb_pipeline_cache::CombPipeline> = match claimed {
            comb_pipeline_cache::Outcome::Hit(cached) => {
                // The pipeline (incl. the in-place event DCE) did not run for
                // this test; reproduce the dead-var drop on its events.
                let dead: HashSet<VarOffset> = cached.dead_offsets.iter().copied().collect();
                if !dead.is_empty() {
                    for stmts in all_event_statements.values_mut() {
                        let taken = std::mem::take(stmts);
                        *stmts = dead_var_dce::apply_counting(taken, &dead).0;
                    }
                    dead_var_dce::apply_to_hier_events(&mut all_event_statements, &dead);
                }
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
            // Compute (single-flight claim) or Disabled (reuse off): expand and
            // unfuse the comb list, run the pipeline once (it DCEs the events
            // in place) and publish.
            other => {
                let mut unified = unified_parts.into_vec();
                if comb_layout::enabled(context.config.use_4state) {
                    comb_layout::expand_compiled_blocks(&mut unified);
                }
                let hier_names =
                    (crate::ir::hier::diag() && !hier_instances.is_empty()).then(|| {
                        build_offset_path_map(&ModuleVariableMeta {
                            name: src.name,
                            hierarchy: Vec::new(),
                            is_test,
                            variable_meta: variable_meta.clone(),
                            children: Arc::new(all_child_modules.clone()),
                            nodump: false,
                        })
                    });
                crate::ir::hier::inject(
                    context,
                    &mut unified,
                    &hier_instances,
                    hier_names.as_ref(),
                );
                let reloc_before = context.comb_reloc.len();
                let mut unfuse_field_offsets: Vec<isize> = Vec::new();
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
                    let events = crate::ir::statement::flat_events(&all_event_statements);
                    let (stats, field_offsets) = field_unfuse::run(
                        &mut unified,
                        &events,
                        &unfuse_blocklist,
                        &mut alloc,
                        &mut context.comb_reloc,
                        use_4state,
                    );
                    unfuse_field_offsets = field_offsets;
                    log::debug!("field_unfuse ({}): {stats:?}", src.name);
                }
                let unfuse_comb_bytes = context.comb_total_bytes - comb_total_pre_unfuse;
                let unfuse_comb_reloc: Vec<(isize, isize, usize)> =
                    context.comb_reloc[reloc_before..].to_vec();

                let aux_extra_offsets: Option<Vec<VarOffset>> = aux_extra_base.map(|mut v| {
                    // Unfused field defs stay materialized by default (see
                    // `field_unfuse::inline_fields`).
                    if !field_unfuse::inline_fields() {
                        v.extend(unfuse_field_offsets.iter().map(|&o| VarOffset::Comb(o)));
                    }
                    v
                });
                let layout_inputs: Option<comb_layout::LayoutInputs> =
                    layout_meta_units.map(|meta_units| comb_layout::LayoutInputs {
                        meta_units,
                        extra_offsets: aux_extra_offsets.clone().unwrap_or_default(),
                    });
                let cone_inputs: Option<owners::OwnerInputs> = cone_event_written.map(|evt| {
                    owners::build_inputs(
                        &src.name.to_string(),
                        &variable_meta,
                        &all_child_modules,
                        &evt,
                        &context.comb_reloc,
                        context.config.use_4state,
                    )
                });

                // Compute holds the claim its peers are blocked on, so their
                // cores are free; Disabled blocks nobody.
                let helpers = matches!(other, comb_pipeline_cache::Outcome::Compute(_));
                let mut result = run_comb_pipeline(
                    context,
                    unified,
                    &mut all_event_statements,
                    &dce_protect,
                    layout_inputs.as_ref(),
                    aux_extra_offsets.as_deref(),
                    cone_inputs.as_ref(),
                    src.name,
                    helpers,
                )?;
                result.unfuse_comb_bytes = unfuse_comb_bytes;
                result.unfuse_comb_reloc = unfuse_comb_reloc;
                match other {
                    comb_pipeline_cache::Outcome::Compute(guard) => guard.store(result),
                    _ => Arc::new(result),
                }
            }
        };

        let mut stage = StageTimer::new(src.name);
        // Comb relayout replay: the pipeline rewrote (or the cache carries)
        // the memoised comb statements through the schedule; every
        // offset-bearing structure the pipeline does not own must follow —
        // this test's event statements, the variable meta tree (testbench
        // handles, derived clocks, localize blocklist and buffer fill all
        // read it), the nested derived-clock candidates, and the
        // external-component connect exprs.  `comb_total_bytes` advances to
        // the layout's end so later comb allocations (`cond_hoist_transform`)
        // stay clear of the packed region.
        if let Some(sched) = cached.layout.clone() {
            for stmts in all_event_statements.values_mut() {
                if stmts
                    .iter()
                    .any(|s| matches!(s, ProtoStatement::HierEvents(_)))
                {
                    let taken = std::mem::take(stmts);
                    for s in taken {
                        match s {
                            ProtoStatement::HierEvents(mut h) => {
                                if comb_layout::shift_hier_events(&mut h, &sched) {
                                    stmts.push(ProtoStatement::HierEvents(h));
                                } else {
                                    stmts.extend(h.expand());
                                }
                            }
                            other => stmts.push(other),
                        }
                    }
                }
                comb_layout::apply_to_stmts(stmts, &sched);
            }
            comb_layout::translate_meta_map(&mut variable_meta, &sched);
            let mut memo = cached.layout_meta.lock().unwrap();
            comb_layout::prune_meta_memo(&mut memo);
            for child in &mut all_child_modules {
                comb_layout::translate_meta_shared(child, &sched, &mut memo);
            }
            for (_, off, _, _, _) in &mut nested_derived_clock_candidates {
                *off = sched.translate_off(*off);
            }
            for reset in &mut nested_reset_nets {
                reset.offset = sched.translate_off(reset.offset);
            }
            comb_layout::translate_meta_map(&mut tb_variables, &sched);
            for external in &mut all_external_components {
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
        // Everything below here is logic storage; the gate state appended
        // past it mutates as bookkeeping, which the event validator excludes
        // from its comparison.
        let gate_state_base = context.comb_total_bytes as u32;
        // `pre_jit_stmts` is shared read-only downstream (Arc, no deep clone);
        // `comb_statements` is cloned into the ProtoModule (mostly `Arc::clone`s
        // of compiled chunks).
        // Checked on every build, not when the pipeline ran: a cached
        // pipeline may have been built under another configuration.
        if let Some(multi) = &cached.multi_pass {
            check_multi_pass(context, src, multi, cached.required_comb_passes)?;
        }
        let pre_jit_stmts = Arc::clone(&cached.pre_jit_stmts);
        let required_comb_passes = cached.required_comb_passes;
        let mut comb_statements = cached.comb_statements.clone();
        // Every template instance is a partition of the dataflow dirty buffer.
        // A wasm build has no dataflow settle to give the partitions to.
        #[cfg_attr(target_family = "wasm", allow(unused_variables))]
        let (hier_partitions, hier_partition_index) =
            crate::ir::hier_cells::assign_partitions(&mut comb_statements);
        let nontrivial_comb_scc = cached.nontrivial_comb_scc;
        let hier_shared_blocks = pre_jit_stmts
            .iter()
            .filter(|s| matches!(s, ProtoStatement::CompiledBlock(cb) if cb.shared))
            .count();

        // Fusion-design census (`VERYL_FUSION_CENSUS=1`, diagnostic only):
        // per-comb-def reader-count distribution over the post-DCE statements,
        // to size what a full DFG contraction (inline single readers, delete
        // unobserved defs, keep multi-reader results) could remove.
        // `readers0` are defs alive only because of the DCE protect set.
        if std::env::var("VERYL_FUSION_CENSUS").as_deref() == Ok("1") {
            let mut readers: HashMap<VarOffset, usize> = HashMap::default();
            let mut defs: Vec<VarOffset> = Vec::new();
            let mut ins: Vec<VarOffset> = vec![];
            let mut outs: Vec<VarOffset> = vec![];
            for stmt in pre_jit_stmts.iter() {
                ins.clear();
                outs.clear();
                stmt.gather_variable_offsets(&mut ins, &mut outs);
                for off in ins.drain(..) {
                    if !off.is_ff() {
                        *readers.entry(off).or_insert(0) += 1;
                    }
                }
                if let ProtoStatement::Assign(a) = stmt
                    && !a.dst.is_ff()
                {
                    defs.push(a.dst);
                }
            }
            for stmts in all_event_statements.values() {
                for stmt in crate::ir::statement::flat_stmts(stmts).iter() {
                    ins.clear();
                    outs.clear();
                    stmt.gather_variable_offsets(&mut ins, &mut outs);
                    for off in ins.drain(..) {
                        if !off.is_ff() {
                            *readers.entry(off).or_insert(0) += 1;
                        }
                    }
                }
            }
            let (mut r0, mut r1, mut r2_4, mut r5p) = (0usize, 0, 0, 0);
            let (mut r0_prot, mut r1_prot) = (0usize, 0usize);
            for d in &defs {
                let n = readers.get(d).copied().unwrap_or(0);
                let prot = dce_protect.contains(d);
                match n {
                    0 => {
                        r0 += 1;
                        if prot {
                            r0_prot += 1;
                        }
                    }
                    1 => {
                        r1 += 1;
                        if prot {
                            r1_prot += 1;
                        }
                    }
                    2..=4 => r2_4 += 1,
                    _ => r5p += 1,
                }
            }
            eprintln!(
                "[fusion_census] module={:?} comb_stmts={} comb_defs={} \
                 readers0={} (protected {}) readers1={} (protected {}) \
                 readers2_4={} readers5plus={} protect_set={}",
                src.name,
                pre_jit_stmts.len(),
                defs.len(),
                r0,
                r0_prot,
                r1,
                r1_prot,
                r2_4,
                r5p,
                dce_protect.len(),
            );
        }

        // Top-level variables written by RTL (post-DCE), for the sole-driver
        // check on component outputs at load time.
        let rtl_driven: crate::HashSet<VarOffset> = if all_external_components.is_empty() {
            crate::HashSet::default()
        } else {
            let mut write_offsets: crate::HashSet<VarOffset> = crate::HashSet::default();
            let mut ins = vec![];
            let mut outs = vec![];
            for (event, stmts) in &all_event_statements {
                // Testbench-side writes (e.g. initialization in `initial`)
                // are not RTL drivers; a component may drive such a
                // variable.
                if event.is_initial() || *event == Event::Final {
                    continue;
                }
                for stmt in crate::ir::statement::flat_stmts(stmts).iter() {
                    ins.clear();
                    outs.clear();
                    stmt.gather_variable_offsets(&mut ins, &mut outs);
                    write_offsets.extend(outs.drain(..));
                }
            }
            for stmt in pre_jit_stmts.iter() {
                ins.clear();
                outs.clear();
                stmt.gather_variable_offsets(&mut ins, &mut outs);
                write_offsets.extend(outs.drain(..));
            }
            // Keyed by storage: a nested test module's component drives
            // a variable of a child scope.
            let mut driven = crate::HashSet::default();
            let mut metas: Vec<&HashMap<VarId, VariableMeta>> = vec![&variable_meta];
            let mut stack: Vec<&ModuleVariableMeta> = all_child_modules.iter().collect();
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
        };

        // Cond-hoist transform (disable with VERYL_COND_HOIST_DISABLE=1):
        // For each top-level `if cond { body }` whose body contains a
        // non-jittable stmt (e.g. `$display`/`$write`) but whose cond is
        // jittable, allocate a 1-bit comb temp and rewrite to
        //     temp = cond ? 1 : 0     (joins the JIT chunk)
        //     if temp != 0 { body }   (interp with a cheap byte-load cond)
        // so the per-cycle cond evaluation runs in JIT instead of through
        // the interpreter (Expression::eval + Op::eval_value_binary +
        // read_native_value etc).
        #[cfg(not(target_family = "wasm"))]
        {
            let cond_hoist_disabled =
                std::env::var("VERYL_COND_HOIST_DISABLE").ok().as_deref() == Some("1");
            if !cond_hoist_disabled {
                for stmts in all_event_statements.values_mut() {
                    cond_hoist_transform(stmts, context);
                }
            }
        }

        // Build FF write site_table from pre-JIT event ProtoStatements.
        // Walks all events before try_jit consumes them; FF writes only
        // appear inside event scopes (always_ff blocks).
        // The event readers up to the reset-dispatch fusion share one layout of
        // the template instances.
        let flat_event_view = crate::ir::statement::flat_events(&all_event_statements);
        let mut site_table = SiteTable::new();
        for stmts in flat_event_view.values() {
            site_table.extend_from_protos(stmts);
        }

        if std::env::var("VERYL_SITE_TABLE_DIAG").ok().as_deref() == Some("1") {
            eprintln!(
                "[site_table_diag] module={:?} sites={}",
                src.name,
                site_table.len(),
            );
        }

        // Chunk-local localization (gated by `emit::localize_enabled`): while
        // events + derived-clock candidates are in scope, precompute the comb
        // offsets the emitter must NOT localize — event-touched, in a
        // runtime-indexed array range, or externally-visible (port / user-var
        // / clock / component connect).
        // LocalizeInfo = (blocklist offsets, array ranges).
        type LocalizeInfo = (HashSet<isize>, Vec<(isize, usize, isize)>);
        // Wasm registers no AOT-C backend, so there is nothing to localize;
        // the binding exists so the dataflow call site is uniform.
        #[cfg(target_family = "wasm")]
        let localize_info: Option<LocalizeInfo> = None;
        #[cfg(not(target_family = "wasm"))]
        let localize_info: Option<LocalizeInfo> = if crate::backend::aot_c::emit::localize_enabled()
        {
            let event_slices: Vec<&[ProtoStatement]> =
                flat_event_view.values().map(|v| v.as_slice()).collect();
            let (mut block_vo, mut ranges) =
                crate::ir::opt::dead_var_dce::collect_localize_info(&event_slices);
            ranges.extend(cached.localize_comb_ranges.iter().copied());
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
                if let Some(meta) = variable_meta.get(vid) {
                    for elem in &meta.elements {
                        block_vo.insert(elem.current);
                    }
                }
            }
            for (_, off, _, _, _) in &nested_derived_clock_candidates {
                block_vo.insert(*off);
            }
            // A component reads its input connections from comb_values too.
            block_vo.extend(component_comb_offsets(&all_external_components));
            // Taken again: the relayout moved the storage.
            block_vo.extend(test_module_storage(
                is_test,
                &variable_meta,
                &all_child_modules,
            ));
            let mut block: HashSet<isize> = HashSet::default();
            for vo in &block_vo {
                if !vo.is_ff() {
                    block.insert(vo.raw());
                }
            }
            Some((block, ranges))
        } else {
            None
        };

        // Diag: count FF offsets with multiple write sites — the
        // "multi-RMW candidates" that require scratch/cache forwarding
        // to preserve NBA semantics under packed [current]-only layout.
        // The remaining (single-site) FFs need no scratch at all.
        //
        // The "simple" count is an upper bound that includes if-else
        // mutual-exclusion sites.  The "true" multi-RMW count enumerates
        // execution paths through the AST and tallies writes per path —
        // sites under disjoint If branches collapse, sites that fire
        // together accumulate.  Path-aware result is the actual scratch
        // requirement.
        if std::env::var("VERYL_FF_MULTI_WRITE_DIAG").ok().as_deref() == Some("1") {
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
            let mut true_multi: std::collections::BTreeSet<u32> =
                std::collections::BTreeSet::default();
            let mut max_chain_per_offset: BTreeMap<u32, u32> = BTreeMap::new();
            for stmts in all_event_statements.values() {
                let mw = collect_max_writes(&crate::ir::statement::flat_stmts(stmts));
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

        drop(flat_event_view);
        // Fuse the per-block `if_reset` dispatches of one reset net, so a
        // module's clock event pays one test instead of one per `always_ff`.
        {
            let mut reset_offsets: crate::HashSet<VarOffset> = crate::HashSet::default();
            collect_reset_offsets(&variable_meta, &mut reset_offsets);
            for child in &all_child_modules {
                collect_reset_offsets_recursive(child, &mut reset_offsets);
            }
            if !reset_offsets.is_empty() {
                // Clock events only: a testbench `initial` may assign a
                // reset-typed variable, making the condition mutable between
                // two dispatches.  `always_ff` cannot (`invalid_clock_assignment`).
                // Each entry holds its source so the address stays unique.
                type Fused = (Arc<Vec<ProtoStatement>>, Arc<Vec<ProtoStatement>>);
                let mut bodies: HashMap<usize, Fused> = HashMap::default();
                for (event, stmts) in all_event_statements.iter_mut() {
                    if matches!(event, Event::Clock(..)) {
                        merge_reset_dispatch(stmts, &reset_offsets);
                        // A template's shared statements fuse once, in the
                        // reference coordinates: its own reset nets shift
                        // back, and a port read from a parent reset net
                        // stands for that net.
                        for s in stmts.iter_mut() {
                            if let ProtoStatement::HierEvents(h) = s {
                                let fused = bodies
                                    .entry(Arc::as_ptr(&h.stmts) as usize)
                                    .or_insert_with(|| {
                                        let back =
                                            |o: &VarOffset| o.adjust(-h.ff_delta, -h.comb_delta);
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

        // The schedule below identifies a net by id alone, so this is where
        // an array's elements stop sharing one.  It has to run before
        // `event_comb_writes` snapshots the key set.
        let mut edge_elem_ids: HashMap<(VarId, u32), VarId> = HashMap::default();
        {
            let port_var_set: crate::HashSet<VarId> = src.ports.values().copied().collect();
            for (vid, var) in edge_signals(src) {
                let is_reset = var.r#type.is_reset();
                let Some(meta) = variable_meta.get(vid) else {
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
                        if let Some(stmts) = all_event_statements.remove(&part) {
                            all_event_statements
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
                    if let Some(stmts) = all_event_statements.remove(&old) {
                        all_event_statements.insert(new, stmts);
                    }
                }
            }
        }

        // An array element's clock or reset fires on its own event id.
        for component in &mut all_external_components {
            for connect in &mut component.connects {
                if let Some((id, element)) = &mut connect.event_var
                    && let Some(&elem_id) = edge_elem_ids.get(&(*id, *element))
                {
                    (*id, *element) = (elem_id, 0);
                }
            }
        }

        let size_ok = {
            let n = pre_jit_stmts.len()
                + all_event_statements
                    .values()
                    .flatten()
                    .map(|s| match s {
                        ProtoStatement::HierEvents(h) => h.stmts.len(),
                        _ => 1,
                    })
                    .sum::<usize>();
            n >= context.config.aot_c_min_stmts
        };
        let comb_touched_offsets = Arc::clone(&cached.comb_touched_offsets);
        // No chunk backend on wasm, so the pre-chunking below would be an
        // identity transform.
        #[cfg(not(target_family = "wasm"))]
        let tb_private = tb_private_offsets(&variable_meta, &comb_touched_offsets);
        let mut event_comb_writes: HashMap<Event, Option<Vec<(isize, isize)>>> = HashMap::default();
        let mut event_access: HashMap<Event, Option<EventAccess>> = HashMap::default();
        let use_4state = context.config.use_4state;
        // Only events on threads need their access; without, none run there.
        let track_access = crate::sim_threads::threads() >= 2 || cfg!(test);
        let event_access_of = |flat: &[ProtoStatement]| collect_event_access(flat, use_4state);
        for (e, stmts) in &all_event_statements {
            let flat = crate::ir::statement::flat_stmts(stmts);
            // An initial or final block stores into FF slots directly
            // (`make_ff_stores_direct`), so no log commit marks the readers.
            let direct_ff_store = (e.is_initial() || *e == Event::Final)
                && flat.iter().any(ProtoStatement::writes_ff);
            let writes = if direct_ff_store {
                None
            } else {
                event_comb_write_offsets(&flat)
            };
            event_comb_writes.insert(e.clone(), writes);
            if track_access {
                event_access.insert(e.clone(), event_access_of(&flat));
            }
        }
        // Collect derived clocks + input-clock offsets BEFORE
        // `variable_meta` moves into `module_variable_meta`.  We must look
        // at both the top module's own clock vars AND any clock vars
        // bubbled up from child instances (e.g. `var w_gclk: '_ clock;`
        // declared inside a sub-module): without the nested ones, a
        // testbench top whose DUT contains the gated clock would have an
        // empty `derived_clock_schedule` and `always_ff(w_gclk, ...)`
        // would never fire.
        let has_any_edge_var = edge_signals(src).next().is_some()
            || !nested_derived_clock_candidates.is_empty()
            || !nested_reset_nets.is_empty();
        let (derived_clock_vars, input_clock_offsets, negedge_inputs, reset_offsets) =
            if !has_any_edge_var {
                (
                    Vec::new(),
                    HashMap::default(),
                    crate::HashSet::default(),
                    HashMap::default(),
                )
            } else {
                // O(V+P) port lookup via HashSet.
                let port_var_set: crate::HashSet<VarId> = src.ports.values().copied().collect();
                let edge_id = |vid: &VarId, elem: usize| -> VarId {
                    edge_elem_ids
                        .get(&(*vid, elem as u32))
                        .copied()
                        .unwrap_or(*vid)
                };
                let mut dc_vars: Vec<crate::ir::EdgeCandidate> = edge_signals(src)
                    .filter(|(vid, var)| var.r#type.is_clock() && !port_var_set.contains(*vid))
                    .filter_map(|(vid, var)| Some((vid, var, variable_meta.get(vid)?)))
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
                let mut top_inst_reset_kinds = None;
                for (vid, var) in edge_signals(src) {
                    if !var.r#type.is_reset() || port_var_set.contains(vid) {
                        continue;
                    }
                    let Some(meta) = variable_meta.get(vid) else {
                        continue;
                    };
                    let mut reset_kind = None;
                    for (i, elem) in meta.elements.iter().enumerate() {
                        let id = edge_id(vid, i);
                        if !all_event_statements.contains_key(&Event::reset(id)) {
                            continue;
                        }
                        let (active_low, is_async) = *reset_kind.get_or_insert_with(|| {
                            let inst_kinds = top_inst_reset_kinds
                                .get_or_insert_with(|| collect_inst_reset_kinds(declarations));
                            resolved_reset_kind(
                                &var.r#type.kind,
                                inst_kinds.get(vid).copied().flatten(),
                                &context.config,
                            )
                        });
                        if is_async {
                            dc_vars.push((
                                id,
                                elem.current,
                                elem.native_bytes,
                                Some(active_low),
                                false,
                            ));
                        }
                    }
                }
                // Nested candidates already carry absolute (parent-rebased)
                // offsets and exclude child ports.  Dedup by (var_id, offset)
                // so a clock-typed input port re-exported through aliasing
                // can't be added twice.
                let mut seen: crate::HashSet<(VarId, VarOffset)> =
                    dc_vars.iter().map(|(v, o, _, _, _)| (*v, *o)).collect();
                for (vid, off, nb, polarity, negedge) in nested_derived_clock_candidates.drain(..) {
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
                for (vid, var) in edge_signals(src) {
                    if !var.r#type.is_clock() {
                        continue;
                    }
                    let negedge = matches!(var.r#type.kind, air::TypeKind::ClockNegedge);
                    if let Some(meta) = variable_meta.get(vid) {
                        for (i, elem) in meta.elements.iter().enumerate() {
                            pc_offsets.insert(elem.current, edge_id(vid, i));
                            if negedge {
                                negedge_inputs.insert(edge_id(vid, i));
                            }
                        }
                    }
                }
                // A nested test module's clock is driven the same way.
                for (id, meta) in &tb_variables {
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
                    nested_reset_nets
                        .into_iter()
                        .map(|net| (net.offset, (net.id, net.kind)))
                        .collect();
                if !all_external_components.is_empty() {
                    for (vid, var) in edge_signals(src) {
                        if var.r#type.is_reset()
                            && let Some(meta) = variable_meta.get(vid)
                        {
                            for (i, elem) in meta.elements.iter().enumerate() {
                                reset_offsets.insert(
                                    elem.current,
                                    (edge_id(vid, i), var.r#type.kind.clone()),
                                );
                            }
                        }
                    }
                }
                (dc_vars, pc_offsets, negedge_inputs, reset_offsets)
            };

        let module_variable_meta = ModuleVariableMeta {
            name: src.name,
            hierarchy: vec![],
            is_test,
            variable_meta,
            children: Arc::new(all_child_modules),
            nodump: false,
        };

        let inst_layout = InstLayout::build_from_top(&module_variable_meta);
        debug_assert!(
            inst_layout.ranges_disjoint(),
            "inst_layout: top-level Inst FF ranges overlap (module={:?})",
            src.name,
        );
        if std::env::var("VERYL_INST_LAYOUT_DIAG").ok().as_deref() == Some("1") {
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

        if std::env::var("VERYL_SCC_TRACE").is_ok() {
            trace_scc_cycles(&pre_jit_stmts, &module_variable_meta);
        }

        let mut derived_clock_schedule = if derived_clock_vars.is_empty() {
            DerivedClockSchedule::default()
        } else {
            build_derived_clock_schedule(
                &derived_clock_vars,
                &pre_jit_stmts,
                &input_clock_offsets,
                &negedge_inputs,
            )
        };
        let master_cone = {
            let mut masters: Vec<isize> = input_clock_offsets
                .iter()
                .filter(|(_, v)| derived_clock_schedule.master_input_clocks.contains(v))
                .map(|(o, _)| o.raw())
                .collect();
            masters.sort_unstable();
            let mut slot = match cached.master_cone.lock() {
                Ok(slot) => slot,
                // A test that panicked while holding it may have left it half
                // built; start over rather than fail every later test.
                Err(poisoned) => {
                    let mut slot = poisoned.into_inner();
                    *slot = None;
                    slot
                }
            };
            let cone = match slot.as_ref() {
                Some((key, cone)) if *key == masters => cone.clone(),
                _ => {
                    let cone = crate::ir::derived_clock::master_cone(
                        &derived_clock_schedule,
                        &pre_jit_stmts,
                        &input_clock_offsets,
                        &hier_partition_index,
                    );
                    *slot = Some((masters, cone.clone()));
                    cone
                }
            };
            drop(slot);
            cone.map(|(stmts, marks)| (try_jit(context, stmts), marks))
        };
        let reset_ids: HashMap<VarOffset, VarId> = reset_offsets
            .iter()
            .map(|(off, (vid, _))| (*off, *vid))
            .collect();
        let reset_kinds: HashMap<_, _> = reset_offsets
            .values()
            .map(|(id, kind)| (*id, kind))
            .collect();
        let reset_event_sources: crate::HashSet<_> = tb_events
            .values()
            .filter_map(|event| match event {
                Event::Reset(id, _) => Some(*id),
                _ => None,
            })
            .chain(
                derived_clock_schedule
                    .resets
                    .iter()
                    .flat_map(|reset| reset.members.iter().copied()),
            )
            .collect();
        derived_clock_schedule.reset_aliases =
            crate::ir::derived_clock::reset_aliases(&reset_ids, &pre_jit_stmts)
                .into_iter()
                .filter(|(copy, source)| {
                    reset_event_sources.contains(source)
                        && reset_kinds.get(copy) == reset_kinds.get(source)
                })
                .collect();
        for &(copy, source) in &derived_clock_schedule.aliases {
            if let Some(stmts) = all_event_statements.remove(&Event::clock(copy)) {
                event_comb_writes.remove(&Event::clock(copy));
                event_access.remove(&Event::clock(copy));
                let merged = all_event_statements
                    .entry(Event::clock(source))
                    .or_default();
                merged.extend(stmts);
                let flat = crate::ir::statement::flat_stmts(merged);
                event_comb_writes.insert(Event::clock(source), event_comb_write_offsets(&flat));
                if track_access {
                    event_access.insert(Event::clock(source), event_access_of(&flat));
                }
            }
        }

        stage.mark("pre-event");
        // Idle-subtree gates over the clock events; see `event_gate`.
        let mut event_gates: HashMap<Event, Vec<crate::ir::opt::event_gate::EventGate>> =
            HashMap::default();
        let mut event_gate_flags: Vec<u32> = Vec::new();
        if let Some(ci) = cached.cone_inputs.as_ref()
            && crate::ir::opt::event_gate::enabled()
        {
            let mut comb_context = match cached.gate_comb.lock() {
                Ok(slot) => slot,
                // A test that panicked while holding it may have left it half
                // built; start over rather than fail every later test.
                Err(poisoned) => {
                    let mut slot = poisoned.into_inner();
                    *slot = None;
                    slot
                }
            };
            // On threads, a gate comparing what another clock event stores
            // would see that store or not by timing, and a skip judged on a
            // mix of the two is unsound; such a gate goes.
            let on_threads = crate::sim_threads::threads() >= 2;
            let mut stored: Vec<(isize, isize, &Event)> = event_access
                .iter()
                .filter(|(e, _)| on_threads && matches!(e, Event::Clock(..)))
                .filter_map(|(e, a)| a.as_ref().map(|a| (e, a)))
                .flat_map(|(e, a)| a.comb_writes.iter().map(move |&(lo, hi)| (lo, hi, e)))
                .collect();
            stored.sort_unstable_by_key(|&(lo, hi, _)| (lo, hi));
            // Disjoint spans with their storer, `None` for several.
            let mut spans: Vec<(isize, isize, Option<&Event>)> = Vec::new();
            for (lo, hi, e) in stored {
                match spans.last_mut() {
                    Some(last) if lo <= last.1 => {
                        last.1 = last.1.max(hi);
                        if last.2 != Some(e) {
                            last.2 = None;
                        }
                    }
                    _ => spans.push((lo, hi, Some(e))),
                }
            }
            let stored_by_other = |event: &Event, a: u32, b: u32| {
                let (a, b) = (a as isize, b as isize - 1);
                spans[spans.partition_point(|&(_, hi, _)| hi < a)..]
                    .iter()
                    .take_while(|&&(lo, _, _)| lo <= b)
                    .any(|&(_, _, e)| e != Some(event))
            };
            for (event, stmts) in all_event_statements.iter() {
                if !matches!(event, Event::Clock(..)) {
                    continue;
                }
                let comb_context = comb_context.get_or_insert_with(|| {
                    crate::ir::opt::event_gate::CombContext::new(
                        Arc::clone(ci),
                        &pre_jit_stmts[..],
                        &comb_touched_offsets,
                    )
                });
                // Only the diagnostics read it, and this runs per clock.
                let label = if crate::ir::opt::event_gate::diag() {
                    format!("{event:?}")
                } else {
                    String::new()
                };
                let mut gates = crate::ir::opt::event_gate::plan(stmts, comb_context, &label);
                gates.retain(|g| {
                    !g.compare
                        .iter()
                        .any(|&(is_ff, a, b)| !is_ff && b > a && stored_by_other(event, a, b))
                });
                for g in &mut gates {
                    let shadow = g.shadow_bytes();
                    let len = (crate::ir::opt::event_gate::GATE_STATE_HEADER_BYTES + shadow)
                        .next_multiple_of(8);
                    g.state_off = context.comb_total_bytes as u32;
                    context.comb_total_bytes += len;
                    event_gate_flags.push(g.state_off);
                }
                if !gates.is_empty() {
                    event_gates.insert(event.clone(), gates);
                }
            }
        }
        // A gate compares comb bytes its event may never name, and writes
        // its own state.
        for (event, gates) in &event_gates {
            if let Some(Some(access)) = event_access.get_mut(event) {
                for g in gates {
                    for &(is_ff, a, b) in &g.compare {
                        if !is_ff && b > a {
                            access.comb_reads.push((a as isize, b as isize - 1));
                        }
                    }
                    let len =
                        crate::ir::opt::event_gate::GATE_STATE_HEADER_BYTES + g.shadow_bytes();
                    let at = g.state_off as isize;
                    access.comb_writes.push((at, at + len as isize - 1));
                }
            }
        }
        stage.mark("event_gate");
        // AOT-C emits a template's events once and calls them per instance;
        // everything else runs them laid out.
        let mut aot_nodes: HashMap<
            Event,
            (
                Vec<ProtoStatement>,
                Vec<crate::ir::opt::event_gate::EventGate>,
            ),
        > = HashMap::default();
        for (event, stmts) in all_event_statements.iter_mut() {
            let mut none = Vec::new();
            let gates = event_gates.get_mut(event).unwrap_or(&mut none);
            if stmts
                .iter()
                .any(|s| matches!(s, ProtoStatement::HierEvents(_)))
            {
                aot_nodes.insert(event.clone(), (stmts.clone(), gates.clone()));
            }
            crate::ir::statement::expand_gated(stmts, gates);
        }
        // A gate compares comb bytes its event may never name, so a C local
        // would leave it a stale buffer. Per byte: ranges are scanned linearly.
        let localize_info = localize_info.map(|(mut block, ranges)| {
            for g in event_gates.values().flatten() {
                for &(is_ff, a, b) in &g.compare {
                    if !is_ff {
                        block.extend((a..b).map(|o| o as isize));
                    }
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

        // AOT-C event path: compile each event's FF-next + write-log to C,
        // keyed by Event.  `prepare_event` returns None on any uncovered stmt,
        // so the map holds only fully-emittable events; the rest stay on
        // Cranelift.  Built before `all_event_statements` is consumed below.
        // Only engage whole-module backends on big-enough modules — see
        // Config::aot_c_min_stmts.  Below threshold, per-chunk Cranelift
        // wins on compile latency.
        if crate::ir::opt::dataflow::enabled() && crate::ir::opt::dataflow::diag() {
            eprintln!(
                "[dataflow] module {}: size_ok={size_ok} aot_c={} 4state={} passes={} cone_inputs={}",
                src.name,
                context.config.aot_c,
                context.config.use_4state,
                cached.required_comb_passes,
                cached.cone_inputs.is_some()
            );
        }
        // A module below the size threshold, or one built with dataflow or
        // both compiled backends switched off on purpose, is not expected to
        // have it; reporting those would bury the declines that cost a big
        // module its settle.
        #[cfg(not(target_family = "wasm"))]
        let dataflow_candidate = size_ok
            && (context.config.aot_c || context.config.use_jit)
            && crate::ir::opt::dataflow::enabled();
        #[cfg(not(target_family = "wasm"))]
        let mut dataflow_declined: Option<String> = if dataflow_candidate {
            crate::ir::opt::dataflow::decline_reason(&context.config, cached.required_comb_passes)
        } else {
            None
        };
        #[cfg(not(target_family = "wasm"))]
        let dataflow_wanted = dataflow_candidate && dataflow_declined.is_none();
        #[cfg(not(target_family = "wasm"))]
        let dataflow_key =
            crate::ir::opt::dataflow::cache_key(key, &context.config, localize_info.as_ref());
        // The claim lives to the end of the build, past `cache_put`, so a
        // test building the same DUT meanwhile waits for this settle.
        #[cfg(not(target_family = "wasm"))]
        let (dataflow_cached, _dataflow_claim) = if dataflow_wanted {
            match crate::ir::opt::dataflow::cache_get(dataflow_key) {
                Ok(rt) => (Some(rt), None),
                Err(claim) => (None, claim),
            }
        } else {
            (None, None)
        };
        #[cfg(not(target_family = "wasm"))]
        let mut dataflow_plan: Option<crate::ir::opt::dataflow::DataflowPlan> =
            if dataflow_wanted && dataflow_cached.is_none() {
                let plan = cached
                    .cone_inputs
                    .as_deref()
                    .and_then(|ci| crate::ir::opt::dataflow::plan(&pre_jit_stmts, ci));
                if plan.is_none() {
                    dataflow_declined = Some(if cached.cone_inputs.is_none() {
                        "event comb writes unbounded".into()
                    } else {
                        "planner declined".into()
                    });
                }
                plan
            } else {
                None
            };
        // Events compiled now mark the dataflow cells reading what they store.
        #[cfg(not(target_family = "wasm"))]
        let dataflow_layout = {
            use crate::ir::opt::dataflow::{CellLayout, PartitionSpec};
            let root = dataflow_cached
                .as_ref()
                .map(|rt| &rt.plan)
                .or(dataflow_plan.as_ref());
            // The root first, at word 0: its cells mark the template
            // instances' words as later words of their own partition.
            let mut specs: Vec<PartitionSpec> = root
                .map(|p| PartitionSpec::root(p, 0))
                .into_iter()
                .collect();
            specs.extend(hier_partitions.iter().map(|(cells, ff_delta, comb_delta)| {
                PartitionSpec {
                    set: None,
                    comb_marked: &cells.comb_marked,
                    ff_marked: &cells.ff_marked,
                    always_run: &[],
                    cells: cells.cell_count(),
                    words: cells.words,
                    ff_base: *ff_delta,
                    comb_base: *comb_delta,
                }
            }));
            (!specs.is_empty()).then(|| CellLayout::new(&specs))
        };
        #[cfg(not(target_family = "wasm"))]
        if let (Some(plan), Some(layout)) = (dataflow_plan.as_mut(), dataflow_layout.as_ref()) {
            crate::ir::opt::dataflow::mark_instance_readers(plan, layout);
        }
        #[cfg(not(target_family = "wasm"))]
        {
            crate::backend::aot_c::emit::packed_array::set_banks(
                (context.config.aot_c
                    && !context.config.use_4state
                    && super::variable::packed_arrays_enabled())
                .then_some(&module_variable_meta),
            );
            crate::backend::aot_c::emit::set_dataflow_event_marks(
                dataflow_layout.as_ref().map(|l| Arc::new(l.store_marks())),
            );
            crate::backend::aot_c::emit::set_dataflow_ff_marks(
                dataflow_layout
                    .as_ref()
                    .map(|l| Arc::new(l.ff_store_marks())),
            );
        }
        // The dataflow source is the largest and is emitted last, so the
        // model's compiles wait for it to be queued, the events' through
        // their Cranelift JIT too; a model emitting none queues them at once.
        #[cfg(not(target_family = "wasm"))]
        let compile_batch = (dataflow_plan.is_some() && context.config.aot_c)
            .then(crate::backend::aot_c::emit::CompileBatch::begin);
        let whole_events: HashMap<Event, Arc<dyn CompiledWhole>> = if !size_ok {
            HashMap::default()
        } else {
            #[cfg(not(target_family = "wasm"))]
            crate::backend::aot_c::emit::begin_event_batch();
            let ctx = CompileCtx {
                config: &context.config,
                use_4state: context.config.use_4state,
                contains_compiled_block: false,
                df_marks: None,
            };
            let mut map = HashMap::default();
            // Every instance calling a shared body, so the body marks what
            // any of them has readers for.
            let mut peers: HashMap<usize, Vec<(isize, isize)>> = HashMap::default();
            for (nodes, _) in aot_nodes.values() {
                for s in nodes {
                    if let ProtoStatement::HierEvents(h) = s {
                        peers
                            .entry(Arc::as_ptr(&h.stmts) as usize)
                            .or_default()
                            .push((h.ff_delta, h.comb_delta));
                    }
                }
            }
            #[cfg(not(target_family = "wasm"))]
            crate::backend::aot_c::emit::set_tev_peers(Some(
                peers
                    .into_iter()
                    .map(|(k, mut v)| {
                        v.sort_unstable();
                        v.dedup();
                        (k, Arc::new(v))
                    })
                    .collect(),
            ));
            for (event, stmts) in all_event_statements.iter() {
                // `initial` and `final` blocks write FF slots directly (blocking
                // semantics via `make_ff_stores_direct`), not through the NBA
                // write log that whole-event backends emit.
                if event.is_initial()
                    || *event == Event::Final
                    || interprets_reset_event(event, stmts)
                {
                    continue;
                }
                let (stmts, gates) = match aot_nodes.get(event) {
                    Some((nodes, gates)) => (nodes.as_slice(), gates.as_slice()),
                    None => (
                        stmts.as_slice(),
                        event_gates.get(event).map_or(&[][..], |v| v.as_slice()),
                    ),
                };
                if let Some(whole) = context
                    .backends
                    .try_compile_whole_event(&ctx, event, stmts, gates)
                {
                    map.insert(event.clone(), whole);
                }
            }
            #[cfg(not(target_family = "wasm"))]
            crate::backend::aot_c::emit::finish_event_batch(context.config.aot_c_async);
            #[cfg(not(target_family = "wasm"))]
            crate::backend::aot_c::emit::set_tev_peers(None);
            map
        };
        #[cfg(not(target_family = "wasm"))]
        {
            crate::backend::aot_c::emit::packed_array::set_banks(None);
            crate::backend::aot_c::emit::set_dataflow_event_marks(None);
            crate::backend::aot_c::emit::set_dataflow_ff_marks(None);
        }
        #[cfg(not(target_family = "wasm"))]
        if (dataflow_plan.is_some() || dataflow_cached.is_some())
            && crate::ir::opt::dataflow::diag()
        {
            let marked = whole_events
                .values()
                .filter(|w| w.dataflow_marked())
                .count();
            eprintln!(
                "[dataflow] events: {} total, {} whole, {} marked",
                all_event_statements.len(),
                whole_events.len(),
                marked
            );
        }

        if std::env::var("VERYL_AOT_C_EVENT_DIAG").as_deref() == Ok("1") {
            for (event, stmts) in all_event_statements.iter() {
                eprintln!(
                    "[aot_event_module] module={:?} event={:?} top_stmts={} aot_c={}",
                    src.name,
                    event,
                    stmts.len(),
                    whole_events.contains_key(event),
                );
                // Census of EVERY uncovered statement, not just the first, so
                // one fix does not simply surface the next bail.
                #[cfg(not(target_family = "wasm"))]
                if !whole_events.contains_key(event) {
                    let census = crate::backend::aot_c::emit::event_uncovered_census(stmts);
                    let mut counts: HashMap<String, usize> = Default::default();
                    for c in census {
                        *counts.entry(c).or_default() += 1;
                    }
                    let mut v: Vec<_> = counts.into_iter().collect();
                    v.sort_by_key(|x| std::cmp::Reverse(x.1));
                    eprintln!(
                        "[aot_event_census] {} distinct uncovered event stmts:",
                        v.len()
                    );
                    for (k, n) in v.iter().take(40) {
                        eprintln!("  {n:6}x  {k}");
                    }
                }
            }
        }

        // Event statements preserve source order (no topological sorting).
        // NBA semantics: reads come from current, writes go to next, then
        // ff_commit copies next → current. Source order must be preserved
        // for sequential writes to the same variable.
        let mut event_gate_chunks: HashMap<Event, Vec<crate::ir::opt::event_gate::ChunkedGate>> =
            HashMap::default();
        // Cranelift event code marks the dataflow readers of its comb stores
        // the way the AOT-C event code does.
        #[cfg(not(target_family = "wasm"))]
        {
            context.df_event_marks = dataflow_layout.as_ref().map(|l| {
                let marks = crate::ir::opt::dataflow::EventMarks {
                    comb: l.store_marks(),
                    ff: l.ff_store_marks(),
                };
                let mut h = crate::backend::registry::Fp128::new();
                std::hash::Hash::hash(&marks, &mut h);
                (Arc::new(marks), h.finish_128())
            });
        }
        stage.mark("event aot_c");
        let mut event_jit_marked: HashSet<Event> = HashSet::default();
        let mut event_jit_ff_marked: HashSet<Event> = HashSet::default();
        let event_statements: HashMap<Event, ProtoStatements> = all_event_statements
            .into_iter()
            .map(|(event, stmts)| {
                // A testbench FF store writes its slot directly, which only
                // the interpreter does (`make_ff_stores_direct`); a compiled
                // chunk would push into the cycle write log instead, and
                // nothing applies one outside an event.  `precompile_tb_bodies`
                // is safe regardless: its own predicate declines any statement
                // that writes an FF.
                let tb_ff_store = (event.is_initial() || event == Event::Final)
                    && stmts.iter().any(ProtoStatement::writes_ff);
                #[cfg(not(target_family = "wasm"))]
                let stmts = if event.is_initial() {
                    precompile_tb_bodies(context, stmts, &tb_private)
                } else {
                    stmts
                };
                // precompile_tb_bodies is the only safe initial-block chunker:
                // it preserves a settle boundary after a DUT-visible write.
                // The general event chunker below can recombine that write
                // with a following guard, which then polls stale comb state.
                if event.is_initial() || tb_ff_store || interprets_reset_event(&event, &stmts) {
                    let stmts = ProtoStatements(vec![ProtoStatementBlock::Interpreted(stmts)]);
                    return (event, stmts);
                }
                // A whole-event function that already loaded runs every fire,
                // so per-statement code for it would never run.
                if !context.config.aot_c_validate
                    && whole_events.get(&event).is_some_and(|w| w.ready())
                {
                    event_gates.remove(&event);
                    let stmts = ProtoStatements(vec![ProtoStatementBlock::Interpreted(stmts)]);
                    return (event, stmts);
                }
                let covered = context
                    .df_event_marks
                    .as_ref()
                    .is_some_and(|(m, _)| crate::ir::opt::dataflow::stores_all_marked(&stmts, m));
                let ff_covered = context.df_event_marks.is_some()
                    && !context.config.use_4state
                    && crate::ir::opt::dataflow::ff_pushes_all_marked(&stmts);
                let stmts = match event_gates.remove(&event) {
                    Some(gates) if !context.config.use_4state => {
                        let (stmts, chunked) = try_jit_gated(context, stmts, gates);
                        event_gate_chunks.insert(event.clone(), chunked);
                        stmts
                    }
                    _ => try_jit(context, stmts),
                };
                // Interpreted code stores without marking.
                if covered
                    && let Some((m, _)) = context.df_event_marks.as_ref()
                    && stmts.0.iter().all(|b| match b {
                        ProtoStatementBlock::Interpreted(v) => !v
                            .iter()
                            .any(|s| crate::ir::opt::dataflow::writes_marked(s, m)),
                        ProtoStatementBlock::Compiled(_) => true,
                    })
                {
                    event_jit_marked.insert(event.clone());
                }
                // Interpreted code pushes without marking.
                if ff_covered
                    && stmts.0.iter().all(|b| match b {
                        ProtoStatementBlock::Interpreted(v) => {
                            !v.iter().any(crate::ir::opt::dataflow::writes_ff_unmarked)
                        }
                        ProtoStatementBlock::Compiled(_) => true,
                    })
                {
                    event_jit_ff_marked.insert(event.clone());
                }
                (event, stmts)
            })
            .collect();
        stage.mark("event jit");
        if context.df_event_marks.is_some() && crate::ir::opt::dataflow::diag() {
            eprintln!(
                "[dataflow] cranelift events marked: {}/{} (ff {})",
                event_jit_marked.len(),
                event_statements.len(),
                event_jit_ff_marked.len()
            );
            for (event, stmts) in &event_statements {
                let comb = event_jit_marked.contains(event);
                let ff = event_jit_ff_marked.contains(event);
                if comb && ff {
                    continue;
                }
                let interpreted: usize = stmts
                    .0
                    .iter()
                    .map(|b| match b {
                        ProtoStatementBlock::Interpreted(v) => v.len(),
                        ProtoStatementBlock::Compiled(_) => 0,
                    })
                    .sum();
                eprintln!(
                    "[dataflow]   unmarked event {event:?}: comb={comb} ff={ff} whole={} blocks={} interpreted_stmts={interpreted}",
                    whole_events.contains_key(event),
                    stmts.0.len(),
                );
            }
        }
        context.df_event_marks = None;

        #[cfg(not(target_family = "wasm"))]
        let dataflow_rt: Option<Arc<crate::ir::opt::dataflow::DataflowRt>> = dataflow_cached
            .or_else(|| {
                dataflow_plan.and_then(|plan| {
                    if !context.config.aot_c {
                        let jit = crate::ir::opt::dataflow::compile_jit(
                            &context.config,
                            &pre_jit_stmts,
                            &plan,
                        )?;
                        let rt = Arc::new(crate::ir::opt::dataflow::DataflowRt {
                            plan,
                            cell: Default::default(),
                            localized: Vec::new(),
                            jit: Some(jit),
                            jit_only: true,
                        });
                        crate::ir::opt::dataflow::cache_put(dataflow_key, Arc::clone(&rt));
                        return Some(rt);
                    }
                    if let Some((block, ranges)) = localize_info.as_ref() {
                        crate::backend::aot_c::emit::set_localize_blocklist(
                            block.clone(),
                            ranges.clone(),
                        );
                    }
                    let cell = crate::backend::aot_c::emit::prepare_dataflow(
                        &pre_jit_stmts,
                        &plan,
                        context.config.aot_c_async,
                    );
                    // Before the Cranelift cells below, which take a while.
                    if let Some(batch) = &compile_batch {
                        batch.submit();
                    }
                    crate::backend::aot_c::emit::clear_localize_blocklist();
                    if cell.is_none() && crate::ir::opt::dataflow::diag() {
                        eprintln!("[dataflow] declined: the emitter could not cover the cells");
                        // Every uncovered statement, not just the first, so
                        // one fix does not simply surface the next decline.
                        let census =
                            crate::backend::aot_c::emit::comb_uncovered_census(&pre_jit_stmts);
                        let mut counts: HashMap<String, usize> = Default::default();
                        for c in census {
                            *counts.entry(c).or_default() += 1;
                        }
                        let mut v: Vec<_> = counts.into_iter().collect();
                        v.sort_by_key(|x| std::cmp::Reverse(x.1));
                        eprintln!("[dataflow] {} distinct uncovered comb stmts:", v.len());
                        for (k, n) in v.iter().take(40) {
                            eprintln!("  {n:6}x  {k}");
                        }
                    }
                    let localized = crate::backend::aot_c::emit::take_last_localized_bytes();
                    let cell = cell?;
                    let jit = if cell.get().is_some() {
                        None
                    } else {
                        crate::ir::opt::dataflow::compile_jit(
                            &context.config,
                            &pre_jit_stmts,
                            &plan,
                        )
                    };
                    let rt = Arc::new(crate::ir::opt::dataflow::DataflowRt {
                        plan,
                        cell,
                        localized,
                        jit,
                        jit_only: false,
                    });
                    crate::ir::opt::dataflow::cache_put(dataflow_key, Arc::clone(&rt));
                    Some(rt)
                })
            });
        #[cfg(not(target_family = "wasm"))]
        drop(compile_batch);
        #[cfg(not(target_family = "wasm"))]
        // Template instances read their marks with or without a root set.
        let dataflow = dataflow_layout
            .filter(|_| dataflow_rt.is_some() || !hier_partitions.is_empty())
            .map(|layout| {
                Arc::new(crate::ir::opt::dataflow::CellSpace {
                    sets: dataflow_rt.into_iter().collect(),
                    layout,
                })
            });
        #[cfg(not(target_family = "wasm"))]
        if dataflow_wanted && dataflow.is_none() && dataflow_declined.is_none() {
            dataflow_declined = Some("the cells did not compile".into());
        }
        #[cfg(not(target_family = "wasm"))]
        if let Some(why) = dataflow_declined {
            let name = src.name.to_string();
            if crate::ir::opt::dataflow::diag() {
                eprintln!("[dataflow] declined {name}: {why}");
            }
            crate::residency::record_fallback("dataflow_declined", &name);
        }
        #[cfg(target_family = "wasm")]
        let dataflow: Option<Arc<crate::ir::opt::dataflow::CellSpace>> = None;

        stage.mark("post-event");

        Ok(ProtoModule {
            name: src.name,
            ports: src.ports.clone(),
            ff_bytes: context.ff_total_bytes,
            comb_bytes: context.comb_total_bytes,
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
            whole_events,
            external_components: all_external_components,
            tb_variables,
            tb_events,
            rtl_driven,
            fused_comb_offsets: cached.fused_offsets.clone(),
            comb_touched_offsets,
            event_comb_writes,
            event_access,
            gate_state_base,
            event_gate_flags,
            event_gates: event_gate_chunks,
            event_jit_marked,
            event_jit_ff_marked,
            settle_info: Default::default(),
        })
    }
}

/// ProtoStatement-walking per-FF-offset max-writes-in-any-execution-path
/// analysis.  Used by the `VERYL_FF_MULTI_WRITE_DIAG=1` diag block (above)
/// to corroborate the analyzer-IR multi_write_analysis result against the
/// post-build ProtoStatement view.  Not on the hot path.
///
/// This counts a loop as one iteration throughout, where the analyzer side
/// raises a partial write inside a runtime-bounded loop
/// (`multi_write_analysis::add_dst_write`), so the two differ there by design.
fn collect_max_writes(stmts: &[ProtoStatement]) -> HashMap<u32, u32> {
    let mut acc: HashMap<u32, u32> = HashMap::default();
    for s in stmts {
        let sub = collect_max_writes_one(s);
        for (off, n) in sub {
            *acc.entry(off).or_insert(0) += n;
        }
    }
    acc
}

fn collect_max_writes_one(stmt: &ProtoStatement) -> HashMap<u32, u32> {
    use crate::ir::statement::ProtoStatement as P;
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

/// Statement calls write their arguments into function storage. Those
/// writes must never generate clock or reset events.
pub(super) fn edge_signals(module: &air::Module) -> impl Iterator<Item = (&VarId, &air::Variable)> {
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

/// Comb storage components reach from Rust, outside any statement list.
fn component_comb_offsets(components: &[ProtoExternalComponent]) -> Vec<VarOffset> {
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

/// Offsets of the reset-typed variables in one module's meta.
fn collect_reset_offsets(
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

fn collect_reset_offsets_recursive(m: &ModuleVariableMeta, out: &mut crate::HashSet<VarOffset>) {
    collect_reset_offsets(&m.variable_meta, out);
    for child in m.children.iter() {
        collect_reset_offsets_recursive(child, out);
    }
}

/// The reset net an `if_reset` dispatch tests, or `None` for any other `if`.
fn reset_dispatch_key(
    x: &ProtoIfStatement,
    reset_offsets: &crate::HashSet<VarOffset>,
) -> Option<(VarOffset, Option<(usize, usize)>)> {
    match x.cond.as_ref()? {
        ProtoExpression::Variable {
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
/// not the input.  A fused group is ONE statement to the chunk budget, to the
/// AOT-C per-statement ceiling and to regalloc alike, so uncapped it defeats
/// all three at once.
const RESET_FUSE_MAX_MASS: usize = 1024;

/// The cap in force, with `VERYL_RESET_FUSE_MAX` overriding it (`0` = uncapped)
/// so a design's before/after can be measured from one binary.
fn reset_fuse_max_mass() -> usize {
    static V: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *V.get_or_init(|| {
        match std::env::var("VERYL_RESET_FUSE_MAX")
            .ok()
            .and_then(|s| s.parse::<usize>().ok())
        {
            Some(0) => usize::MAX,
            Some(n) => n,
            None => RESET_FUSE_MAX_MASS,
        }
    })
}

/// Fuse adjacent `if_reset` dispatches on the same reset net, up to
/// [`RESET_FUSE_MAX_MASS`] statements per group.
///
/// Sound because the analyzer rejects an `always_ff` that writes a reset-typed
/// variable, so nothing a clock event evaluates can change the condition
/// between two dispatches.  Only ADJACENT ones fuse, so nothing is reordered;
/// stopping early is equally safe — an unfused dispatch just tests reset itself.
fn merge_reset_dispatch(
    stmts: &mut Vec<ProtoStatement>,
    reset_offsets: &crate::HashSet<VarOffset>,
) {
    // `VERYL_RESET_FUSE=0` leaves each `if_reset` dispatch standing, so the
    // saving the fusion buys can be measured against it rather than assumed.
    if std::env::var("VERYL_RESET_FUSE").as_deref() == Ok("0") {
        return;
    }
    let diag = std::env::var("VERYL_RESET_FUSE_DIAG").as_deref() == Ok("1");
    let cap = reset_fuse_max_mass();
    let before = stmts.len();
    let mut out: Vec<ProtoStatement> = Vec::with_capacity(stmts.len());
    // How many source dispatches went into each output statement, so the diag
    // can report the reset tests actually saved rather than a statement count.
    let mut fused: Vec<usize> = Vec::with_capacity(stmts.len());
    let mut last_key: Option<(VarOffset, Option<(usize, usize)>)> = None;
    // Running size of the group at `out.last()`, carried rather than recomputed
    // (walking the growing tree per dispatch would be quadratic).
    let mut group_mass = 0usize;
    for stmt in stmts.drain(..) {
        let key = match &stmt {
            ProtoStatement::If(x) => reset_dispatch_key(x, reset_offsets),
            _ => None,
        };
        let mass = stmt.statement_mass();
        if key.is_some()
            && key == last_key
            && group_mass + mass <= cap
            && let Some(ProtoStatement::If(prev)) = out.last_mut()
        {
            let ProtoStatement::If(cur) = stmt else {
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

/// Every variable offset the settled comb list can touch, as a SUPERSET.
///
/// Consumed by the testbench's comb-dirty filter: a testbench statement that
/// writes nothing in here cannot change what the next comb evaluation reads,
/// so it does not have to invalidate the comb.
///
/// This deliberately does NOT reuse `ProtoStatement::gather_variable_offsets`
/// at block level. That one is tuned for dependency analysis and drops a
/// `CompiledBlock`'s FF offsets, which it is right to drop there and wrong to
/// drop here. So the walk is done here, unioning inputs and outputs alike —
/// over-approximating costs only a missed optimization, under-approximating
/// would silently skip a required settle, leaving a stale comb value to be
/// read as settled.
pub(crate) fn collect_comb_touched_offsets(stmts: &[ProtoStatement]) -> HashSet<VarOffset> {
    let mut acc = HashSet::default();
    walk_touched_offsets(stmts, &mut acc);
    acc
}

fn walk_touched_offsets(stmts: &[ProtoStatement], acc: &mut HashSet<VarOffset>) {
    fn walk(stmts: &[ProtoStatement], acc: &mut HashSet<VarOffset>) {
        let mut ins: Vec<VarOffset> = Vec::new();
        let mut outs: Vec<VarOffset> = Vec::new();
        for s in stmts {
            match s {
                ProtoStatement::SequentialBlock(body) => walk(body, acc),
                ProtoStatement::If(x) => {
                    if let Some(cond) = &x.cond {
                        cond.gather_variable_offsets(&mut ins);
                    }
                    walk(&x.true_side, acc);
                    walk(&x.false_side, acc);
                }
                ProtoStatement::Case(x) => {
                    for arm in &x.arms {
                        arm.cond.gather_variable_offsets(&mut ins);
                        walk(&arm.body, acc);
                    }
                    walk(&x.default, acc);
                }
                ProtoStatement::For(x) => {
                    // Written on every pass, so it belongs in the set even
                    // when the body does not read it.
                    acc.insert(x.var_offset);
                    for e in x.range.dynamic_bounds() {
                        e.gather_variable_offsets(&mut ins);
                    }
                    walk(&x.body, acc);
                }
                ProtoStatement::CompiledBlock(x) => {
                    acc.extend(x.input_offsets.iter().copied());
                    acc.extend(x.output_offsets.iter().copied());
                    for (dep_ins, dep_outs) in x.stmt_deps.iter() {
                        acc.extend(dep_ins.iter().copied());
                        acc.extend(dep_outs.iter().copied());
                    }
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

/// Give the readers that sit BETWEEN two writes of one comb variable their own
/// storage.
///
/// A reader between two versions observes the earlier one, but sharing one
/// offset forces a WAR edge to the later write, which can close a cycle the
/// circuit does not have.  Copying the earlier version into a temp right after
/// its write removes the edge without moving any computation; where the
/// versions this block produced form one static range, only that range is
/// copied and only readers within it are redirected.  Runs on the DEEP-SPLIT
/// table because only there is each write a separate statement.
fn rename_versions(
    stmts: &mut Vec<ProtoStatement>,
    blocks: &mut Vec<usize>,
    groups: &mut Vec<usize>,
    alloc: &mut dyn FnMut(usize, isize) -> isize,
) -> usize {
    // Offsets a runtime bit select touches.
    let mut dynamic: HashSet<VarOffset> = HashSet::default();
    for s in stmts.iter() {
        collect_dynamic_bases(s, &mut dynamic);
    }
    let accesses = AccessOffsets::collect(stmts.iter());

    let n = stmts.len();
    let mut writes: HashMap<VarOffset, Vec<usize>> = HashMap::default();
    let mut reads: HashMap<VarOffset, Vec<usize>> = HashMap::default();
    let mut widths: HashMap<VarOffset, usize> = HashMap::default();
    for (i, s) in stmts.iter().enumerate() {
        let mut ins = vec![];
        let mut outs = vec![];
        s.gather_variable_offsets(&mut ins, &mut outs);
        accesses.interior_writes(s, &mut outs);
        for o in outs.iter().filter(|o| !o.is_ff()) {
            let w = writes.entry(*o).or_default();
            if w.last() != Some(&i) {
                w.push(i);
            }
            if let Some(width) = assign_width_of(s, *o) {
                widths.entry(*o).or_insert(width);
            }
        }
        for o in ins.iter().filter(|o| !o.is_ff()) {
            let r = reads.entry(*o).or_default();
            if r.last() != Some(&i) {
                r.push(i);
            }
        }
    }

    struct Plan {
        after: usize,
        readers: Vec<usize>,
        from: VarOffset,
        to: VarOffset,
        width: usize,
        select: BitRange,
    }
    let mut plans: Vec<Plan> = Vec::new();
    let mut declined = 0usize;
    for (off, ws) in &writes {
        if ws.len() < 2 || dynamic.contains(off) {
            continue;
        }
        let Some(&width) = widths.get(off) else {
            continue;
        };
        let (first, last) = (ws[0], *ws.last().unwrap());
        // A reader through a runtime index names the whole array, which the
        // copy of one element cannot stand in for: it keeps its edges.
        let by_runtime_index = |r: usize| {
            let mut ranges = vec![];
            stmts[r].gather_dynamic_read_ranges(&mut ranges);
            dynamic_ranges_contain(&ranges, *off)
        };
        let mids: Vec<usize> = reads
            .get(off)
            .into_iter()
            .flatten()
            .copied()
            .filter(|&r| r > first && r < last && !ws.contains(&r) && !by_runtime_index(r))
            .collect();
        let (Some(&lo), Some(&hi)) = (mids.first(), mids.last()) else {
            continue;
        };
        // One gap only: readers on both sides of a write would need a temp per
        // gap, and the block they came from must be the producer's.
        if ws.iter().any(|&w| w > lo && w < hi) {
            continue;
        }
        let Some(&after) = ws.iter().rfind(|&&w| w < lo) else {
            continue;
        };
        if mids.iter().any(|&r| blocks[r] != blocks[after]) {
            continue;
        }
        // The copy holds the versions this block produced up to `after`.  A
        // whole-variable copy would also read bits only other statements
        // write, binding it to them for nothing, so where those versions
        // cover one range, copy just that range for the readers inside it.
        // Any other reader keeps the variable and its edges.
        let mut produced_spans: Vec<BitRange> = Vec::new();
        for &w in ws
            .iter()
            .filter(|&&w| w <= after && blocks[w] == blocks[after])
        {
            let mut outs = vec![];
            gather_bit_aware_outputs(&stmts[w], &mut outs);
            produced_spans.extend(outs.iter().filter(|(o, _)| o == off).map(|(_, r)| *r));
        }
        let produced = if produced_spans.iter().any(|r| r.is_none()) {
            None
        } else {
            let mut spans: Vec<(usize, usize)> = produced_spans
                .iter()
                .flatten()
                .map(|&(h, l)| (l, h))
                .collect();
            spans.sort_unstable();
            spans
                .into_iter()
                .try_fold(None::<(usize, usize)>, |acc, (l, h)| match acc {
                    None => Some(Some((l, h))),
                    Some((al, ah)) if l <= ah + 1 => Some(Some((al, ah.max(h)))),
                    Some(_) => None,
                })
                .flatten()
                .map(|(l, h)| (h, l))
                .filter(|&(hi, _)| hi < width)
        };
        let (select, readers) = match produced {
            Some((hi, lo)) => {
                let inside: Vec<usize> = mids
                    .iter()
                    .copied()
                    .filter(|&r| {
                        let mut reads = vec![];
                        stmts[r].gather_reads_with_ranges(&mut reads);
                        reads
                            .iter()
                            .filter(|(o, _)| o == off)
                            .all(|(_, rr)| rr.is_some_and(|(rh, rl)| lo <= rl && rh <= hi))
                    })
                    .collect();
                if inside.is_empty() {
                    continue;
                }
                (produced, inside)
            }
            None => (None, mids.clone()),
        };
        // The WAR edge this copy breaks is false when every write and
        // mid-reader is a piece of one conditional with differing tags.
        let group = groups[ws[0]];
        if group != 0
            && ws.iter().all(|&w| groups[w] == group)
            && mids.iter().all(|&r| groups[r] == group)
            && mids.iter().all(|&r| {
                let tr = branch_tag(&stmts[r]);
                tr != 0
                    && ws.iter().filter(|&&w| w > r).all(|&w| {
                        let tw = branch_tag(&stmts[w]);
                        tw != 0 && tw != tr
                    })
            })
        {
            declined += 1;
            continue;
        }
        let to = VarOffset::Comb(alloc(width, off.raw()));
        plans.push(Plan {
            after,
            readers,
            from: *off,
            to,
            width,
            select,
        });
    }
    if plans.is_empty() {
        return 0;
    }
    // Deterministic: allocation order already follows `writes`' iteration, so
    // sort by the position the copy lands at and then by the temp.
    plans.sort_by_key(|p| (p.after, p.to.raw()));

    let mut insert_at: HashMap<usize, Vec<ProtoStatement>> = HashMap::default();
    for p in &plans {
        for &r in &p.readers {
            let (from, to) = (p.from, p.to);
            stmts[r].remap_offsets_with(&|o| if o == from { to } else { o });
        }
        let whole = ProtoExpression::Variable {
            var_offset: p.from,
            select: None,
            dynamic_select: None,
            width: p.width,
            var_full_width: p.width,
            expr_context: crate::ir::ExpressionContext {
                width: p.width,
                signed: false,
            },
        };
        let expr = match p.select {
            Some((hi, lo)) => whole
                .bit_parallel_window(hi, lo)
                .expect("a plain variable read has every window"),
            None => whole,
        };
        insert_at
            .entry(p.after)
            .or_default()
            .push(ProtoStatement::Assign(ProtoAssignStatement {
                dst: p.to,
                dst_width: p.width,
                select: p.select,
                dynamic_select: None,
                rhs_select: None,
                expr,
                dst_ff_current_offset: 0,
                comb_direct: false,
                token: stmts[p.after].token().unwrap_or_default(),
            }));
    }

    let old_stmts = std::mem::take(stmts);
    let old_blocks = std::mem::take(blocks);
    let old_groups = std::mem::take(groups);
    for (i, s) in old_stmts.into_iter().enumerate() {
        stmts.push(s);
        blocks.push(old_blocks[i]);
        groups.push(old_groups[i]);
        if let Some(copies) = insert_at.remove(&i) {
            for c in copies {
                stmts.push(c);
                blocks.push(old_blocks[i]);
                // A copy runs unconditionally, so it is nobody's branch.
                groups.push(0);
            }
        }
    }
    debug_assert_eq!(stmts.len(), blocks.len());
    debug_assert_eq!(stmts.len(), groups.len());
    if declined > 0 && std::env::var("VERYL_PASS_DIAG").is_ok() {
        log::info!(
            "pass_diag: {declined} version copy/copies declined: their writes are alternatives \
             of one conditional, and the WAR edge they would break is false anyway"
        );
    }
    let _ = n;
    plans.len()
}

/// Width of the variable an `Assign` inside `stmt` writes to `off`.
pub(crate) fn assign_width_of(stmt: &ProtoStatement, off: VarOffset) -> Option<usize> {
    match stmt {
        ProtoStatement::Assign(a) if a.dst == off => Some(a.dst_width),
        ProtoStatement::If(x) => x
            .true_side
            .iter()
            .chain(&x.false_side)
            .find_map(|s| assign_width_of(s, off)),
        ProtoStatement::Case(x) => x
            .arms
            .iter()
            .flat_map(|a| a.body.iter())
            .chain(x.default.iter())
            .find_map(|s| assign_width_of(s, off)),
        ProtoStatement::For(x) => x.body.iter().find_map(|s| assign_width_of(s, off)),
        ProtoStatement::SequentialBlock(body) => body.iter().find_map(|s| assign_width_of(s, off)),
        _ => None,
    }
}

/// Offsets whose bits a runtime select reads or writes.
fn collect_dynamic_bases(stmt: &ProtoStatement, out: &mut HashSet<VarOffset>) {
    fn expr(e: &ProtoExpression, out: &mut HashSet<VarOffset>) {
        match e {
            ProtoExpression::Variable {
                var_offset,
                dynamic_select: Some(d),
                ..
            } => {
                out.insert(*var_offset);
                expr(&d.index_expr, out);
            }
            ProtoExpression::Variable { .. } | ProtoExpression::HierVariable(_) => {}
            ProtoExpression::Unary { x, .. } | ProtoExpression::Resize { x, .. } => expr(x, out),
            ProtoExpression::StringBytes {
                x, dynamic_select, ..
            } => {
                expr(x, out);
                if let Some(d) = dynamic_select {
                    expr(&d.index_expr, out);
                }
            }
            ProtoExpression::String { op, .. } => {
                for x in op.children() {
                    expr(x, out);
                }
            }
            ProtoExpression::Binary { x, y, .. } => {
                expr(x, out);
                expr(y, out);
            }
            ProtoExpression::Ternary {
                cond,
                true_expr,
                false_expr,
                ..
            } => {
                expr(cond, out);
                expr(true_expr, out);
                expr(false_expr, out);
            }
            ProtoExpression::Concatenation { elements, .. } => {
                for (e, _, _) in elements {
                    expr(e, out);
                }
            }
            _ => {}
        }
    }
    match stmt {
        ProtoStatement::Assign(a) => {
            if a.dynamic_select.is_some() {
                out.insert(a.dst);
            }
            expr(&a.expr, out);
        }
        ProtoStatement::If(x) => {
            if let Some(c) = &x.cond {
                expr(c, out);
            }
            for s in x.true_side.iter().chain(&x.false_side) {
                collect_dynamic_bases(s, out);
            }
        }
        ProtoStatement::Case(x) => {
            for a in &x.arms {
                expr(&a.cond, out);
                for s in &a.body {
                    collect_dynamic_bases(s, out);
                }
            }
            for s in &x.default {
                collect_dynamic_bases(s, out);
            }
        }
        ProtoStatement::For(x) => {
            for s in &x.body {
                collect_dynamic_bases(s, out);
            }
        }
        ProtoStatement::SequentialBlock(body) => {
            for s in body {
                collect_dynamic_bases(s, out);
            }
        }
        _ => {}
    }
}

#[cfg(test)]
mod event_written_comb_tests {
    use super::*;
    use crate::backend::ChunkArtifact;
    use crate::ir::statement::{ProtoTbMethodKind, ReadmemhElement};
    use crate::ir::{
        CompiledBlockStatement, ProtoAssignDynamicStatement, ProtoAssignStatement, ProtoExpression,
        ProtoSystemFunctionCall, VarOffset,
    };
    use veryl_analyzer::value::{Value, ValueU64};
    use veryl_parser::token_range::TokenRange;

    fn lit(payload: u64, width: usize) -> ProtoExpression {
        ProtoExpression::Value {
            value: Value::U64(ValueU64 {
                payload,
                mask_xz: 0,
                width: width as u32,
                signed: false,
            }),
            width,
            expr_context: crate::ir::ExpressionContext {
                width,
                signed: false,
            },
        }
    }

    /// `if (rst) { .. } else { .. }` on `rst`, the shape the fusion merges.
    fn reset_dispatch(rst: VarOffset) -> ProtoStatement {
        ProtoStatement::If(crate::ir::statement::ProtoIfStatement {
            cond: Some(ProtoExpression::Variable {
                var_offset: rst,
                select: None,
                dynamic_select: None,
                width: 1,
                var_full_width: 1,
                expr_context: crate::ir::ExpressionContext {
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
        // unbounded size — which is what defeats the chunk cap, the AOT-C
        // per-statement ceiling and Cranelift's register allocator at once.
        let rst = VarOffset::Comb(0x40);
        let mut resets = crate::HashSet::default();
        resets.insert(rst);
        let n = 3000;
        let mut stmts: Vec<ProtoStatement> = (0..n).map(|_| reset_dispatch(rst)).collect();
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

    fn cassign(dst: VarOffset, w: usize) -> ProtoStatement {
        ProtoStatement::Assign(ProtoAssignStatement {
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

    fn cdyn_write(base: isize, stride: isize, num: usize) -> ProtoStatement {
        ProtoStatement::AssignDynamic(Box::new(ProtoAssignDynamicStatement {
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

    fn events(stmts: Vec<ProtoStatement>) -> HashMap<Event, Vec<ProtoStatement>> {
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
        let stmts = vec![ProtoStatement::SystemFunctionCall(
            ProtoSystemFunctionCall::Readmemh {
                filename: crate::ir::ProtoText::constant("x.hex"),
                elements: vec![
                    ReadmemhElement {
                        current: VarOffset::Comb(0x30),
                        next_offset: None,
                    },
                    ReadmemhElement {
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
    fn walks_compiled_block_originals_and_disarms_without_them() {
        fn cb(originals: Vec<ProtoStatement>) -> ProtoStatement {
            unsafe extern "system" fn stub(_: *const u8, _: *const u8, _: *mut u8, _: isize) {}
            ProtoStatement::CompiledBlock(CompiledBlockStatement {
                artifact: std::sync::Arc::new(ChunkArtifact {
                    func: stub,
                    keepalive: None,
                    content_fp: None,
                }),
                ff_delta_bytes: 0,
                comb_delta_bytes: 0,
                input_offsets: vec![],
                output_offsets: vec![VarOffset::Comb(0x0), VarOffset::Comb(0x10)],
                ff_canonical_offsets: vec![],
                stmt_deps: std::sync::Arc::new(vec![]),
                original_stmts: std::sync::Arc::new(originals),
                shared: false,
                hier: None,
            })
        }
        // The originals\u2019 dynamic write taints the middle element the
        // compressed output list omits.
        let out =
            collect_event_written_comb(&events(vec![cb(vec![cdyn_write(0x0, 0x8, 3)])])).unwrap();
        assert!(out.contains(&0x8isize));
        // No originals: the writes are unboundable, the split must disarm.
        assert!(collect_event_written_comb(&events(vec![cb(vec![])])).is_none());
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
            event_comb_write_offsets(&[ProtoStatement::SequentialBlock(vec![
                cassign(VarOffset::Ff(0x8), 32),
                cassign(VarOffset::Comb(0x0), 32),
            ])]),
            Some(vec![(0x0, 0x3)])
        );
        // Readmemh writes elements directly — FF ones bypass the log.
        assert_eq!(
            event_comb_write_offsets(&[ProtoStatement::SystemFunctionCall(
                ProtoSystemFunctionCall::Readmemh {
                    filename: crate::ir::ProtoText::constant("x.hex"),
                    elements: vec![ReadmemhElement {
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
            event_comb_write_offsets(&[ProtoStatement::SystemFunctionCall(
                ProtoSystemFunctionCall::Display {
                    format_str: "x".into(),
                    args: vec![],
                }
            )]),
            Some(vec![])
        );
        // A tb-method return lands via a VarId outside the log.
        let call = |ret| ProtoStatement::TbMethodCall {
            inst: StrId::default(),
            method: ProtoTbMethodKind::RandomGet {
                width: 32,
                signed: false,
                ret,
            },
        };
        assert_eq!(event_comb_write_offsets(&[call(None)]), Some(vec![]));
        assert_eq!(
            event_comb_write_offsets(&[call(Some((
                crate::ir::VarId::SYNTHETIC,
                crate::ir::statement::RetWidthCheck::Dst,
            )))]),
            None
        );
    }

    #[test]
    fn disarms_on_a_tb_method_with_an_unresolvable_return() {
        let call = |ret| ProtoStatement::TbMethodCall {
            inst: StrId::default(),
            method: ProtoTbMethodKind::RandomGet {
                width: 32,
                signed: false,
                ret,
            },
        };
        assert!(collect_event_written_comb(&events(vec![call(None)])).is_some());
        assert!(
            collect_event_written_comb(&events(vec![call(Some((
                crate::ir::VarId::SYNTHETIC,
                crate::ir::statement::RetWidthCheck::Dst,
            )))]))
            .is_none()
        );
    }
}

#[cfg(test)]
mod reorder_in_place_tests {
    use super::{expand_in_place, permute_in_place};

    #[test]
    fn permute_matches_gather() {
        // Fixed points, a 2-cycle and a 3-cycle.
        let order = [3, 1, 6, 5, 4, 0, 2, 7];
        let mut v: Vec<String> = (0..order.len()).map(|i| i.to_string()).collect();
        let want: Vec<String> = order.iter().map(|&i| v[i].clone()).collect();
        permute_in_place(&mut v, &order);
        assert_eq!(v, want);
    }

    #[test]
    #[should_panic(expected = "repeated in permutation")]
    fn permute_rejects_a_repeated_index() {
        let mut v = [0, 1, 2];
        permute_in_place(&mut v, &[1, 1, 2]);
    }

    #[test]
    fn expand_keeps_order_past_capacity() {
        let mut v: Vec<usize> = Vec::with_capacity(4);
        v.extend([1, 0, 3, 2]);
        expand_in_place(&mut v, |x, out| out.extend(std::iter::repeat_n(x, x)));
        assert_eq!(v, [1, 3, 3, 3, 2, 2]);
    }
}
