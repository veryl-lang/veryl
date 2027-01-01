use crate::HashMap;
use crate::HashSet;
use crate::backend::Compiler;
use crate::ir::Config;
use crate::ir::VarId;
use crate::ir::VariableMeta;
use crate::ir::sir;
use crate::ir::variable::VarOffset;
use crate::simulator_error::SimulatorError;
use std::sync::Arc;
use veryl_analyzer::ir as air;
use veryl_analyzer::symbol::Affiliation;

pub struct ScopeContext {
    pub variable_meta: HashMap<VarId, VariableMeta>,
    pub analyzer_context: veryl_analyzer::conv::Context,
    pub ff_table: Arc<air::FfTable>,
    /// `(active low, synchronous)` a polarity-agnostic `reset` net of this
    /// module takes from the instance ports it is wired to.  `None` when
    /// those ports disagree; absent when none of them declares a polarity,
    /// which leaves the project's `reset_type` to decide.
    pub inst_reset_kind: HashMap<VarId, Option<(bool, bool)>>,
    /// Lazily-built reverse index `comb byte offset -> owning VarId` for
    /// variables affiliated with a function body.  Used to relocate the
    /// inlined-function storage per call-site (see the `FunctionCall`
    /// factor in `expression.rs`).  `None` until first queried.
    pub func_offset_index: Option<HashMap<isize, VarId>>,
    pub ff_shadow_offsets: Option<HashMap<isize, isize>>,
}

impl ScopeContext {
    /// An initial block writes both slots of a dual-slot FF. Cache their
    /// locations once so initializing an array element costs one lookup.
    pub fn ff_shadow_offset(&mut self, off: isize) -> Option<isize> {
        self.ff_shadow_offsets
            .get_or_insert_with(|| {
                self.variable_meta
                    .values()
                    .flat_map(|meta| &meta.elements)
                    .filter(|e| e.is_ff() && e.current_offset() != e.next_offset)
                    .map(|e| (e.current_offset(), e.next_offset))
                    .collect()
            })
            .get(&off)
            .copied()
    }

    /// Map a comb byte offset to the function-affiliated variable that owns
    /// it, or `None` if the offset belongs to a non-function (module /
    /// always-block) variable.  Builds the index on first call.
    pub fn func_offset_varid(&mut self, off: isize) -> Option<VarId> {
        if self.func_offset_index.is_none() {
            let mut idx: HashMap<isize, VarId> = HashMap::default();
            for (vid, var) in &self.analyzer_context.variables {
                if var.affiliation != Affiliation::Function {
                    continue;
                }
                if let Some(meta) = self.variable_meta.get(vid) {
                    for e in &meta.elements {
                        if let VarOffset::Comb(o) = e.current {
                            idx.insert(o, *vid);
                        }
                    }
                }
            }
            self.func_offset_index = Some(idx);
        }
        self.func_offset_index.as_ref().unwrap().get(&off).copied()
    }
}

/// What the conversion of a module derives from its declarations alone, the
/// same for every instance.
pub(crate) struct PreparedModule {
    pub declarations: Vec<air::Declaration>,
    pub ff_table: Arc<air::FfTable>,
    pub multi_write: HashSet<(VarId, usize)>,
    pub dyn_indexed: HashSet<VarId>,
    pub string_widths: crate::ir::variable::StringLayout,
}

#[derive(Default)]
pub struct Context {
    pub config: Config,
    pub scope_contexts: Vec<ScopeContext>,
    pub ff_total_bytes: usize,
    pub comb_total_bytes: usize,
    pub pending_statements: Vec<sir::Statement>,
    /// `peeled_declarations` of each instantiated component, so identical
    /// instances peel once.  Keyed by the `Arc`'s address: the analyzer gives
    /// each parameter specialization its own.
    pub peel_cache: HashMap<*const air::Component, Option<Vec<air::Declaration>>>,
    /// Each instantiated component's functions after `lower_function_loops`,
    /// keyed as `peel_cache` is, so identical instances lower once; `None`
    /// when lowering changed nothing and the component's own map serves.
    pub lowered_functions: HashMap<*const air::Component, Option<HashMap<VarId, air::Function>>>,
    /// What each instantiated component is converted from, keyed as
    /// `peel_cache` is.
    pub(crate) prepared: HashMap<*const air::Component, Arc<PreparedModule>>,
    /// `nested_tb::has_testbench` of each instantiated component.
    pub testbench_cache: HashMap<*const air::Component, bool>,
    pub expanding_functions: HashSet<VarId>,
    pub in_initial: bool,
    /// True while converting an `always_comb` / `assign` body.
    ///
    /// A combinational write reaches FF storage where an `always_ff` writes
    /// OTHER bits of the same packed word, or where a runtime-indexed array
    /// forced every element FF.  It has no NBA delay, so it stores directly
    /// into the current slot and pushes no write-log entry; see
    /// `sir::AssignStatement::comb_direct`.
    pub in_comb: bool,
    /// Next-slot mirrors of `comb_direct` writes, drained by the
    /// `Vec<sir::Statement>` conversion that wraps the statement.
    pub comb_ff_mirror: Vec<sir::Statement>,
    /// True while converting a de-aliased DUT's subtree, so only the topmost
    /// boundary is de-aliased — the DUT's internals stay aliased (they relocate
    /// uniformly with it, no per-cycle boundary copies on hot paths).
    pub in_reuse_dut: bool,
    /// The groups of the templates whose conversions enclose the current one.
    pub hier_open: Vec<usize>,
    /// The parameters read from storage instead of folded while converting
    /// a template of several specializations (`TemplateSet::lifted`).
    pub hier_lifted: Option<Arc<HashSet<veryl_parser::resource_table::StrId>>>,
    /// Why the hierarchy templates fell back to flat statements: the
    /// conversion then differs from one without templates, so the caller
    /// converts again with them off.
    pub hier_fell_back: Option<String>,
    /// Shared only by builds in the same `BuildSession`.
    pub(crate) dut_reuse: Arc<crate::ir::convert::reuse::DutReuseCache>,
    pub(crate) comb_cache: Arc<crate::ir::comb::cache::CombPipelineCache>,
    pub compiler: Compiler,
    /// See `alloc_internal_event_id`.
    pub internal_event_ids_allocated: u32,
    /// Per-call-site copies of a function's comb scratch, as
    /// `(old_offset, new_offset, bytes)`.  A copy carries no `VariableMeta`,
    /// so without this record nothing owns it and `cone_order` pins every
    /// statement touching it to the root.
    pub comb_reloc: Vec<(isize, isize, usize)>,
    /// While events compile: the dataflow marks their comb stores and FF log
    /// pushes set, with a fingerprint for the code cache.
    pub df_event_marks: Option<(crate::marks::StoreMarks, u128)>,
    /// What the last build of the module being converted chose.
    pub(crate) last: crate::ir::keep::last_build::LastBuild,
    /// Templates planned so far, by name.
    pub(crate) templates: HashMap<veryl_parser::resource_table::StrId, u32>,
    /// Where to keep the plan of the module being converted.
    #[cfg(not(target_family = "wasm"))]
    pub(crate) keep_as: Option<crate::backend::code_cache::Key>,
}

impl Context {
    pub fn scope(&mut self) -> &mut ScopeContext {
        self.scope_contexts.last_mut().unwrap()
    }

    /// Mint a globally-unique VarId for an event declared inside a child
    /// instance.  Ids come from the top of the u32 range (just below
    /// `VarId::SYNTHETIC`), which real per-scope ids never reach, so the
    /// inst-boundary event remap is a guaranteed no-op for them at every
    /// ancestor level.  See the re-key in `InstDeclaration`'s `Conv` impl
    /// (ir/declaration.rs) for the collision this prevents.
    pub fn alloc_internal_event_id(&mut self) -> VarId {
        self.internal_event_ids_allocated += 1;
        // SYNTHETIC is u32::MAX; start below it.  Real ids count up from
        // 0, so the ranges meet only after ~2^31 allocations.
        debug_assert!(
            self.internal_event_ids_allocated < u32::MAX / 2,
            "internal event id allocator exhausted its half of the u32 range"
        );
        VarId::from_raw(u32::MAX - self.internal_event_ids_allocated)
    }

    /// Whether `id` came from `alloc_internal_event_id`.
    pub fn is_internal_event_id(id: VarId) -> bool {
        id > VarId::from_raw(u32::MAX / 2)
    }
}

pub trait Conv<T>: Sized {
    fn conv(context: &mut Context, src: T) -> Result<Self, SimulatorError>;
}
