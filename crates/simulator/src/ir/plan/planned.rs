//! A module converted, ordered and planned, with nothing compiled yet.

use crate::ir::analysis::event_access::EventAccess;
use crate::ir::opt::dataflow::{CellLayout, DataflowPlan, GateReads};
#[cfg(not(target_family = "wasm"))]
use crate::ir::opt::owners::OwnerInputs;
use crate::ir::plan::derived_clock::DerivedClockSchedule;
use crate::ir::plan::inst_layout::InstLayout;
use crate::ir::plan::site_table::SiteTable;
use crate::ir::variable::{ModuleVariableMeta, VarOffset, VariableMeta};
use crate::ir::{Event, VarId, VarPath, sir};
use crate::{HashMap, HashSet};
use std::sync::Arc;
use veryl_parser::resource_table::StrId;
use veryl_parser::token_range::TokenRange;

#[derive(serde::Serialize, serde::Deserialize)]
pub(crate) struct Planned {
    pub name: StrId,
    #[serde(with = "crate::ir::keep::encode::token")]
    pub token: TokenRange,
    pub ports: HashMap<VarPath, VarId>,
    pub ff_bytes: usize,
    pub comb_bytes: usize,
    pub module_variable_meta: ModuleVariableMeta,
    /// Every event's statements, template instances whole.
    pub events: HashMap<Event, Vec<sir::Statement>>,
    /// See `tb_private_offsets`.
    pub tb_private: HashSet<VarOffset>,
    pub comb_stmts: Arc<Vec<sir::Statement>>,
    /// The settle with its template cells numbered, if it has any; from
    /// `comb_stmts` as well.
    #[serde(skip)]
    pub hier_blocks: Option<Vec<sir::Statement>>,
    /// The templates whose instances own part of the dirty buffer, from
    /// `comb_stmts` too.
    #[serde(skip)]
    pub templates: Vec<Arc<crate::ir::hier::cells::HierCells>>,
    #[cfg(not(target_family = "wasm"))]
    pub cells: PlannedCells,
    pub required_comb_passes: usize,
    pub site_table: SiteTable,
    pub inst_layout: InstLayout,
    pub derived_clock_schedule: DerivedClockSchedule,
    pub nontrivial_comb_scc: usize,
    pub hier_shared_blocks: usize,
    pub master_cone: Option<PlannedCone>,
    pub external_components: Vec<sir::ExternalComponent>,
    pub tb_variables: HashMap<VarId, VariableMeta>,
    pub tb_events: HashMap<StrId, Event>,
    pub rtl_driven: HashSet<VarOffset>,
    pub fused_comb_offsets: Vec<isize>,
    pub comb_touched_offsets: Arc<HashSet<VarOffset>>,
    pub event_comb_writes: HashMap<Event, Option<Vec<(isize, isize)>>>,
    pub event_access: HashMap<Event, Option<EventAccess>>,
    pub gate_state_base: u32,
    pub gate_numbers: HashMap<Event, (u32, u32)>,
}

/// The statements of `BuiltModule::master_cone` and the cells it rewrites.
pub(crate) type PlannedCone = (Vec<sir::Statement>, Vec<(u32, u32)>);

/// The dataflow settle as planned.
#[cfg(not(target_family = "wasm"))]
#[derive(serde::Serialize, serde::Deserialize)]
pub(crate) struct PlannedCells {
    pub wanted: bool,
    /// Why there is no plan where one was wanted.
    pub declined: Option<String>,
    pub plan: Option<Arc<DataflowPlan>>,
    /// Whether that is the plan of an earlier build in this process.
    #[serde(skip)]
    pub known: bool,
    /// See `cell_layout`.
    #[serde(skip)]
    pub layout: Option<CellLayout>,
    pub inputs: Option<Arc<OwnerInputs>>,
    pub localize: Option<crate::ir::plan::planned::LocalizeInfo>,
    pub gates: Vec<GateReads>,
    pub key: u128,
}

#[cfg(not(target_family = "wasm"))]
impl PlannedCells {
    /// Whether every pass runs all cells, as no marks can lead it.
    pub fn whole(&self) -> bool {
        self.plan.as_ref().is_some_and(|p| p.whole)
    }
}

/// Names the cells of `stmts` within the process: the comb pipeline's key pins what `stmts` came from, but
/// their order and places may follow an earlier build, so they count too, as
/// does what else the compile reads.  The cache outlives a build session, so
/// it sees every config a process builds with.
#[cfg(not(target_family = "wasm"))]
pub(crate) fn cells_key(
    comb_key: u128,
    stmts: &[sir::Statement],
    config: &crate::ir::Config,
    localize: Option<&LocalizeInfo>,
    gates: &[GateReads],
) -> u128 {
    use std::hash::Hash;
    let mut h = crate::fingerprint::Fp128::new();
    stmts.hash(&mut h);
    // The FF layout the plan's FF spans and next-slot aliases come from.
    config.disable_ff_opt.hash(&mut h);
    // The bytes a cell may keep in registers.
    localize
        .map(|(block, ranges)| {
            let mut block: Vec<isize> = block.iter().copied().collect();
            block.sort_unstable();
            (block, ranges)
        })
        .hash(&mut h);
    gates.hash(&mut h);
    comb_key ^ h.finish_128()
}

/// The dirty buffer of a settle by `root` and template instances.
#[cfg(not(target_family = "wasm"))]
pub(crate) fn cell_layout(
    root: Option<&DataflowPlan>,
    instances: &[crate::ir::hier::cells::Instance],
) -> Option<CellLayout> {
    use crate::ir::opt::dataflow::PartitionSpec;
    // The root first, at word 0: its cells mark the template instances' words
    // as later words of their own partition.
    let root = root.map(PartitionSpec::root);
    let templates = crate::ir::hier::cells::templates(instances);
    let number = |cells| templates.iter().position(|t| Arc::ptr_eq(t, cells));
    let mut specs: Vec<PartitionSpec> = root.into_iter().collect();
    specs.extend(
        instances
            .iter()
            .map(|(cells, ff_delta, comb_delta)| PartitionSpec {
                template: number(cells).map(|t| t as u32),
                comb_marked: &cells.plan.comb_marked,
                ff_marked: &cells.plan.ff_marked,
                always_run: &[],
                cells: cells.cell_count(),
                words: cells.words,
                gates: 0,
                ff_base: *ff_delta,
                comb_base: *comb_delta,
            }),
    );
    (!specs.is_empty()).then(|| CellLayout::new(&specs))
}

/// Comb offsets a cell must not keep in a register, and the runtime-indexed
/// array ranges `(base, elements, stride)`, precomputed in
/// `BuiltModule::conv` while events and derived-clock candidates are in scope
/// (see `cell_locals`).
pub type LocalizeInfo = (crate::HashSet<isize>, Vec<(isize, usize, isize)>);

#[cfg(all(test, not(target_family = "wasm")))]
mod tests {
    use super::*;
    use crate::ir::opt::dataflow::tests::assign;

    #[test]
    fn cache_key_tells_the_places_of_the_statements_apart() {
        let config = crate::ir::Config::default();
        let key = |at: isize| cells_key(7, &[assign(at, 16)], &config, None, &[]);
        assert_eq!(key(0), key(0));
        assert_ne!(key(0), key(8));
    }

    #[test]
    fn cache_key_tells_compile_configs_apart() {
        let base = crate::ir::Config::default();
        let key = |config: &crate::ir::Config, localize| cells_key(7, &[], config, localize, &[]);
        let block: LocalizeInfo = ([4, 12].into_iter().collect(), vec![]);
        let same: LocalizeInfo = ([12, 4].into_iter().collect(), vec![]);
        let other: LocalizeInfo = ([4].into_iter().collect(), vec![]);
        assert_eq!(key(&base, None), key(&base.clone(), None));
        assert_eq!(key(&base, Some(&block)), key(&base, Some(&same)));
        assert_ne!(key(&base, Some(&block)), key(&base, Some(&other)));
        assert_ne!(key(&base, None), key(&base, Some(&block)));
        let no_ff_opt = crate::ir::Config {
            disable_ff_opt: true,
            ..base.clone()
        };
        assert_ne!(key(&base, None), key(&no_ff_opt, None));
    }
}
