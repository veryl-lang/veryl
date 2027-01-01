//! sir::Statement / analyzer-IR optimization passes.
//!
//! These passes serve compiled code: on wasm they degrade to identity /
//! empty stubs so `BuiltModule::conv` and friends can call the public
//! API without inline `#[cfg]` branches at every site.

#[cfg(not(target_family = "wasm"))]
pub(crate) mod comb_fusion;
pub(crate) mod cone_order;
pub(crate) mod dataflow;
#[cfg(not(target_family = "wasm"))]
pub(crate) mod dead_var_dce;
#[cfg(not(target_family = "wasm"))]
pub(crate) mod dup_assign_dce;
#[cfg(not(target_family = "wasm"))]
pub(crate) mod field_unfuse;
#[cfg(not(target_family = "wasm"))]
pub(crate) mod multi_write_analysis;
pub(crate) mod owners;
pub(crate) mod ranges;
#[cfg(not(target_family = "wasm"))]
pub(crate) mod regroup;
pub(crate) mod statement_gate;

#[cfg(not(target_family = "wasm"))]
pub(crate) mod version_split;

#[cfg(target_family = "wasm")]
pub(crate) mod multi_write_analysis {
    use crate::HashSet;
    use veryl_analyzer::conv::Context as AnalyzerContext;
    use veryl_analyzer::ir as air;
    use veryl_analyzer::ir::VarId;
    pub fn analyze_multi_write(
        _decls: &[air::Declaration],
        _analyzer_ctx: &mut AnalyzerContext,
        _force_all_ff: bool,
    ) -> HashSet<(VarId, usize)> {
        HashSet::default()
    }
    pub fn collect_dyn_indexed_vars(_decls: &[air::Declaration]) -> HashSet<VarId> {
        HashSet::default()
    }
}

#[cfg(target_family = "wasm")]
pub(crate) mod comb_fusion {
    use crate::ir::event::Event;
    use crate::ir::sir;
    use crate::ir::variable::VarOffset;
    use crate::{HashMap, HashSet};
    pub fn enabled(_use_4state: bool) -> bool {
        false
    }
    pub fn force_disable() {}
    pub fn inline_single_readers(
        stmts: Vec<sir::Statement>,
        _events: &HashMap<Event, Vec<sir::Statement>>,
        _externals_extra: &HashSet<VarOffset>,
    ) -> (Vec<sir::Statement>, Vec<isize>, Vec<isize>) {
        (stmts, Vec::new(), Vec::new())
    }
}

#[cfg(target_family = "wasm")]
pub(crate) mod dup_assign_dce {
    use crate::ir::sir;
    pub fn dce_aggressive(stmts: Vec<sir::Statement>) -> Vec<sir::Statement> {
        stmts
    }
}

#[cfg(target_family = "wasm")]
pub(crate) mod field_unfuse {
    use crate::ir::event::Event;
    use crate::ir::sir;
    use crate::{HashMap, HashSet};

    #[derive(Default, Debug)]
    pub struct RunStats;

    pub fn enabled(_use_4state: bool) -> bool {
        false
    }
    pub fn force_disable() {}
    pub fn event_census_digest(_events: &HashMap<Event, Vec<sir::Statement>>) -> u128 {
        0
    }
    pub fn run(
        _unified: &mut [sir::Statement],
        _event_statements: &HashMap<Event, Vec<sir::Statement>>,
        _blocklist: &HashSet<isize>,
        _alloc: &mut dyn FnMut(usize) -> isize,
        _comb_reloc: &mut Vec<(isize, isize, usize)>,
        _use_4state: bool,
    ) -> RunStats {
        RunStats
    }
}

#[cfg(target_family = "wasm")]
pub(crate) mod dead_var_dce {
    use crate::HashSet;
    use crate::ir::sir;
    use crate::ir::variable::VarOffset;
    pub fn enabled() -> bool {
        false
    }
    pub fn force_disable() {}
    pub fn census_digest(_slices: &[&[sir::Statement]]) -> u64 {
        0
    }
    pub fn collect_dead_closure(
        _slices: &[&[sir::Statement]],
        _protect: &HashSet<VarOffset>,
    ) -> HashSet<VarOffset> {
        HashSet::default()
    }
    pub fn apply_counting(
        stmts: Vec<sir::Statement>,
        _dead: &HashSet<VarOffset>,
    ) -> (Vec<sir::Statement>, usize) {
        (stmts, 0)
    }
    pub fn apply_to_hier_events(
        _events: &mut crate::HashMap<crate::ir::Event, Vec<sir::Statement>>,
        _dead: &HashSet<VarOffset>,
    ) {
    }
    pub fn localize_comb_ranges(_comb: &[sir::Statement]) -> Vec<(isize, usize, isize)> {
        Vec::new()
    }
    pub fn collect_localize_info(
        _event_slices: &[&[sir::Statement]],
    ) -> (HashSet<VarOffset>, Vec<(isize, usize, isize)>) {
        (HashSet::default(), Vec::new())
    }
}

#[cfg(target_family = "wasm")]
pub(crate) mod version_split {
    use crate::ir::sir;

    #[derive(Default, Debug)]
    pub struct RunStats;

    pub fn pass_enabled(_use_4state: bool) -> bool {
        false
    }
    pub fn run(
        _stmts: &mut [sir::Statement],
        _alloc: &mut dyn FnMut(usize, isize) -> isize,
    ) -> RunStats {
        RunStats
    }
    pub fn accumulate(_s: &RunStats) {}
    pub fn totals_line() -> String {
        String::new()
    }
}
