//! Plans on disk, for the next build of the same sources.
//!
//! A file holds a whole `Planned` under a key its maker derives from every
//! input of the build. The code it leads to is not in it: finishing the plan
//! finds that in the code files.

#[cfg(not(target_family = "wasm"))]
use crate::backend::code_cache;
#[cfg(not(target_family = "wasm"))]
use crate::ir::hier::cells::{Instance, assign_partitions, templates};
#[cfg(not(target_family = "wasm"))]
use crate::ir::keep::encode::{File, read, shared, value, write};
#[cfg(not(target_family = "wasm"))]
use crate::ir::opt::dataflow::{mark_instance_readers, plan_gated};
#[cfg(not(target_family = "wasm"))]
use crate::ir::plan::planned::{Planned, cell_layout};
#[cfg(not(target_family = "wasm"))]
use crate::ir::{Config, sir};
#[cfg(not(target_family = "wasm"))]
use veryl_parser::resource_table::StrId;

/// How many plans of a top stay as its design is edited: enough that undoing
/// an edit, or choosing other tests, still finds one.
#[cfg(not(target_family = "wasm"))]
pub(crate) const PLANS: usize = 3;

/// Whether the file form can hold `plan`.
#[cfg(not(target_family = "wasm"))]
fn is_keepable(plan: &Planned) -> bool {
    !plan.cells.known
        // Every build has to warn of more passes.
        && plan.required_comb_passes <= 1
}

/// The key of the plan of `top` in a session building `tops` from `sources`.
/// `None` where a build may not be answered from a file.
#[cfg(not(target_family = "wasm"))]
pub(crate) fn key(
    sources: &str,
    top: StrId,
    tops: &[StrId],
    config: &Config,
) -> Option<code_cache::Key> {
    use crate::ir::opt::{comb_fusion, dead_var_dce, field_unfuse, regroup};
    // The check runs against what only a conversion makes.
    if !config.use_jit || config.validate {
        return None;
    }
    let four = config.use_4state;
    let config = (
        four,
        config.abstract_reset_active_high,
        config.abstract_reset_sync,
        config.disable_ff_opt,
        config.allow_multi_pass,
        config.dut_reuse,
        config.hier_templates,
        &config.shared_modules,
    );
    // What a waveform dump turns off.
    let passes = (
        comb_fusion::enabled(four),
        dead_var_dce::enabled(),
        field_unfuse::enabled(four),
        crate::backend::cell_locals::enabled(),
    );
    let mut names: Vec<String> = tops.iter().map(StrId::to_string).collect();
    names.sort_unstable();
    let run = (crate::sim_threads::threads(), regroup::mode());
    let rest = (sources, top.to_string(), names, config, passes, run);
    code_cache::key("plan", &[], rest)
}

#[cfg(not(target_family = "wasm"))]
pub(crate) fn save(key: code_cache::Key, plan: &Planned) {
    if let Some(file) = encode(plan) {
        code_cache::save_bytes(key, &file);
    }
}

/// The plans of every top a session is to build, which then needs no analysis
/// of the sources.
#[cfg(not(target_family = "wasm"))]
pub struct KeptPlans {
    pub(crate) tops: Vec<StrId>,
    pub(crate) plans: std::sync::Mutex<crate::HashMap<StrId, Planned>>,
}

#[cfg(not(target_family = "wasm"))]
impl KeptPlans {
    /// `None` unless `BuildSession::keep_plans` left all of them. The sources
    /// have to be in the text table for the errors of a run to show them.
    pub fn load(sources: &str, config: &Config, tops: &[StrId]) -> Option<Self> {
        use veryl_parser::{resource_table, text_table};
        let mut files = Vec::new();
        for &top in tops {
            let key = key(sources, top, tops, config)?;
            files.push((key, top, read(&code_cache::load_bytes(key)?)?));
        }
        // Named here, a string has one number in all the threads.
        for (_, _, file) in &files {
            for x in &file.strings {
                resource_table::insert_str(x);
            }
            for x in &file.paths {
                resource_table::insert_path(x);
            }
        }
        let names = resource_table::export_tables();
        let texts = text_table::export_tables();
        let load = |(key, top, file): (code_cache::Key, StrId, File)| {
            resource_table::import_tables(&names);
            text_table::import_tables(&texts);
            Some((top, resume(key, file, config)?))
        };
        let plans: Option<crate::HashMap<StrId, Planned>> = std::thread::scope(|s| {
            let load = &load;
            let spawn = |file| {
                std::thread::Builder::new()
                    .stack_size(crate::IR_WALK_STACK_BYTES)
                    .spawn_scoped(s, move || load(file))
                    .expect("spawn plan loader")
            };
            let threads: Vec<_> = files.into_iter().map(spawn).collect();
            threads.into_iter().map(|x| x.join().unwrap()).collect()
        });
        let plans = plans?;
        // A top built twice would find its plan taken.
        (plans.len() == tops.len()).then(|| Self {
            tops: tops.to_vec(),
            plans: plans.into(),
        })
    }
}

#[cfg(not(target_family = "wasm"))]
pub(crate) fn load(key: code_cache::Key, config: &Config) -> Option<Planned> {
    resume(key, read(&code_cache::load_bytes(key)?)?, config)
}

#[cfg(not(target_family = "wasm"))]
fn resume(key: code_cache::Key, file: File, config: &Config) -> Option<Planned> {
    let from = file.grouping;
    let (mut plan, regrouped, instances) = decode(file, config)?;
    // A run has left a better grouping since. The cells of the root mark those
    // of the templates, so they follow.
    if regrouped || grouping(&plan) != from {
        let inputs = plan.cells.inputs.as_deref()?;
        let root = plan_gated(&plan.comb_stmts, inputs, &plan.cells.gates)?;
        plan.cells.plan = Some(root.into());
        plan.cells.layout = cell_layout(plan.cells.plan.as_deref(), &instances);
        let cells = &mut plan.cells;
        mark_instance_readers(
            std::sync::Arc::make_mut(cells.plan.as_mut()?),
            cells.layout.as_ref()?,
        );
        save(key, &plan);
    }
    Some(plan)
}

/// Makes the settle of template instances again, which a file leaves out.
#[cfg(not(target_family = "wasm"))]
fn link(plan: &mut Planned) -> Vec<Instance> {
    let stmts = &plan.comb_stmts;
    let of_template = |s: &sir::Statement| matches!(s, sir::Statement::TemplateCall(_));
    let mut instances = Vec::new();
    if stmts.iter().any(of_template) {
        let mut blocks = stmts.to_vec();
        instances = assign_partitions(&mut blocks).0;
        plan.templates = templates(&instances);
        plan.hier_blocks = Some(blocks);
    }
    instances
}

/// What a later build would read of `plan`; `None` when it stays unkept.
#[cfg(not(target_family = "wasm"))]
fn encode(plan: &Planned) -> Option<Vec<u8>> {
    if !is_keepable(plan) {
        return None;
    }
    shared::begin(None);
    let file = write(plan, grouping(plan));
    shared::end();
    file
}

#[cfg(not(target_family = "wasm"))]
/// The plan, whether its templates got other cells than it was made with, and
/// its template instances.
fn decode(file: File, config: &Config) -> Option<(Planned, bool, Vec<Instance>)> {
    shared::begin(Some(config));
    let plan = value::<Planned>(&file);
    let regrouped = shared::end();
    let mut plan = plan?;
    let instances = link(&mut plan);
    plan.cells.layout = cell_layout(plan.cells.plan.as_deref(), &instances);
    Some((plan, regrouped, instances))
}

#[cfg(all(test, not(target_family = "wasm")))]
pub(crate) fn round_trip(plan: Planned, config: &Config) -> Planned {
    if !crate::ir::keep::encode::tests_round_trip() || !is_keepable(&plan) {
        return plan;
    }
    let file = encode(&plan).expect("a keepable plan has a file form");
    let plan = read(&file).and_then(|x| decode(x, config));
    plan.expect("the file reads back").0
}

/// What stands for the grouping the next plan of the same comb would use.
#[cfg(not(target_family = "wasm"))]
fn grouping(plan: &Planned) -> Option<[u8; 16]> {
    let root = plan.cells.plan.as_ref()?;
    root.regroup.as_ref()?.saved_as()
}
