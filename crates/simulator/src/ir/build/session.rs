use crate::backend::Compiler;
#[cfg(not(target_family = "wasm"))]
use crate::backend::code_cache::Key;
#[cfg(not(target_family = "wasm"))]
use crate::ir::build::kept;
use crate::ir::comb::cache::CombPipelineCache;
use crate::ir::convert::reuse::DutReuseCache;
#[cfg(not(target_family = "wasm"))]
use crate::ir::stage_time::StageTimer;
use crate::ir::{BuiltModule, Config, Context, Conv, Ir};
use crate::simulator_error::SimulatorError;
use crate::{HashMap, HashSet};
use std::collections::hash_map::Entry;
use std::sync::{Arc, Mutex, OnceLock};
use veryl_analyzer::ir as air;
use veryl_parser::resource_table::StrId;
use veryl_parser::token_range::TokenRange;

/// A group of simulator builds sharing one analysis IR and a fixed configuration.
///
/// Create this before starting workers, with all test tops used to select the
/// recurring DUT boundaries. Workers may call `build_ir` concurrently. The IR
/// is borrowed immutably, keeping its component addresses valid until the last
/// build finishes; the configuration is snapshotted, so subsequent caller edits
/// cannot change the meaning of a cache entry. A new session has fresh caches,
/// even when it borrows the same IR as another session.
///
/// A session cannot outlive the analysis IR whose addresses its caches use:
/// ```compile_fail
/// use veryl_simulator::ir::{BuildSession, Config};
/// let config = Config::default();
/// let session = {
///     let ir = veryl_analyzer::ir::Ir::default();
///     BuildSession::new(&ir, &config, &[])
/// };
/// session.build_ir("Top".into());
/// ```
pub struct BuildSession<'ir> {
    ir: &'ir air::Ir,
    config: Config,
    tops: Vec<StrId>,
    dut_reuse: Arc<DutReuseCache>,
    comb_cache: Arc<CombPipelineCache>,
    /// The configuration and reuse cache without hierarchy templates, for
    /// the tops whose templates fell back.
    flat: OnceLock<(Config, Arc<DutReuseCache>)>,
    fell_back: Mutex<HashSet<StrId>>,
    /// See `keep_plans`.
    sources: Option<String>,
    /// What the builds of one design share however it is edited.
    design: String,
    /// Plans loaded in place of the analysis IR, which is then empty.
    #[cfg(not(target_family = "wasm"))]
    loaded: Option<kept::KeptPlans>,
    #[cfg(test)]
    kept_plans_used: std::sync::atomic::AtomicUsize,
}

impl<'ir> BuildSession<'ir> {
    #[cfg(test)]
    pub(crate) fn hier_conversions(&self) -> usize {
        self.dut_reuse
            .hier_conversions
            .load(std::sync::atomic::Ordering::Relaxed)
    }

    #[cfg(test)]
    pub(crate) fn hier_matched(&self) -> usize {
        self.dut_reuse
            .hier_matched
            .load(std::sync::atomic::Ordering::Relaxed)
    }

    #[cfg(test)]
    pub(crate) fn kept_plans_used(&self) -> usize {
        self.kept_plans_used
            .load(std::sync::atomic::Ordering::Relaxed)
    }

    pub fn new(ir: &'ir air::Ir, config: &Config, tops: &[StrId]) -> Self {
        Self {
            ir,
            config: config.clone(),
            tops: tops.to_vec(),
            dut_reuse: Arc::new(DutReuseCache::new(ir, tops, config)),
            comb_cache: Arc::default(),
            flat: OnceLock::new(),
            fell_back: Mutex::default(),
            sources: None,
            design: String::new(),
            #[cfg(not(target_family = "wasm"))]
            loaded: None,
            #[cfg(test)]
            kept_plans_used: Default::default(),
        }
    }

    /// Keep what the builds plan for later sessions with the same `sources`,
    /// and start from what an earlier one kept. `sources` has to tell apart
    /// any two analysis IRs. A build of other sources follows what the last
    /// one of the same `design` chose, where the choice is free.
    pub fn keep_plans(&mut self, design: String, sources: String) {
        self.design = design;
        self.sources = Some(sources);
    }

    /// A session building the tops of `plans`, each once. `ir` may be empty.
    #[cfg(not(target_family = "wasm"))]
    pub fn from_plans(ir: &'ir air::Ir, config: &Config, plans: kept::KeptPlans) -> Self {
        let mut session = Self::new(ir, config, &plans.tops);
        session.loaded = Some(plans);
        session
    }

    /// Build a top with fresh simulation storage, sharing conversion and code
    /// artifacts with other builds in this session when DUT reuse is enabled.
    pub fn build_ir(&self, top: StrId) -> Result<Ir, SimulatorError> {
        let entry = self.convert(top)?;
        Ok(self.instantiate(&entry))
    }

    /// `Config::shared_modules` entries none of the session's tops
    /// instantiates twice.
    pub fn unmatched_shared_modules(&self) -> &[String] {
        // A plan is kept only when they all match.
        #[cfg(not(target_family = "wasm"))]
        if self.loaded.is_some() {
            return &[];
        }
        &self.dut_reuse.unmatched_shared_modules
    }

    fn convert(&self, top: StrId) -> Result<CacheEntry, SimulatorError> {
        #[cfg(not(target_family = "wasm"))]
        if let Some(loaded) = &self.loaded
            && let Some(plan) = loaded.plans.lock().unwrap().remove(&top)
        {
            let mut context = self.context(&self.config, &self.dut_reuse);
            let token = plan.token;
            let built = plan.finish(&mut context, None, StageTimer::new(top))?;
            return Ok(CacheEntry { built, token });
        }
        let module = self.ir.components.iter().find_map(|c| match c {
            air::Component::Module(m) if m.name == top => Some(m),
            _ => None,
        });
        let module = module.ok_or_else(|| SimulatorError::TopModuleNotFound {
            module_name: top.to_string(),
        })?;
        #[cfg(not(target_family = "wasm"))]
        let mut keep_as = self.kept_key(top);
        #[cfg(not(target_family = "wasm"))]
        if let Some(key) = keep_as {
            let mut stage = StageTimer::new(top);
            if let Some(plan) = kept::load(key, &self.config) {
                stage.mark("kept plan");
                #[cfg(test)]
                self.kept_plans_used
                    .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                let mut context = self.context(&self.config, &self.dut_reuse);
                return Ok(CacheEntry {
                    built: plan.finish(&mut context, None, stage)?,
                    token: module.token,
                });
            }
        }
        let templates = self.config.has_hier_templates();
        if templates && !self.fell_back.lock().unwrap().contains(&top) {
            let (built, fell_back) = self.convert_with(
                module,
                &self.config,
                &self.dut_reuse,
                #[cfg(not(target_family = "wasm"))]
                keep_as,
            )?;
            let Some(why) = fell_back else {
                return Ok(CacheEntry {
                    built,
                    token: module.token,
                });
            };
            if !self.config.shared_modules.is_empty() {
                log::warn!("[test] shared_modules: {top} is built without them: {why}");
                // The next build has to say so too.
                #[cfg(not(target_family = "wasm"))]
                {
                    keep_as = None;
                }
            }
            self.fell_back.lock().unwrap().insert(top);
        }
        let (config, dut_reuse) = if templates {
            let (config, dut_reuse) = self.flat.get_or_init(|| {
                let mut config = self.config.clone();
                config.hier_templates = None;
                config.shared_modules.clear();
                let dut_reuse = Arc::new(DutReuseCache::new(self.ir, &self.tops, &config));
                (config, dut_reuse)
            });
            (config, dut_reuse)
        } else {
            (&self.config, &self.dut_reuse)
        };
        let (built, _) = self.convert_with(
            module,
            config,
            dut_reuse,
            #[cfg(not(target_family = "wasm"))]
            keep_as,
        )?;
        Ok(CacheEntry {
            built,
            token: module.token,
        })
    }

    /// Where the plan of `top` is kept, if a file may answer for it. One that
    /// fell back from its templates is kept as the plan of this configuration.
    #[cfg(not(target_family = "wasm"))]
    fn kept_key(&self, top: StrId) -> Option<Key> {
        if !self.dut_reuse.unmatched_shared_modules.is_empty() {
            return None;
        }
        kept::key(self.sources.as_ref()?, top, &self.tops, &self.config)
    }

    /// Tests of one design share it: they share the pipeline too, whichever
    /// comes first.
    #[cfg(not(target_family = "wasm"))]
    fn last_build(
        &self,
        module: &air::Module,
        config: &Config,
    ) -> crate::ir::keep::last_build::LastBuild {
        if self.sources.is_none() {
            return Default::default();
        }
        let mut parts: Vec<String> = module
            .declarations
            .iter()
            .filter_map(|d| match d {
                air::Declaration::Inst(x) => match x.component.as_ref() {
                    air::Component::Module(m) => Some(m.name.to_string()),
                    _ => None,
                },
                _ => None,
            })
            .collect();
        parts.sort_unstable();
        let config = (
            config.use_4state,
            config.hier_templates,
            &config.shared_modules,
        );
        crate::ir::keep::last_build::LastBuild::of((&self.design, parts, config))
    }

    fn context(&self, config: &Config, dut_reuse: &Arc<DutReuseCache>) -> Context {
        Context {
            config: config.clone(),
            compiler: Compiler::for_config(config),
            dut_reuse: Arc::clone(dut_reuse),
            comb_cache: Arc::clone(&self.comb_cache),
            ..Default::default()
        }
    }

    /// The top converted under `config`, and why its hierarchy templates fell
    /// back if they did.
    fn convert_with(
        &self,
        module: &air::Module,
        config: &Config,
        dut_reuse: &Arc<DutReuseCache>,
        #[cfg(not(target_family = "wasm"))] keep_as: Option<Key>,
    ) -> Result<(BuiltModule, Option<String>), SimulatorError> {
        let mut context = self.context(config, dut_reuse);
        #[cfg(not(target_family = "wasm"))]
        {
            context.keep_as = keep_as;
            context.last = self.last_build(module, config);
        }
        let built = Conv::conv(&mut context, module)?;
        Ok((built, context.hier_fell_back))
    }

    fn instantiate(&self, entry: &CacheEntry) -> Ir {
        Ir::from_module(entry.built.instantiate(), &self.config, entry.token)
    }
}

struct CacheEntry {
    built: BuiltModule,
    token: TokenRange,
}

/// Per-worker cache of complete top modules, bound to one build session.
/// Keys are top names, which are meaningful only within that session's IR and
/// configuration. Each hit instantiates fresh buffers; compiled artifacts are
/// kept alive by the `Arc`s embedded in the cached `BuiltModule`.
pub struct ModuleCache<'a> {
    session: &'a BuildSession<'a>,
    entries: HashMap<StrId, CacheEntry>,
}

impl<'a> ModuleCache<'a> {
    pub fn new(session: &'a BuildSession<'a>) -> Self {
        Self {
            session,
            entries: HashMap::default(),
        }
    }

    /// Drop the cached conversion of `top`, once no later build needs it.
    pub fn release(&mut self, top: StrId) {
        self.entries.remove(&top);
    }

    pub fn build_ir(&mut self, top: StrId) -> Result<Ir, SimulatorError> {
        let entry = match self.entries.entry(top) {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(entry) => entry.insert(self.session.convert(top)?),
        };
        Ok(self.session.instantiate(entry))
    }
}
