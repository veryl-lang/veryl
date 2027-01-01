//! Cross-test cache for the whole comb pipeline.
//!
//! `BuiltModule::conv` runs the top module's merged comb list through
//! `analyze_dependency` → `dce_aggressive` → dead-var DCE
//! → layout. For a `veryl test` suite that instantiates one shared
//! DUT per test, that whole chain is redundant work: every test tops out with a
//! byte-identical comb list (same statements, same absolute offsets — cross-test
//! relocation delta is zero) and identical event statements. The code cache
//! already elides the *compile*, but the sort and DCE still rerun per test.
//!
//! This cache memoises the entire chain, keyed by a structural fingerprint of
//! the comb list plus a digest of the event statements and DCE protect set (the
//! two inputs, besides the comb list, that dead-var DCE depends on). A hit
//! returns the stmts, the pass count, and the DCE dead-offset set, so
//! the caller reproduces the exact miss-path result — including the in-place dead-var drop on the event statements.
//!
//! Single-flight (like `backend::inst`'s `DutReuseCache`): the first test to
//! reach a key computes while parallel peers block on the condvar, so a fleet of
//! tests launched together share one compute instead of all missing at once.
//!
//! Gated to `config.dut_reuse` and owned by a `BuildSession`. Content keys
//! identify equivalent work within that session; the session fixes the IR and
//! configuration, including the backend selection the content does not encode.

use crate::HashMap;
use crate::fingerprint::Fp128;
use crate::ir::sir;
use crate::ir::variable::VarOffset;
use std::hash::{Hash, Hasher};
use std::sync::{Arc, Condvar, Mutex};

/// Why a comb list needs more than one settle pass.
pub struct MultiPass {
    /// Whether some granularity of the dependency analysis ordered it; if
    /// one did, the extra passes are the simulator's own error.
    pub linearized: bool,
    /// Statements on a backward edge, both the reader and the later writer it
    /// reads, in source order; truncated to the first few.
    pub participants: Vec<veryl_parser::token_range::TokenRange>,
}

/// Memoised result of the whole comb pipeline for one comb-list key.
pub struct CombPipeline {
    /// Post-sort, post-DCE comb stmts (the `comb_stmts` snapshot). `Arc` so a
    /// hit shares it (read-only downstream) instead of deep-cloning ~10^5 stmts
    /// per test — the dominant per-test cost the cache would otherwise add.
    pub comb_stmts: Arc<Vec<sir::Statement>>,
    pub required_comb_passes: usize,
    /// Set when `required_comb_passes` is above one.
    pub multi_pass: Option<MultiPass>,
    /// Dead offsets dropped by dead-var DCE. Re-applied to the caller's event
    /// statements on a hit so they match the miss path exactly.
    pub dead_offsets: Vec<VarOffset>,
    /// Comb relayout schedule: the memoised
    /// `comb_stmts` are already rewritten through it, so
    /// the caller must replay it — like `dead_offsets` — on every structure
    /// the pipeline does not own (its event statements, the variable meta
    /// tree, external connects, derived-clock candidates).  The layout inputs
    /// are folded into the cache key, so a hit implies the same schedule.
    pub layout: Option<Arc<crate::ir::comb::layout::CombLayoutSchedule>>,
    /// Comb offsets whose defs the fusion pass consumed
    ///: their storage is never written, so raw-buffer
    /// comparisons (the dual-run checker) must skip them.  Diagnostic only.
    pub fused_offsets: Vec<isize>,
    /// Non-trivial SCC count (debug/test-only diagnostic; 0 in release).
    pub nontrivial_comb_scc: usize,
    /// The comb half of `LocalizeInfo`: also a pure function of
    /// `comb_stmts` (see `dead_var_dce::localize_comb_ranges`).
    pub localize_comb_ranges: Vec<(isize, usize, isize)>,
    /// Every comb offset `comb_stmts` touches, kept so a hit does not
    /// re-walk the shared DUT's comb list per test.
    pub comb_touched_offsets: Arc<crate::HashSet<VarOffset>>,
    /// What `field_unfuse` allocated and recorded in `Context::comb_reloc`.
    /// The pass runs on the miss path only (the key pins its decisions by
    /// their inputs), so a hit reserves the same span, which the cached
    /// statements address, and restores the same ownership records.
    pub unfuse_comb_bytes: usize,
    pub unfuse_comb_reloc: Vec<(isize, isize, usize)>,
    /// Comb bytes the version-split pass reserved for its rename temps.
    /// The pipeline does not run on a hit, so the caller must reserve them
    /// itself — the cached statements address those offsets, and a key
    /// match implies the same layout, so the same reservation reproduces it
    /// exactly (the instance-reuse path does the same with `comb_size`).
    pub vsplit_temp_bytes: usize,
    /// The instance tree and storage owners the cone order was built over,
    /// in the FINAL storage space; the dataflow plan and the event gates
    /// attribute statements to subtrees with it.
    pub cone_inputs: Option<Arc<crate::ir::opt::owners::OwnerInputs>>,
    /// `derived_clock::master_cone` over `comb_stmts`, keyed by the sorted
    /// master input clock offsets it starts from.
    #[allow(clippy::type_complexity)]
    pub master_cone: Mutex<Option<(Vec<isize>, Option<(Vec<sir::Statement>, Vec<(u32, u32)>)>)>>,
    /// Child-module meta lists translated through `layout`, shared by the
    /// tests whose reused subtrees hand in the same lists.
    pub layout_meta: Mutex<crate::ir::comb::layout::MetaMemo>,
}

enum Slot {
    Computing,
    Done(Arc<CombPipeline>),
}

#[derive(Default)]
pub(crate) struct CombPipelineCache {
    entries: Mutex<HashMap<u128, Slot>>,
    ready: Condvar,
}

/// Outcome of consulting the cache for one comb-list key.
pub enum Outcome {
    /// Hit — the memoised pipeline, shared via `Arc` (no deep clone).
    Hit(Arc<CombPipeline>),
    /// Miss, claimed (single-flight): compute the pipeline then `guard.store`.
    /// Dropping the guard without storing (e.g. a conv error) releases the
    /// claim so blocked peers retry.
    Compute(Claim),
    /// Reuse disabled: compute inline, don't cache.
    Disabled,
}

/// Single-flight claim on a key's slot. `store` publishes the result; `Drop`
/// releases an unfulfilled claim.
pub struct Claim {
    cache: Arc<CombPipelineCache>,
    key: u128,
    fulfilled: bool,
}

impl Claim {
    /// Publish `result`, returning it as the shared `Arc` (so the computing
    /// thread uses the same allocation it just cached, no extra clone).
    pub fn store(mut self, result: CombPipeline) -> Arc<CombPipeline> {
        let entry = Arc::new(result);
        let mut cache = self.cache.entries.lock().unwrap();
        cache.insert(self.key, Slot::Done(Arc::clone(&entry)));
        self.fulfilled = true;
        self.cache.ready.notify_all();
        entry
    }
}

impl Drop for Claim {
    fn drop(&mut self) {
        if !self.fulfilled {
            let mut cache = self.cache.entries.lock().unwrap();
            cache.remove(&self.key);
            self.cache.ready.notify_all();
        }
    }
}

impl CombPipelineCache {
    /// Consult the cache. On a hit, clone out the memoised pipeline. On a miss,
    /// claim the slot single-flight: peers requesting the same key block until this
    /// thread publishes via the returned guard.
    pub(crate) fn try_get_or_claim(self: &Arc<Self>, key: u128, dut_reuse: bool) -> Outcome {
        if !dut_reuse {
            return Outcome::Disabled;
        }
        let mut cache = self.entries.lock().unwrap();
        loop {
            match cache.get(&key) {
                Some(Slot::Done(entry)) => {
                    let entry = Arc::clone(entry);
                    drop(cache);
                    return Outcome::Hit(entry);
                }
                Some(Slot::Computing) => {
                    cache = self.ready.wait(cache).unwrap();
                }
                None => {
                    cache.insert(key, Slot::Computing);
                    return Outcome::Compute(Claim {
                        cache: Arc::clone(self),
                        key,
                        fulfilled: false,
                    });
                }
            }
        }
    }
}

/// Structural fingerprint of a whole comb statement list plus the extra inputs
/// that determine the sort/DCE pipeline result: `use_4state` (codegen) and
/// `extra` (a caller-supplied digest of the event-statement liveness census and
/// the DCE protect set — the pieces of dead-var DCE that depend on state outside
/// the comb list).  Every `Hash` impl it goes through mirrors its `Debug`, so
/// that a field that affects the code cannot be dropped, and leaves tokens out.
pub(crate) fn comb_list_fingerprint(
    use_4state: bool,
    stmts: &(impl Hash + ?Sized),
    extra: u128,
) -> u128 {
    let mut h = Fp128::new();
    h.write_u8(use_4state as u8);
    stmts.hash(&mut h);
    // Domain-separate the extra digest from the statement bytes.
    h.write_u8(0xE5);
    h.write_u128(extra);
    h.finish_128()
}

/// `comb_list_fingerprint` for a caller that hashed the statement list
/// earlier than it builds the key.
pub(crate) fn comb_list_fingerprint_from(stmts_fp: u128, extra: u128) -> u128 {
    let mut h = Fp128::new();
    h.write_u128(stmts_fp);
    h.write_u8(0xE5);
    h.write_u128(extra);
    h.finish_128()
}
