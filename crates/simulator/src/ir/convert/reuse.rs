//! Cross-test DUT reuse: `DutReuseCache` caches a whole converted subtree
//! (single-flight) and relocates it into later tests by a single
//! `(ff_delta, comb_delta)`, skipping IR assembly and codegen.
//! `port_alias_enabled` picks which boundary becomes the reuse DUT — the
//! topmost component recurring across tests — and de-aliases only that one,
//! so its internals relocate uniformly with it.

use crate::ir::Event;
use crate::ir::hier::{HierInstance, HierTemplate};
use crate::ir::sir;
use crate::ir::variable::{ModuleVariableMeta, VariableElement, VariableMeta};
use crate::switches::Off;
use crate::{HashMap, HashSet};
use std::sync::Arc;
use std::sync::{Condvar, Mutex};
use veryl_analyzer::ir as air;

/// Size floor (ff + comb bytes) below which a recurring component is treated as
/// trivial infra ($tb clock/reset, interface shims) not worth a de-aliased
/// boundary.  Recurrence is the real selector.
const DUT_REUSE_MIN_BYTES: usize = 256;

/// Reuse state for one immutable analysis IR and one configuration, owned by
/// `BuildSession`. Its borrow of the IR keeps every component address live for
/// all builds using this cache. No pointer key escapes into a process-wide map.
/// The recurring set is fixed before workers start; replication within one top
/// never makes a component recurring.
pub(crate) struct DutReuseCache {
    recurring: HashSet<usize>,
    disable_port_alias: bool,
    statements: Mutex<HashMap<usize, Slot>>,
    ready: Condvar,
    /// Hierarchy templates (see `ir::hier`) and their first conversion.
    hier_templates: HashSet<usize>,
    /// See `TemplateSet::named`.
    hier_named: HashSet<usize>,
    /// See `TemplateSet::groups` and `TemplateSet::lifted`.
    hier_groups: HashMap<usize, usize>,
    hier_lifted: HashMap<usize, Arc<HashSet<veryl_parser::resource_table::StrId>>>,
    /// `Config::shared_modules` entries no top instantiates twice.
    pub(crate) unmatched_shared_modules: Vec<String>,
    hier_entries: Mutex<HashMap<usize, HierSlot>>,
    hier_ready: Condvar,
    #[cfg(test)]
    pub(crate) hier_conversions: std::sync::atomic::AtomicUsize,
    /// Specializations that run another's template.
    #[cfg(test)]
    pub(crate) hier_matched: std::sync::atomic::AtomicUsize,
}

#[cfg(test)]
thread_local! {
    /// How long a claiming conversion stalls, so a parallel test overlaps it.
    pub(crate) static HIER_CLAIM_STALL: std::cell::Cell<std::time::Duration> =
        const { std::cell::Cell::new(std::time::Duration::ZERO) };
}

impl Default for DutReuseCache {
    fn default() -> Self {
        Self {
            recurring: HashSet::default(),
            disable_port_alias: Off::PortAlias.on(),
            statements: Mutex::default(),
            ready: Condvar::new(),
            hier_templates: HashSet::default(),
            hier_named: HashSet::default(),
            hier_groups: HashMap::default(),
            hier_lifted: HashMap::default(),
            unmatched_shared_modules: Vec::new(),
            hier_entries: Mutex::default(),
            hier_ready: Condvar::new(),
            #[cfg(test)]
            hier_conversions: Default::default(),
            #[cfg(test)]
            hier_matched: Default::default(),
        }
    }
}

impl DutReuseCache {
    pub(crate) fn new(
        ir: &air::Ir,
        tops: &[veryl_parser::resource_table::StrId],
        config: &crate::ir::Config,
    ) -> Self {
        let set = if config.has_hier_templates() {
            crate::ir::hier::template_set(ir, tops, config.hier_templates, &config.shared_modules)
        } else {
            Default::default()
        };
        Self {
            recurring: if config.dut_reuse {
                compute_recurring_set(ir, tops)
            } else {
                HashSet::default()
            },
            hier_templates: set.templates,
            hier_named: set.named,
            hier_groups: set.groups,
            hier_lifted: set.lifted,
            unmatched_shared_modules: set.unmatched,
            ..Self::default()
        }
    }

    pub(crate) fn is_hier_template(&self, component_key: *const air::Component) -> bool {
        self.hier_templates.contains(&(component_key as usize))
    }

    /// Whether `component_key` becomes a template where its conversion is
    /// inside the templates of the groups in `open`: below a template only a
    /// named one is, and not one of a group still converting there.
    pub(crate) fn is_hier_template_in(
        &self,
        component_key: *const air::Component,
        open: &[usize],
    ) -> bool {
        self.is_hier_template(component_key)
            && (open.is_empty()
                || (self.hier_named.contains(&(component_key as usize))
                    && !open.contains(&self.hier_group(component_key))))
    }

    pub(crate) fn hier_group(&self, component_key: *const air::Component) -> usize {
        let key = component_key as usize;
        self.hier_groups.get(&key).copied().unwrap_or(key)
    }

    /// The parameters a template's conversion reads from storage, for a
    /// template of several specializations.
    pub(crate) fn hier_lifted(
        &self,
        component_key: *const air::Component,
    ) -> Option<Arc<HashSet<veryl_parser::resource_table::StrId>>> {
        self.hier_lifted
            .get(&self.hier_group(component_key))
            .cloned()
    }

    /// A template's earlier conversion relocated to this instance, with the
    /// instance's handle on the shared schedule when the template holds.  On a
    /// miss the caller converts it, holding the claim until `hier_store`, while
    /// parallel tests wait for that conversion instead of repeating it.
    pub(crate) fn hier_lookup(
        self: &Arc<Self>,
        component_key: *const air::Component,
        ff_start: isize,
        comb_start: isize,
    ) -> HierOutcome {
        let key = self.hier_group(component_key);
        let mut entries = self.hier_entries.lock().unwrap();
        let entry = loop {
            match entries.get(&key) {
                Some(HierSlot::Done(entry)) => break Arc::clone(entry),
                Some(HierSlot::Computing) => entries = self.hier_ready.wait(entries).unwrap(),
                Some(HierSlot::Abandoned) => return HierOutcome::Compute(None),
                None => {
                    entries.insert(key, HierSlot::Computing);
                    #[cfg(test)]
                    {
                        drop(entries);
                        std::thread::sleep(HIER_CLAIM_STALL.with(|d| d.get()));
                    }
                    return HierOutcome::Compute(Some(HierClaim {
                        cache: Arc::clone(self),
                        key,
                    }));
                }
            }
        };
        drop(entries);
        if entry.rep != component_key as usize {
            return HierOutcome::Verify(entry);
        }
        let (reused, inst) = hier_relocate(&entry, ff_start, comb_start);
        HierOutcome::Hit(reused, inst)
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn hier_store(
        &self,
        component_key: *const air::Component,
        ff_start: isize,
        comb_start: isize,
        ff_size: usize,
        comb_size: usize,
        event_statements: &HashMap<Event, Vec<sir::Statement>>,
        comb_statements: Arc<Vec<sir::Statement>>,
        child_modules: &[ModuleVariableMeta],
        derived_clock_candidates: &[crate::ir::EdgeCandidate],
        comb_reloc: &[(isize, isize, usize)],
        template: Option<Arc<HierTemplate>>,
        raw_fingerprint: Option<u128>,
        nested: &[HierInstance],
        nested_events: &HashMap<Event, Vec<sir::Statement>>,
    ) -> Option<HashMap<Event, Vec<sir::Statement>>> {
        let events: HashMap<Event, Arc<Vec<sir::Statement>>> = if template.is_some() {
            event_statements
                .iter()
                .map(|(e, s)| (e.clone(), Arc::new(s.clone())))
                .collect()
        } else {
            HashMap::default()
        };
        let nodes = template.is_some().then(|| event_nodes(&events, 0, 0));
        let conv = CachedStatements {
            ref_ff_start: ff_start,
            ref_comb_start: comb_start,
            ff_size,
            comb_size,
            // With a template, only the nested templates' nodes: the rest
            // are the template's own nodes, made per instance.
            event_statements: if template.is_some() {
                nested_events.clone()
            } else {
                event_statements.clone()
            },
            comb_statements,
            child_modules: child_modules.to_vec(),
            derived_clock_candidates: derived_clock_candidates.to_vec(),
            comb_reloc: comb_reloc.to_vec(),
            hier_instances: nested.to_vec(),
        };
        #[cfg(test)]
        self.hier_conversions
            .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let mut entries = self.hier_entries.lock().unwrap();
        let slot = entries
            .entry(self.hier_group(component_key))
            .or_insert(HierSlot::Computing);
        if !matches!(slot, HierSlot::Done(_)) {
            *slot = HierSlot::Done(Arc::new(HierEntry {
                conv,
                template,
                events,
                rep: component_key as usize,
                raw_fingerprint,
            }));
        }
        self.hier_ready.notify_all();
        nodes
    }

    /// De-alias only the topmost recurring DUT boundary. Its internals remain
    /// aliased so the cached subtree can relocate by a single byte delta.
    pub(crate) fn port_alias_enabled(
        &self,
        component_key: *const air::Component,
        own_ff_bytes: usize,
        own_comb_bytes: usize,
        in_reuse_dut: bool,
        dut_reuse: bool,
    ) -> bool {
        if self.disable_port_alias {
            return false;
        }
        let is_dut_boundary = dut_reuse
            && self.recurring.contains(&(component_key as usize))
            && !in_reuse_dut
            && (own_ff_bytes + own_comb_bytes) >= DUT_REUSE_MIN_BYTES;
        !is_dut_boundary
    }
}

/// Deterministically compute which components are instantiated under two or more
/// of `tops` — the DUT(s) shared across testbenches. Early-terminating: once a
/// component is known to recur its whole subtree is marked once and later tops
/// skip it, so the (large, shared) DUT subtree is walked ~twice total rather than
/// once per top.
fn compute_recurring_set(
    ir: &air::Ir,
    tops: &[veryl_parser::resource_table::StrId],
) -> HashSet<usize> {
    let mut owner: HashMap<usize, veryl_parser::resource_table::StrId> = HashMap::default();
    let mut recurring: HashSet<usize> = HashSet::default();

    // Mark `m`'s whole subtree recurring.
    fn mark_subtree(m: &air::Module, recurring: &mut HashSet<usize>) {
        for decl in &m.declarations {
            if let air::Declaration::Inst(inst) = decl {
                let key = Arc::as_ptr(&inst.component) as usize;
                if recurring.insert(key)
                    && let air::Component::Module(child) = inst.component.as_ref()
                {
                    mark_subtree(child, recurring);
                }
            }
        }
    }

    fn walk(
        m: &air::Module,
        top: veryl_parser::resource_table::StrId,
        owner: &mut HashMap<usize, veryl_parser::resource_table::StrId>,
        recurring: &mut HashSet<usize>,
    ) {
        for decl in &m.declarations {
            if let air::Declaration::Inst(inst) = decl {
                let key = Arc::as_ptr(&inst.component) as usize;
                let air::Component::Module(child) = inst.component.as_ref() else {
                    continue;
                };
                if recurring.contains(&key) {
                    continue; // already recurring — subtree is too
                }
                match owner.get(&key) {
                    Some(&o) if o != top => {
                        // Seen under a different top: this component and its whole
                        // subtree recur.
                        recurring.insert(key);
                        mark_subtree(child, recurring);
                    }
                    Some(_) => {} // same top (SMP replication): not recurring, already walked
                    None => {
                        owner.insert(key, top);
                        walk(child, top, owner, recurring);
                    }
                }
            }
        }
    }

    for &top in tops {
        if let Some(air::Component::Module(m)) = ir
            .components
            .iter()
            .find(|c| matches!(c, air::Component::Module(m) if m.name == top))
        {
            walk(m, top, &mut owner, &mut recurring);
        }
    }
    recurring
}

// Caches a component's fully-converted subtree (statements, child_modules,
// derived-clock candidates) so later instances/tests skip IR assembly,
// relocating it by a single `(ff_delta, comb_delta)`.
// Keyed by component `Arc` pointer (stable within one `air::Ir`); the per-
// instance `child_variable_meta` and port copies are rebuilt fresh.
struct CachedStatements {
    ref_ff_start: isize,
    ref_comb_start: isize,
    /// Total ff/comb bytes the reference conv consumed (incl. function-local
    /// temps); the reuse path advances the running totals by these to reserve the
    /// region a full re-run would, so a sibling instance can't overlap it.
    ff_size: usize,
    comb_size: usize,
    event_statements: HashMap<Event, Vec<sir::Statement>>,
    /// Shared with the conversion that stored it and with every hit that
    /// lands at the same offsets.
    comb_statements: Arc<Vec<sir::Statement>>,
    child_modules: Vec<ModuleVariableMeta>,
    derived_clock_candidates: Vec<crate::ir::EdgeCandidate>,
    /// `Context::comb_reloc` entries the reference conv recorded inside its
    /// region; a copy needs them relocated too or its temps stay unowned.
    comb_reloc: Vec<(isize, isize, usize)>,
    hier_instances: Vec<HierInstance>,
}

pub(crate) struct HierEntry {
    conv: CachedStatements,
    template: Option<Arc<HierTemplate>>,
    /// The template's events in the reference coordinates, shared by every
    /// instance's nodes; empty when the template fell back to flat.
    events: HashMap<Event, Arc<Vec<sir::Statement>>>,
    /// The specialization converted first.
    rep: usize,
    /// For a group of several specializations, the representative's
    /// statements before the template was built, relative to its start:
    /// another specialization converts and runs the template only when its
    /// own match.
    raw_fingerprint: Option<u128>,
}

impl HierEntry {
    pub(crate) fn raw_fingerprint(&self) -> Option<u128> {
        self.raw_fingerprint
    }
}

/// `entry`'s conversion relocated to an instance at `ff_start`/`comb_start`,
/// with the instance's handle on the template when it holds one.
pub(crate) fn hier_relocate(
    entry: &HierEntry,
    ff_start: isize,
    comb_start: isize,
) -> (ReusedStatements, Option<HierInstance>) {
    let inst = entry.template.as_ref().map(|t| HierInstance {
        template: Arc::clone(t),
        ff_delta: ff_start - entry.conv.ref_ff_start,
        comb_delta: comb_start - entry.conv.ref_comb_start,
    });
    let mut reused = relocate_entry(&entry.conv, ff_start, comb_start, true);
    if let Some(inst) = &inst {
        let nested = std::mem::take(&mut reused.event_statements);
        reused.event_statements = event_nodes(&entry.events, inst.ff_delta, inst.comb_delta);
        for (event, stmts) in nested {
            reused
                .event_statements
                .entry(event)
                .or_default()
                .extend(stmts);
        }
    }
    (reused, inst)
}

/// A template instance's events: each clock and reset event as one node
/// over the shared statements, the rest laid out.
fn event_nodes(
    events: &HashMap<Event, Arc<Vec<sir::Statement>>>,
    ff_delta: isize,
    comb_delta: isize,
) -> HashMap<Event, Vec<sir::Statement>> {
    events
        .iter()
        .map(|(event, stmts)| {
            let node = sir::HierEvents {
                first_gate: 0,
                at_boundary: false,
                stmts: Arc::clone(stmts),
                ff_delta,
                comb_delta,
                inputs: Vec::new(),
            };
            let laid = if matches!(event, Event::Clock(..) | Event::Reset(..)) {
                vec![sir::Statement::HierEvents(Box::new(node))]
            } else {
                node.expand()
            };
            (event.clone(), laid)
        })
        .collect()
}

enum HierSlot {
    Computing,
    Done(Arc<HierEntry>),
    /// The claiming conversion failed; later tests convert on their own.
    Abandoned,
}

pub(crate) enum HierOutcome {
    Hit(ReusedStatements, Option<HierInstance>),
    Compute(Option<HierClaim>),
    /// Another specialization of the group: convert, then run the template
    /// when the statements match its representative's.
    Verify(Arc<HierEntry>),
}

/// Held across a template's conversion; dropping it before `hier_store`
/// releases the tests waiting on it.
pub(crate) struct HierClaim {
    cache: Arc<DutReuseCache>,
    key: usize,
}

impl Drop for HierClaim {
    fn drop(&mut self) {
        let mut entries = self.cache.hier_entries.lock().unwrap();
        if let Some(slot @ HierSlot::Computing) = entries.get_mut(&self.key) {
            *slot = HierSlot::Abandoned;
        }
        self.cache.hier_ready.notify_all();
    }
}

/// Single-flight cache slot: one thread `Computing` a component blocks others
/// (waiting on `ready`) until it publishes `Done`, so parallel tests share the
/// first conv of a shared DUT instead of all converting it redundantly.
enum Slot {
    Computing,
    Done(Arc<CachedStatements>),
}

/// Relocated subtree internals returned to `InstDeclaration::conv` on a cache
/// hit.  Derived-clock event ids are still keyed by the reference conv's
/// (grandchild) internal ids; the caller re-keys them to fresh ids.
pub struct ReusedStatements {
    pub event_statements: HashMap<Event, Vec<sir::Statement>>,
    pub comb_statements: crate::ir::convert::comb_list::CombList,
    pub child_modules: Vec<ModuleVariableMeta>,
    pub derived_clock_candidates: Vec<crate::ir::EdgeCandidate>,
    pub ff_size: usize,
    pub comb_size: usize,
    pub comb_reloc: Vec<(isize, isize, usize)>,
    pub(crate) hier_instances: Vec<HierInstance>,
}

fn reloc_stmt(s: &sir::Statement, ff_delta: isize, comb_delta: isize) -> sir::Statement {
    let mut c = s.clone();
    c.adjust_offsets(ff_delta, comb_delta);
    c
}

fn reloc_stmts(
    stmts: &[sir::Statement],
    ff_delta: isize,
    comb_delta: isize,
) -> Vec<sir::Statement> {
    stmts
        .iter()
        .map(|s| reloc_stmt(s, ff_delta, comb_delta))
        .collect()
}

fn reloc_var_meta(m: &VariableMeta, ff_delta: isize, comb_delta: isize) -> VariableMeta {
    VariableMeta {
        shape: Arc::clone(&m.shape),
        elements: m
            .elements
            .iter()
            .map(|e| VariableElement {
                native_bytes: e.native_bytes,
                current: e.current.adjust(ff_delta, comb_delta),
                next_offset: if e.current.is_ff() {
                    e.next_offset + ff_delta
                } else {
                    e.next_offset
                },
            })
            .collect(),
    }
}

fn reloc_module_meta(
    mm: &ModuleVariableMeta,
    ff_delta: isize,
    comb_delta: isize,
) -> ModuleVariableMeta {
    ModuleVariableMeta {
        name: mm.name,
        hierarchy: mm.hierarchy.clone(),
        is_test: mm.is_test,
        variable_meta: mm
            .variable_meta
            .iter()
            .map(|(k, v)| (*k, reloc_var_meta(v, ff_delta, comb_delta)))
            .collect(),
        children: if ff_delta == 0 && comb_delta == 0 {
            Arc::clone(&mm.children)
        } else {
            Arc::new(
                mm.children
                    .iter()
                    .map(|c| reloc_module_meta(c, ff_delta, comb_delta))
                    .collect(),
            )
        },
        nodump: mm.nodump,
    }
}

fn relocate_entry(
    entry: &CachedStatements,
    ff_start: isize,
    comb_start: isize,
    with_events: bool,
) -> ReusedStatements {
    let ff_delta = ff_start - entry.ref_ff_start;
    let comb_delta = comb_start - entry.ref_comb_start;
    // Testbenches lay out identically up to the DUT, so a reused subtree
    // usually lands where the reference conv put it and its baked offsets
    // need no rewrite.
    let zero = ff_delta == 0 && comb_delta == 0;
    let reloc = |stmts: &[sir::Statement]| -> Vec<sir::Statement> {
        if zero {
            stmts.to_vec()
        } else {
            reloc_stmts(stmts, ff_delta, comb_delta)
        }
    };
    let event_statements = if with_events {
        entry
            .event_statements
            .iter()
            .map(|(ev, stmts)| (ev.clone(), reloc(stmts)))
            .collect()
    } else {
        HashMap::default()
    };
    let child_modules = entry
        .child_modules
        .iter()
        .map(|mm| reloc_module_meta(mm, ff_delta, comb_delta))
        .collect();
    let derived_clock_candidates = entry
        .derived_clock_candidates
        .iter()
        .map(|(id, off, nb, pol, neg)| (*id, off.adjust(ff_delta, comb_delta), *nb, *pol, *neg))
        .collect();
    let comb_reloc = entry
        .comb_reloc
        .iter()
        .map(|&(from, to, vs)| (from + comb_delta, to + comb_delta, vs))
        .collect();
    ReusedStatements {
        event_statements,
        comb_statements: if zero {
            crate::ir::convert::comb_list::CombList::shared(Arc::clone(&entry.comb_statements))
        } else {
            reloc_stmts(&entry.comb_statements, ff_delta, comb_delta).into()
        },
        child_modules,
        derived_clock_candidates,
        ff_size: entry.ff_size,
        comb_size: entry.comb_size,
        comb_reloc,
        hier_instances: entry
            .hier_instances
            .iter()
            .map(|h| h.adjusted(ff_delta, comb_delta))
            .collect(),
    }
}

/// Outcome of consulting the cross-test cache for a component instance.
pub enum ReuseOutcome {
    /// Cache hit — the subtree relocated to this instance, ready to use.
    Hit(ReusedStatements),
    /// Cache miss and we claimed it (single-flight): convert fully, then call
    /// `guard.store(...)` to publish.  Dropping the guard without storing
    /// (e.g. on a conv error) releases the claim so waiters retry.
    Compute(ClaimGuard),
    /// Reuse disabled for this component — convert fully, don't cache.
    Disabled,
}

/// Single-flight claim on a component's cache slot.  Held by the converting
/// thread across the conv; `store` publishes the result, `Drop` releases an
/// unfulfilled claim.
pub struct ClaimGuard {
    cache: Arc<DutReuseCache>,
    key: usize,
    fulfilled: bool,
}

impl ClaimGuard {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn store(
        mut self,
        ff_start: isize,
        comb_start: isize,
        ff_size: usize,
        comb_size: usize,
        event_statements: &HashMap<Event, Vec<sir::Statement>>,
        comb_statements: Arc<Vec<sir::Statement>>,
        child_modules: &[ModuleVariableMeta],
        derived_clock_candidates: &[crate::ir::EdgeCandidate],
        comb_reloc: &[(isize, isize, usize)],
        hier_instances: &[HierInstance],
    ) {
        let entry = Arc::new(CachedStatements {
            ref_ff_start: ff_start,
            ref_comb_start: comb_start,
            ff_size,
            comb_size,
            event_statements: event_statements.clone(),
            comb_statements,
            child_modules: child_modules.to_vec(),
            derived_clock_candidates: derived_clock_candidates.to_vec(),
            comb_reloc: comb_reloc.to_vec(),
            hier_instances: hier_instances.to_vec(),
        });
        let mut cache = self.cache.statements.lock().unwrap();
        cache.insert(self.key, Slot::Done(entry));
        self.fulfilled = true;
        self.cache.ready.notify_all();
    }
}

impl Drop for ClaimGuard {
    fn drop(&mut self) {
        if !self.fulfilled {
            let mut cache = self.cache.statements.lock().unwrap();
            cache.remove(&self.key);
            self.cache.ready.notify_all();
        }
    }
}

impl DutReuseCache {
    /// Consult the cross-test cache for a component instance. On a hit, relocate
    /// the cached subtree to `(ff_start, comb_start)`. On a miss, claim the slot
    /// single-flight: peers wait for the guard to publish or abandon the claim.
    /// Relocation runs outside the lock (the slot holds an `Arc`).
    pub(crate) fn try_reuse_or_claim(
        self: &Arc<Self>,
        component_key: *const air::Component,
        alias_enabled: bool,
        ff_start: isize,
        comb_start: isize,
        dut_reuse: bool,
    ) -> ReuseOutcome {
        if !dut_reuse || alias_enabled {
            return ReuseOutcome::Disabled;
        }
        let key = component_key as usize;
        let mut cache = self.statements.lock().unwrap();
        loop {
            match cache.get(&key) {
                Some(Slot::Done(entry)) => {
                    let entry = Arc::clone(entry);
                    drop(cache);
                    return ReuseOutcome::Hit(relocate_entry(&entry, ff_start, comb_start, true));
                }
                Some(Slot::Computing) => {
                    cache = self.ready.wait(cache).unwrap();
                }
                None => {
                    cache.insert(key, Slot::Computing);
                    return ReuseOutcome::Compute(ClaimGuard {
                        cache: Arc::clone(self),
                        key,
                        fulfilled: false,
                    });
                }
            }
        }
    }
}
