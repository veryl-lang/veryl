//! The comb logic of a module as its passes leave it, before storage is
//! placed.
//!
//! An edit often leaves the comb logic alone: it is in the events, or inside
//! a template. A build then takes the order the last one left. What the
//! events and the outside touch may differ, as long as the passes have not
//! done away with any of it.

#[cfg(not(target_family = "wasm"))]
use crate::HashMap;
#[cfg(not(target_family = "wasm"))]
use crate::ir::analysis::deps::{Dep, StmtDeps, collect_stmt_deps};
use crate::ir::comb::cache::MultiPass;
#[cfg(not(target_family = "wasm"))]
use crate::ir::comb::patch::{Marks, Touched, each, touched};
#[cfg(not(target_family = "wasm"))]
use crate::ir::keep::last_build::LastBuild;
#[cfg(not(target_family = "wasm"))]
use crate::ir::opt::{comb_fusion, dead_var_dce, field_unfuse};
use crate::ir::sir;
use crate::ir::variable::VarOffset;
#[cfg(not(target_family = "wasm"))]
use crate::ir::{Context, Event};
#[cfg(not(target_family = "wasm"))]
use std::hash::{Hash, Hasher};
#[cfg(not(target_family = "wasm"))]
use veryl_parser::resource_table::StrId;

#[derive(Default, serde::Serialize, serde::Deserialize)]
pub(crate) struct Ordered {
    pub stmts: Vec<sir::Statement>,
    pub passes: usize,
    /// Set when `passes` is above one.
    #[serde(skip)]
    pub multi_pass: Option<MultiPass>,
    pub nontrivial_scc: usize,
    /// Variables without a reader, whose stores are gone.
    pub dead: Vec<VarOffset>,
    /// Variables that a reader took the value of, and no longer whole in
    /// storage.
    pub fused: Vec<isize>,
    /// The same of those whose store stays.
    pub copied: Vec<isize>,
    /// What `field_unfuse` allocated, and `(packed, field, bytes)` of each.
    pub unfuse_bytes: usize,
    pub unfuse_reloc: Vec<(isize, isize, usize)>,
    /// The same of the version renames that came after.
    pub temp_bytes: usize,
    pub temp_reloc: Vec<(isize, isize, usize)>,
    /// How many statements went through the passes apart from the others, over
    /// all edits since they last went through as one.
    pub apart: usize,
}

/// What must find its value in storage, other than for the comb logic.
#[cfg(not(target_family = "wasm"))]
pub(crate) struct Outside<'a> {
    events: Vec<&'a sir::Statement>,
    /// What each of `events` reads and writes.
    pub touched: Vec<Touched>,
    /// See `dead_var_dce`.
    pub protect: &'a crate::HashSet<VarOffset>,
    /// See `comb_fusion`; on top of `protect`.
    pub external: &'a [VarOffset],
    /// See `field_unfuse`.
    pub whole: &'a crate::HashSet<isize>,
}

#[cfg(not(target_family = "wasm"))]
impl Ordered {
    /// The variables `outside` looks for that are not in their place.
    fn missing(&self, outside: &Outside) -> Vec<isize> {
        let gone = self.dead.iter().filter(|d| !d.is_ff()).map(|d| d.raw());
        let gone = gone
            .chain(self.fused.iter().copied())
            .chain(self.unfuse_reloc.iter().map(|r| r.0));
        let len = gone.clone().max().map_or(0, |x| x as usize + 1);
        let (mut read, mut met) = (Marks::new(len), Marks::new(len));
        let mut note = |d: &Touched| {
            read.set(&d.ins);
            met.set(&d.ins);
            met.set(&d.outs);
        };
        let gone: crate::HashSet<VarOffset> = self.dead.iter().copied().collect();
        let mut dead = Marks::new(len);
        for d in self.dead.iter().filter(|d| !d.is_ff()) {
            dead.set(&[(d.raw() as u32, d.raw() as u32 + 1)]);
        }
        for (s, d) in outside.events.iter().zip(&outside.touched) {
            if dead.any(&d.outs) {
                // As the dead stores leave it.
                let (left, _) = dead_var_dce::apply_counting(vec![(*s).clone()], &gone);
                left.iter().for_each(|s| note(&touched(s)));
            } else {
                note(d);
            }
        }
        let keep = |x: isize| outside.protect.contains(&VarOffset::Comb(x));
        let external: crate::HashSet<VarOffset> = outside.external.iter().copied().collect();
        let mut out: Vec<isize> = Vec::new();
        let dead = self.dead.iter().filter(|d| !d.is_ff()).map(|d| d.raw());
        out.extend(dead.filter(|&x| keep(x) || read.at(x)));
        let fused = self.fused.iter().copied();
        out.extend(
            fused.filter(|&x| keep(x) || external.contains(&VarOffset::Comb(x)) || met.at(x)),
        );
        let split = self.unfuse_reloc.iter().map(|r| r.0);
        out.extend(split.filter(|&x| outside.whole.contains(&x) || met.at(x)));
        out
    }
}

#[cfg(not(target_family = "wasm"))]
impl<'a> Outside<'a> {
    pub fn new(
        events: &'a HashMap<Event, Vec<sir::Statement>>,
        protect: &'a crate::HashSet<VarOffset>,
        external: &'a [VarOffset],
        whole: &'a crate::HashSet<isize>,
    ) -> Self {
        let events: Vec<&sir::Statement> = events.values().flatten().collect();
        Self {
            touched: each(&events, |s| touched(s)),
            events,
            protect,
            external,
            whole,
        }
    }
}

/// The order the last build left for `stmts`, which hold the calls of the
/// templates as `hier::inject` makes them; else why there is none. The flag
/// tells whether it had to be changed.
#[cfg(not(target_family = "wasm"))]
pub(crate) fn load(
    context: &mut Context,
    key: u128,
    stmts: &[sir::Statement],
    outside: &Outside,
    name: StrId,
) -> Result<(Ordered, bool), &'static str> {
    let file = slot(context).load_bytes().ok_or("none")?;
    let (of, made, file) = parts(&file).ok_or("none")?;
    if (of ^ key) & SWITCHES != 0 {
        return Err("other passes");
    }
    let calls = calls(stmts).map(|(run, cb)| (run, cb.clone())).collect();
    let order: Ordered =
        crate::ir::keep::encode::read_around_calls(file, calls).ok_or("unreadable")?;
    let missing = order.missing(outside);
    if of != key || !missing.is_empty() {
        let order =
            crate::ir::comb::patch::patch(context, made, stmts, order, outside, &missing, name)?;
        if !order.missing(outside).is_empty() {
            return Err("a value it did away with");
        }
        #[cfg(test)]
        {
            PATCHED.with(|t| t.set(t.get() + 1));
            let passes =
                crate::ir::comb::order::passes::compute_required_passes("patched", &order.stmts);
            assert_eq!(passes, 1, "the patched order does not fit");
        }
        return Ok((order, true));
    }
    #[cfg(test)]
    {
        TAKEN.with(|t| t.set(t.get() + 1));
        let passes =
            crate::ir::comb::order::passes::compute_required_passes("last order", &order.stmts);
        assert_eq!(passes, 1, "the last order does not fit");
    }
    Ok((order, false))
}

/// Leaves `order`, which came from `stmts`. The temporaries start at `len`.
#[cfg(not(target_family = "wasm"))]
pub(crate) fn save(
    context: &Context,
    key: u128,
    stmts: &[sir::Statement],
    order: &Ordered,
    len: usize,
) {
    // Every build has to report more passes.
    if order.passes > 1 || call_shapes(stmts) != call_shapes(&order.stmts) {
        return;
    }
    if let Some(file) = crate::ir::keep::encode::write_around_calls(order) {
        let made = crate::ir::comb::patch::made(stmts, order, len);
        slot(context).save_bytes(&join(key, &made, &file));
    }
}

/// The order `last` holds of the statements of a template, if `key` is
/// theirs. Nothing outside looks into a template, so the key is all it takes.
#[cfg(not(target_family = "wasm"))]
pub(crate) fn load_template(last: LastBuild, key: u128) -> Option<Ordered> {
    let file = last.part("order").load_bytes()?;
    let (of, _, file) = parts(&file)?;
    let order =
        (of == key).then(|| crate::ir::keep::encode::read_around_calls(file, HashMap::default()));
    let order = order.flatten();
    #[cfg(test)]
    if order.is_some() {
        TEMPLATES.with(|t| t.set(t.get() + 1));
    }
    order
}

#[cfg(not(target_family = "wasm"))]
pub(crate) fn save_template(last: LastBuild, key: u128, order: &Ordered) {
    if let Some(file) = crate::ir::keep::encode::write_around_calls(order) {
        last.part("order").save_bytes(&join(key, &[], &file));
    }
}

/// A file of `key`, what `patch::made` gave and an order.
#[cfg(not(target_family = "wasm"))]
fn join(key: u128, made: &[u8], order: &[u8]) -> Vec<u8> {
    let size = (made.len() as u64).to_le_bytes();
    [&key.to_le_bytes(), &size[..], made, order].concat()
}

#[cfg(not(target_family = "wasm"))]
fn parts(file: &[u8]) -> Option<(u128, &[u8], &[u8])> {
    let (key, file) = file.split_first_chunk::<16>()?;
    let (size, file) = file.split_first_chunk::<8>()?;
    let (made, order) = file.split_at_checked(u64::from_le_bytes(*size) as usize)?;
    Some((u128::from_le_bytes(*key), made, order))
}

/// See `kept::round_trip`.
#[cfg(all(test, not(target_family = "wasm")))]
pub(crate) fn round_trip(made: Vec<sir::Statement>, order: Ordered) -> Ordered {
    if !crate::ir::keep::encode::tests_round_trip()
        || order.passes > 1
        || call_shapes(&made) != call_shapes(&order.stmts)
    {
        return order;
    }
    // Blocks compiled apart from cells have no file form.
    let Some(file) = crate::ir::keep::encode::write_around_calls(&order) else {
        return order;
    };
    let calls = calls(&made).map(|(run, cb)| (run, cb.clone())).collect();
    crate::ir::keep::encode::read_around_calls(&file, calls).expect("the file reads back")
}

/// One order for each design, as each may take hundreds of megabytes.
#[cfg(not(target_family = "wasm"))]
fn slot(context: &Context) -> LastBuild {
    context.last.part("order")
}

#[cfg(all(test, not(target_family = "wasm")))]
thread_local! {
    /// How many orders this thread has taken from a file.
    pub static TAKEN: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// How many it has changed to fit an edit.
    pub static PATCHED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// How many of templates it has taken.
    pub static TEMPLATES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(not(target_family = "wasm"))]
fn calls(stmts: &[sir::Statement]) -> impl Iterator<Item = (u32, &sir::TemplateCall)> {
    stmts.iter().filter_map(|s| match s {
        sir::Statement::TemplateCall(cb) => Some((cb.hier.run, cb)),
        _ => None,
    })
}

/// A hash of each call, to tell whether the passes changed one.
#[cfg(not(target_family = "wasm"))]
type CallShapes = HashMap<u32, u64>;

#[cfg(not(target_family = "wasm"))]
pub(crate) fn call_shapes(stmts: &[sir::Statement]) -> CallShapes {
    let shape = |cb: &sir::TemplateCall| {
        let mut h = std::collections::hash_map::DefaultHasher::new();
        cb.hash(&mut h);
        h.finish()
    };
    calls(stmts).map(|(run, cb)| (run, shape(cb))).collect()
}

/// The bits of a key that say which passes ran. An order other passes made is
/// of no use, however little was edited.
#[cfg(not(target_family = "wasm"))]
const SWITCHES: u128 = 0b111;

/// The key of the order of `stmts`, whose temporaries start at
/// `comb_total`. Of a template's call it holds what orders it among the
/// others, which leaves out most of what an edit in the template changes.
/// `None` where no later build looks for it.
#[cfg(not(target_family = "wasm"))]
pub(crate) fn key(context: &Context, stmts: &[sir::Statement], comb_total: usize) -> Option<u128> {
    if !context.last.is_kept() || context.hier_fell_back.is_some() {
        return None;
    }
    let four = context.config.use_4state;
    let mut h = crate::fingerprint::Fp128::new();
    (four, comb_total).hash(&mut h);
    let switches = [
        comb_fusion::enabled(four),
        dead_var_dce::enabled(),
        field_unfuse::enabled(four),
    ];
    let mut others = StmtDeps::default();
    for s in stmts {
        match s {
            sir::Statement::TemplateCall(cb) => {
                let class = (cb.hier.class, cb.hier.run);
                (class, cb.ff_delta_bytes, cb.comb_delta_bytes).hash(&mut h);
            }
            _ => {
                s.hash(&mut h);
                loop_places(s, &mut h);
                collect_stmt_deps(s, &mut others);
            }
        }
    }
    hash_call_edges(stmts, &others, four, &mut h);
    let switches = switches.iter().fold(0, |all, &on| all << 1 | on as u128);
    Some(h.finish_128() & !SWITCHES | switches)
}

/// Where the loops are that may report being stuck at run time.
#[cfg(not(target_family = "wasm"))]
pub(crate) fn loop_places(s: &sir::Statement, h: &mut impl Hasher) {
    let mut all = |v: &[sir::Statement]| v.iter().for_each(|s| loop_places(s, h));
    match s {
        sir::Statement::For(x) => {
            all(&x.body);
            if matches!(x.range, sir::ForRange::Stepped { .. }) {
                let at = x.token.beg;
                (at.source.to_string(), at.line, at.column).hash(h);
            }
        }
        sir::Statement::If(x) => {
            all(&x.true_side);
            all(&x.false_side);
        }
        sir::Statement::Case(x) => {
            x.arms.iter().for_each(|a| all(&a.body));
            all(&x.default);
        }
        sir::Statement::SequentialBlock(x) | sir::Statement::Gated(_, x) => all(x),
        _ => {}
    }
}

/// `(ff, start, end)`.
#[cfg(not(target_family = "wasm"))]
type Span = (bool, isize, isize);

/// Sorted and disjoint.
#[cfg(not(target_family = "wasm"))]
struct Cover(Vec<Span>);

#[cfg(not(target_family = "wasm"))]
impl Cover {
    fn new(mut spans: Vec<Span>) -> Self {
        spans.sort_unstable();
        let mut out: Vec<Span> = Vec::new();
        for (ff, a, b) in spans {
            match out.last_mut() {
                Some(last) if last.0 == ff && a <= last.2 => last.2 = last.2.max(b),
                _ => out.push((ff, a, b)),
            }
        }
        Self(out)
    }

    fn meets(&self, (ff, a, b): Span) -> bool {
        let k = self.0.partition_point(|x| (x.0, x.2) <= (ff, a));
        self.0.get(k).is_some_and(|x| x.0 == ff && x.1 < b)
    }
}

/// What the calls in `stmts` read and write that `others` or another call
/// does too. Storage only calls touch comes in as which of them read and
/// write it: that alone decides their order.
#[cfg(not(target_family = "wasm"))]
fn hash_call_edges(stmts: &[sir::Statement], others: &StmtDeps, four: bool, h: &mut impl Hasher) {
    let span = |d: &Dep| {
        let bytes = d.bytes.map_or(8, |b| b.max(1) as usize);
        let len = crate::ir::variable::value_size(bytes, four) as isize;
        (d.off.is_ff(), d.off.raw(), d.off.raw() + len)
    };
    let of_calls: Vec<(u32, StmtDeps)> = calls(stmts)
        .map(|(run, cb)| {
            let mut deps = StmtDeps::default();
            cb.hier.summary.deps(cb, &mut deps);
            (run, deps)
        })
        .collect();
    if of_calls.is_empty() {
        return;
    }
    let around = Cover::new(others.ins.iter().chain(&others.outs).map(span).collect());
    // The comb logic orders nothing by a register it does not write.
    let outs = of_calls.iter().flat_map(|(_, d)| &d.outs);
    let written = Cover::new(outs.chain(&others.outs).map(span).collect());
    // `(ff, place, opens, call, write)`.
    let mut inner: Vec<(bool, isize, bool, u32, bool)> = Vec::new();
    for (run, deps) in &of_calls {
        let ins = deps.ins.iter().map(|d| (span(d), false));
        let outs = deps.outs.iter().map(|d| (span(d), true));
        for (at, write) in ins.chain(outs) {
            if at.0 && !written.meets(at) {
                continue;
            }
            if around.meets(at) {
                (run, at, write).hash(h);
            } else {
                inner.push((at.0, at.1, true, *run, write));
                inner.push((at.0, at.2, false, *run, write));
            }
        }
    }
    inner.sort_unstable();
    let mut patterns: crate::HashSet<Vec<(u32, bool)>> = Default::default();
    let mut open: Vec<(u32, bool)> = Vec::new();
    for (k, &(ff, at, opens, run, write)) in inner.iter().enumerate() {
        if opens {
            open.push((run, write));
        } else if let Some(i) = open.iter().position(|x| *x == (run, write)) {
            open.swap_remove(i);
        }
        if inner.get(k + 1).is_some_and(|x| (x.0, x.1) == (ff, at)) {
            continue;
        }
        if open.iter().any(|x| x.0 != open[0].0) {
            let mut here = open.clone();
            here.sort_unstable();
            here.dedup();
            patterns.insert(here);
        }
    }
    let mut patterns: Vec<_> = patterns.into_iter().collect();
    patterns.sort_unstable();
    patterns.hash(h);
}
