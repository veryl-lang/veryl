//! Gates over statements of an event, their conditions included.
//!
//! Statements that ran repeat what they did until something computes again
//! what they read, or something else stores to a variable of theirs.  The
//! cells computing what they read open the gate by running, a register that
//! changed opens it by its mark, and a store elsewhere to what they write
//! opens it where it is.  Such a store may not run at the same fire.
//!
//! The gates of a template's statements are the same in all its instances,
//! which share the code; only what opens them differs.

use super::owners::has_side_effects;
use super::ranges::{expr_reads, stmt_ranges};
use crate::ir::opt::dataflow::GateReads;
use crate::ir::sir::GateMark;
use crate::ir::variable::native_bytes;
use crate::ir::{Event, VarOffset, sir};
use crate::switches::{Diag, Off};
use crate::{HashMap, HashSet};
use smallvec::SmallVec;
use std::collections::BTreeMap;
use std::sync::Arc;

/// The work a gate is to cover, unless what goes together is more.
const USUAL: usize = if cfg!(test) { 1 } else { 300 };
/// The work in all clock events below which the gates' own bits cost more than
/// skipping saves.
const LEAST: usize = if cfg!(test) { 1 } else { 3000 };
/// The work of a gate that is worth comparing one more word for.  A cell also
/// runs for what the gate does not read, so where the work is many times what
/// is read, the gate opens by the values and not by the runs.
const COMPARING: usize = if cfg!(test) { 4 } else { 16 };
/// More stores elsewhere to a variable than this, and opening costs too much.
const MOST_OPENS: usize = 32;
/// Where stores overlap in more pieces than this per store, they are taken to
/// store to the same variable.
const MOST_PIECES: usize = 8;

const NONE: u32 = u32::MAX;
const SEVERAL: u32 = u32::MAX - 1;

/// Places in an event: `Scan` counts conditions and leaves in their order.
type Span = (u32, u32);

fn within(parts: &[Span], at: u32) -> bool {
    parts.iter().any(|&(a, b)| a <= at && at < b)
}

fn any_in(places: &[u32], (lo, hi): Span) -> bool {
    places
        .get(places.partition_point(|&p| p < lo))
        .is_some_and(|&p| p < hi)
}

/// Adds a range, to the last one where they touch.
fn push(to: &mut Vec<Span>, a: u32, b: u32) {
    match to.last_mut() {
        Some(l) if l.1 == a => l.1 = b,
        _ => to.push((a, b)),
    }
}

/// `VERYL_SIM_OFF=event-gate` opts out, for A/B and bisection.
pub fn enabled() -> bool {
    !Off::EventGate.on()
}

/// Something about each byte of a buffer, as it is gathered: by where it
/// changes, as a memory may take most of the buffer.
struct Bytes<T> {
    of: BTreeMap<u32, T>,
    none: T,
}

impl<T: Copy + PartialEq> Bytes<T> {
    fn new(none: T) -> Self {
        Bytes {
            of: BTreeMap::from([(0, none)]),
            none,
        }
    }

    /// What is said of byte `at`.
    fn of(&self, at: u32) -> T {
        self.of.range(..=at).next_back().map_or(self.none, |x| *x.1)
    }

    fn change(&mut self, (a, b): Span, to: impl Fn(T) -> T) {
        if a >= b {
            return;
        }
        for at in [a, b] {
            let x = self.of(at);
            self.of.insert(at, x);
        }
        let mut last = a.checked_sub(1).map(|at| self.of(at));
        let mut same: SmallVec<u32, 4> = SmallVec::new();
        for (&at, x) in self.of.range_mut(a..=b) {
            if at < b {
                *x = to(*x);
            }
            if last.replace(*x) == Some(*x) {
                same.push(at);
            }
        }
        for at in same {
            self.of.remove(&at);
        }
    }

    fn runs(self) -> Runs<T> {
        Runs {
            of: self.of.into_iter().collect(),
        }
    }
}

/// The same by where it changes.
struct Runs<T> {
    of: Vec<(u32, T)>,
}

impl<T: Copy + PartialEq> Runs<T> {
    fn at(&self, o: u32) -> T {
        self.of[self.of.partition_point(|r| r.0 <= o) - 1].1
    }

    fn over(&self, a: u32, b: u32) -> impl Iterator<Item = (u32, u32, T)> + '_ {
        let first = self.of.partition_point(|r| r.0 <= a) - 1;
        let runs = self.of[first..].iter().enumerate();
        runs.take_while(move |(_, r)| r.0 < b).map(move |(k, r)| {
            let end = self.of.get(first + k + 1).map_or(b, |n| n.0.min(b));
            (r.0.max(a), end, r.1)
        })
    }
}

impl Runs<u32> {
    /// Whether something other than `i` has some of the range.
    fn others(&self, i: u32, a: u32, b: u32) -> bool {
        self.over(a, b).any(|r| ![NONE, i].contains(&r.2))
    }
}

/// Why statements get no gate.
#[derive(Clone, Copy)]
enum Why {
    Effect,
    Shared,
    Stored,
    ReadLater,
    StoredBefore,
}

#[derive(Default)]
struct Opened {
    reads: GateReads,
    /// The places of the stores that open it.
    stores: Vec<u32>,
}

struct Site {
    at: u32,
    /// Where the list it is in ends, once a store of the whole variable:
    /// what is read up to there is this.
    until: u32,
}

/// Bits the event stores to together: a register's by where its stores begin
/// and end, others by the ranges that overlap.
struct Var {
    ff: bool,
    a: u64,
    b: u64,
    sites: Vec<Site>,
    /// Where it is read, and the last store before that always runs then.
    reads: Vec<(u32, Option<u32>)>,
    /// What it stores is there at once.
    direct: bool,
    /// Something but this event stores there.
    shared: bool,
    /// Nothing sees what a fire leaves there.
    scratch: bool,
}

impl Var {
    /// Whether what is read at `r` may come from a store at `s`.
    fn reaches(&self, s: u32, r: &(u32, Option<u32>)) -> bool {
        s < r.0 && r.1.is_none_or(|c| c <= s)
    }
}

struct Store {
    at: u32,
    until: u32,
    ff: bool,
    /// In bits.
    a: u64,
    b: u64,
    direct: bool,
}

impl Store {
    /// The bytes it has some of.
    fn bytes(&self) -> Span {
        bytes(self.a, self.b)
    }
}

fn bytes(a: u64, b: u64) -> Span {
    ((a / 8) as u32, b.div_ceil(8) as u32)
}

/// The bits a store to a fixed field changes, from where its variable starts,
/// in each plane; none if it may change any.
fn field(s: &sir::Statement, planes: usize) -> Vec<(u64, u64)> {
    let sir::Statement::Assign(a) = s else {
        return Vec::new();
    };
    let Some((x, y)) = a.select.filter(|_| a.dynamic_select.is_none()) else {
        return Vec::new();
    };
    let plane = native_bytes(a.dst_width) as u64 * 8;
    let (lo, hi) = (x.min(y) as u64, x.max(y) as u64 + 1);
    if hi > plane {
        return Vec::new();
    }
    let at = |p| (p * plane + lo, p * plane + hi);
    (0..planes as u64).map(at).collect()
}

#[derive(Default)]
struct Scan {
    planes: usize,
    next: u32,
    reads: Vec<(u32, bool, u32, u32)>,
    stores: Vec<Store>,
    effects: Vec<u32>,
    loops: u32,
}

impl Scan {
    fn expr(&mut self, e: &sir::Expression) {
        let mut r = Vec::new();
        expr_reads(e, self.planes, &mut r);
        let at = self.next;
        self.reads
            .extend(r.iter().map(|r| (at, r.0, r.1 as u32, r.2 as u32)));
        self.next += 1;
    }

    fn list(&mut self, stmts: &[sir::Statement]) {
        let mut whole = Vec::new();
        for s in stmts {
            match s {
                sir::Statement::SequentialBlock(b) => self.list(b),
                sir::Statement::HierEvents(h) => self.list(&h.expand()),
                sir::Statement::If(x) => {
                    match &x.cond {
                        Some(c) => self.expr(c),
                        None => self.next += 1,
                    }
                    self.list(&x.true_side);
                    self.list(&x.false_side);
                }
                sir::Statement::Case(x) => {
                    x.arms.iter().for_each(|a| self.expr(&a.cond));
                    x.arms.iter().for_each(|a| self.list(&a.body));
                    self.list(&x.default);
                }
                sir::Statement::For(x) => {
                    let at = self.next;
                    for e in x.range.dynamic_bounds() {
                        self.expr(e);
                        self.next = at;
                    }
                    self.next = at + 1;
                    let k = self.stores.len();
                    let (a, n) = (x.var_offset.raw() as u32, x.var_native_bytes * self.planes);
                    self.stores.push(Store {
                        at,
                        until: 0,
                        ff: x.var_offset.is_ff(),
                        a: a as u64 * 8,
                        b: (a as u64 + n as u64) * 8,
                        direct: true,
                    });
                    self.loops += 1;
                    self.list(&x.body);
                    self.loops -= 1;
                    self.stores[k].until = self.next;
                }
                _ => {
                    let (mut r, mut w) = (Vec::new(), Vec::new());
                    stmt_ranges(s, self.planes, &mut r, &mut w);
                    let at = self.next;
                    self.next += 1;
                    self.reads
                        .extend(r.iter().map(|r| (at, r.0, r.1 as u32, r.2 as u32)));
                    if has_side_effects(s) || self.loops == 0 && matches!(s, sir::Statement::Break)
                    {
                        self.effects.push(at);
                    }
                    if let sir::Statement::Assign(a) = s
                        && a.select.is_none()
                        && a.dynamic_select.is_none()
                        && !a.dst.is_ff()
                    {
                        whole.push(self.stores.len());
                    }
                    let logged = match s {
                        sir::Statement::Assign(a) => a.dst.is_ff() && !a.comb_direct,
                        sir::Statement::AssignDynamic(a) => a.dst_base.is_ff() && !a.comb_direct,
                        _ => false,
                    };
                    let field = match logged {
                        true => field(s, self.planes),
                        false => Vec::new(),
                    };
                    for (ff, a, b) in w {
                        let (a, b) = (a as u64 * 8, b as u64 * 8);
                        let whole = [(0, b - a)];
                        let parts = if field.is_empty() { &whole } else { &field[..] };
                        self.stores.extend(parts.iter().map(|p| Store {
                            at,
                            until: 0,
                            ff,
                            a: a + p.0,
                            b: a + p.1,
                            direct: !ff || !logged,
                        }));
                    }
                }
            }
        }
        for k in whole {
            self.stores[k].until = self.next;
        }
    }
}

/// Where to tell the bits of overlapping stores apart.
fn pieces(stores: &[Store]) -> Vec<(u64, u64)> {
    let end = stores.iter().map(|s| s.b).max().unwrap();
    let whole = vec![(stores[0].a, end)];
    // An event reads back at once what it stores directly.
    if stores.iter().any(|s| s.direct) {
        return whole;
    }
    let mut cuts: Vec<u64> = stores.iter().flat_map(|s| [s.a, s.b]).collect();
    cuts.sort_unstable();
    cuts.dedup();
    let at = |x| cuts.partition_point(|&c| c < x);
    let n: usize = stores.iter().map(|s| at(s.b) - at(s.a)).sum();
    if n > MOST_PIECES * stores.len() {
        return whole;
    }
    cuts.windows(2).map(|c| (c[0], c[1])).collect()
}

struct Facts {
    vars: Vec<Var>,
    /// By place.
    reads: Vec<(u32, bool, u32, u32)>,
    writes: Vec<(u32, u32)>,
    effects: Vec<u32>,
    /// Reads of what another event may store at the same time.
    foreign: Vec<u32>,
    /// The variables stored to at once.
    direct: Vec<u32>,
}

impl Facts {
    fn new(
        scan: Scan,
        shared: impl Fn(bool, u32, u32) -> bool,
        seen: impl Fn(u32, u32) -> bool,
        foreign: impl Fn(u32, u32) -> bool,
    ) -> Self {
        let Scan {
            mut reads,
            mut stores,
            effects,
            ..
        } = scan;
        stores.sort_by_key(|s| (s.ff, s.a, s.b));
        let mut vars: Vec<Var> = Vec::new();
        let mut writes = Vec::new();
        let mut rest = &stores[..];
        while let Some(first) = rest.first() {
            let mut end = first.b;
            let n = rest.iter().position(|s| {
                let apart = s.ff != first.ff || end <= s.a;
                end = end.max(s.b);
                apart
            });
            let (over, after) = rest.split_at(n.unwrap_or(rest.len()));
            rest = after;
            let k = vars.len();
            vars.extend(pieces(over).into_iter().map(|(a, b)| Var {
                ff: first.ff,
                a,
                b,
                sites: Vec::new(),
                reads: Vec::new(),
                direct: false,
                shared: false,
                scratch: false,
            }));
            for s in over {
                let from = k + vars[k..].partition_point(|v| v.b <= s.a);
                for (i, v) in vars.iter_mut().enumerate().skip(from) {
                    if v.a >= s.b {
                        break;
                    }
                    let until = if (v.a, v.b) == (s.a, s.b) { s.until } else { 0 };
                    v.direct |= s.direct;
                    v.sites.push(Site { at: s.at, until });
                    writes.push((s.at, i as u32));
                }
            }
        }
        for v in &mut vars {
            v.sites.sort_by_key(|s| s.at);
            let (a, b) = bytes(v.a, v.b);
            v.shared = shared(v.ff, a, b);
        }
        reads.sort_unstable();
        reads.dedup();
        writes.sort_unstable();
        writes.dedup();
        let mut out = Facts {
            vars,
            reads: Vec::new(),
            writes,
            effects,
            foreign: Vec::new(),
            direct: Vec::new(),
        };
        let direct = out.vars.iter().enumerate().filter(|v| v.1.direct);
        out.direct = direct.map(|v| v.0 as u32).collect();
        for &(at, ff, a, b) in &reads {
            let over: Vec<usize> = out.over(ff, a, b).collect();
            for k in over {
                let v = &mut out.vars[k];
                let mut before = v.sites.iter().rev().filter(|s| s.at < at);
                let last = before.find(|s| at < s.until).map(|s| s.at);
                v.reads.push((at, last));
            }
        }
        for v in &mut out.vars {
            // One never read here may be an output.
            let covered = !v.reads.is_empty() && v.reads.iter().all(|r| r.1.is_some());
            let (a, b) = bytes(v.a, v.b);
            v.scratch = !v.ff && covered && !seen(a, b);
        }
        let late = reads.iter().filter(|r| !r.1 && foreign(r.2, r.3));
        out.foreign = late.map(|r| r.0).collect();
        out.reads = reads;
        out
    }

    /// The variables stored to at once that meet a range of bytes.
    fn over(&self, ff: bool, a: u32, b: u32) -> impl Iterator<Item = usize> + '_ {
        let (a, b) = (a as u64 * 8, b as u64 * 8);
        let var = |k: u32| &self.vars[k as usize];
        let lo = self.direct.partition_point(|&k| {
            let v = var(k);
            (v.ff, v.b) <= (ff, a)
        });
        let from = self.direct[lo..].iter().copied();
        from.take_while(move |&k| (var(k).ff, var(k).a) < (ff, b))
            .map(|k| k as usize)
    }

    fn reads_in(&self, (lo, hi): Span) -> &[(u32, bool, u32, u32)] {
        let at = |x| self.reads.partition_point(|r| r.0 < x);
        &self.reads[at(lo)..at(hi)]
    }

    fn writes_in(&self, (lo, hi): Span) -> &[(u32, u32)] {
        let at = |x| self.writes.partition_point(|r| r.0 < x);
        &self.writes[at(lo)..at(hi)]
    }

    fn effect_in(&self, at: Span) -> bool {
        any_in(&self.effects, at)
    }

    /// What opens a gate over `parts`, `apart` being the places that do not
    /// run when these do.
    fn opened(&self, parts: &[Span], apart: &[Span], cells: &Runs<u32>) -> Result<Opened, Why> {
        if parts.iter().any(|&p| self.effect_in(p)) {
            return Err(Why::Effect);
        }
        if parts.iter().any(|&p| any_in(&self.foreign, p)) {
            return Err(Why::Shared);
        }
        let writes = parts.iter().flat_map(|&p| self.writes_in(p));
        let mut vars: Vec<u32> = writes.map(|w| w.1).collect();
        vars.sort_unstable();
        vars.dedup();
        if vars.is_empty() {
            return Err(Why::Effect);
        }
        let mut out = Opened::default();
        for &v in &vars {
            let v = &self.vars[v as usize];
            let elsewhere = |at: u32| !within(parts, at) && !within(apart, at);
            let taken = |r: &(u32, Option<u32>)| {
                let mut from = v.sites.iter().filter(|s| within(parts, s.at));
                elsewhere(r.0) && from.any(|s| v.reaches(s.at, r))
            };
            if v.direct && v.reads.iter().any(taken) {
                return Err(Why::ReadLater);
            }
            if v.scratch {
                continue;
            }
            if v.shared {
                return Err(Why::Shared);
            }
            let before = out.stores.len();
            for s in v.sites.iter().filter(|s| !within(parts, s.at)) {
                if elsewhere(s.at) || out.stores.len() - before == MOST_OPENS {
                    return Err(Why::Stored);
                }
                out.stores.push(s.at);
            }
        }
        for &p in parts {
            for &(at, ff, a, b) in self.reads_in(p) {
                let mut own = false;
                for v in self.over(ff, a, b).map(|k| &self.vars[k]) {
                    let r = &v.reads[v.reads.partition_point(|r| r.0 < at)];
                    let elsewhere = |s: &&Site| !within(parts, s.at) && !within(apart, s.at);
                    if v.sites.iter().filter(elsewhere).any(|s| v.reaches(s.at, r)) {
                        return Err(Why::StoredBefore);
                    }
                    own |= r.1.is_some_and(|c| within(parts, c))
                        && v.a <= a as u64 * 8
                        && b as u64 * 8 <= v.b;
                }
                if own {
                    continue;
                }
                if ff {
                    out.reads.ff.push((a, b));
                    continue;
                }
                for (from, to, cell) in cells.over(a, b) {
                    let computed = cell != NONE;
                    if computed {
                        push(&mut out.reads.ran, from, to);
                    }
                    // Some bits of a word may be a cell's and some a register's.
                    let stored = || {
                        let mut vars = self.over(false, from, to);
                        vars.any(|k| !self.vars[k].scratch)
                    };
                    if !computed || stored() {
                        push(&mut out.reads.comb, from, to);
                    }
                }
            }
        }
        let GateReads { comb, ff, ran } = &mut out.reads;
        for v in [comb, ff, ran] {
            v.sort_unstable();
            v.dedup();
        }
        Ok(out)
    }
}

struct Unit {
    stmt: sir::Statement,
    at: Span,
    mass: usize,
}

impl Unit {
    /// Whether it stands for a template's statements, which have gates of
    /// their own.
    fn is_node(&self) -> bool {
        matches!(self.stmt, sir::Statement::HierEvents(_))
    }
}

/// Statements of a list that go together, in their order.
#[derive(Default)]
struct Knot {
    units: Vec<Unit>,
    mass: usize,
    /// It keeps its place among others that do.
    kept: bool,
}

fn root(up: &mut [usize], mut i: usize) -> usize {
    while up[i] != i {
        up[i] = up[up[i]];
        i = up[i];
    }
    i
}

fn join(up: &mut [usize], a: usize, b: usize) {
    let (a, b) = (root(up, a), root(up, b));
    up[a.max(b)] = a.min(b);
}

/// Where statements stand: in an event, from a place on.
type View = (usize, u32);

fn seen_from(base: u32, spans: &[Span]) -> Vec<Span> {
    spans.iter().map(|&(a, b)| (a + base, b + base)).collect()
}

/// Gates over one list of statements, wherever it stands.
struct Plan<'a> {
    facts: &'a [Facts],
    /// The first comb statement to write a comb byte.
    cells: &'a Runs<u32>,
    views: Vec<View>,
    /// Per gate, what opens it in each view.
    made: Vec<Vec<GateReads>>,
    /// Per store, the gates it opens.
    opens: HashMap<u32, Vec<u32>>,
    declined: [usize; 5],
}

impl Plan<'_> {
    /// What opens a gate over `parts` in each view, and the stores that do.
    fn opened(&mut self, parts: &[Span], apart: &[Span]) -> Option<(Vec<GateReads>, Vec<u32>)> {
        let mut reads = Vec::with_capacity(self.views.len());
        let mut stores = Vec::new();
        for &(event, base) in &self.views {
            let (parts, apart) = (seen_from(base, parts), seen_from(base, apart));
            match self.facts[event].opened(&parts, &apart, self.cells) {
                Ok(o) => {
                    reads.push(o.reads);
                    stores.extend(o.stores.iter().map(|s| s - base));
                }
                Err(why) => {
                    self.declined[why as usize] += 1;
                    return None;
                }
            }
        }
        stores.sort_unstable();
        stores.dedup();
        Some((reads, stores))
    }

    fn gate(&mut self, units: Vec<Unit>, apart: &[Span], out: &mut Vec<sir::Statement>) {
        let mass: usize = units.iter().map(|u| u.mass).sum();
        let parts: Vec<Span> = units.iter().map(|u| u.at).collect();
        let fits = mass * 3 >= USUAL && !units.iter().any(Unit::is_node);
        let opened = fits.then(|| self.opened(&parts, apart)).flatten();
        let body = units.into_iter().map(|u| u.stmt);
        let Some((mut reads, stores)) = opened else {
            out.extend(body);
            return;
        };
        for r in &mut reads {
            let words = r.ran.iter().map(|&(a, b)| (b - a).div_ceil(8) as usize);
            if words.sum::<usize>() * COMPARING <= mass {
                r.comb.append(&mut r.ran);
                r.comb.sort_unstable();
                r.comb.dedup();
            }
        }
        let id = self.made.len() as u32;
        for s in stores {
            self.opens.entry(s).or_default().push(id);
        }
        self.made.push(reads);
        let mark = GateMark {
            id: Some(id),
            opens: Vec::new(),
        };
        out.push(sir::Statement::Gated(mark, body.collect()));
    }

    /// Runs of `knots` as gates of the usual size.
    fn gates(&mut self, knots: Vec<Knot>, apart: &[Span], out: &mut Vec<sir::Statement>) {
        let (mut run, mut held): (Vec<Unit>, usize) = Default::default();
        for k in knots {
            let alone = k.units.iter().any(Unit::is_node);
            if (held + k.mass > USUAL || alone) && !run.is_empty() {
                self.gate(std::mem::take(&mut run), apart, out);
                held = 0;
            }
            if alone {
                out.extend(k.units.into_iter().map(|u| u.stmt));
                continue;
            }
            held += k.mass;
            run.extend(k.units);
        }
        if !run.is_empty() {
            self.gate(run, apart, out);
        }
    }

    /// The first cell that computes what `k` reads.
    fn first_cell(&self, k: &Knot) -> u32 {
        let (event, base) = self.views[0];
        let reads = k.units.iter().flat_map(|u| {
            let (a, b) = u.at;
            self.facts[event].reads_in((a + base, b + base))
        });
        let comb = reads.filter(|r| !r.1);
        comb.map(|r| self.cells.at(r.2)).min().unwrap_or(NONE)
    }

    /// Joins the units storing to the same variable or using what another
    /// stored at this fire.  One that reads a register before another stores
    /// to it keeps its place.
    fn knots(&self, units: Vec<Unit>) -> Vec<Knot> {
        let n = units.len();
        let mut up: Vec<usize> = (0..n).collect();
        let mut kept = vec![false; n];
        for &(event, base) in &self.views {
            let spans: Vec<Span> = units
                .iter()
                .map(|u| (u.at.0 + base, u.at.1 + base))
                .collect();
            tie(&self.facts[event], &spans, &mut up, &mut kept);
        }
        for i in 0..n {
            if kept[i] {
                kept[root(&mut up, i)] = true;
            }
        }
        // Those keeping their places may not reach across one another.
        let mut last = vec![0; n];
        for i in 0..n {
            last[root(&mut up, i)] = i;
        }
        let mut open: Option<(usize, usize)> = None;
        for i in 0..n {
            let r = root(&mut up, i);
            if !kept[r] {
                continue;
            }
            match open {
                Some((o, end)) if i <= end => {
                    open = Some((o, end.max(last[r])));
                    join(&mut up, o, i);
                }
                _ => open = Some((i, last[r])),
            }
            kept[root(&mut up, i)] = true;
        }
        let mut place = vec![usize::MAX; n];
        let mut out: Vec<Knot> = Vec::new();
        for (i, u) in units.into_iter().enumerate() {
            let r = root(&mut up, i);
            if place[r] == usize::MAX {
                place[r] = out.len();
                out.push(Knot::default());
            }
            let k = &mut out[place[r]];
            k.mass += u.mass;
            k.kept |= kept[r];
            k.units.push(u);
        }
        out
    }

    /// `stmts`, which start at `at`, with their gates; and their work.
    fn list(
        &mut self,
        stmts: Vec<sir::Statement>,
        at: &mut u32,
        apart: &mut Vec<Span>,
    ) -> (Vec<sir::Statement>, usize) {
        let mut units = Vec::with_capacity(stmts.len());
        self.units(stmts, at, apart, &mut units);
        let mass: usize = units.iter().map(|u| u.mass).sum();
        if mass * 3 < USUAL {
            return (units.into_iter().map(|u| u.stmt).collect(), mass);
        }
        let mut out = Vec::new();
        let (kept, free): (Vec<Knot>, Vec<Knot>) =
            self.knots(units).into_iter().partition(|k| k.kept);
        // What gets no gate alone would keep others from theirs.
        let mut able = Vec::with_capacity(free.len());
        for k in free {
            let parts: Vec<Span> = k.units.iter().map(|u| u.at).collect();
            if !k.units.iter().any(Unit::is_node) && self.opened(&parts, apart).is_some() {
                able.push((self.first_cell(&k), k));
            } else {
                out.extend(k.units.into_iter().map(|u| u.stmt));
            }
        }
        self.gates(kept, apart, &mut out);
        // Those whose nets are computed together change together.
        able.sort_by_key(|(first, k)| (*first, k.units[0].at));
        self.gates(able.into_iter().map(|k| k.1).collect(), apart, &mut out);
        (out, mass)
    }

    fn units(
        &mut self,
        stmts: Vec<sir::Statement>,
        at: &mut u32,
        apart: &mut Vec<Span>,
        out: &mut Vec<Unit>,
    ) {
        for s in stmts {
            let start = *at;
            let (stmt, mass) = match s {
                sir::Statement::SequentialBlock(b) => {
                    self.units(b, at, apart, out);
                    continue;
                }
                sir::Statement::If(mut x) => {
                    *at += 1;
                    let own = x.cond.as_ref().map_or(0, work) + 1;
                    let sides = [&mut x.true_side, &mut x.false_side].map(std::mem::take);
                    let (sides, mass) = self.sides(sides.into(), at, apart);
                    [x.true_side, x.false_side] = sides.try_into().unwrap();
                    (sir::Statement::If(x), own + mass)
                }
                sir::Statement::Case(mut x) => {
                    *at += x.arms.len() as u32;
                    let own: usize = x.arms.iter().map(|a| work(&a.cond) + 1).sum();
                    let arms = x.arms.iter_mut().map(|a| &mut a.body);
                    let sides = arms.chain([&mut x.default]).map(std::mem::take);
                    let (mut sides, mass) = self.sides(sides.collect(), at, apart);
                    x.default = sides.pop().unwrap();
                    for (a, s) in x.arms.iter_mut().zip(sides) {
                        a.body = s;
                    }
                    (sir::Statement::Case(x), own + mass)
                }
                s => {
                    *at += places(&s);
                    let mass = leaf_mass(&s);
                    (self.opening(s, (start, *at)), mass)
                }
            };
            out.push(Unit {
                stmt,
                at: (start, *at),
                mass,
            });
        }
    }

    /// A leaf with its places noted where its stores may open gates.
    fn opening(&self, s: sir::Statement, (lo, hi): Span) -> sir::Statement {
        if matches!(s, sir::Statement::HierEvents(_)) {
            return s;
        }
        let mut stores: Vec<u32> = Vec::new();
        for &(event, base) in &self.views {
            let f = &self.facts[event];
            let own = f.writes_in((lo + base, hi + base)).iter();
            let several = own.filter(|w| f.vars[w.1 as usize].sites.len() > 1);
            stores.extend(several.map(|w| w.0 - base));
        }
        if stores.is_empty() {
            return s;
        }
        stores.sort_unstable();
        stores.dedup();
        let mark = GateMark {
            id: None,
            opens: stores,
        };
        sir::Statement::Gated(mark, vec![s])
    }

    /// The bodies of which one runs.
    fn sides(
        &mut self,
        sides: Vec<Vec<sir::Statement>>,
        at: &mut u32,
        apart: &mut Vec<Span>,
    ) -> (Vec<Vec<sir::Statement>>, usize) {
        let mut starts = vec![*at];
        for s in &sides {
            starts.push(starts.last().unwrap() + s.iter().map(places).sum::<u32>());
        }
        let end = *starts.last().unwrap();
        let mut mass = 0;
        let mut out = Vec::with_capacity(sides.len());
        for (k, s) in sides.into_iter().enumerate() {
            let n = apart.len();
            apart.extend([(starts[0], starts[k]), (starts[k + 1], end)]);
            let (s, m) = self.list(s, at, apart);
            apart.truncate(n);
            debug_assert_eq!(*at, starts[k + 1]);
            out.push(s);
            mass += m;
        }
        (out, mass)
    }

    /// Puts the gates that the noted stores open in place of their places,
    /// each once per list.
    fn open(&self, stmts: Vec<sir::Statement>) -> Vec<sir::Statement> {
        let mut out: Vec<sir::Statement> = Vec::with_capacity(stmts.len());
        let mut here: HashSet<u32> = HashSet::default();
        for s in stmts {
            match s {
                sir::Statement::Gated(m, mut b) if m.id.is_none() => {
                    let opens = m.opens.iter().filter_map(|s| self.opens.get(s));
                    let mut opens: Vec<u32> = opens.flatten().copied().collect();
                    opens.sort_unstable();
                    opens.retain(|&g| here.insert(g));
                    match opens.is_empty() {
                        true => out.append(&mut b),
                        false => out.push(sir::Statement::Gated(GateMark { id: None, opens }, b)),
                    }
                }
                sir::Statement::Gated(m, b) => {
                    out.push(sir::Statement::Gated(m, self.open(b)));
                }
                sir::Statement::If(mut x) => {
                    x.true_side = self.open(x.true_side);
                    x.false_side = self.open(x.false_side);
                    out.push(sir::Statement::If(x));
                }
                sir::Statement::Case(mut x) => {
                    for a in &mut x.arms {
                        a.body = self.open(std::mem::take(&mut a.body));
                    }
                    x.default = self.open(x.default);
                    out.push(sir::Statement::Case(x));
                }
                s => out.push(s),
            }
        }
        out
    }
}

/// `Plan::knots` for the units at `spans` of one event.
fn tie(f: &Facts, spans: &[Span], up: &mut [usize], kept: &mut [bool]) {
    let n = spans.len();
    if spans.iter().any(|&u| f.effect_in(u)) {
        (1..n).for_each(|i| join(up, 0, i));
        return;
    }
    let unit = |at: u32| {
        let k = spans.partition_point(|u| u.1 <= at);
        (k < n && spans[k].0 <= at).then_some(k)
    };
    // Who stores each variable, but for one no fire leaves anything in.
    let mut by: HashMap<u32, usize> = HashMap::default();
    for (i, &u) in spans.iter().enumerate() {
        for &(_, v) in f.writes_in(u) {
            if !f.vars[v as usize].scratch {
                let first = *by.entry(v).or_insert(i);
                join(up, first, i);
            }
        }
    }
    for (i, &u) in spans.iter().enumerate() {
        for &(at, ff, a, b) in f.reads_in(u) {
            for k in f.over(ff, a, b) {
                let v = &f.vars[k];
                if !v.scratch && !by.contains_key(&(k as u32)) {
                    continue;
                }
                let r = &v.reads[v.reads.partition_point(|r| r.0 < at)];
                for s in &v.sites {
                    let Some(j) = unit(s.at).filter(|&j| j != i) else {
                        continue;
                    };
                    if v.reaches(s.at, r) {
                        join(up, i, j);
                    } else if !v.scratch {
                        (kept[i], kept[j]) = (true, true);
                    }
                }
            }
        }
    }
}

/// How many places `Scan` gives a statement.
fn places(s: &sir::Statement) -> u32 {
    let all = |b: &[sir::Statement]| b.iter().map(places).sum::<u32>();
    match s {
        sir::Statement::SequentialBlock(b) | sir::Statement::Gated(_, b) => all(b),
        sir::Statement::HierEvents(h) => all(&h.stmts),
        sir::Statement::If(x) => 1 + all(&x.true_side) + all(&x.false_side),
        sir::Statement::Case(x) => {
            let arms = x.arms.iter().map(|a| 1 + all(&a.body));
            arms.sum::<u32>() + all(&x.default)
        }
        sir::Statement::For(x) => 1 + all(&x.body),
        _ => 1,
    }
}

/// The work of a statement without a body gates can go into.
fn leaf_mass(s: &sir::Statement) -> usize {
    match s {
        sir::Statement::Assign(a) => 1 + work(&a.expr),
        sir::Statement::AssignDynamic(a) => 4 + work(&a.expr) + work(&a.dst_index_expr),
        sir::Statement::HierEvents(_) => 0,
        s => 3 * s.statement_mass(),
    }
}

/// The work of statements, a template's in each of its instances.
fn all_mass(stmts: &[sir::Statement]) -> usize {
    let of = |s: &sir::Statement| match s {
        sir::Statement::SequentialBlock(b) => all_mass(b),
        sir::Statement::HierEvents(h) => all_mass(&h.stmts),
        sir::Statement::If(x) => {
            let own = x.cond.as_ref().map_or(0, work) + 1;
            own + all_mass(&x.true_side) + all_mass(&x.false_side)
        }
        sir::Statement::Case(x) => {
            let arms = x.arms.iter().map(|a| work(&a.cond) + 1 + all_mass(&a.body));
            arms.sum::<usize>() + all_mass(&x.default)
        }
        s => leaf_mass(s),
    };
    stmts.iter().map(of).sum()
}

/// Operations and loads of an expression.
fn work(e: &sir::Expression) -> usize {
    match e {
        sir::Expression::Variable { dynamic_select, .. } => {
            1 + dynamic_select
                .as_ref()
                .map_or(0, |d| 2 + work(&d.index_expr))
        }
        sir::Expression::Value { .. } => 0,
        sir::Expression::Unary { x, .. } => 1 + work(x),
        sir::Expression::Resize { x, .. } => work(x),
        sir::Expression::Binary { x, y, .. } => 1 + work(x) + work(y),
        sir::Expression::Concatenation { elements, .. } => {
            elements.iter().map(|(x, _, _)| 1 + work(x)).sum()
        }
        sir::Expression::Ternary {
            cond,
            true_expr,
            false_expr,
            ..
        } => 1 + work(cond) + work(true_expr) + work(false_expr),
        sir::Expression::DynamicVariable { index_expr, .. } => 3 + work(index_expr),
        _ => 3,
    }
}

/// What the clock events of a module do.
fn facts(
    events: &[(&Event, Vec<sir::Statement>)],
    cells: &Runs<u32>,
    comb_reads: Bytes<bool>,
    planes: usize,
) -> Vec<Facts> {
    let mut stored = [Bytes::new(NONE), Bytes::new(NONE)];
    let mut read = Bytes::new(NONE);
    let mut outside = comb_reads;
    let mut scans = Vec::with_capacity(events.len());
    let note = |by: &mut Bytes<u32>, bytes: Span, i: usize| {
        by.change(bytes, |by| match [NONE, i as u32].contains(&by) {
            true => i as u32,
            false => SEVERAL,
        });
    };
    for (i, (e, stmts)) in events.iter().enumerate() {
        let mut scan = Scan {
            planes,
            ..Default::default()
        };
        scan.list(stmts);
        let clock = matches!(e, Event::Clock(..));
        for &(_, _, a, b) in scan.reads.iter().filter(|r| !r.1) {
            match clock {
                true => note(&mut read, (a, b), i),
                false => outside.change((a, b), |_| true),
            }
        }
        // Every gate runs after what is no clock.
        if clock {
            for s in &scan.stores {
                note(&mut stored[s.ff as usize], s.bytes(), i);
            }
        }
        scans.push(scan);
    }
    let (stored, read, outside) = (stored.map(Bytes::runs), read.runs(), outside.runs());
    let facts = scans.into_iter().enumerate().map(|(i, scan)| {
        let i = i as u32;
        let shared = |ff: bool, a, b| stored[ff as usize].others(i, a, b);
        // The cells use a variable of a function called from both only after
        // storing to it themselves.
        let seen = |a, b| {
            cells
                .over(a, b)
                .filter(|c| c.2 == NONE)
                .any(|(a, b, _)| outside.over(a, b).any(|r| r.2) || read.others(i, a, b))
        };
        Facts::new(scan, shared, seen, |a, b| stored[0].others(i, a, b))
    });
    facts.collect()
}

/// Tells a template's statements with its inputs from those of others.
type Shape = (usize, Vec<(VarOffset, bool)>);

/// The gates of a module: per event the first number and the one past its
/// last, and per gate what opens it.
pub type Gates = (HashMap<Event, (u32, u32)>, Vec<GateReads>);

/// Puts statements of the clock events behind gates.
pub fn plan(
    events: &mut HashMap<Event, Vec<sir::Statement>>,
    comb: &[sir::Statement],
    planes: usize,
) -> Gates {
    let clocks = events.iter().filter(|e| matches!(e.0, Event::Clock(..)));
    if clocks.map(|e| all_mass(e.1)).sum::<usize>() < LEAST {
        return Default::default();
    }
    let mut order: Vec<Event> = events.keys().cloned().collect();
    order.sort_unstable_by_key(|e| format!("{e:?}"));
    let (cells, comb_reads) = {
        let mut writer = Bytes::new(NONE);
        let mut read = Bytes::new(false);
        let (mut r, mut w) = (Vec::new(), Vec::new());
        for (i, s) in comb.iter().enumerate() {
            r.clear();
            w.clear();
            stmt_ranges(s, planes, &mut r, &mut w);
            for &(_, a, b) in w.iter().filter(|w| !w.0) {
                let first = |by| if by == NONE { i as u32 } else { by };
                writer.change((a as u32, b as u32), first);
            }
            for &(_, a, b) in r.iter().filter(|r| !r.0) {
                read.change((a as u32, b as u32), |_| true);
            }
        }
        (writer.runs(), read)
    };
    let given: Vec<(&Event, Vec<sir::Statement>)> =
        order.iter().map(|e| (e, events[e].clone())).collect();
    let facts = facts(&given, &cells, comb_reads, planes);
    drop(given);

    // The nodes of each template, wherever they stand.
    let mut nodes: HashMap<Shape, Vec<(View, usize)>> = HashMap::default();
    let mut shapes: Vec<Shape> = Vec::new();
    for (e, event) in order.iter().enumerate() {
        if !matches!(event, Event::Clock(..)) {
            continue;
        }
        let mut at = 0;
        for (k, s) in events[event].iter().enumerate() {
            if let sir::Statement::HierEvents(h) = s {
                let shape = h.shape();
                let of = nodes.entry(shape.clone()).or_insert_with(|| {
                    shapes.push(shape);
                    Vec::new()
                });
                of.push(((e, at), k));
            }
            at += places(s);
        }
    }
    let gated = |stmts: Vec<sir::Statement>, views: Vec<View>| {
        let mut plan = Plan {
            facts: &facts,
            cells: &cells,
            views,
            made: Vec::new(),
            opens: HashMap::default(),
            declined: [0; 5],
        };
        let (stmts, mass) = plan.list(stmts, &mut 0, &mut Vec::new());
        if Diag::EventGate.on() {
            let [effect, shared, stored, later, before] = plan.declined;
            eprintln!(
                "[event_gate] {:?} in {} places: mass {mass}, {} gates; none for effects {effect}, \
                 shared {shared}, stored elsewhere {stored}, read later {later}, stored before {before}",
                order[plan.views[0].0],
                plan.views.len(),
                plan.made.len(),
            );
        }
        (plan.open(stmts), plan.made)
    };
    // What opens the gates of each node, and their number.
    let mut of_node: HashMap<(usize, u32), Vec<GateReads>> = HashMap::default();
    for shape in shapes {
        let of = &nodes[&shape];
        let at = |&((e, _), k): &(View, usize)| (e, k);
        let (e, k) = at(&of[0]);
        let sir::Statement::HierEvents(h) = &events[&order[e]][k] else {
            unreachable!("a node was here")
        };
        let views: Vec<View> = of.iter().map(|n| n.0).collect();
        let (stmts, made) = gated(h.stmts.as_ref().clone(), views);
        if made.is_empty() {
            continue;
        }
        let stmts = Arc::new(stmts);
        let mut per_view: Vec<Vec<GateReads>> = vec![Vec::new(); of.len()];
        for gate in made {
            for (to, reads) in per_view.iter_mut().zip(gate) {
                to.push(reads);
            }
        }
        for (n, reads) in of.iter().zip(per_view) {
            let (e, k) = at(n);
            if let sir::Statement::HierEvents(h) = &mut events.get_mut(&order[e]).unwrap()[k] {
                h.stmts = Arc::clone(&stmts);
                // Finds it again once the statements have moved.
                h.first_gate = k as u32 + 1;
            }
            of_node.insert((e, k as u32 + 1), reads);
        }
    }
    let mut numbers = HashMap::default();
    let mut reads: Vec<GateReads> = Vec::new();
    for (e, event) in order.iter().enumerate() {
        if !matches!(event, Event::Clock(..)) {
            continue;
        }
        let stmts = events.get_mut(event).unwrap();
        let first = reads.len() as u32;
        let (new, made) = gated(std::mem::take(stmts), vec![(e, 0)]);
        *stmts = new;
        reads.extend(made.into_iter().flatten());
        for s in stmts.iter_mut() {
            s.shift_gates(first);
            let sir::Statement::HierEvents(h) = s else {
                continue;
            };
            let Some(own) = of_node.remove(&(e, h.first_gate)) else {
                continue;
            };
            // Within a word where they fit in one, which the shared code
            // counts on.
            let apart = own.len().next_power_of_two().min(64);
            reads.resize_with(reads.len().next_multiple_of(apart), GateReads::default);
            h.first_gate = reads.len() as u32;
            reads.extend(own);
        }
        if first < reads.len() as u32 {
            numbers.insert(event.clone(), (first, reads.len() as u32));
        }
    }
    (numbers, reads)
}
