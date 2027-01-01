//! Regrouping of dataflow cells by what ran together.
//!
//! A cell runs all of its statements when any input changes, so what does
//! not change together should not share one.  The shape of the logic does
//! not say what changes together; a run does.  A run therefore compares the
//! storage across a few of its settles, notes the UNITS (the smallest groups
//! of statements a cell may hold) an input of which changed, and now and
//! then takes the cells that would have run the least.  The next build of
//! the same comb starts with them.
//!
//! Any grouping that follows the order of the units computes the same
//! values, so a poor or outdated one costs time only.

use crate::backend::code_cache;
use crate::ir::keep::last_build::{self, LastBuild};
use crate::ir::opt::dataflow::{CALL_COST, ReadyCalls};
use crate::ir::sir::{self, contains_template_call};
use crate::{HashMap, HashSet};
use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::sync::Arc;

/// Statements up to which cells that run together are joined: past it the
/// call saved is little against the statements run.
const JOINED_WEIGHT: u32 = 256;
/// Units that never ran share cells of at most this many.
const IDLE_UNITS: u32 = 64;
/// Settles a run keeps at the end, up to twice as many.
const SAMPLES: usize = 64;
/// Settles between the first samples, doubled each time they fill up.
const FIRST_GAP: u64 = 128;
/// Groups to look through for a path between two before leaving them apart.
const SEARCHED: usize = 512;
/// Bytes past which a span is not compared but taken to change when an
/// event marks the cells reading it: a memory may be most of the storage.
const LONGEST: u32 = 4096;
/// New cells are worth compiling when they leave less than this much work.
const WORTH: f64 = 0.9;
/// Work the new cells must have saved, had the run so far used them, per
/// statement to compile.  Compiling one takes as long as running thousands,
/// but on another thread.
const REPAY: f64 = 1000.0;
/// Settles to count block runs for: the code that does is slow.
const COUNTED: u64 = 1 << 14;

/// A byte range some unit reads.
#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub struct Span {
    pub is_ff: bool,
    pub start: u32,
    pub end: u32,
    pub writer: Option<u32>,
    pub readers: Vec<u32>,
}

/// The units of a comb, numbered in a topological order.
#[derive(Debug, Default, serde::Serialize, serde::Deserialize)]
pub struct Units {
    /// The unit of each statement.
    pub of: Vec<u32>,
    /// Statements a run of each executes at most.
    pub weight: Vec<u32>,
    /// Units that run at every settle, which stay alone.
    pub effect: Vec<bool>,
    /// Units that are the call of a template class.
    pub call: Vec<bool>,
    /// The units that have to come after each.
    pub after: Vec<Vec<u32>>,
    /// The cell each is in without a record of a run.
    pub usual: Vec<u32>,
    /// Tells each apart in the next build of an edited design.
    pub id: Vec<u64>,
    pub spans: Vec<Span>,
}

/// How a plan's units went into its cells, and where the next build looks
/// for a better way.
#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub struct Regroup {
    units: Arc<Units>,
    /// Cell per unit.
    pub cell: Vec<u32>,
    /// Per unit, the part of the comb it is in, when the parts run at
    /// different times: units of two parts share no cell.
    part: Vec<u32>,
    /// Work per settle the grouping promised, when it comes from a run.
    promised: Option<f64>,
    /// `None` where nothing is kept.
    key: Option<code_cache::Key>,
    #[serde(skip, default = "mode")]
    mode: Mode,
}

/// The plan's cells already say what this chose.
impl std::hash::Hash for Regroup {
    fn hash<H: std::hash::Hasher>(&self, _: &mut H) {}
}

#[derive(Clone, Copy, Debug, PartialEq, Hash)]
pub enum Mode {
    Off,
    /// Use what is saved, record nothing.
    Keep,
    /// Take new cells during the run, and leave them to the next.
    On,
    /// The same, with the run waiting for them: what it does then does not
    /// depend on how fast they are made.
    Wait,
    /// Any grouping the order allows: the result must not depend on it.
    Random(u64),
    /// Another such grouping every time the run looks for a better one.
    Shuffle(u64),
}

#[cfg(test)]
thread_local! {
    pub static TEST_MODE: std::cell::Cell<Option<Mode>> = const { std::cell::Cell::new(None) };
}

/// `VERYL_CELL_REGROUP`: `0`, `keep`, `wait`, `random:SEED`,
/// `shuffle:SEED`, on by default.
pub(crate) fn mode() -> Mode {
    #[cfg(test)]
    if let Some(mode) = TEST_MODE.get() {
        return mode;
    }
    set_mode()
}

fn set_mode() -> Mode {
    static MODE: std::sync::OnceLock<Mode> = std::sync::OnceLock::new();
    *MODE.get_or_init(|| {
        let set = std::env::var("VERYL_CELL_REGROUP").unwrap_or_default();
        match set.as_str() {
            "0" => Mode::Off,
            "keep" => Mode::Keep,
            "wait" => Mode::Wait,
            s => match s.split_once(':').map(|(m, seed)| (m, seed.parse())) {
                Some(("random", Ok(seed))) => Mode::Random(seed),
                Some(("shuffle", Ok(seed))) => Mode::Shuffle(seed),
                _ => Mode::On,
            },
        }
    })
}

/// The seed of a run told to differ from others in all that must not matter.
pub fn made_up() -> Option<u64> {
    match set_mode() {
        Mode::Random(seed) | Mode::Shuffle(seed) => Some(seed),
        _ => None,
    }
}

/// The cell of each unit, when not the usual one, and the record a run of
/// the plan leaves its findings to.
pub fn choose(
    last: LastBuild,
    stmts: &[sir::Statement],
    units: impl FnOnce() -> Units,
) -> (Option<Vec<u32>>, Option<Arc<Regroup>>) {
    let mode = mode();
    if let Mode::Random(seed) = mode {
        return (Some(at_random(&units(), seed)), None);
    }
    if mode == Mode::Off {
        return (None, None);
    }
    // The bodies a template's cells call are not cut anew.
    if contains_template_call(stmts) {
        let units = units();
        let chosen = units.inherited(last).map(|x| x.1);
        units.leave(last, None, chosen.as_deref());
        return (chosen, None);
    }
    let key = code_cache::key("cell groups", stmts, ());
    let units = units();
    let (promised, chosen) = if matches!(mode, Mode::Shuffle(_)) {
        (None, None)
    } else if let Some((promised, cell)) = units.saved(key) {
        (Some(promised), Some(cell))
    } else {
        let (promised, cell) = units.inherited(last).unzip();
        (promised.flatten(), cell)
    };
    units.leave(last, key, chosen.as_deref());
    if crate::ir::opt::dataflow::diag() {
        let n = units.weight.len();
        eprintln!("[dataflow] {n} units, regrouped: {}", chosen.is_some());
    }
    if mode == Mode::Keep {
        return (chosen, None);
    }
    let cell = chosen.clone().unwrap_or_else(|| units.usual.clone());
    let regroup = Regroup {
        units: Arc::new(units),
        cell,
        part: Vec::new(),
        promised,
        key,
        mode,
    };
    (chosen, Some(Arc::new(regroup)))
}

impl Regroup {
    /// The same for a comb whose statements run in the parts `part_of`.
    pub fn in_parts(&self, part_of: &[u32]) -> Regroup {
        let mut part = vec![0; self.units.weight.len()];
        for (&u, &p) in self.units.of.iter().zip(part_of) {
            part[u as usize] = p;
        }
        Regroup {
            units: self.units.clone(),
            cell: self.cell.clone(),
            part,
            promised: self.promised,
            key: self.key,
            mode: self.mode,
        }
    }

    /// The cells that take less work on `samples`. `None` when they are not
    /// worth compiling in this run, `settles` old, or it cannot take them; the
    /// next build may use them all the same, so a run ending meanwhile does not
    /// stop this.
    pub fn better(&self, samples: &[Vec<u32>], settles: Option<u64>) -> Option<Regroup> {
        let units = &self.units;
        let with = |cell, promised| Regroup {
            units: units.clone(),
            cell,
            part: self.part.clone(),
            promised: Some(promised),
            key: self.key,
            mode: self.mode,
        };
        if let Mode::Shuffle(seed) = self.mode {
            let seed = seed ^ samples.iter().flatten().map(|&u| u as u64).sum::<u64>();
            return Some(with(at_random(units, seed), 0.0));
        }
        let all: u64 = units.weight.iter().map(|&w| w as u64).sum();
        let now = units.work(&self.cell, samples);
        // The cells still do what they were made for.
        if self.promised.is_some_and(|p| p >= now * WORTH) {
            return None;
        }
        // Another run may have left some that suit this one.
        let saved = units
            .saved(self.key)
            .map(|(p, cell)| (p, units.work(&cell, samples), cell));
        let (left, cell, found) = match saved {
            Some((p, left, cell)) if p >= left * WORTH => (left, cell, true),
            _ => {
                let cell = units.group(samples, &self.part);
                (units.work(&cell, samples), cell, false)
            }
        };
        if crate::ir::opt::dataflow::diag() {
            eprintln!(
                "[dataflow] regrouping {} units: work per settle {now:.0} -> {left:.0}",
                units.weight.len(),
            );
        }
        let repaid = settles.is_some_and(|n| n as f64 * (now - left) >= REPAY * all as f64);
        let new = (left < now * WORTH).then(|| with(cell, left))?;
        // Cells with code on disk stay there until these have theirs, and those
        // found there keep the promise of the run that made them.
        if !found && (self.promised.is_none() || !repaid) {
            new.save();
        }
        repaid.then_some(new)
    }

    /// What tells apart the cells left to the next build.
    pub fn saved_as(&self) -> Option<[u8; 16]> {
        code_cache::stamp(self.key?)
    }

    /// Leaves the cells to the next build, if a run asked for them.
    pub fn save(&self) {
        if let (Some(key), Some(promised)) = (self.key, self.promised) {
            let words = std::iter::once((promised as f32).to_bits()).chain(self.cell.clone());
            code_cache::save_words(key, &words.collect::<Vec<_>>());
        }
    }

    /// Whether counting block runs is worth its compiles in this run,
    /// `settles` old: the code laid out by them would have saved enough of
    /// the work so far had it done only as much as makes new cells worth it.
    /// Those of `laid_out` already are.
    pub fn worth_counting(
        &self,
        samples: &[Vec<u32>],
        settles: Option<u64>,
        laid_out: &[bool],
    ) -> bool {
        let open = |u: &u32| !laid_out[self.cell[*u as usize] as usize];
        let units = (0..self.units.weight.len() as u32).filter(open);
        let all: u64 = units.map(|u| self.units.weight[u as usize] as u64).sum();
        let samples: Vec<Vec<u32>> = samples
            .iter()
            .map(|s| s.iter().copied().filter(|u| open(u)).collect())
            .collect();
        let saved = self.units.work(&self.cell, &samples) * (1.0 - WORTH);
        settles.is_some_and(|n| n as f64 * saved >= REPAY * all as f64)
    }

    /// Per cell, whether `samples` saw it run.
    pub fn ran(&self, samples: &[Vec<u32>], cells: usize) -> Vec<bool> {
        let mut ran = vec![false; cells];
        for &u in samples.iter().flatten() {
            ran[self.cell[u as usize] as usize] = true;
        }
        ran
    }

    /// The settles to count block runs for.
    pub fn counted(&self) -> u64 {
        match self.mode {
            Mode::Shuffle(_) => 16,
            _ => COUNTED,
        }
    }

    /// Whether the run waits for its new cells.
    pub fn waits(&self) -> bool {
        matches!(self.mode, Mode::Wait | Mode::Shuffle(_))
    }
}

/// Joins random neighbours; the order is checked as for any other grouping.
fn at_random(units: &Units, seed: u64) -> Vec<u32> {
    let mut x = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
    let mut draw = |n: usize| {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        (x >> 16) as usize % n
    };
    let n = units.weight.len();
    let mut g = Groups::new(units);
    for _ in 0..2 * n {
        let a = draw(n);
        let b = match &units.after[a][..] {
            [] => draw(n),
            v if draw(4) != 0 => v[draw(v.len())] as usize,
            _ => draw(n),
        };
        let (a, b) = (g.find(a as u32), g.find(b as u32));
        if a != b && !units.effect[a as usize] && !units.effect[b as usize] {
            g.join_if_acyclic(a, b);
        }
    }
    g.numbered()
}

impl Units {
    /// What an earlier run left under `key`: the work per settle promised,
    /// and the cells.
    fn saved(&self, key: Option<code_cache::Key>) -> Option<(f64, Vec<u32>)> {
        let words = code_cache::load_words(key?)?;
        let (promised, cell) = words.split_first()?;
        let promised = f32::from_bits(*promised) as f64;
        self.allows(cell).then(|| (promised, cell.to_vec()))
    }

    /// Leaves the cells, `usual` or chosen, to the next build of the design,
    /// with the key a run may leave better ones under.
    fn leave(&self, last: LastBuild, key: Option<code_cache::Key>, cell: Option<&[u32]>) {
        last.save(|| {
            let mut words = key.map_or([0; 4], |k| k.words()).to_vec();
            for (&id, &c) in self.id.iter().zip(cell.unwrap_or(&self.usual)) {
                words.extend(last_build::split(id));
                words.push(c);
            }
            words
        });
    }

    /// The cells of the last build of the design, and the work per settle
    /// they promised, if a run chose them. `None` when the design has changed
    /// too much to follow them.
    fn inherited(&self, last: LastBuild) -> Option<(Option<f64>, Vec<u32>)> {
        let words = last.load()?;
        let (key, rest) = words.split_first_chunk::<4>()?;
        let rest = rest.as_chunks::<3>().0;
        let better = code_cache::load_words(code_cache::Key::from_words(*key))
            .filter(|w| w.len() == rest.len() + 1);
        let promised = better.as_ref().map(|w| f32::from_bits(w[0]) as f64);
        let known: HashMap<u64, u32> = rest
            .iter()
            .enumerate()
            .map(|(i, &[a, b, cell])| {
                let cell = better.as_ref().map_or(cell, |b| b[i + 1]);
                (last_build::join([a, b]), cell)
            })
            .collect();
        let was: Vec<Option<u32>> = self.id.iter().map(|id| known.get(id).copied()).collect();
        let new = was.iter().filter(|w| w.is_none()).count();
        if new > 16.max(was.len() / 16) {
            return None;
        }
        let cell = self.follow(&was);
        if crate::ir::opt::dataflow::diag() {
            let moved = was
                .iter()
                .zip(&cell)
                .filter(|(w, c)| w.is_some_and(|w| w != **c))
                .count();
            eprintln!("[dataflow] cells of the last build, {new} units new, {moved} moved");
        }
        #[cfg(test)]
        last_build::FOLLOWED.with(|f| {
            let same = was.iter().zip(&cell).filter(|(w, c)| **w == Some(**c));
            f.set((f.get().0, f.get().1 + same.count()))
        });
        self.allows(&cell).then_some((promised, cell))
    }

    /// Cells where each unit `was`, as far as the order allows: one reading a
    /// later cell than its own moves there. A new unit joins the last cell it
    /// reads, else the first reading it.
    fn follow(&self, was: &[Option<u32>]) -> Vec<u32> {
        let n = was.len();
        let mut held: HashMap<u32, u32> = HashMap::default();
        for &c in was.iter().flatten() {
            *held.entry(c).or_default() += 1;
        }
        let own = |u: usize| was[u].filter(|c| !self.effect[u] || held[c] == 1);
        // A unit running at every settle shares its cell with none.
        let alone: HashSet<u32> = (0..n).filter(|&u| self.effect[u]).filter_map(own).collect();
        // The second number is of a cell put in after the first.
        let mut at = vec![(0u32, 0u32); n];
        let mut last_read: Vec<Option<(u32, u32)>> = vec![None; n];
        let mut put_in = 0;
        for u in 0..n {
            let read = last_read[u];
            at[u] = if self.effect[u] {
                match own(u).map(|c| (c, 0)).filter(|&c| Some(c) > read) {
                    Some(c) => c,
                    None => {
                        put_in += 1;
                        (read.map_or(0, |r| r.0), put_in)
                    }
                }
            } else {
                let mut c = own(u).map(|c| (c, 0)).or(read).unwrap_or_else(|| {
                    let readers = self.after[u].iter();
                    (
                        readers.filter_map(|&v| own(v as usize)).min().unwrap_or(0),
                        0,
                    )
                });
                c = c.max(read.unwrap_or(c));
                while c.1 != 0 || alone.contains(&c.0) {
                    c = (c.0 + 1, 0);
                }
                c
            };
            for &v in &self.after[u] {
                let r = &mut last_read[v as usize];
                *r = (*r).max(Some(at[u]));
            }
        }
        if put_in == 0 {
            return at.into_iter().map(|c| c.0).collect();
        }
        let mut order = at.clone();
        order.sort_unstable();
        order.dedup();
        let number = |c| order.binary_search(&c).unwrap() as u32;
        at.into_iter().map(number).collect()
    }

    /// Whether every cell of `cell` runs after the cells it reads, and what
    /// runs at every settle is alone.
    fn allows(&self, cell: &[u32]) -> bool {
        let n = self.weight.len();
        let mut held = vec![0u32; n];
        for &c in cell.iter().filter(|&&c| (c as usize) < n) {
            held[c as usize] += 1;
        }
        cell.len() == n
            && cell.iter().all(|&c| (c as usize) < n)
            && (0..n).all(|u| !self.effect[u] || held[cell[u] as usize] == 1)
            && self
                .after
                .iter()
                .enumerate()
                .all(|(u, a)| a.iter().all(|&v| cell[u] <= cell[v as usize]))
    }

    /// Statements and calls, in statements, a settle of `samples` takes.
    fn work(&self, cell: &[u32], samples: &[Vec<u32>]) -> f64 {
        let cells = cell.iter().max().map_or(0, |&m| m as usize + 1);
        let mut weight = vec![0u64; cells];
        for (u, &c) in cell.iter().enumerate() {
            weight[c as usize] += self.weight[u] as u64;
        }
        let mut last = vec![usize::MAX; cells];
        let mut sum = 0;
        for (i, s) in samples.iter().enumerate() {
            for &u in s {
                let c = cell[u as usize] as usize;
                if std::mem::replace(&mut last[c], i) != i {
                    sum += weight[c] + CALL_COST as u64;
                }
            }
        }
        sum as f64 / samples.len().max(1) as f64
    }

    /// The cells that take the least work on `samples`: joins, best first,
    /// two groups whose shared calls cost more than what either would run
    /// for the other.
    fn group(&self, samples: &[Vec<u32>], part: &[u32]) -> Vec<u32> {
        let n = self.weight.len();
        // The samples each group ran in, a bit each.
        let mut ran = vec![0u128; n];
        for (i, s) in samples.iter().enumerate() {
            for &u in s {
                ran[u as usize] |= 1 << i;
            }
        }
        let mut weight = self.weight.clone();
        let mut version = vec![0u32; n];
        let mut near = self.siblings(&ran);
        let mut g = Groups::new(self);
        let mut heap: BinaryHeap<Join> = BinaryHeap::new();
        let gain = |ran: &[u128], weight: &[u32], a: usize, b: usize| -> i64 {
            if self.effect[a] || self.effect[b] || weight[a] + weight[b] > JOINED_WEIGHT {
                return 0;
            }
            if part.get(a) != part.get(b) {
                return 0;
            }
            let both = (ran[a] & ran[b]).count_ones() as i64;
            let only = |x: usize, y: usize| (ran[x] & !ran[y]).count_ones() as i64;
            both * CALL_COST as i64 - only(a, b) * weight[b] as i64 - only(b, a) * weight[a] as i64
        };
        let push = |heap: &mut BinaryHeap<Join>,
                    ran: &[u128],
                    weight: &[u32],
                    version: &[u32],
                    a: u32,
                    b: u32| {
            let (x, y) = (a as usize, b as usize);
            let w = gain(ran, weight, x, y);
            if a != b && w > 0 {
                heap.push((w, Reverse((a, b)), version[x], version[y]));
            }
        };
        for (a, (after, near)) in self.after.iter().zip(&near).enumerate() {
            for &b in after.iter().chain(near) {
                push(&mut heap, &ran, &weight, &version, a as u32, b);
            }
        }
        while let Some((_, Reverse((a, b)), va, vb)) = heap.pop() {
            let (x, y) = (a as usize, b as usize);
            if g.find(a) != a || g.find(b) != b || version[x] != va || version[y] != vb {
                continue;
            }
            if !g.join_if_acyclic(a, b) {
                continue;
            }
            // `a` stands for both from here on.
            ran[x] |= ran[y];
            weight[x] += weight[y];
            version[x] += 1;
            let more = std::mem::take(&mut near[y]);
            near[x].extend(more);
            g.settle_list(a, &mut near[x]);
            for &c in near[x].iter().chain(&g.after[x]).chain(&g.before[x]) {
                push(&mut heap, &ran, &weight, &version, a, c);
            }
        }
        // What never ran goes back to the cells it usually shares.
        let mut open: HashMap<u32, (u32, u32)> = HashMap::default();
        for u in 0..n as u32 {
            if ran[g.find(u) as usize] != 0 || self.effect[u as usize] {
                continue;
            }
            let of = self.usual[u as usize];
            match open.get_mut(&of) {
                Some((host, held)) if *held < IDLE_UNITS && g.join_if_acyclic(*host, u) => {
                    *held += 1;
                }
                _ => {
                    open.insert(of, (u, 1));
                }
            }
        }
        g.numbered()
    }

    /// Units worth joining though neither reads the other: those that ran in
    /// the same samples, and the readers of one unit.
    fn siblings(&self, ran: &[u128]) -> Vec<Vec<u32>> {
        const MANY: usize = 64;
        let mut near = vec![Vec::new(); ran.len()];
        let mut link = |a: u32, b: u32| {
            near[a as usize].push(b);
            near[b as usize].push(a);
        };
        let mut last: HashMap<u128, u32> = HashMap::default();
        for (u, &r) in ran.iter().enumerate() {
            if r != 0
                && let Some(before) = last.insert(r, u as u32)
            {
                link(before, u as u32);
            }
        }
        for a in self.after.iter().filter(|a| a.len() <= MANY) {
            let ran: Vec<u32> = a
                .iter()
                .copied()
                .filter(|&u| ran[u as usize] != 0)
                .collect();
            ran.windows(2).for_each(|w| link(w[0], w[1]));
        }
        near
    }
}

/// What joining two groups saves, the two, and the version of each.
type Join = (i64, Reverse<(u32, u32)>, u32, u32);

/// Units joined into groups, with the order between the groups.
struct Groups<'a> {
    call: &'a [bool],
    of: Vec<u32>,
    /// Per group, possibly by units since joined.
    after: Vec<Vec<u32>>,
    before: Vec<Vec<u32>>,
    /// Higher than that of every group before it.
    level: Vec<u32>,
    seen: Vec<u32>,
    round: u32,
}

impl<'a> Groups<'a> {
    fn new(units: &'a Units) -> Self {
        let n = units.weight.len();
        let mut before = vec![Vec::new(); n];
        let mut level = vec![0; n];
        for (u, a) in units.after.iter().enumerate() {
            for &v in a {
                before[v as usize].push(u as u32);
                level[v as usize] = level[v as usize].max(level[u] + 1);
            }
        }
        Self {
            call: &units.call,
            of: (0..n as u32).collect(),
            after: units.after.clone(),
            before,
            level,
            seen: vec![0; n],
            round: 0,
        }
    }

    fn find(&mut self, mut x: u32) -> u32 {
        while self.of[x as usize] != x {
            let up = self.of[self.of[x as usize] as usize];
            self.of[x as usize] = up;
            x = up;
        }
        x
    }

    /// Names every group in `list` once, `me` not at all.
    fn settle_list(&mut self, me: u32, list: &mut Vec<u32>) {
        for x in list.iter_mut() {
            *x = self.find(*x);
        }
        list.sort_unstable();
        list.dedup();
        list.retain(|&x| x != me);
    }

    /// Whether `b` comes after `a` through some other group, or may.
    fn passes(&mut self, a: u32, b: u32) -> bool {
        let top = self.level[b as usize];
        if self.level[a as usize] >= top {
            return false;
        }
        self.round += 1;
        let mut stack = vec![a];
        let mut left = SEARCHED;
        while let Some(x) = stack.pop() {
            if left == 0 {
                return true;
            }
            left -= 1;
            for i in 0..self.after[x as usize].len() {
                let y = self.after[x as usize][i];
                let y = self.find(y);
                if y == b {
                    if x != a {
                        return true;
                    }
                } else if self.level[y as usize] < top && self.seen[y as usize] != self.round {
                    self.seen[y as usize] = self.round;
                    stack.push(y);
                }
            }
        }
        false
    }

    /// Makes `b` part of `a`, unless a group between them would then have to
    /// run both before and after it.
    fn join_if_acyclic(&mut self, a: u32, b: u32) -> bool {
        if self.passes(a, b) || self.passes(b, a) {
            return false;
        }
        let (x, y) = (a as usize, b as usize);
        self.of[y] = a;
        for forward in [true, false] {
            let lists = if forward {
                &mut self.after
            } else {
                &mut self.before
            };
            let more = std::mem::take(&mut lists[y]);
            let mut all = std::mem::take(&mut lists[x]);
            all.extend(more);
            self.settle_list(a, &mut all);
            if forward {
                self.after[x] = all;
            } else {
                self.before[x] = all;
            }
        }
        self.level[x] = self.level[x].max(self.level[y]);
        let mut stack = vec![a];
        while let Some(x) = stack.pop() {
            let least = self.level[x as usize] + 1;
            for i in 0..self.after[x as usize].len() {
                let v = self.after[x as usize][i];
                let v = self.find(v);
                if self.level[v as usize] < least {
                    self.level[v as usize] = least;
                    stack.push(v);
                }
            }
        }
        true
    }

    /// The group of each unit, numbered in an order the groups can run in.
    fn numbered(mut self) -> Vec<u32> {
        let n = self.of.len();
        let mut first = vec![u32::MAX; n];
        let group: Vec<u32> = (0..n as u32).map(|u| self.find(u)).collect();
        for (u, &g) in group.iter().enumerate().rev() {
            first[g as usize] = u as u32;
        }
        let mut waits = vec![0u32; n];
        let mut after = std::mem::take(&mut self.after);
        for (g, a) in after.iter_mut().enumerate() {
            if group[g] != g as u32 {
                continue;
            }
            self.settle_list(g as u32, a);
            a.iter().for_each(|&v| waits[v as usize] += 1);
        }
        let mut ready: BinaryHeap<Reverse<(u32, u32)>> = BinaryHeap::new();
        let mut calls = ReadyCalls::default();
        // A call is alone in its group.
        let call = self.call;
        let push = |ready: &mut BinaryHeap<_>, calls: &mut ReadyCalls, g: u32| {
            let entry = (first[g as usize], g);
            match call[g as usize] {
                true => calls.push(entry),
                false => ready.push(Reverse(entry)),
            }
        };
        for g in (0..n as u32).filter(|&g| group[g as usize] == g && waits[g as usize] == 0) {
            push(&mut ready, &mut calls, g);
        }
        let mut number = vec![0; n];
        let mut next = 0;
        while let Some(g) = ready.pop().map(|Reverse((_, g))| g).or_else(|| calls.pop()) {
            number[g as usize] = next;
            next += 1;
            for &v in &after[g as usize] {
                waits[v as usize] -= 1;
                if waits[v as usize] == 0 {
                    push(&mut ready, &mut calls, v);
                }
            }
        }
        group.iter().map(|&g| number[g as usize]).collect()
    }
}

fn first_gap(mode: Mode) -> u64 {
    match mode {
        Mode::Shuffle(_) => 1,
        _ => FIRST_GAP,
    }
}

/// Notes which units settles of one run would run.
pub struct Recorder {
    of: Arc<Regroup>,
    /// Where the comb runs, as the offsets to add in the FF and the comb
    /// storage.  A sample is of one of them, and a settle counts as one of
    /// each.
    instances: Vec<(isize, isize)>,
    instance: usize,
    /// The ranges to compare, `(is_ff, start, end)`, disjoint and sorted.
    ranges: Vec<(bool, u32, u32)>,
    /// Per range, the spans in it.
    inside: Vec<Vec<u32>>,
    /// Per unit, the spans it writes whose readers run whenever it does:
    /// FF storage, which cells mark uncompared, and what no store reaches.
    chained: HashMap<u32, Vec<u32>>,
    /// Per cell, the units reading long spans, taken as run when the cell is
    /// marked ahead of the settle.
    long: HashMap<u32, Vec<u32>>,
    /// Per cell, the units reading comb storage only events write, which can
    /// change and change back between two settles: taken as run when nothing
    /// that did change explains the mark.
    restored: HashMap<u32, Vec<u32>>,
    /// The cells marked ahead of the settle to compare.
    seeds: Vec<u64>,
    /// Settles until the next one to hold.
    wait: u64,
    gap: u64,
    /// The settle to compare has nothing to run.
    idle: bool,
    draws: u64,
    held: Option<Vec<u8>>,
    samples: Vec<Vec<u32>>,
    /// Settles seen.
    settles: u64,
    /// It is time to look for better cells: there are samples enough for the
    /// first time, or many more settles than at the last look.
    due: bool,
}

impl Recorder {
    /// `unstored`: the comb ranges the cells keep in registers, sorted.
    pub fn new(
        of: Arc<Regroup>,
        instances: Vec<(isize, isize)>,
        unstored: &[(isize, usize)],
    ) -> Self {
        let mut chained: HashMap<u32, Vec<u32>> = HashMap::default();
        let mut by_mark = [(); 2].map(|_| HashMap::<u32, Vec<u32>>::default());
        let mut stored: Vec<(bool, u32, u32, u32)> = Vec::new();
        for (i, s) in of.units.spans.iter().enumerate() {
            let at = unstored.partition_point(|&(o, n)| o + n as isize <= s.start as isize);
            let kept = unstored.get(at).is_some_and(|&(o, _)| o < s.end as isize);
            let long = s.end - s.start > LONGEST;
            if s.writer.is_none() && (long || !s.is_ff) {
                for &u in &s.readers {
                    by_mark[long as usize]
                        .entry(of.cell[u as usize])
                        .or_default()
                        .push(u);
                }
            }
            match s.writer.filter(|_| s.is_ff || kept || long) {
                Some(w) => chained.entry(w).or_default().push(i as u32),
                None if long => {}
                None => stored.push((s.is_ff, s.start, s.end, i as u32)),
            }
        }
        let [restored, long] = by_mark;
        stored.sort_unstable();
        // Short enough that a change names few spans, long enough that
        // comparing a range is cheap per byte.
        const LONG: u32 = 256;
        let mut ranges: Vec<(bool, u32, u32)> = Vec::new();
        let mut inside: Vec<Vec<u32>> = Vec::new();
        for (is_ff, a, b, i) in stored {
            match ranges.last_mut() {
                Some(r) if r.0 == is_ff && (a < r.2 || a == r.2 && b - r.1 <= LONG) => {
                    r.2 = r.2.max(b);
                    inside.last_mut().unwrap().push(i);
                }
                _ => {
                    ranges.push((is_ff, a, b));
                    inside.push(vec![i]);
                }
            }
        }
        if crate::ir::opt::dataflow::diag() {
            let bytes: u64 = ranges.iter().map(|r| (r.2 - r.1) as u64).sum();
            eprintln!(
                "[dataflow] recording {bytes} bytes in {} ranges",
                ranges.len()
            );
        }
        let gap = first_gap(of.mode);
        Self {
            of,
            instances,
            instance: 0,
            ranges,
            inside,
            chained,
            long,
            restored,
            seeds: Vec::new(),
            wait: gap,
            gap,
            idle: false,
            draws: 0,
            held: None,
            samples: Vec::new(),
            settles: 0,
            due: false,
        }
    }

    /// Goes on as `new`, which knows the units in other cells.
    pub fn regrouped(&mut self, new: Recorder) {
        let old = std::mem::replace(self, new);
        (self.wait, self.gap, self.draws) = (old.wait, old.gap, old.draws);
        (self.samples, self.settles) = (old.samples, old.settles);
    }

    /// The samples and the settles they span, when it is time to look for
    /// better cells.
    #[inline]
    pub fn take_due(&mut self) -> Option<(Vec<Vec<u32>>, u64)> {
        std::mem::take(&mut self.due).then(|| (self.samples.clone(), self.settles))
    }

    /// The instance looked at.
    pub fn instance(&self) -> usize {
        self.instance
    }

    /// Whether the run waits for its new cells.
    pub fn waits(&self) -> bool {
        self.of.waits()
    }

    /// Called before every settle: `marks` gives the cells marked so far, and
    /// whether nothing will run.
    #[inline]
    pub fn settling(&mut self, marks: impl FnOnce(&mut Vec<u64>) -> bool) {
        if self.held.is_some() {
            self.seeds.clear();
            self.idle = marks(&mut self.seeds);
        }
    }

    /// Called after every settle.
    #[inline]
    pub fn settled(&mut self, comb: &[u8], ff: &[u8]) {
        if self.wait != 0 {
            self.wait = self.wait.saturating_sub(self.instances.len() as u64);
            return;
        }
        self.record(comb, ff);
    }

    #[cold]
    fn record(&mut self, comb: &[u8], ff: &[u8]) {
        let (in_ff, in_comb) = self.instances[self.instance];
        let at = |is_ff: bool, a: u32, b: u32| {
            let (of, by) = if is_ff { (ff, in_ff) } else { (comb, in_comb) };
            &of[(a as isize + by) as usize..(b as isize + by) as usize]
        };
        let Some(held) = self.held.take() else {
            let mut all =
                Vec::with_capacity(self.ranges.iter().map(|r| (r.2 - r.1) as usize).sum());
            for &(is_ff, a, b) in &self.ranges {
                all.extend_from_slice(at(is_ff, a, b));
            }
            self.held = Some(all);
            return;
        };
        if std::mem::take(&mut self.idle) {
            self.look_later();
            return;
        }
        let units = &self.of.units;
        let mut moved = vec![false; units.weight.len()];
        let mut explained: HashSet<u32> = HashSet::default();
        let mut before = 0;
        for (&(is_ff, a, b), inside) in self.ranges.iter().zip(&self.inside) {
            let now = at(is_ff, a, b);
            let old = &held[before..before + now.len()];
            before += now.len();
            if now == old {
                continue;
            }
            for &i in inside {
                let s = &units.spans[i as usize];
                let r = (s.start - a) as usize..(s.end - a) as usize;
                if now[r.clone()] != old[r] {
                    for &u in &s.readers {
                        moved[u as usize] = true;
                        if s.writer.is_none() {
                            explained.insert(self.of.cell[u as usize]);
                        }
                    }
                }
            }
        }
        for (i, &word) in self.seeds.iter().enumerate() {
            let mut left = word;
            while left != 0 {
                let c = i as u32 * 64 + left.trailing_zeros();
                left &= left - 1;
                let long = self.long.get(&c);
                let restored = self.restored.get(&c).filter(|_| !explained.contains(&c));
                let units = long.into_iter().chain(restored).flatten();
                units.for_each(|&u| moved[u as usize] = true);
            }
        }
        let mut sample = Vec::new();
        for u in 0..moved.len() {
            if !moved[u] {
                continue;
            }
            if !units.effect[u] {
                sample.push(u as u32);
            }
            for &i in self.chained.get(&(u as u32)).into_iter().flatten() {
                let readers = &units.spans[i as usize].readers;
                readers.iter().for_each(|&u| moved[u as usize] = true);
            }
        }
        if !sample.is_empty() {
            self.samples.push(sample);
            self.due = match self.of.mode {
                Mode::Shuffle(_) => self.samples.len().is_power_of_two(),
                _ => {
                    // Halfway to the next doubling too: what the last look
                    // missed of a run is then at most a third of it.
                    let first = self.gap == FIRST_GAP && self.samples.len() == SAMPLES;
                    first || [3 * SAMPLES / 2, 2 * SAMPLES].contains(&self.samples.len())
                }
            };
        }
        if self.samples.len() == 2 * SAMPLES {
            let mut odd = false;
            self.samples.retain(|_| {
                odd = !odd;
                odd
            });
            self.gap *= 2;
        }
        self.look_later();
    }

    fn look_later(&mut self) {
        // Not at a fixed distance: a clock would then always be sampled in
        // the same phase.
        self.draws += 1;
        self.wait = self.gap / 2 + crate::ir::opt::dataflow::splitmix(self.draws) % self.gap;
        self.settles += self.wait + 2 * self.instances.len() as u64;
        self.instance = (self.draws % self.instances.len() as u64) as usize;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn below(x: &mut u64, n: u64) -> u64 {
        *x = crate::ir::opt::dataflow::splitmix(*x);
        *x % n
    }

    /// Units in random order relations, each sometimes in the cell of the
    /// one before.
    fn random_units(x: &mut u64) -> Units {
        let n = 2 + below(x, 60) as u32;
        let mut u = Units::default();
        for i in 0..n {
            let mut after: Vec<u32> = (0..below(x, 4))
                .map(|_| i + 1 + below(x, 8) as u32)
                .filter(|&v| v < n)
                .collect();
            after.sort_unstable();
            after.dedup();
            u.after.push(after);
            u.weight.push(1 + below(x, 6) as u32);
            u.effect.push(below(x, 12) == 0);
            let calls = u.effect[i as usize] && below(x, 2) == 0;
            u.call.push(calls);
            let last = u.usual.last().map_or(0, |&c| c + 1);
            let shares = i > 0 && below(x, 3) == 0 && !u.effect[i as usize];
            u.usual
                .push(last - (shares && !u.effect[i as usize - 1]) as u32);
        }
        u
    }

    fn check(u: &Units, cell: &[u32], what: &str) {
        assert!(u.allows(cell), "{what}: {cell:?} breaks the order of {u:?}");
        let most = cell.iter().max().unwrap();
        assert!((0..=*most).all(|c| cell.contains(&c)), "{what}: {cell:?}");
        for (i, _) in u.effect.iter().enumerate().filter(|(_, e)| **e) {
            let sharing = cell.iter().filter(|&&c| c == cell[i]).count();
            assert_eq!(sharing, 1, "{what}: {cell:?} shares {i} of {u:?}");
        }
    }

    #[test]
    fn every_grouping_follows_the_order() {
        let mut x = 1;
        for seed in 0..500 {
            let u = random_units(&mut x);
            let n = u.weight.len() as u64;
            check(&u, &at_random(&u, seed), "random");
            let samples: Vec<Vec<u32>> = (0..2 * SAMPLES)
                .map(|_| {
                    (0..n as u32)
                        .filter(|&i| i % 3 == 0 || below(&mut x, 4) == 0)
                        .collect()
                })
                .collect();
            check(&u, &u.group(&samples, &[]), "grouped");
            check(&u, &u.group(&[], &[]), "idle");
        }
    }

    #[test]
    fn units_that_run_together_share_a_cell() {
        // Two chains the usual cells mix, and a unit that never runs.
        let u = Units {
            of: Vec::new(),
            weight: vec![20; 7],
            effect: vec![false; 7],
            call: vec![false; 7],
            after: vec![vec![2], vec![3], vec![4], vec![5], vec![], vec![], vec![]],
            usual: vec![0, 0, 1, 1, 2, 2, 2],
            id: Vec::new(),
            spans: Vec::new(),
        };
        let samples: Vec<Vec<u32>> = (0..64)
            .map(|i| (0..6).filter(|u| u % 2 == i % 2).collect())
            .collect();
        let cell = u.group(&samples, &[]);
        assert_eq!(cell[0], cell[2]);
        assert_eq!(cell[0], cell[4]);
        assert_eq!(cell[1], cell[3]);
        assert_eq!(cell[1], cell[5]);
        assert_ne!(cell[0], cell[1]);
        assert!(cell[6] != cell[0] && cell[6] != cell[1]);
        assert_eq!(u.work(&cell, &samples), (60 + CALL_COST) as f64);
        assert_eq!(u.work(&u.usual, &samples), 140.0 + 3.0 * CALL_COST as f64);
    }

    #[test]
    fn a_recorder_sees_what_the_marks_would_run() {
        let span = |is_ff, start, end, writer, readers: &[u32]| Span {
            is_ff,
            start,
            end,
            writer,
            readers: readers.to_vec(),
        };
        let units = Units {
            of: Vec::new(),
            weight: vec![1; 7],
            effect: vec![false, false, false, false, false, false, true],
            call: vec![false; 7],
            after: vec![Vec::new(); 7],
            usual: (0..7).collect(),
            id: Vec::new(),
            spans: vec![
                span(false, 0, 4, None, &[0, 6]),
                span(false, 8, 12, Some(0), &[1]),
                span(false, 16, 20, Some(0), &[2]),
                span(true, 0, 4, Some(1), &[3]),
                span(true, 8, 8 + 2 * LONGEST, None, &[4]),
                span(false, 24, 28, None, &[5]),
            ],
        };
        let cell = units.usual.clone();
        let of = Arc::new(Regroup {
            units: Arc::new(units),
            cell,
            part: Vec::new(),
            promised: None,
            key: None,
            mode: Mode::On,
        });
        let (comb, ff) = (vec![0u8; 32], vec![0u8; 8 + 2 * LONGEST as usize]);
        let run = |marks: u64, change: &dyn Fn(&mut [u8], &mut [u8])| {
            // The cells keep comb bytes 8..12 in registers.
            let mut r = Recorder::new(of.clone(), vec![(0, 0)], &[(8, 4)]);
            while r.held.is_none() {
                r.settled(&comb, &ff);
            }
            r.settling(|m| {
                m.push(marks);
                false
            });
            let (mut comb, mut ff) = (comb.clone(), ff.clone());
            change(&mut comb, &mut ff);
            r.settled(&comb, &ff);
            r.samples.pop().unwrap_or_default()
        };
        assert!(run(0, &|_, _| ()).is_empty());
        // Unit 0 changed only what it stores nowhere: its reader runs, and
        // the reader of the FF storage that one writes.
        assert_eq!(run(1, &|c, _| c[1] = 1), [0, 1, 3]);
        assert_eq!(run(1, &|c, _| (c[1], c[17]) = (1, 1)), [0, 1, 2, 3]);
        // A memory is not compared: the mark of its reader tells.
        assert_eq!(run(1 << 4, &|_, f| f[9] = 1), [4]);
        // A mark nothing explains: storage changed and changed back.
        assert_eq!(run(1 << 5, &|_, _| ()), [5]);
        // Settles that run nothing bring no look for better cells.
        let mut r = Recorder::new(of.clone(), vec![(0, 0)], &[]);
        let mut looks = 0;
        for i in 0..200_000 {
            let mut comb = comb.clone();
            comb[1] = (r.samples.len() < SAMPLES && i % 2 == 0) as u8;
            r.settling(|m| {
                m.push(0);
                false
            });
            r.settled(&comb, &ff);
            looks += r.take_due().is_some() as u32;
        }
        assert_eq!((r.samples.len(), looks), (SAMPLES, 1));
        // A settle with nothing marked is not compared.
        let mut r = Recorder::new(of.clone(), vec![(0, 0)], &[]);
        (r.wait, r.held) = (0, Some(Vec::new()));
        r.settling(|m| {
            m.push(0);
            true
        });
        r.settled(&comb, &ff);
        assert!(r.samples.is_empty() && r.held.is_none() && r.wait > 0);
    }
}
