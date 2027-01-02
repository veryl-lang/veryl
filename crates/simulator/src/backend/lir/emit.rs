//! LIR to the word IR: every value becomes its
//! 64-bit words, and the known-zero bits of a value spare the masks.

use super::eval::{nw, range_mask, top_mask};
use super::{Func, Item, Loc, Op, V};
use crate::backend::native::build::{Words, is_unit};
use crate::backend::native::wir::{self, Bin, Cond, Symbol, Ty, Un, Value};
use crate::{HashMap, HashSet};

pub(super) struct Em<'a> {
    f: &'a Func,
    pub(super) b: &'a mut Words,
    pub(super) words: Vec<Vec<Value>>,
    consts: HashMap<u64, Value>,
    ff: Value,
    pub(super) comb: Value,
    /// What finds each input of a shared body.
    pub(super) inputs: Vec<Value>,
    height: Vec<u32>,
    /// What was made since the current branch side began, forgotten when it
    /// ends: it does not dominate the join.
    made: Vec<V>,
    made_consts: Vec<u64>,
    /// Values put in a stack slot to take words of by a runtime index.
    spilled: HashMap<V, Value>,
    made_spills: Vec<V>,
    /// The users of each value that something still needs.
    users: Vec<Vec<V>>,
    /// Written to storage, so needed outside any branch.
    rooted: Vec<bool>,
    /// The enclosing branch sides.
    scope: Vec<Scope>,
    /// Per value the side it is made in, if it is the innermost that only
    /// one needs, and how many sides were numbered.
    side: Vec<u32>,
    sides: u32,
    /// Reads not yet made, each due before the first write to its bytes.
    pending: Vec<(Loc, V)>,
    /// What storage holds, as of the body item being emitted.
    content: HashMap<Loc, V>,
    /// The range a value is written to and the item that does, when it is
    /// written once.
    write_loc: HashMap<V, Option<(Loc, usize)>>,
    /// The body item being emitted.
    at: usize,
    /// Selects stored inside the branch side that changes them.
    sunk: HashSet<V>,
}

/// A branch side being emitted.
struct Scope {
    /// What `side` has for the values made only there. A side with most of
    /// the values of the one around it goes by the same number.
    id: u32,
    /// What the side is for.
    roots: Vec<V>,
    /// The values whose side this one changed, with what it was.
    moved: Vec<(V, u32)>,
}

/// The values only one side of a branch needs.
enum Own {
    These(Vec<V>),
    /// All of the side around it but these.
    AllBut(Vec<V>),
}

/// A part of a concatenation within one word, taken from one word.
struct Field {
    part: usize,
    to: u32,
    of: V,
    lo: u32,
    w: u32,
}

/// Products of up to this many words are worked out in place: past it the
/// partial products, which grow as the square, outweigh a call.
const INLINE_MUL_WORDS: usize = 4;

impl<'a> Em<'a> {
    pub(super) fn new(f: &'a Func, ff: Value, comb: Value, b: &'a mut Words) -> Self {
        let mut e = Em {
            f,
            b,
            words: vec![Vec::new(); f.vals.len()],
            consts: HashMap::default(),
            ff,
            comb,
            inputs: Vec::new(),
            height: Vec::with_capacity(f.vals.len()),
            made: Vec::new(),
            made_consts: Vec::new(),
            spilled: HashMap::default(),
            made_spills: Vec::new(),
            users: vec![Vec::new(); f.vals.len()],
            rooted: vec![false; f.vals.len()],
            scope: Vec::new(),
            side: vec![0; f.vals.len()],
            sides: 0,
            pending: Vec::new(),
            content: HashMap::default(),
            write_loc: HashMap::default(),
            at: 0,
            sunk: HashSet::default(),
        };
        for i in &f.vals {
            let h = i.op.args().iter().map(|&a| e.height[a as usize] + 1).max();
            e.height.push(h.unwrap_or(0));
        }
        e
    }
}

impl Em<'_> {
    /// Notes that an item of the body needs `v` itself.
    pub(super) fn root(&mut self, v: V) {
        self.rooted[v as usize] = true;
    }

    /// Finds the users of each value, once every root is known.
    pub(super) fn find_users(&mut self) {
        let mut needed = self.rooted.clone();
        for v in (0..self.f.vals.len()).rev() {
            if needed[v] {
                for a in self.f.vals[v].op.args() {
                    needed[a as usize] = true;
                    self.users[a as usize].push(v as V);
                }
            }
        }
    }
}

/// How much was made at some point.
pub(super) struct Mark(usize, usize, usize);

pub(super) fn store_words(b: &mut Words, base: Value, l: Loc, words: &[Value]) {
    if is_unit(l.nb) {
        b.store(l.nb, words[0], base, l.off as i32);
        return;
    }
    for (j, &x) in words.iter().enumerate() {
        b.store(8, x, base, (l.off + 8 * j as u32) as i32);
    }
}

pub fn emit(f: &Func, ff: Value, comb: Value, b: &mut Words) {
    let mut e = Em::new(f, ff, comb, b);
    for (i, it) in f.body.iter().enumerate() {
        if let Item::Write(l, v) = *it {
            e.rooted[v as usize] = true;
            e.write_loc
                .entry(v)
                .and_modify(|x| *x = None)
                .or_insert(Some((l, i)));
        }
    }
    e.find_users();
    // Values are made where they are first needed, so a long assembly does
    // not hold all its parts at once. A read waits too, but no longer than
    // the first write to the bytes it reads.
    for (i, it) in f.body.iter().enumerate() {
        e.at = i;
        match *it {
            Item::Def(v) => {
                if let Some(l) = f.op(v).reads() {
                    e.pending.push((l, v));
                }
                if let Op::Read(l) = *f.op(v) {
                    e.content.insert(l, v);
                }
            }
            Item::WriteAt(..)
            | Item::Region(_)
            | Item::Push(_)
            | Item::PushAt(..)
            | Item::Break
            | Item::Open(_)
            | Item::Print(_) => {
                unreachable!("cells have no regions")
            }
            Item::Write(l, v) => {
                e.due(l);
                if let Some(g) = e.sinkable(v) {
                    e.branch(g, None, Vec::new());
                }
                if !e.sunk.contains(&v) {
                    e.get(v);
                    e.store(l, v);
                }
                e.content.retain(|m, _| !m.overlaps(&l));
                e.content.insert(l, v);
            }
        }
    }
}

impl Em<'_> {
    /// Makes the pending reads of bytes `l` covers, before a write to them.
    fn due(&mut self, l: Loc) {
        let due: Vec<V> = self
            .pending
            .iter()
            .filter(|(r, _)| r.overlaps(&l))
            .map(|&(_, r)| r)
            .collect();
        self.pending.retain(|(r, _)| !r.overlaps(&l));
        for r in due {
            if self.wanted(r) {
                self.get(r);
            }
        }
    }

    /// Whether something still to be made or stored needs `x`; what only
    /// sunk stores use is not.
    fn wanted(&self, x: V) -> bool {
        let mut seen: HashSet<V> = HashSet::default();
        let mut stack = vec![x];
        while let Some(y) = stack.pop() {
            if self.sunk.contains(&y) || !seen.insert(y) {
                continue;
            }
            if self.rooted[y as usize] {
                return true;
            }
            stack.extend(
                self.users[y as usize]
                    .iter()
                    .filter(|&&u| self.words[u as usize].is_empty()),
            );
        }
        false
    }

    /// The side of select `s` that leaves `l` as storage holds it, if `s` is
    /// a merge's select and nothing but its store uses it: storing the other
    /// side where it is taken then does the whole write.
    fn keeps(&self, s: V, l: Loc, parent: Option<V>) -> Option<bool> {
        let Op::Select(_, t, e) = *self.f.op(s) else {
            return None;
        };
        let users = &self.users[s as usize];
        let only = match parent {
            None => users.is_empty(),
            Some(p) => users.len() == 1 && users[0] == p && !self.rooted[s as usize],
        };
        if !only || !self.words[s as usize].is_empty() || !self.f.group_of.contains_key(&s) {
            return None;
        }
        let old = *self.content.get(&l)?;
        match (t == old, e == old) {
            (true, false) => Some(true),
            (false, true) => Some(false),
            _ => None,
        }
    }

    /// The group of a written select to store inside its branch.
    fn sinkable(&self, v: V) -> Option<usize> {
        let (l, at) = (*self.write_loc.get(&v)?)?;
        if self.sunk.contains(&v) || !self.scope.is_empty() {
            return None;
        }
        self.keeps(v, l, None)?;
        // The store moves up to here. A merge's stores follow one another,
        // but its value may be stored elsewhere, past a read.
        let moves = |it: &Item| match *it {
            Item::Write(m, _) => !m.overlaps(&l),
            Item::Def(d) => self.f.op(d).reads().is_none(),
            _ => false,
        };
        if at > self.at && !self.f.body[self.at..at].iter().all(moves) {
            return None;
        }
        self.f.group_of.get(&v).copied()
    }

    /// Stores `x` to `l` inside a branch side; a merge's select there that
    /// keeps `l` on one side branches again instead of being made.
    fn store_into(&mut self, l: Loc, x: V, parent: V) {
        if self.keeps(x, l, Some(parent)).is_some() {
            let g = self.f.group_of[&x];
            self.branch(g, None, vec![(l, x)]);
        } else {
            self.get(x);
            self.store(l, x);
        }
    }

    /// The words of `v`, made now if they are not yet.
    pub(super) fn get(&mut self, v: V) -> Vec<Value> {
        let mut stack = vec![(v, false)];
        while let Some((x, ready)) = stack.pop() {
            if !self.words[x as usize].is_empty() {
                continue;
            }
            let group = match *self.f.op(x) {
                Op::Select(..) => self.f.group_of.get(&x).copied(),
                _ => None,
            };
            if ready {
                match group {
                    Some(g) => self.branch(g, Some(x), Vec::new()),
                    None => {
                        let w = self.def(x);
                        self.set(x, w);
                    }
                }
                continue;
            }
            stack.push((x, true));
            if let Some(g) = group {
                stack.push((self.f.groups[g].0, false));
                continue;
            }
            // An assembly makes each part as it places it.
            if matches!(self.f.op(x), Op::Cat(_)) {
                continue;
            }
            // The taller operand first, so the shorter ones are made just
            // before their use instead of waiting through it.
            let mut args = self.f.op(x).args();
            args.sort_by_key(|&a| self.height[a as usize]);
            for a in args {
                if self.words[a as usize].is_empty() {
                    stack.push((a, false));
                }
            }
        }
        self.words[v as usize].clone()
    }

    pub(super) fn set(&mut self, x: V, w: Vec<Value>) {
        self.words[x as usize] = w;
        self.made.push(x);
    }

    /// Whether `x` is among the values only the innermost side needs.
    fn in_scope(&self, x: V) -> bool {
        self.scope
            .last()
            .is_none_or(|s| self.side[x as usize] == s.id)
    }

    /// The values under `roots` that only this side of a branch over `sels`
    /// needs: every user still to be made is one of them, or a select taking
    /// the value on this side alone. Placing anything else in a side would
    /// make it again after the join, and again per level of nesting.
    ///
    /// Within a side those are all of its own values but the ones reached
    /// past the edge to this side, and of a chain of branches one of the two
    /// sets is small at each: whichever is found first is the answer.
    fn exclusive(&self, roots: &[V], sels: &HashMap<V, (V, V)>, taken: bool) -> Own {
        if self.scope.is_empty() {
            return Own::These(self.only_under(roots, sels, taken, usize::MAX).unwrap());
        }
        let mut most = 64;
        loop {
            if let Some(own) = self.only_under(roots, sels, taken, most) {
                return Own::These(own);
            }
            if let Some(rest) = self.reached_past(sels, taken, most) {
                return Own::AllBut(rest);
            }
            most *= 4;
        }
    }

    /// Whether `s` takes `x` on this side alone.
    fn takes(sels: &HashMap<V, (V, V)>, s: V, x: V, taken: bool) -> bool {
        sels.get(&s)
            .is_some_and(|&(t, e)| t != e && x == if taken { t } else { e })
    }

    /// The set by its users, unless there are more than `most` values under
    /// `roots`.
    fn only_under(
        &self,
        roots: &[V],
        sels: &HashMap<V, (V, V)>,
        taken: bool,
        most: usize,
    ) -> Option<Vec<V>> {
        let mut cone: Vec<V> = Vec::new();
        let mut seen: HashSet<V> = HashSet::default();
        let mut stack: Vec<V> = roots.to_vec();
        while let Some(x) = stack.pop() {
            if !self.words[x as usize].is_empty() || !seen.insert(x) {
                continue;
            }
            if cone.len() == most {
                return None;
            }
            cone.push(x);
            stack.extend(self.f.op(x).args());
        }
        cone.sort_unstable_by(|a, b| b.cmp(a));
        let mut own: HashSet<V> = HashSet::default();
        cone.retain(|&x| {
            let only_here = !self.rooted[x as usize]
                && self.users[x as usize].iter().all(|&u| {
                    own.contains(&u)
                        || !self.words[u as usize].is_empty()
                        || Self::takes(sels, u, x, taken)
                });
            if only_here {
                own.insert(x);
            }
            only_here
        });
        Some(cone)
    }

    /// The values of the innermost side that something needs without the edge
    /// to this one, unless there are more than `most`.
    fn reached_past(&self, sels: &HashMap<V, (V, V)>, taken: bool, most: usize) -> Option<Vec<V>> {
        let mut out: Vec<V> = Vec::new();
        let mut seen: HashSet<V> = HashSet::default();
        let mut stack: Vec<V> = self.scope.last()?.roots.clone();
        while let Some(x) = stack.pop() {
            if !self.words[x as usize].is_empty() || !self.in_scope(x) || !seen.insert(x) {
                continue;
            }
            if out.len() == most {
                return None;
            }
            out.push(x);
            let args = self.f.op(x).args().into_iter();
            stack.extend(args.filter(|&a| !Self::takes(sels, x, a, taken)));
        }
        Some(out)
    }

    /// What a side with `own` values needs made ahead of it.
    fn before(&self, own: &Own, roots: &[V]) -> Vec<V> {
        let mut out = Vec::new();
        match own {
            Own::These(own) => {
                let all: HashSet<V> = own.iter().copied().collect();
                out.extend(roots.iter().filter(|r| !all.contains(r)));
                for &x in own {
                    out.extend(self.f.op(x).args().iter().filter(|a| !all.contains(a)));
                }
            }
            Own::AllBut(rest) => {
                let all: HashSet<V> = rest.iter().copied().collect();
                let own = |u: &V| {
                    self.in_scope(*u) && self.words[*u as usize].is_empty() && !all.contains(u)
                };
                out.extend(roots.iter().filter(|r| !own(r)));
                out.extend(
                    rest.iter()
                        .filter(|&&x| self.users[x as usize].iter().any(own)),
                );
            }
        }
        out.sort_unstable();
        out.dedup();
        out
    }

    fn enter_side(&mut self, own: Own, roots: Vec<V>) {
        let outer = self.scope.last().map_or(0, |s| s.id);
        let (id, moved) = match own {
            Own::These(own) => {
                self.sides += 1;
                (self.sides, own)
            }
            Own::AllBut(rest) => (outer, rest),
        };
        let to = if id == outer { 0 } else { id };
        let moved = moved
            .into_iter()
            .map(|x| (x, std::mem::replace(&mut self.side[x as usize], to)))
            .collect();
        self.scope.push(Scope { id, roots, moved });
    }

    fn leave_side(&mut self) {
        for (x, was) in self.scope.pop().expect("inside a side").moved {
            self.side[x as usize] = was;
        }
    }

    /// Makes a merge's selects as a branch: each side computes only its own
    /// values. The native backend turns a small one back into selects. The
    /// selects in `sinks`, and at the top level every select of the merge
    /// that `sinkable` accepts, are stored inside the side that changes
    /// them instead of being made.
    fn branch(&mut self, g: usize, want: Option<V>, mut sinks: Vec<(Loc, V)>) {
        let (c, ref all) = self.f.groups[g];
        if self.scope.is_empty() {
            for &(v, ..) in all {
                if self.sinkable(v).is_some() {
                    let (l, _) = self.write_loc[&v].unwrap();
                    sinks.push((l, v));
                }
            }
        }
        let sinks: Vec<(Loc, V, bool)> = sinks
            .into_iter()
            .map(|(l, v)| {
                let keep = self.keeps(v, l, None).or_else(|| {
                    self.users[v as usize]
                        .first()
                        .and_then(|&p| self.keeps(v, l, Some(p)))
                });
                (l, v, keep.expect("a sink keeps one side"))
            })
            .collect();
        let sunk_here: HashSet<V> = sinks.iter().map(|x| x.1).collect();
        // Inside a side, a select needed elsewhere is made later, where it
        // dominates its uses.
        let sels: Vec<(V, V, V)> = all
            .iter()
            .filter(|(v, ..)| {
                self.words[*v as usize].is_empty()
                    && !sunk_here.contains(v)
                    && (Some(*v) == want || self.in_scope(*v))
            })
            .copied()
            .collect();
        for &(l, v, _) in &sinks {
            self.sunk.insert(v);
            if self.scope.is_empty() {
                self.due(l);
            }
        }
        let mut users_here: HashMap<V, (V, V)> =
            sels.iter().map(|&(v, t, e)| (v, (t, e))).collect();
        for &(_, v, _) in &sinks {
            if let Op::Select(_, t, e) = *self.f.op(v) {
                users_here.insert(v, (t, e));
            }
        }
        let cw = self.get(c)[0];
        let mut sides = Vec::new();
        for taken in [true, false] {
            let roots: Vec<V> = sels
                .iter()
                .map(|&(_, t, e)| if taken { t } else { e })
                .collect();
            // A sink's changed value, on the side that changes it.
            let stores: Vec<(Loc, V, V)> = sinks
                .iter()
                .filter(|&&(_, _, keep)| keep != taken)
                .map(|&(l, v, _)| {
                    let Op::Select(_, t, e) = *self.f.op(v) else {
                        unreachable!()
                    };
                    (l, if taken { t } else { e }, v)
                })
                .collect();
            let mut all_roots = roots.clone();
            all_roots.extend(stores.iter().map(|x| x.1));
            let own = self.exclusive(&all_roots, &users_here, taken);
            for x in self.before(&own, &all_roots) {
                self.get(x);
            }
            sides.push((taken, roots, stores, own, all_roots));
        }
        let tb = self.b.block();
        let eb = self.b.block();
        let jb = self.b.block();
        let mut n = 0;
        for &(v, ..) in &sels {
            n += nw(self.f.w(v));
        }
        let params: Vec<Value> = (0..n).map(|_| self.b.param(jb)).collect();
        self.b.br(cw, tb, eb);
        for (taken, roots, stores, own, all_roots) in sides {
            self.b.enter(if taken { tb } else { eb });
            let mark = self.mark();
            self.enter_side(own, all_roots);
            let mut args = Vec::new();
            for a in roots {
                args.extend(self.get(a));
            }
            for (l, x, parent) in stores {
                self.store_into(l, x, parent);
            }
            self.leave_side();
            debug_assert_eq!(args.len(), n);
            self.b.jump(jb, &args);
            self.forget_since(mark);
        }
        self.b.enter(jb);
        let mut i = 0;
        for &(v, ..) in &sels {
            let k = nw(self.f.w(v));
            self.set(v, params[i..i + k].to_vec());
            i += k;
        }
    }

    pub(super) fn c(&mut self, x: u64) -> Value {
        if let Some(&v) = self.consts.get(&x) {
            return v;
        }
        let v = self.b.word(x);
        self.consts.insert(x, v);
        self.made_consts.push(x);
        v
    }

    pub(super) fn base(&self, l: Loc) -> Value {
        match super::shared::input_of(l) {
            Some(k) if !self.inputs.is_empty() => self.inputs[k],
            _ if l.ff => self.ff,
            _ => self.comb,
        }
    }

    pub(super) fn store(&mut self, l: Loc, v: V) {
        let base = self.base(l);
        store_words(self.b, base, l, &self.words[v as usize]);
    }

    pub(super) fn mark(&self) -> Mark {
        Mark(
            self.made.len(),
            self.made_consts.len(),
            self.made_spills.len(),
        )
    }

    /// Drops what was made since `mark`.
    pub(super) fn forget_since(&mut self, Mark(made, consts, spills): Mark) {
        for v in self.made_spills.split_off(spills) {
            self.spilled.remove(&v);
        }
        for v in self.made.split_off(made) {
            self.words[v as usize].clear();
        }
        for k in self.made_consts.split_off(consts) {
            self.consts.remove(&k);
        }
    }

    pub(super) fn load(&mut self, base: Value, off: u32, nb: u32) -> Vec<Value> {
        if is_unit(nb) {
            return vec![self.b.load(nb, base, off as i32)];
        }
        (0..nw(nb * 8))
            .map(|j| self.b.load(8, base, (off + 8 * j as u32) as i32))
            .collect()
    }

    /// The address of `v`'s words in memory.
    fn spill(&mut self, v: V) -> Value {
        if let Some(&p) = self.spilled.get(&v) {
            return p;
        }
        let words = self.words[v as usize].clone();
        let p = self.b.slot(8 * words.len() as u32);
        let p = self.b.addr(p);
        for (j, &x) in words.iter().enumerate() {
            self.b.store(8, x, p, 8 * j as i32);
        }
        self.spilled.insert(v, p);
        self.made_spills.push(v);
        p
    }

    fn is_zero_word(&self, v: V, j: usize) -> bool {
        self.f.zero_range(v, 64 * j as u32, 64 * j as u32 + 64)
    }

    /// The 64 bits of `v` from bit `start`.
    fn window(&mut self, v: V, start: i64) -> Value {
        self.window_n(v, start, 64)
    }

    /// The bits of `v` from bit `start`, of which only the low `need` count:
    /// the bits above may hold anything.
    fn window_n(&mut self, v: V, start: i64, need: u32) -> Value {
        if start <= -64 || (start >= 0 && self.f.zero_range(v, start as u32, start as u32 + 64)) {
            return self.c(0);
        }
        let ws = self.words[v as usize].clone();
        if start < 0 {
            let s = self.c((-start) as u64);
            return self.b.bin(Bin::Shl, ws[0], s);
        }
        let k = (start / 64) as usize;
        let s = (start % 64) as u32;
        let lo = (k < ws.len() && !self.is_zero_word(v, k)).then(|| ws[k]);
        if s == 0 {
            return lo.unwrap_or_else(|| self.c(0));
        }
        let hi = (k + 1 < ws.len()
            && need > 64 - s
            && !self
                .f
                .zero_range(v, 64 * (k as u32 + 1), 64 * (k as u32 + 1) + s))
        .then(|| ws[k + 1]);
        let lo = lo.map(|x| {
            let s = self.c(s as u64);
            self.b.bin(Bin::Shr, x, s)
        });
        let hi = hi.map(|x| {
            let s = self.c(64 - s as u64);
            self.b.bin(Bin::Shl, x, s)
        });
        match (lo, hi) {
            (Some(a), Some(b)) => self.b.bin(Bin::Or, a, b),
            (Some(a), None) | (None, Some(a)) => a,
            (None, None) => self.c(0),
        }
    }

    /// Per word, what bytes in reverse and rotations make of the parts, and
    /// which parts that covers.
    fn moved(&mut self, parts: &[V], n: usize) -> (Vec<Option<Value>>, Vec<bool>) {
        let mut acc = vec![None; n];
        let mut done = vec![false; parts.len()];
        let mut fields: Vec<Field> = Vec::new();
        let mut to = 0;
        for (part, &p) in parts.iter().enumerate() {
            let w = self.f.w(p);
            let (of, lo) = match *self.f.op(p) {
                Op::Extract(x, lo) => (x, lo),
                _ => (p, 0),
            };
            let one = |lo: u32| lo / 64 == (lo + w - 1) / 64;
            if one(to) && one(lo) && !self.f.zero_range(p, 0, w) {
                fields.push(Field {
                    part,
                    to,
                    of,
                    lo,
                    w,
                });
            }
            to += w;
        }
        let mut put = |s: &mut Self, j: usize, x: Value| {
            acc[j] = Some(match acc[j] {
                Some(a) => s.b.bin(Bin::Or, a, x),
                None => x,
            });
        };
        for pair in fields.windows(2) {
            // The low field ends the source, where the high one starts it.
            let (a, b) = (&pair[0], &pair[1]);
            let w = a.w + b.w;
            let turned = a.of == b.of && a.lo == b.lo + b.w && a.to + a.w == b.to;
            let whole = w == 64 && b.lo.is_multiple_of(64) || w == 32 && b.lo % 64 <= 32;
            let there = a.to / 64 == b.to / 64 && !done[a.part];
            if !turned || !whole || !there {
                continue;
            }
            let mut x = self.get(b.of)[(b.lo / 64) as usize];
            let by = b.w;
            if w == 64 {
                let k = self.c(by as u64);
                x = self.b.bin(Bin::Rotr, x, k);
            } else {
                x = self.shifted(x, -((b.lo % 64) as i32));
                x = self.b.low32(x);
                let k = self.b.word32(by);
                x = self.b.bin(Bin::Rotr, x, k);
                x = self.b.un(Un::Zext, x);
                x = self.shifted(x, (a.to % 64) as i32);
            }
            put(self, (a.to / 64) as usize, x);
            done[a.part] = true;
            done[b.part] = true;
        }
        // Bytes moved by reversing a word and one shift, told by the words
        // and the sum of the places.
        let key = |f: &Field| (f.to / 64, f.of, f.lo / 64, f.to % 64 + f.lo % 64);
        let mut bytes: Vec<&Field> = fields
            .iter()
            .filter(|f| f.w == 8 && !done[f.part] && key(f).3.is_multiple_of(8))
            .filter(|f| f.lo.is_multiple_of(8))
            .collect();
        bytes.sort_by_key(|f| (key(f), f.to));
        for group in bytes.chunk_by(|a, b| key(a) == key(b)) {
            if group.len() < 3 {
                continue;
            }
            let (j, of, word, sum) = key(group[0]);
            let x = self.get(of)[word as usize];
            let x = self.b.un(Un::Bswap, x);
            let by = sum as i32 - 56;
            let mut x = self.shifted(x, by);
            let kept = group.iter().fold(0, |m, f| m | 0xff << (f.to % 64));
            let there = match by {
                0.. => !0u64 << by,
                _ => !0u64 >> -by,
            };
            if kept != there {
                let m = self.c(kept);
                x = self.b.bin(Bin::And, x, m);
            }
            put(self, j as usize, x);
            for f in group {
                done[f.part] = true;
            }
        }
        (acc, done)
    }

    /// `x` shifted left by `by`, or right where that is negative.
    fn shifted(&mut self, x: Value, by: i32) -> Value {
        if by == 0 {
            return x;
        }
        let k = self.c(by.unsigned_abs() as u64);
        let op = if by > 0 { Bin::Shl } else { Bin::Shr };
        self.b.bin(op, x, k)
    }

    /// The low words of `a * b`, as many as each has.
    fn long_mul(&mut self, a: &[Value], b: &[Value]) -> Vec<Value> {
        let n = a.len();
        let mut r = Vec::with_capacity(n);
        let mut over: Option<Value> = None;
        for k in 0..n {
            let mut sum = over.take();
            let low = (0..=k).map(|i| (Bin::Mul, i, k - i));
            let high = (0..k).map(|i| (Bin::Mulh, i, k - 1 - i));
            for (op, i, j) in low.chain(high) {
                let t = self.b.bin(op, a[i], b[j]);
                let Some(s) = sum else {
                    sum = Some(t);
                    continue;
                };
                let s = self.b.bin(Bin::Add, s, t);
                sum = Some(s);
                if k + 1 < n {
                    let c = self.b.cmp(Cond::Ult, s, t);
                    let c = self.b2w(c);
                    over = Some(match over {
                        Some(o) => self.b.bin(Bin::Add, o, c),
                        None => c,
                    });
                }
            }
            r.push(sum.expect("a column has a product"));
        }
        r
    }

    /// `x / d` for an `x` of `w` bits, by way of a product with `1 / d`; `d`
    /// is not a power of two.
    fn quotient(&mut self, x: Value, w: u32, d: u64) -> Value {
        let two64 = 1u128 << 64;
        if w <= 32 {
            // Rounded up, the inverse is off by less than `1 / d` in all.
            let m = self.c((two64 / d as u128) as u64 + 1);
            return self.b.bin(Bin::Mulh, x, m);
        }
        // The inverse takes 65 bits, the top one of which is added apart.
        let up = 64 - d.leading_zeros();
        let m = (u128::MAX >> (64 - up)) / d as u128 + 1 - two64;
        let m = self.c(m as u64);
        let t = self.b.bin(Bin::Mulh, x, m);
        let (one, k) = (self.c(1), self.c(up as u64 - 1));
        let left = self.b.bin(Bin::Sub, x, t);
        let half = self.b.bin(Bin::Shr, left, one);
        let sum = self.b.bin(Bin::Add, half, t);
        self.b.bin(Bin::Shr, sum, k)
    }

    fn mask_top(&mut self, x: Value, w: u32) -> Value {
        if w.is_multiple_of(64) {
            x
        } else {
            let m = self.c(top_mask(w));
            self.b.bin(Bin::And, x, m)
        }
    }

    fn b2w(&mut self, c: Value) -> Value {
        self.b.un(Un::Zext, c)
    }

    /// Sign-extends the low `s` bits of `x` to 64.
    fn sx(&mut self, x: Value, s: u32) -> Value {
        if s.is_multiple_of(64) {
            return x;
        }
        for ty in [Ty::I8, Ty::I16, Ty::I32] {
            if s % 64 == ty.bits() {
                let low = self.b.make(wir::Op::Un(Un::Trunc, x), ty);
                return self.b.un(Un::Sext, low);
            }
        }
        let k = self.c(64 - s as u64 % 64);
        let t = self.b.bin(Bin::Shl, x, k);
        self.b.bin(Bin::Sar, t, k)
    }

    fn ult(&mut self, a: &[Value], b: &[Value]) -> Value {
        let mut lt = self.b.cmp(Cond::Ult, a[0], b[0]);
        lt = self.b2w(lt);
        for j in 1..a.len() {
            let l = self.b.cmp(Cond::Ult, a[j], b[j]);
            let l = self.b2w(l);
            let e = self.b.cmp(Cond::Eq, a[j], b[j]);
            let e = self.b2w(e);
            let t = self.b.bin(Bin::And, e, lt);
            lt = self.b.bin(Bin::Or, l, t);
        }
        lt
    }

    fn def(&mut self, v: V) -> Vec<Value> {
        let w = self.f.w(v);
        let n = nw(w);
        let op = self.f.op(v).clone();
        let ws = |s: &Self, x: V| s.words[x as usize].clone();
        match op {
            Op::Const(c) => c.iter().map(|&x| self.c(x)).collect(),
            Op::Read(l) => {
                let base = self.base(l);
                self.load(base, l.off, l.nb)
            }
            Op::Load(l, i, stride) => {
                let iv = ws(self, i)[0];
                let off = if stride.is_power_of_two() {
                    let k = self.c(stride.trailing_zeros() as u64);
                    self.b.bin(Bin::Shl, iv, k)
                } else {
                    let k = self.c(stride as u64);
                    self.b.bin(Bin::Mul, iv, k)
                };
                let base = self.base(l);
                let base = self.b.bin(Bin::Add, base, off);
                self.load(base, l.off, w / 8)
            }
            Op::Extract(x, lo) => (0..n)
                .map(|j| {
                    let start = lo as i64 + 64 * j as i64;
                    let valid = (w - 64 * j as u32).min(64);
                    let r = self.window_n(x, start, valid);
                    if valid < 64
                        && !self
                            .f
                            .zero_range(x, start as u32 + valid, start as u32 + 64)
                    {
                        self.mask_top(r, valid)
                    } else {
                        r
                    }
                })
                .collect(),
            Op::Insert(b, lo, x) => {
                let xw = self.f.w(x);
                let bw = ws(self, b);
                (0..n)
                    .map(|j| {
                        let m = range_mask(j, lo, lo + xw);
                        if m == 0 {
                            return bw[j];
                        }
                        let piece = self.window(x, 64 * j as i64 - lo as i64);
                        // Whatever of the word the insert leaves is zero.
                        let kz = self.f.kz_word(b, j);
                        if (m | kz) == !0 {
                            return piece;
                        }
                        let (a, z) = (lo.max(64 * j as u32), (lo + xw).min(64 * j as u32 + 64));
                        let base = if self.f.zero_range(b, a, z) {
                            bw[j]
                        } else {
                            let k = self.c(!m);
                            self.b.bin(Bin::And, bw[j], k)
                        };
                        self.b.bin(Bin::Or, base, piece)
                    })
                    .collect()
            }
            Op::Zext(x) => {
                let mut r = ws(self, x);
                while r.len() < n {
                    r.push(self.c(0));
                }
                r
            }
            Op::Sext(x) => {
                let xw = self.f.w(x);
                let k = nw(xw);
                let mut r = ws(self, x);
                let top = if xw == 1 {
                    self.b.un(Un::Neg, r[0])
                } else {
                    self.sx(r[k - 1], xw % 64)
                };
                r[k - 1] = top;
                if n > k {
                    let s = self.c(63);
                    let fill = self.b.bin(Bin::Sar, top, s);
                    r.resize(n, fill);
                }
                let last = r[n - 1];
                r[n - 1] = self.mask_top(last, w);
                r
            }
            Op::Cat(parts) => {
                let (mut acc, moved) = self.moved(&parts, n);
                let mut lo = 0u32;
                for (&p, moved) in parts.iter().zip(moved) {
                    if moved {
                        lo += self.f.w(p);
                        continue;
                    }
                    self.get(p);
                    let pw = self.f.w(p);
                    let (first, last) = (lo / 64, (lo + pw - 1) / 64);
                    #[allow(clippy::needless_range_loop)]
                    for j in first as usize..=last as usize {
                        let a = (64 * j as u32).saturating_sub(lo);
                        let z = (64 * j as u32 + 64 - lo).min(pw);
                        if self.f.zero_range(p, a, z) {
                            continue;
                        }
                        let x = if let Op::Sext(bit) = *self.f.op(p)
                            && self.f.w(bit) == 1
                        {
                            // All ones or all zeros: mask it in place.
                            let bw = self.get(bit)[0];
                            let all = self.b.un(Un::Neg, bw);
                            let m = self.c(range_mask(j, lo, lo + pw));
                            self.b.bin(Bin::And, all, m)
                        } else if lo.is_multiple_of(64) {
                            self.words[p as usize][j - first as usize]
                        } else {
                            self.window(p, 64 * j as i64 - lo as i64)
                        };
                        acc[j] = Some(match acc[j] {
                            None => x,
                            Some(a) => self.b.bin(Bin::Or, a, x),
                        });
                    }
                    lo += pw;
                }
                acc.into_iter()
                    .map(|x| x.unwrap_or_else(|| self.c(0)))
                    .collect()
            }
            Op::And(a, b) | Op::Or(a, b) | Op::Xor(a, b) => {
                let (aw, bw) = (ws(self, a), ws(self, b));
                (0..n)
                    .map(|j| {
                        let (za, zb) = (self.is_zero_word(a, j), self.is_zero_word(b, j));
                        match op {
                            Op::And(..) if za || zb => self.c(0),
                            Op::And(..) => self.b.bin(Bin::And, aw[j], bw[j]),
                            _ if za => bw[j],
                            _ if zb => aw[j],
                            Op::Or(..) => self.b.bin(Bin::Or, aw[j], bw[j]),
                            _ => self.b.bin(Bin::Xor, aw[j], bw[j]),
                        }
                    })
                    .collect()
            }
            Op::Not(a) => {
                let aw = ws(self, a);
                (0..n)
                    .map(|j| {
                        let m = if j + 1 == n { top_mask(w) } else { !0 };
                        let m = self.c(m);
                        self.b.bin(Bin::Xor, aw[j], m)
                    })
                    .collect()
            }
            Op::Add(a, b) | Op::Sub(a, b) => {
                let (aw, bw) = (ws(self, a), ws(self, b));
                let add = matches!(op, Op::Add(..));
                let mut r = Vec::with_capacity(n);
                let mut carry: Option<Value> = None;
                for j in 0..n {
                    let t = if add {
                        self.b.bin(Bin::Add, aw[j], bw[j])
                    } else {
                        self.b.bin(Bin::Sub, aw[j], bw[j])
                    };
                    let out = match carry {
                        None => t,
                        Some(c) if add => self.b.bin(Bin::Add, t, c),
                        Some(c) => self.b.bin(Bin::Sub, t, c),
                    };
                    if j + 1 < n {
                        let c1 = if add {
                            self.b.cmp(Cond::Ult, t, aw[j])
                        } else {
                            self.b.cmp(Cond::Ult, aw[j], bw[j])
                        };
                        let c1 = self.b2w(c1);
                        carry = Some(match carry {
                            None => c1,
                            Some(c) => {
                                let c2 = if add {
                                    self.b.cmp(Cond::Ult, out, t)
                                } else {
                                    self.b.cmp(Cond::Ult, t, c)
                                };
                                let c2 = self.b2w(c2);
                                self.b.bin(Bin::Or, c1, c2)
                            }
                        });
                    }
                    r.push(out);
                }
                let last = r[n - 1];
                r[n - 1] = self.mask_top(last, w);
                r
            }
            Op::Var(_) => unreachable!("a loop makes its counter"),
            Op::Word(x, i) => {
                let iv = ws(self, i)[0];
                let p = self.spill(x);
                let k = self.c(3);
                let off = self.b.bin(Bin::Shl, iv, k);
                let p = self.b.bin(Bin::Add, p, off);
                vec![self.b.load(8, p, 0)]
            }
            Op::Udiv(a, b) | Op::Urem(a, b)
                if self
                    .f
                    .konst(b)
                    .is_some_and(|d| !d[0].is_power_of_two() && d[0] != 0) =>
            {
                let d = self.f.konst(b).expect("seen above")[0];
                let x = ws(self, a)[0];
                let q = self.quotient(x, w, d);
                if matches!(op, Op::Udiv(..)) {
                    return vec![q];
                }
                let d = self.c(d);
                let whole = self.b.bin(Bin::Mul, q, d);
                vec![self.b.bin(Bin::Sub, x, whole)]
            }
            Op::Udiv(a, b) | Op::Urem(a, b) => {
                let (x, y) = (ws(self, a)[0], ws(self, b)[0]);
                let q = self.b.bin(Bin::Udiv, x, y);
                if matches!(op, Op::Udiv(..)) {
                    return vec![q];
                }
                let whole = self.b.bin(Bin::Mul, q, y);
                let rest = self.b.bin(Bin::Sub, x, whole);
                let zero = self.c(0);
                let some = self.b.cmp(Cond::Ne, y, zero);
                vec![self.b.select(some, rest, zero)]
            }
            Op::Sdiv(a, b) | Op::Srem(a, b) | Op::Pow(a, b) => {
                let (mut x, mut y) = (ws(self, a)[0], ws(self, b)[0]);
                if matches!(op, Op::Sdiv(..) | Op::Srem(..)) {
                    x = self.sx(x, w);
                    y = self.sx(y, w);
                }
                let f = match op {
                    Op::Sdiv(..) => Symbol::Sdiv,
                    Op::Pow(..) => Symbol::Pow,
                    _ => Symbol::Srem,
                };
                let r = self.b.call(f, &[x, y], 8, true).unwrap();
                vec![self.mask_top(r, w)]
            }
            Op::Mul(a, b) if (2..=INLINE_MUL_WORDS).contains(&n) => {
                let (aw, bw) = (ws(self, a), ws(self, b));
                let mut r = self.long_mul(&aw[..n], &bw[..n]);
                r[n - 1] = self.mask_top(r[n - 1], w);
                r
            }
            Op::Mul(a, b) if n > 1 => {
                let (pa, pb) = (self.spill(a), self.spill(b));
                let d = self.b.slot(8 * n as u32);
                let d = self.b.addr(d);
                self.b
                    .call(Symbol::WideMul, &[d, pa, pb], 8 * n as u32, false);
                let mut r: Vec<Value> = (0..n as i32).map(|j| self.b.load(8, d, 8 * j)).collect();
                r[n - 1] = self.mask_top(r[n - 1], w);
                r
            }
            Op::Mul(a, b) => {
                let (aw, bw) = (ws(self, a), ws(self, b));
                let m = self.b.bin(Bin::Mul, aw[0], bw[0]);
                vec![self.mask_top(m, w)]
            }
            Op::Shl(x, a) | Op::Lshr(x, a) | Op::Ashr(x, a) => {
                debug_assert!(w <= 64 && self.f.w(a) <= 64);
                let xv = ws(self, x)[0];
                let amt = ws(self, a)[0];
                let zero = self.c(0);
                let r = match op {
                    Op::Shl(..) => {
                        let r = self.b.bin(Bin::Shl, xv, amt);
                        let r = self.mask_top(r, w);
                        let lim = self.c(w as u64);
                        let big = self.b.cmp(Cond::Uge, amt, lim);
                        self.b.select(big, zero, r)
                    }
                    Op::Lshr(..) => {
                        let r = self.b.bin(Bin::Shr, xv, amt);
                        let lim = self.c(w as u64);
                        let big = self.b.cmp(Cond::Uge, amt, lim);
                        self.b.select(big, zero, r)
                    }
                    _ => {
                        let xs = self.sx(xv, w);
                        let lim = self.c(63);
                        let big = self.b.cmp(Cond::Uge, amt, lim);
                        let a2 = self.b.select(big, lim, amt);
                        let r = self.b.bin(Bin::Sar, xs, a2);
                        self.mask_top(r, w)
                    }
                };
                vec![r]
            }
            Op::Eq(a, b) => {
                let (aw, bw) = (ws(self, a), ws(self, b));
                let r = if aw.len() == 1 {
                    self.b.cmp(Cond::Eq, aw[0], bw[0])
                } else {
                    let mut acc = self.b.bin(Bin::Xor, aw[0], bw[0]);
                    for j in 1..aw.len() {
                        let x = self.b.bin(Bin::Xor, aw[j], bw[j]);
                        acc = self.b.bin(Bin::Or, acc, x);
                    }
                    let z = self.c(0);
                    self.b.cmp(Cond::Eq, acc, z)
                };
                vec![self.b2w(r)]
            }
            Op::Ult(a, b) => {
                let (aw, bw) = (ws(self, a), ws(self, b));
                vec![self.ult(&aw, &bw)]
            }
            Op::Slt(a, b) => {
                let aw0 = self.f.w(a);
                let (mut aw, mut bw) = (ws(self, a), ws(self, b));
                let k = aw.len() - 1;
                aw[k] = self.sx(aw[k], aw0 % 64);
                bw[k] = self.sx(bw[k], aw0 % 64);
                let top = self.b.cmp(Cond::Slt, aw[k], bw[k]);
                let top = self.b2w(top);
                if k == 0 {
                    vec![top]
                } else {
                    let lower = self.ult(&aw[..k], &bw[..k]);
                    let e = self.b.cmp(Cond::Eq, aw[k], bw[k]);
                    let e = self.b2w(e);
                    let t = self.b.bin(Bin::And, e, lower);
                    vec![self.b.bin(Bin::Or, top, t)]
                }
            }
            Op::RedOr(a) | Op::RedAnd(a) | Op::RedXor(a) => {
                let aw0 = self.f.w(a);
                let aw = ws(self, a);
                let k = aw.len();
                let r = match op {
                    Op::RedOr(_) => {
                        let mut acc = aw[0];
                        for &x in &aw[1..] {
                            acc = self.b.bin(Bin::Or, acc, x);
                        }
                        let z = self.c(0);
                        let r = self.b.cmp(Cond::Ne, acc, z);
                        self.b2w(r)
                    }
                    Op::RedAnd(_) => {
                        let mut acc: Option<Value> = None;
                        for (j, &x) in aw.iter().enumerate() {
                            let m = if j + 1 == k { top_mask(aw0) } else { !0 };
                            let m = self.c(m);
                            let d = self.b.bin(Bin::Xor, x, m);
                            acc = Some(match acc {
                                None => d,
                                Some(a) => self.b.bin(Bin::Or, a, d),
                            });
                        }
                        let z = self.c(0);
                        let r = self.b.cmp(Cond::Eq, acc.unwrap(), z);
                        self.b2w(r)
                    }
                    _ => {
                        let mut acc = aw[0];
                        for &x in &aw[1..] {
                            acc = self.b.bin(Bin::Xor, acc, x);
                        }
                        acc = self.b.un(Un::Popcnt, acc);
                        let one = self.c(1);
                        self.b.bin(Bin::And, acc, one)
                    }
                };
                vec![r]
            }
            Op::Select(c, a, b) => {
                let cw = ws(self, c)[0];
                let (aw, bw) = (ws(self, a), ws(self, b));
                (0..n).map(|j| self.b.select(cw, aw[j], bw[j])).collect()
            }
        }
    }
}
