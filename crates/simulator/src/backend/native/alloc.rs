//! Where every value lives: how long each is live, and the register or slot
//! it is given.
//!
//! Values are taken in the order they start, each to the first register free
//! wherever it is live. With none, it takes the one whose holders are used
//! least for the time they are live, if they are used less than it is; what
//! goes without gets a register within single blocks where one is free.

use super::*;

/// Where a value is live: half-open ranges, sorted and disjoint.  An
/// instruction at `p` reads at `p` and writes at `p + 1`, so an operand's
/// last use and the result can share a register.
pub struct Interval {
    pub v: Value,
    pub ranges: SmallVec<[(u32, u32); 2]>,
    /// The positions covered, less those between blocks.
    len: u32,
}

impl Interval {
    fn new(v: Value) -> Self {
        Self {
            v,
            ranges: SmallVec::new(),
            len: 0,
        }
    }

    /// Live over `[s, e)` too, which starts after its last range does.
    fn add(&mut self, s: u32, e: u32) {
        match self.ranges.last_mut() {
            // No instruction stands between the end of a block and the start
            // of the next.
            Some(l) if s <= l.1 + 1 => l.1 = e,
            _ => self.ranges.push((s, e)),
        }
        self.len += e - s;
    }

    /// Live from its last range on to `e`.
    fn reach(&mut self, e: u32) {
        let l = self.ranges.last_mut().expect("live somewhere");
        self.len += e.saturating_sub(l.1);
        l.1 = l.1.max(e);
    }

    fn start(&self) -> u32 {
        self.ranges[0].0
    }

    fn end(&self) -> u32 {
        self.ranges.last().expect("live somewhere").1
    }

    fn overlaps(&self, other: &Interval) -> bool {
        other.ranges.iter().any(|&(s, e)| {
            let k = self.ranges.partition_point(|r| r.1 <= s);
            self.ranges.get(k).is_some_and(|r| r.0 < e)
        })
    }

    /// The positions of `calls`, which is sorted, it is live both before and
    /// after.
    pub fn across<'c>(&self, calls: &'c [u32]) -> impl Iterator<Item = u32> + use<'c, '_> {
        self.ranges.iter().flat_map(move |&(s, e)| {
            let from = calls.partition_point(|&p| p < s);
            calls[from..]
                .iter()
                .copied()
                .take_while(move |&p| p + 1 < e)
        })
    }
}

/// The registers in use at each position, a bit each.
struct Busy(Vec<u32>);

impl Busy {
    fn over(&self, s: u32, e: u32) -> u32 {
        self.0[s as usize..e as usize].iter().fold(0, |a, b| a | b)
    }

    fn of(&self, iv: &Interval) -> u32 {
        iv.ranges.iter().fold(0, |a, &(s, e)| a | self.over(s, e))
    }

    fn take(&mut self, r: R, s: u32, e: u32) {
        for x in &mut self.0[s as usize..e as usize] {
            *x |= 1 << r.0;
        }
    }

    fn give(&mut self, r: R, iv: &Interval) {
        for &(s, e) in &iv.ranges {
            for x in &mut self.0[s as usize..e as usize] {
                *x &= !(1 << r.0);
            }
        }
    }
}

/// The intervals given a register, by the stretches of positions they are
/// live in.
struct Holders {
    of: Vec<Vec<u32>>,
    /// The search that last came upon each interval.
    met: Vec<u32>,
    searches: u32,
}

impl Holders {
    const STRETCH: u32 = 256;

    fn new(positions: usize, intervals: usize) -> Self {
        Self {
            of: vec![Vec::new(); positions / Self::STRETCH as usize + 1],
            met: vec![0; intervals],
            searches: 0,
        }
    }

    fn stretches(iv: &Interval) -> impl Iterator<Item = usize> {
        iv.ranges
            .iter()
            .flat_map(|&(s, e)| s / Self::STRETCH..=(e - 1) / Self::STRETCH)
            .map(|k| k as usize)
    }

    fn add(&mut self, k: usize, iv: &Interval) {
        for at in Self::stretches(iv) {
            let of = &mut self.of[at];
            if of.last() != Some(&(k as u32)) {
                of.push(k as u32);
            }
        }
    }

    /// Those that may be live where `iv` is, each once, some evicted since.
    fn near(&mut self, iv: &Interval) -> Vec<usize> {
        self.searches += 1;
        let mut out = Vec::new();
        for at in Self::stretches(iv) {
            for &k in &self.of[at] {
                if std::mem::replace(&mut self.met[k as usize], self.searches) != self.searches {
                    out.push(k as usize);
                }
            }
        }
        out
    }
}

fn is_free(mask: u32, r: R) -> bool {
    mask >> r.0 & 1 == 0
}

impl Compiler<'_> {
    /// Everything `i` reads, on its edges too.
    fn reads(&self, i: Inst) -> Operands {
        let mut us = self.uses(i);
        us.extend(self.edge_args(i));
        us
    }

    pub(super) fn analyze(&mut self) -> Result<(), String> {
        let f = self.f;
        let blocks = std::mem::take(&mut self.blocks);
        let live = std::mem::take(&mut self.live);
        let done = self.number(&blocks, &live);
        self.live = live;
        self.blocks = blocks;
        done?;
        self.fuse();

        // Liveness, value by value: from the blocks reading one before they
        // define it back to its definition.
        let late: Vec<Value> = match self.abi {
            Abi::Outer => Vec::new(),
            Abi::Cell => f.params(self.blocks[0])[2..].to_vec(),
        };
        let mut late_uses: Vec<Vec<(Block, u32)>> = vec![Vec::new(); late.len()];
        let mut reads: IdMap<Value, SmallVec<[Block; 4]>> = IdMap::default();
        let made_in = |v: Value| match f.def(v) {
            Def::Inst(d) => f.block_of(d),
            Def::Param(b, _) => Some(b),
        };
        for &b in &self.blocks {
            for &i in &self.live[&b] {
                for v in self.reads(i) {
                    if let Some(k) = late.iter().position(|&l| l == v) {
                        late_uses[k].push((b, self.pos[&i]));
                    }
                    if made_in(v) != Some(b) && !self.consts.contains_key(&v) {
                        let at = reads.at(v);
                        if at.last() != Some(&b) {
                            at.push(b);
                        }
                    }
                }
            }
            let t = *self.live[&b].last().ok_or("empty block")?;
            for e in f.op(t).edges() {
                self.preds.at(e.to).push(b);
            }
        }
        let mut live_in: IdMap<Block, Vec<Value>> = IdMap::default();
        let mut live_out: IdMap<Block, Vec<Value>> = IdMap::default();
        for (v, from) in reads.iter() {
            let home = made_in(v);
            let mut work = from.clone();
            while let Some(b) = work.pop() {
                let known = live_in.at(b);
                if known.last() == Some(&v) {
                    continue;
                }
                known.push(v);
                for &p in self.preds.get(&b).into_iter().flatten() {
                    let out = live_out.at(p);
                    if out.last() != Some(&v) {
                        out.push(v);
                    }
                    if home != Some(p) {
                        work.push(p);
                    }
                }
            }
        }

        // A parameter a cell reads from its caller's block is loaded at the
        // first point every use follows.
        let dt = late_uses
            .iter()
            .any(|us| !us.is_empty())
            .then(|| Cfg::new(f));
        let mut late_from: Vec<Option<(Block, u32)>> = vec![None; late.len()];
        for ((&v, us), from) in late.iter().zip(&late_uses).zip(&mut late_from) {
            let Some(&(first, _)) = us.first() else {
                continue;
            };
            let dt = dt.as_ref().expect("built for the uses");
            let mut d = first;
            for &(b, _) in us {
                while !dt.dominates(d, b) {
                    d = dt.idom(d).ok_or("unreachable use")?;
                }
            }
            let last = *self.live[&d].last().ok_or("empty block")?;
            let p = us.iter().filter(|u| u.0 == d).map(|u| u.1).min();
            let p = p.unwrap_or(self.pos[&last]);
            *from = Some((d, p));
            self.param_from.insert(v, p);
        }

        // Intervals: per block, from the block start (live in) or the
        // definition to the last use or the block end (live out).
        let mut of: IdMap<Value, Interval> = IdMap::default();
        let skip = |v: Value| self.consts.contains_key(&v) || self.fused.contains(&v);
        let late_at = |v: Value| late.iter().position(|&l| l == v);
        let start = |of: &mut IdMap<Value, Interval>, v: Value, s: u32| {
            if !skip(v) {
                of.or_insert_with(v, || Interval::new(v)).add(s, s + 1);
            }
        };
        for &b in &self.blocks {
            let bs = self.block_start[&b];
            let be = self.block_end[&b];
            // Such a parameter is live from where it is loaded, which only
            // the end of the block tells for all of it.
            let mut held: SmallVec<[Option<(u32, u32)>; 4]> = smallvec![None; late.len()];
            let live_in = live_in.get(&b).into_iter().flatten();
            for &v in f.params(b).iter().chain(live_in) {
                match late_at(v) {
                    Some(k) => held[k] = Some((bs, bs + 1)),
                    None => start(&mut of, v, bs),
                }
            }
            let mut reach = |of: &mut IdMap<Value, Interval>, v: Value, e: u32| {
                if let Some(k) = late_at(v) {
                    let at = held[k].as_mut().expect("live at the start");
                    at.1 = at.1.max(e);
                } else if !skip(v) {
                    of.get_mut(&v).expect("made before its use").reach(e);
                }
            };
            for &i in &self.live[&b] {
                let ip = self.pos[&i];
                for v in self.reads(i) {
                    reach(&mut of, v, ip + 1);
                }
                for &r in f.results(i) {
                    start(&mut of, r, ip + 1);
                }
                if f.op(i).is_call() {
                    self.call_pos.push(ip);
                }
            }
            for &v in live_out.get(&b).into_iter().flatten() {
                reach(&mut of, v, be + 1);
            }
            for ((&v, held), from) in late.iter().zip(held).zip(&late_from) {
                let (Some((s, e)), Some((d, p))) = (held, *from) else {
                    continue;
                };
                let (s, e) = if d == b {
                    (p, e.max(p + 1))
                } else if dt.as_ref().is_some_and(|t| t.dominates(d, b)) {
                    (s, e)
                } else {
                    continue;
                };
                of.or_insert_with(v, || Interval::new(v)).add(s, e);
            }
        }
        self.intervals = of
            .into_values()
            .filter(|iv| self.nuses.contains_key(&iv.v) || !self.is_param(iv.v))
            .collect();
        self.intervals
            .sort_unstable_by_key(|i| (i.start(), i.end(), i.v));
        for (v, &c) in self.consts.iter() {
            self.loc.insert(v, Loc::Const(c));
        }
        for v in self.fused.iter() {
            self.loc.insert(v, Loc::Flags);
        }
        Ok(())
    }

    /// Gives every instruction its position and counts the uses.
    fn number(&mut self, blocks: &[Block], live: &IdMap<Block, Vec<Inst>>) -> Result<(), String> {
        let f = self.f;
        let mut p = 0u32;
        for &b in blocks {
            self.block_start.insert(b, p);
            p += 2;
            for &i in &live[&b] {
                match self.target.isa {
                    Isa::X64 => self.check_x64(i)?,
                    Isa::A64 => self.check_a64(i)?,
                }
                self.pos.insert(i, p);
                p += 2;
                for v in self.uses(i) {
                    *self.nuses.at(v) += 1;
                }
                for e in f.op(i).edges() {
                    for &a in &e.args {
                        *self.nuses.at(self.rv(a)) += 2;
                    }
                }
                if let Op::Const(c) = *f.op(i) {
                    let r = f.result(i);
                    self.consts.insert(r, c & f.ty(r).mask());
                }
            }
            self.block_end.insert(b, p);
            p += 2;
        }
        Ok(())
    }

    /// A compare whose only use is the next instruction's condition rides
    /// the flags.
    fn fuse(&mut self) {
        let f = self.f;
        for &b in &self.blocks {
            for w in self.live[&b].windows(2) {
                if !matches!(f.op(w[0]), Op::Cmp(..)) {
                    continue;
                }
                let r = f.result(w[0]);
                if self.nuses.get(&r) != Some(&1) || self.consts.contains_key(&r) {
                    continue;
                }
                let consumer = match *f.op(w[1]) {
                    Op::Br(..) => self.cond_of(w[1]) == r,
                    Op::Select(_, x, y) => {
                        self.cond_of(w[1]) == r && self.rv(x) != r && self.rv(y) != r
                    }
                    _ => false,
                };
                if consumer {
                    self.fused.insert(r);
                }
            }
        }
    }

    /// The register a parameter arrives in, if it is one handed out.
    fn arrives_in(&self, v: Value) -> Option<R> {
        let Def::Param(b, n) = self.f.def(v) else {
            return None;
        };
        if b != self.blocks[0] {
            return None;
        }
        match self.abi {
            Abi::Outer => self.target.args.get(n).copied(),
            Abi::Cell => self.target.bases.get(n).copied(),
        }
        .filter(|r| self.regs.contains(r))
    }

    /// The parameter's place in the block of a cell's caller, as a slot
    /// number past every spill slot.
    pub(super) fn param_slot(&self, v: Value) -> Option<i32> {
        match self.f.def(v) {
            Def::Param(b, n) if b == self.blocks[0] && self.abi == Abi::Cell => {
                Some(PARAM_SLOTS + cell::param_at(n))
            }
            _ => None,
        }
    }

    /// How much a value is worth a register: its uses for the time it is
    /// live.
    fn weight(&self, iv: &Interval) -> f64 {
        let uses = *self.nuses.get(&iv.v).unwrap_or(&0) as f64 + 1.0;
        // The buffers' base pointers live throughout, so their density is
        // low, but every reload of one comes on top of an access.
        if uses > 2.0 && self.is_param(iv.v) && !self.param_from.contains_key(&iv.v) {
            return f64::MAX;
        }
        uses / (iv.len as f64 + 2.0)
    }

    pub(super) fn allocate(&mut self) {
        let f = self.f;
        self.leaf = self.call_pos.is_empty();
        self.regs = match self.abi {
            Abi::Outer => self.target.alloc.to_vec(),
            Abi::Cell => self.target.alloc_cell.to_vec(),
        };
        if self.leaf
            && let Some(frame) = self.target.frame
        {
            let first = self.target.callee_saved[0];
            let at = self.regs.iter().position(|&r| r == first).unwrap();
            self.regs.insert(at + 1, frame);
        }
        let n = self.intervals.len();
        self.interval_of = (0..n).map(|k| (self.intervals[k].v, k)).collect();
        let mut assigned: Vec<Option<R>> = vec![None; n];
        let last = self.blocks.last().map_or(0, |b| self.block_end[b]);
        let mut busy = Busy(vec![0; last as usize + 2]);
        let mut holders = Holders::new(busy.0.len(), n);
        for idx in 0..n {
            let iv = &self.intervals[idx];
            let v = iv.v;
            let start = iv.start();
            let want_callee = iv.across(&self.call_pos).next().is_some();
            // The registers of the operands the defining instruction reads
            // last, so the result can take one over.
            let hints: SmallVec<[R; 4]> = match f.def(v) {
                Def::Inst(di) if self.pos.get(&di).map(|p| p + 1) == Some(start) => self
                    .uses(di)
                    .iter()
                    .filter_map(|o| self.interval_of.get(o).and_then(|&k| assigned[k]))
                    // A cell has to put these back.
                    .filter(|r| self.abi != Abi::Cell || !self.target.bases.contains(r))
                    .collect(),
                _ if !want_callee => self.arrives_in(v).into_iter().collect(),
                _ => SmallVec::new(),
            };
            let taken = busy.of(iv);
            let better = |r: &&R| {
                if want_callee {
                    self.target.callee_saved.contains(r)
                } else {
                    self.target.caller_saved.contains(r) && self.abi == Abi::Outer
                }
            };
            let mut pick = hints
                .iter()
                .chain(self.regs.iter().filter(better))
                .chain(&self.regs)
                .copied()
                .find(|&r| is_free(taken, r));
            if pick.is_none() {
                // Evict from the register whose holders weigh least, if they
                // weigh less than this value.
                let mut near = holders.near(iv);
                near.retain(|&k| assigned[k].is_some() && self.intervals[k].overlaps(iv));
                let mut held = [0.0; 32];
                for &k in &near {
                    let r = assigned[k].expect("kept above");
                    held[r.0 as usize] += self.weight(&self.intervals[k]);
                }
                let least = self
                    .regs
                    .iter()
                    .copied()
                    .min_by(|a, b| held[a.0 as usize].total_cmp(&held[b.0 as usize]))
                    .expect("registers to hand out");
                if held[least.0 as usize] < self.weight(iv) {
                    for k in near {
                        if assigned[k] == Some(least) {
                            assigned[k] = None;
                            busy.give(least, &self.intervals[k]);
                        }
                    }
                    pick = Some(least);
                }
            }
            if let Some(r) = pick {
                assigned[idx] = Some(r);
                holders.add(idx, iv);
                for &(s, e) in &iv.ranges {
                    busy.take(r, s, e);
                }
            }
        }
        let mut spilled: Vec<usize> = Vec::new();
        for (idx, r) in assigned.iter().enumerate() {
            let v = self.intervals[idx].v;
            match *r {
                Some(r) => {
                    self.note_used(r);
                    self.loc.insert(v, Loc::Reg(r));
                }
                None => {
                    spilled.push(idx);
                    self.loc.insert(v, Loc::Stack(0));
                }
            }
        }
        if !spilled.is_empty() {
            self.split_spilled(&mut busy);
        }
        if cfg!(debug_assertions) {
            self.check(&assigned, busy.0.len());
        }
        if self.abi == Abi::Cell {
            for (n, r) in self.target.bases.into_iter().enumerate() {
                let own = f.params(self.blocks[0])[n];
                let lent = self.split.values().any(|s| s.2 == r)
                    || (0..self.intervals.len())
                        .any(|k| assigned[k] == Some(r) && self.intervals[k].v != own);
                let kept = self.leaf || self.target.callee_saved.contains(&r);
                if lent || !kept {
                    self.restore.push(r);
                }
            }
        }
        if !spilled.is_empty() {
            self.give_slots(&spilled);
        }
        self.used_callee.sort();
    }

    /// No register holds two values at once.
    fn check(&self, assigned: &[Option<R>], positions: usize) {
        let mut busy = Busy(vec![0; positions]);
        let mut take = |r: R, s: u32, e: u32| {
            assert!(is_free(busy.over(s, e), r), "{r:?} taken twice in {s}..{e}");
            busy.take(r, s, e);
        };
        for (iv, r) in self.intervals.iter().zip(assigned) {
            for &(s, e) in r.iter().flat_map(|_| &iv.ranges) {
                take(r.expect("has one"), s, e);
            }
        }
        for (&(v, _), &(s, e, r)) in &self.split {
            take(r, s + self.split_def.contains_key(&v) as u32, e);
        }
    }

    /// A slot holds its value from the definition to the last use, so values
    /// whose intervals do not overlap share one.
    fn give_slots(&mut self, spilled: &[usize]) {
        let homes = home::enabled().then(|| {
            let vs = spilled.iter().map(|&k| self.intervals[k].v).collect();
            self.find_homes(&vs)
        });
        let mut slots: Vec<std::collections::BTreeMap<u32, u32>> = Vec::new();
        for &idx in spilled {
            let iv = &self.intervals[idx];
            let v = iv.v;
            if let Some(s) = self.param_slot(v) {
                self.loc.insert(v, Loc::Stack(s));
                continue;
            }
            if let Some(d) = self.def_of(v)
                && let Op::Offset(base, k) = *self.f.op(d)
            {
                self.loc
                    .insert(v, Loc::Stack(HOME_SLOTS + self.homes.len() as i32));
                self.homes.push(Home::Offset(base, k));
                continue;
            }
            if let Some(h) = homes.as_ref().and_then(|h| self.home(h, iv)) {
                self.loc
                    .insert(v, Loc::Stack(HOME_SLOTS + self.homes.len() as i32));
                self.homes.push(h);
                continue;
            }
            let fits = |m: &std::collections::BTreeMap<u32, u32>| {
                iv.ranges
                    .iter()
                    .all(|&(s, e)| m.range(..e).next_back().is_none_or(|(_, &oe)| oe <= s))
            };
            let k = slots.iter().position(fits).unwrap_or(slots.len());
            if k == slots.len() {
                slots.push(Default::default());
            }
            slots[k].extend(iv.ranges.iter().copied());
            self.slot_of.insert(v, k as i32);
            self.loc.insert(v, Loc::Stack(k as i32));
        }
        self.spill_slots = slots.len() as i32;
    }

    /// A register of the outer caller's to save, once.
    fn note_used(&mut self, r: R) {
        if self.abi == Abi::Outer
            && (Some(r) == self.target.frame || self.target.callee_saved.contains(&r))
            && !self.used_callee.contains(&r)
        {
            self.used_callee.push(r);
        }
    }

    /// Gives a spilled value a register free across its uses within a
    /// block, so it is reloaded once there instead of at every use.
    fn split_spilled(&mut self, busy: &mut Busy) {
        let on_stack = |c: &Self, v: Value| matches!(c.loc.get(&v), Some(Loc::Stack(_)));
        let total = self.use_counts();
        for &b in &self.blocks.clone() {
            // The uses here of each such value, and where one is made here.
            let mut uses: Vec<(Value, u32)> = Vec::new();
            let mut defs: Vec<(Value, u32)> = Vec::new();
            for &i in &self.live[&b] {
                let ip = self.pos[&i];
                defs.extend(
                    self.f
                        .results(i)
                        .iter()
                        .filter(|&&r| on_stack(self, r))
                        .map(|&r| (r, ip)),
                );
                let us = self.reads(i).into_iter();
                uses.extend(us.filter(|&v| on_stack(self, v)).map(|v| (v, ip)));
            }
            uses.sort_unstable();
            defs.sort_unstable();
            let def_of = |v: Value| {
                let k = defs.binary_search_by_key(&v, |d| d.0).ok()?;
                Some(defs[k].1)
            };
            // A value defined here is split from its definition through as
            // many of its uses here as a register stays free for: it is
            // written to the register, and to the slot only if it is read
            // past them.  Another value is split only across all its uses
            // here, when there are several.
            let mut span: Vec<&[(Value, u32)]> = uses
                .chunk_by(|a, b| a.0 == b.0)
                .filter(|us| us.len() >= 2 || def_of(us[0].0).is_some())
                .collect();
            span.sort_by_key(|us| (std::cmp::Reverse(us.len()), us[0].1, us[0].0));
            for us in span {
                let v = us[0].0;
                let def = def_of(v);
                // The result is written after the operands are read.
                let (s, from) = match def {
                    Some(d) => (d, d + 1),
                    None => (us[0].1, us[0].1),
                };
                let found = (0..us.len())
                    .rev()
                    .filter(|&j| j + 1 == us.len() || us[j + 1].1 != us[j].1)
                    .take(if def.is_some() { usize::MAX } else { 1 })
                    .find_map(|j| {
                        let (last, e) = (us[j].1, us[j].1 + 1);
                        let k = self.call_pos.partition_point(|&c| c < s);
                        let across_call = self.call_pos.get(k).is_some_and(|&c| c < last);
                        let taken = busy.over(from, e);
                        self.regs
                            .iter()
                            .copied()
                            .filter(|r| !across_call || self.target.callee_saved.contains(r))
                            .find(|&r| is_free(taken, r))
                            .map(|r| (r, e, j + 1))
                    });
                let Some((r, e, n)) = found else {
                    continue;
                };
                busy.take(r, from, e);
                if def.is_some() {
                    self.split_def
                        .insert(v, total.get(&v).copied().unwrap_or(0) > n as u32);
                }
                self.note_used(r);
                self.split.insert((v, b), (s, e, r));
            }
        }
    }
}
