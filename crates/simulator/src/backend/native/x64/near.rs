//! Registers nothing else uses, holding addresses near those accessed next.
//!
//! An offset past a base takes four bytes in an instruction where it is over
//! 127, and most are: the simulator's buffers are large. From an address
//! nearby it takes one. Code this long runs as fast as its bytes come in.
//! What the allocator handed out stays as it is.

use super::pack::{Node, Tree};
use super::*;

/// `r` holds `base + at`.
#[derive(Clone, Copy, PartialEq)]
pub struct Near {
    base: Value,
    at: i32,
    r: R,
}

/// An offset some instruction accesses `base` at.
struct Place {
    pos: u32,
    base: Value,
    disp: i32,
}

#[derive(Default)]
pub struct Places {
    /// By position.
    all: Vec<Place>,
    /// The stretches of positions that only the current block leads to, with
    /// how often each is come by for each time that block is.
    ahead: Vec<(u32, u32, f32)>,
}

/// How many accesses, and how many blocks, to look ahead.
const PLACES: usize = 48;
const BLOCKS: usize = 16;

/// The bytes an address has to save to be worth another instruction.
const LEAST: f32 = 1.0;

fn short(disp: i32) -> bool {
    i8::try_from(disp).is_ok()
}

/// From `b` to `a`; what an offset cannot hold is far all the same.
fn apart(a: i32, b: i32) -> i32 {
    a.saturating_sub(b)
}

fn loads(t: &Tree, out: &mut Vec<(Value, i32)>) {
    match &t.node {
        Node::Load(base, disp) => out.push((*base, *disp)),
        Node::Shift(_, a, _) => loads(a, out),
        Node::Bit(_, a, b) | Node::Select(_, a, b) => {
            loads(a, out);
            loads(b, out);
        }
        Node::Const(_) | Node::Splat(_) | Node::Gather => {}
    }
}

impl Places {
    pub fn new(c: &Compiler<Machine>) -> Self {
        let mut all = Vec::new();
        let mut of = Vec::new();
        for b in &c.blocks {
            for i in &c.live[b] {
                if let Some(p) = c.own.packs.get(i) {
                    p.trees.iter().for_each(|t| loads(t, &mut of));
                }
                let taken = [&c.own.folded, &c.own.arm].map(|m| m.get(i));
                let own = (!c.absorbed.contains(i)).then_some(i);
                for l in taken.into_iter().chain([own]).flatten() {
                    of.extend(c.addr.get(l).map(|&(base, _, disp)| (base, disp)));
                }
                let pos = c.pos[i];
                all.extend(of.drain(..).map(|(base, disp)| Place { pos, base, disp }));
            }
        }
        let ahead = Vec::new();
        Self { all, ahead }
    }

    /// Looks ahead from the start of block `k`.
    fn enter(&mut self, c: &Compiler<Machine>, k: usize) {
        let runs = |b: Block| c.runs.map(|n| runs::of(n, b).max(1) as f32);
        let first = c.blocks[k];
        let mut within: SmallVec<Block, BLOCKS> = SmallVec::from([first]);
        self.ahead.clear();
        self.ahead
            .push((c.block_start[&first], c.block_end[&first], 1.0));
        for &b in c.blocks[k + 1..].iter().take(BLOCKS) {
            let from = c.preds.get(&b).map_or(&[][..], Vec::as_slice);
            if from.is_empty() || !from.iter().all(|p| within.contains(p)) {
                continue;
            }
            within.push(b);
            let often = match (runs(b), runs(first)) {
                (Some(n), Some(of)) => (n / of).min(1.0),
                _ => 1.0,
            };
            self.ahead.push((c.block_start[&b], c.block_end[&b], often));
        }
    }
}

impl Emitter<'_, '_> {
    /// Whether nothing else has `r` at `pos`, where an instruction reads,
    /// nor after it, where it writes.
    fn unused(&self, r: R, pos: u32) -> bool {
        let at = &self.c.busy[pos as usize..];
        (at[0] | at.get(1).copied().unwrap_or(0)) >> r.0 & 1 == 0
    }

    /// Drops what the values live at `pos` have taken over.
    pub(super) fn drop_near(&mut self, pos: u32) {
        let mut near = std::mem::take(&mut self.near);
        near.retain(|n| self.unused(n.r, pos));
        self.near = near;
    }

    pub(super) fn enter_near(&mut self, k: usize) {
        let b = self.c.blocks[k];
        let from = self.c.preds.get(&b).map_or(&[][..], Vec::as_slice);
        self.near = match from.split_first() {
            Some((p, rest)) => {
                let mut near = self.near_out.get(p).cloned().unwrap_or_default();
                near.retain(|n| {
                    rest.iter()
                        .all(|p| self.near_out.get(p).is_some_and(|o| o.contains(n)))
                });
                near
            }
            None => Vec::new(),
        };
        self.places.enter(self.c, k);
        self.drop_near(self.c.block_start[&b]);
    }

    /// `base + disp` for an access, from the closest register at hand.
    pub(super) fn place(&mut self, base: Value, disp: i32) -> Mem {
        let r = self.reg_of(base, S2);
        if short(disp) || r == S2 {
            return Mem::new(r, disp);
        }
        let pos = self.cur.1;
        let mut near = self.near.iter();
        if let Some(n) = near.find(|n| n.base == base && short(apart(disp, n.at))) {
            return Mem::new(n.r, disp - n.at);
        }
        let Some(n) = self.choose_near(base, disp, pos) else {
            return Mem::new(r, disp);
        };
        self.make_near(n, r);
        Mem::new(n.r, disp - n.at)
    }

    /// From one next to it, where that is shorter to reach.
    fn make_near(&mut self, n: Near, r: R) {
        let mut close = self.near.iter();
        let from = close.find(|o| o.base == n.base && short(apart(n.at, o.at)));
        let from = from.map_or(Mem::new(r, n.at), |o| Mem::new(o.r, n.at - o.at));
        self.a.lea(n.r, from);
        self.near.retain(|o| o.r != n.r);
        self.near.push(n);
    }

    /// The register and address that shorten the most code from `pos` on, if
    /// more than it takes to make it.
    fn choose_near(&self, base: Value, disp: i32, pos: u32) -> Option<Near> {
        let c = self.c;
        // The offsets near by, how often each counts, and the registers taken
        // on the way.
        let mut next: SmallVec<(i32, f32, u32), PLACES> = SmallVec::new();
        let mut of_others = SmallVec::<(Value, i32), PLACES>::new();
        let mut taken = 0;
        let mut k = self.places.all.partition_point(|p| p.pos < pos);
        let mut seen = 0;
        'ahead: for &(start, end, often) in &self.places.ahead {
            let mut at = start.max(pos);
            if at >= end {
                continue;
            }
            while self.places.all.get(k).is_some_and(|p| p.pos < at) {
                k += 1;
            }
            while let Some(p) = self.places.all.get(k).filter(|p| p.pos < end) {
                for x in at..=p.pos + 1 {
                    taken |= c.busy[x as usize];
                }
                at = p.pos;
                if p.base == base && apart(p.disp, disp).unsigned_abs() < 256 {
                    next.push((p.disp, often, taken));
                } else {
                    of_others.push((p.base, p.disp));
                }
                k += 1;
                seen += 1;
                if seen == PLACES {
                    break 'ahead;
                }
            }
            for x in at..end {
                taken |= c.busy[x as usize];
            }
        }
        let from = next
            .iter()
            .map(|p| p.0)
            .filter(|&s| s <= disp && apart(disp, s) < 256)
            .map(|s| {
                let within = next
                    .iter()
                    .filter(|p| (s..s.saturating_add(256)).contains(&p.0));
                (s, within.map(|p| p.1).sum::<f32>())
            })
            .max_by(|a, b| a.1.total_cmp(&b.1))?
            .0;
        let still_used = |n: &Near| {
            next.iter()
                .any(|p| n.base == base && short(apart(p.0, n.at)))
                || of_others
                    .iter()
                    .any(|&(b, d)| n.base == b && short(apart(d, n.at)))
        };
        let mut best: Option<(f32, R)> = None;
        for &r in &c.regs {
            if c.target.bases.contains(&r)
                || !self.unused(r, pos)
                || self.near.iter().any(|n| n.r == r && still_used(n))
            {
                continue;
            }
            // Bytes saved each time: a register past the first eight takes a
            // prefix, and one of them another byte.
            let each = match r {
                R12 => 1.4,
                r if r.0 >= 8 => 2.4,
                _ => 3.0,
            };
            let n: f32 = next
                .iter()
                .filter(|p| (from..from.saturating_add(256)).contains(&p.0) && p.2 >> r.0 & 1 == 0)
                .map(|p| p.1)
                .sum();
            let saved = n * each - 7.0;
            if saved >= LEAST && best.is_none_or(|b| saved > b.0) {
                best = Some((saved, r));
            }
        }
        let r = best?.1;
        let at = from.saturating_add(128);
        Some(Near { base, at, r })
    }
}
