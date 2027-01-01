//! Addresses that several loads and stores reach their places from.
//!
//! The simulator's buffers are far larger than what an instruction reaches
//! past a base. Accesses out of reach share `base + offset` with others near
//! by, as a value like any other: the allocator gives it a register where it
//! can, and where it cannot the address is made again. `addr` keeps the
//! place as it was, so what may overlap is still told from there.

use super::*;

/// The distance from `base` of the anchor for `disp`, when the access of
/// `w` needs one.
pub fn anchor_of(w: W, disp: i32) -> Option<i32> {
    if in_reach(w, disp) {
        return None;
    }
    let bytes = match w {
        W::B1 => 1,
        W::B2 => 2,
        W::B4 => 4,
        W::B8 => 8,
    };
    // An offset that is no multiple of the width has only the short reach.
    let at = match disp % bytes {
        0 => disp & !0xfff,
        _ => disp.checked_add(256).map_or(disp & !0xff, |d| d & !0x1ff),
    };
    Some(at)
}

/// The places of a function's accesses that share an anchor.
struct Group {
    base: Value,
    at: i32,
    users: Vec<(Block, usize, Inst)>,
}

impl Compiler<'_, Machine> {
    /// The function with an instruction for every anchor worth sharing, in
    /// place in `live`; `None` where there is none.
    pub(super) fn make_anchors(&mut self) -> Option<Func> {
        let mut groups: Vec<Group> = Vec::new();
        let mut of: HashMap<(Value, i32), usize> = HashMap::default();
        for &b in &self.blocks {
            for (k, &i) in self.live[&b].iter().enumerate() {
                let Some(&(base, None, disp)) = self.addr.get(&i) else {
                    continue;
                };
                // Those have a register from the entry to their last use.
                let held = match self.f.def(base) {
                    Def::Param(at, n) => at == self.blocks[0] && n < 2,
                    Def::Inst(_) => false,
                };
                let w = size(self.f.op(i).width() as u8);
                let Some(at) = anchor_of(w, disp).filter(|_| held) else {
                    continue;
                };
                let g = *of.entry((base, at)).or_insert(groups.len());
                if g == groups.len() {
                    let users = Vec::new();
                    groups.push(Group { base, at, users });
                }
                groups[g].users.push((b, k, i));
            }
        }
        groups.retain(|g| g.users.len() > 1);
        if groups.is_empty() {
            return None;
        }
        let cfg = Cfg::new(self.f);
        let looped = self.in_loops(&cfg);
        let mut f = self.f.clone();
        let mut made: HashMap<Block, Vec<(usize, Inst)>> = HashMap::default();
        for g in &groups {
            // The nearest block before all of them that runs only once.
            let mut d = g.users[0].0;
            for &(b, ..) in &g.users {
                d = cfg.common(d, b);
            }
            while looped.contains(&d)
                && let Some(up) = cfg.idom(d)
            {
                d = up;
            }
            let insts = &self.live[&d];
            let first = g.users.iter().filter(|u| u.0 == d).map(|u| u.1).min();
            let k = first.unwrap_or_else(|| {
                // A compare stays next to the branch it is for.
                let end = insts.len() - 1;
                let test = end > 0 && matches!(self.f.op(insts[end - 1]), Op::Cmp(..));
                end - test as usize
            });
            let i = f.make(Op::Offset(g.base, g.at), Some(Ty::I64), d);
            made.entry(d).or_default().push((k, i));
            for u in &g.users {
                self.own.anchor.insert(u.2, (f.result(i), g.at));
            }
        }
        for (b, mut at) in made {
            at.sort_unstable();
            let old = std::mem::take(self.live.at(b));
            let mut at = at.into_iter().peekable();
            let mut new = Vec::with_capacity(old.len() + at.len());
            for (k, i) in old.into_iter().enumerate() {
                while let Some((_, a)) = at.next_if(|a| a.0 == k) {
                    new.push(a);
                }
                new.push(i);
            }
            self.live.insert(b, new);
        }
        Some(f)
    }

    /// The blocks some way leads back to.
    fn in_loops(&self, cfg: &Cfg) -> HashSet<Block> {
        let mut inside: HashSet<Block> = HashSet::default();
        for &b in &self.blocks {
            for e in self.f.edges_of(b) {
                if !cfg.dominates(e.to, b) {
                    continue;
                }
                let mut seen: HashSet<Block> = [e.to].into_iter().collect();
                let mut work = vec![b];
                while let Some(x) = work.pop() {
                    if seen.insert(x) {
                        work.extend(cfg.preds(x));
                    }
                }
                inside.extend(seen);
            }
        }
        inside
    }
}
