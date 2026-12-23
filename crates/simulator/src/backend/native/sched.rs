//! Reorders each block so that a value is made just before its first use.
//!
//! The effects (stores, calls, the terminator) keep their order, and what
//! each one needs is made in front of it, the operand taking most registers
//! first. A load waits like any other value, but no longer than the first
//! effect that may write what it reads.

use super::*;

pub fn enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("VERYL_NATIVE_SCHED").as_deref() != Ok("0"))
}

/// The loads not made yet, by what may write them.
#[derive(Default)]
struct Pending {
    /// At a fixed offset from an entry parameter, by eight-byte lane.
    fixed: HashMap<Value, HashMap<i32, Vec<Inst>>>,
    /// Elsewhere, by region: a handful of regions at most.
    loose: Vec<(Region, Vec<Inst>)>,
}

impl Pending {
    fn add_loose(&mut self, r: Region, i: Inst) {
        match self.loose.iter_mut().find(|e| e.0 == r) {
            Some(e) => e.1.push(i),
            None => self.loose.push((r, vec![i])),
        }
    }

    /// Takes the loads a write may reach: `at` is its base and byte range
    /// when fixed, `region` where it lands.
    fn hit(&mut self, region: Region, at: Option<(Value, i32, i32)>) -> Vec<Inst> {
        let mut out = Vec::new();
        for (r, loads) in &mut self.loose {
            let apart = match (region, *r) {
                (Region::Param(p), Region::Param(q)) => p != q,
                (Region::Other, Region::Param(_)) | (Region::Param(_), Region::Other) => {
                    alias_split()
                }
                _ => false,
            };
            if !apart {
                out.append(loads);
            }
        }
        for (&base, lanes) in &mut self.fixed {
            let apart = match region {
                Region::Param(p) => p != base,
                Region::Other => alias_split(),
                Region::Number | Region::Unknown => false,
            };
            if apart {
                continue;
            }
            match at {
                Some((_, o, w)) => {
                    for lane in lanes_of(o, w) {
                        out.extend(lanes.remove(&lane).unwrap_or_default());
                    }
                }
                None => out.extend(lanes.drain().flat_map(|(_, v)| v)),
            }
        }
        out.sort_unstable();
        out.dedup();
        out
    }
}

pub(super) fn lanes_of(o: i32, w: i32) -> std::ops::RangeInclusive<i32> {
    (o >> 3)..=((o as i64 + w as i64 - 1) >> 3) as i32
}

impl Compiler<'_> {
    pub(super) fn schedule(&mut self) {
        let uses = self.use_counts();
        for b in self.blocks.clone() {
            let order = self.schedule_block(&self.live[&b], &uses);
            debug_assert_eq!(order.len(), self.live[&b].len());
            self.live.insert(b, order);
        }
    }

    /// Where a load or store goes, and its base and byte range when fixed.
    pub(super) fn target(&self, i: Inst, w: i32) -> (Region, Option<(Value, i32, i32)>) {
        let Some(&(base, idx, disp)) = self.addr.get(&i) else {
            return (Region::Unknown, None);
        };
        match idx {
            None if self.is_param(base) => (Region::Param(base), Some((base, disp, w))),
            None => (self.region(base), None),
            Some(x) => match (self.region(base), self.region(x)) {
                (r, Region::Number) | (Region::Number, r) => (r, None),
                _ => (Region::Unknown, None),
            },
        }
    }

    fn schedule_block(&self, insts: &[Inst], uses: &IdMap<Value, u32>) -> Vec<Inst> {
        let f = self.f;
        let at: HashMap<Inst, usize> = insts.iter().enumerate().map(|(k, &i)| (i, k)).collect();
        // What each instruction reads that this block makes, in the order to
        // make it: a test read off the flags stays next to its user, its own
        // operands taking their turn among the others.
        let mut need: Vec<u32> = Vec::with_capacity(insts.len());
        let mut operands: Vec<Vec<usize>> = Vec::with_capacity(insts.len());
        for (k, &i) in insts.iter().enumerate() {
            let local = |v: Value| {
                self.def_of(v)
                    .and_then(|d| at.get(&d).copied())
                    .filter(|_| !self.consts.contains_key(&v))
            };
            let mut us = self.uses(i);
            us.extend(self.edge_args(i));
            let test = match f.op(i) {
                Op::Br(..) | Op::Select(..) if !self.tests.contains_key(&i) => {
                    let c = self.cond_of(i);
                    local(c).filter(|&d| {
                        uses.get(&c) == Some(&1)
                            && (matches!(f.op(insts[d]), Op::Cmp(..))
                                || self.leaves_flags(insts[d], c))
                    })
                }
                _ => None,
            };
            let mut ks: Vec<usize> = us.into_iter().filter_map(local).collect();
            if let Some(d) = test {
                ks.retain(|&x| x != d);
                ks.extend(operands[d].iter().copied());
            }
            ks.sort_unstable();
            ks.dedup();
            ks.sort_by_key(|&x| std::cmp::Reverse(need[x]));
            let n = ks
                .iter()
                .enumerate()
                .map(|(held, &x)| need[x] + held as u32)
                .max()
                .unwrap_or(0);
            need.push(n.max(1));
            ks.extend(test);
            debug_assert!(ks.iter().all(|&x| x < k));
            operands.push(ks);
        }

        let mut out: Vec<Inst> = Vec::with_capacity(insts.len());
        let mut done = vec![false; insts.len()];
        let make = |root: usize, done: &mut Vec<bool>, out: &mut Vec<Inst>| {
            let mut stack = vec![(root, 0usize)];
            while let Some((k, n)) = stack.pop() {
                if done[k] {
                    continue;
                }
                match operands[k].get(n) {
                    Some(&x) => {
                        stack.push((k, n + 1));
                        stack.push((x, 0));
                    }
                    None => {
                        done[k] = true;
                        out.push(insts[k]);
                    }
                }
            }
        };
        let mut pending = Pending::default();
        for (k, &i) in insts.iter().enumerate() {
            let hit = match *f.op(i) {
                Op::Load { bytes, .. } => {
                    match self.target(i, bytes as i32) {
                        (_, Some((base, o, w))) => {
                            let lanes = pending.fixed.entry(base).or_default();
                            for lane in lanes_of(o, w) {
                                lanes.entry(lane).or_default().push(i);
                            }
                        }
                        (r, None) => pending.add_loose(r, i),
                    }
                    continue;
                }
                Op::Store { .. } => {
                    let (r, fixed) = self.target(i, self.store_width(i));
                    pending.hit(r, fixed)
                }
                Op::Call(_) => pending.hit(Region::Unknown, None),
                _ if k + 1 == insts.len() => {
                    // What only other blocks read, then the terminator with
                    // its own operands.
                    let mut own = vec![k];
                    let mut mine = vec![false; insts.len()];
                    while let Some(x) = own.pop() {
                        if !std::mem::replace(&mut mine[x], true) {
                            own.extend(operands[x].iter().copied());
                        }
                    }
                    for (x, mine) in mine.into_iter().enumerate().take(k) {
                        if !mine {
                            make(x, &mut done, &mut out);
                        }
                    }
                    make(k, &mut done, &mut out);
                    break;
                }
                _ => continue,
            };
            // The effect's own operands first: they may take these loads.
            for &x in &operands[k] {
                make(x, &mut done, &mut out);
            }
            for l in hit {
                make(at[&l], &mut done, &mut out);
            }
            make(k, &mut done, &mut out);
        }
        out
    }
}
