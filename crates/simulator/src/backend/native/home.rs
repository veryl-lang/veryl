//! Spilled values that need no slot: the simulator's buffers still hold them.
//!
//! A value loaded from a fixed place, or stored to one while in a register,
//! is read back from there instead, unless something may write the place
//! while the value lives.

use super::*;

pub fn enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("VERYL_NATIVE_HOME").as_deref() != Ok("0"))
}

/// Where a value can be read back: `base + disp`, zero-extended from `w`.
#[derive(Clone, Copy)]
pub struct Place {
    base: Value,
    disp: i32,
    w: i32,
    /// The store that put it there.
    from: Option<(Block, u32)>,
}

#[derive(Default)]
pub struct Homes {
    of: HashMap<Value, Vec<Place>>,
    /// Positions writing a lane at a fixed offset from a parameter.
    fixed: HashMap<(Value, i32), Vec<u32>>,
    /// Positions writing somewhere in a region.
    loose: Vec<(Region, Vec<u32>)>,
}

impl Compiler<'_> {
    pub(super) fn find_homes(&self, spilled: &HashSet<Value>) -> Homes {
        let f = self.f;
        let mut h = Homes::default();
        let mut passed: HashSet<Value> = HashSet::default();
        for &b in &self.blocks {
            for &i in &self.live[&b] {
                let p = self.pos[&i];
                match *f.op(i) {
                    Op::Load { bytes, signed, .. } => {
                        let v = f.result(i);
                        if spilled.contains(&v)
                            && !signed
                            && let (_, Some((base, disp, w))) = self.target(i, bytes as i32)
                        {
                            h.of.entry(v).or_default().push(Place {
                                base,
                                disp,
                                w,
                                from: None,
                            });
                        }
                    }
                    Op::Store { val, .. } => match self.target(i, self.store_width(i)) {
                        (_, Some((base, disp, w))) => {
                            for lane in sched::lanes_of(disp, w) {
                                h.fixed.entry((base, lane)).or_default().push(p);
                            }
                            let v = self.store_val(i, val);
                            if !self.rmw.contains_key(&i)
                                && !self.packs.contains_key(&i)
                                && spilled.contains(&v)
                                && self.kb(v) <= 8 * w as u32
                            {
                                h.of.entry(v).or_default().push(Place {
                                    base,
                                    disp,
                                    w,
                                    from: Some((b, p)),
                                });
                            }
                        }
                        (r, None) => match h.loose.iter_mut().find(|e| e.0 == r) {
                            Some(e) => e.1.push(p),
                            None => h.loose.push((r, vec![p])),
                        },
                    },
                    _ => {}
                }
                // The moves of an edge may overwrite the base first.
                passed.extend(self.edge_args(i));
            }
        }
        h.of.retain(|v, _| !passed.contains(v));
        h
    }

    /// The register and place to read the spilled `iv` back from.
    pub(super) fn home(&self, homes: &Homes, iv: &Interval) -> Option<Home> {
        let hit = |at: &[u32], skip: &dyn Fn(u32) -> bool| {
            iv.ranges.iter().any(|&(s, e)| {
                let k = at.partition_point(|&p| p < s);
                at[k..].iter().take_while(|&&p| p < e).any(|&p| !skip(p))
            })
        };
        homes.of.get(&iv.v)?.iter().find_map(|h| {
            // What the block did up to the store came before the value was
            // there; until then it must have a register.
            let skip = |p: u32| match h.from {
                Some((b, at)) => p <= at && p >= self.block_start[&b],
                None => false,
            };
            if let Some((b, at)) = h.from {
                let made = self.def_of(iv.v).and_then(|d| self.f.block_of(d));
                let held = self.split.get(&(iv.v, b));
                if made != Some(b)
                    || !self.split_def.contains_key(&iv.v)
                    || held.is_none_or(|&(_, e, _)| at >= e)
                {
                    return None;
                }
            }
            let Loc::Reg(r) = *self.loc.get(&h.base)? else {
                return None;
            };
            let base = &self.intervals[*self.interval_of.get(&h.base)?];
            let covered = iv.ranges.iter().all(|&(s, e)| {
                let k = base.ranges.partition_point(|r| r.0 <= s);
                k > 0 && e <= base.ranges[k - 1].1
            });
            let clobbered = hit(&self.call_pos, &skip)
                || homes.loose.iter().any(|(r, at)| {
                    let apart = match r {
                        Region::Param(p) => *p != h.base,
                        Region::Other => alias_split(),
                        Region::Number | Region::Unknown => false,
                    };
                    !apart && hit(at, &skip)
                })
                || sched::lanes_of(h.disp, h.w).any(|lane| {
                    homes
                        .fixed
                        .get(&(h.base, lane))
                        .is_some_and(|at| hit(at, &skip))
                });
            (covered && !clobbered).then_some(Home::Mem(r, h.disp, size(h.w as u8)))
        })
    }
}
