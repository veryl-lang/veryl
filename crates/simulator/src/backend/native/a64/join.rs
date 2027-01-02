//! Operations that one instruction does together: a shift with what uses it,
//! a shift with a mask, a product with a sum.

use super::*;

/// What an instruction does in place of its own operation.
#[derive(Clone, Copy, Debug)]
pub enum Join {
    /// Its second operand shifted by a constant.
    Shifted { x: Value, y: Value, by: Bin, k: u32 },
    /// Its second operand with all bits inverted.
    Inverted { x: Value, y: Value },
    /// `n` bits of `x` from `lo` on.
    Field { x: Value, lo: u32, n: u32 },
    /// The low `n` bits of `x`, moved up by `to`.
    Placed { x: Value, to: u32, n: u32 },
    /// The bits from `k` on of `low` with `high` above it.
    Across { high: Value, low: Value, k: u32 },
    /// `a + x * y`, or `a - x * y`.
    Product { a: Value, x: Value, y: Value },
}

impl Join {
    pub fn operands(self) -> SmallVec<Value, 4> {
        match self {
            Join::Shifted { x, y, .. } | Join::Inverted { x, y } => SmallVec::from([x, y]),
            Join::Field { x, .. } | Join::Placed { x, .. } => SmallVec::from([x]),
            Join::Across { high, low, .. } => SmallVec::from([high, low]),
            Join::Product { a, x, y } => SmallVec::from([a, x, y]),
        }
    }
}

/// How many bits the mask `m` keeps, when those are the lowest.
fn low_ones(m: u64) -> Option<u32> {
    (m != 0 && m & m.wrapping_add(1) == 0).then(|| m.trailing_ones())
}

impl Compiler<'_, Machine> {
    pub(super) fn join(&mut self) {
        let uses = self.use_counts();
        let mut joins = IdMap::default();
        let mut scaled = IdMap::default();
        for insts in self.live.values() {
            for &i in insts {
                if let Some(j) = self.join_of(i, &uses) {
                    joins.insert(i, j);
                } else if let Some(&(_, Some(x), _)) = self.addr.get(&i)
                    && let Some((Bin::Shl, z, k)) = self.shift_by(x, Ty::I64, &uses)
                    && k <= 4
                {
                    scaled.insert(i, (z, k));
                }
            }
        }
        for (i, &(z, k)) in scaled.iter() {
            let at = self.addr.get_mut(&i).expect("it was there");
            at.1 = Some(z);
            self.own.scale.insert(i, k);
        }
        self.own.joins = joins;
    }

    /// `v` as a shift by a constant that only one instruction reads.
    fn shift_by(&self, v: Value, t: Ty, uses: &IdMap<Value, u32>) -> Option<(Bin, Value, u32)> {
        let f = self.f;
        if uses.get(&v) != Some(&1) || self.consts.contains_key(&v) || f.ty(v) != t {
            return None;
        }
        let Op::Bin(op @ (Bin::Shl | Bin::Shr | Bin::Sar | Bin::Rotr), x, by) =
            *f.op(self.def_of(v)?)
        else {
            return None;
        };
        let k = (*self.consts.get(&self.rv(by))? & (t.bits() as u64 - 1)) as u32;
        let x = self.rv(x);
        (k > 0 && !self.consts.contains_key(&x)).then_some((op, x, k))
    }

    fn join_of(&self, i: Inst, uses: &IdMap<Value, u32>) -> Option<Join> {
        let f = self.f;
        let Op::Bin(op, x, y) = *f.op(i) else {
            return None;
        };
        let r = f.result(i);
        let t = f.ty(r);
        if !matches!(t, Ty::I64 | Ty::I32) || self.consts.contains_key(&r) {
            return None;
        }
        let bits = t.bits();
        let (x, y) = (self.rv(x), self.rv(y));
        let konst = |v: Value| self.consts.get(&v).copied();
        let once = |v: Value| uses.get(&v) == Some(&1) && konst(v).is_none();
        let made = |v: Value| self.def_of(v).filter(|_| once(v) && f.ty(v) == t);
        let commutes = matches!(op, Bin::And | Bin::Or | Bin::Xor | Bin::Add);
        match (op, konst(x), konst(y)) {
            (_, None, None) => {}
            (Bin::And, None, Some(m)) | (Bin::And, Some(m), None) => {
                let v = if konst(x).is_none() { x } else { y };
                let n = low_ones(m & t.mask())?;
                let (Bin::Shr, x, lo) = self.shift_by(v, t, uses)? else {
                    return None;
                };
                return (lo + n < bits).then_some(Join::Field { x, lo, n });
            }
            (Bin::Shl, None, Some(k)) => {
                let to = (k & (bits as u64 - 1)) as u32;
                let Op::Bin(Bin::And, p, q) = *f.op(made(x)?) else {
                    return None;
                };
                let (p, q) = (self.rv(p), self.rv(q));
                let (p, m) = match (konst(p), konst(q)) {
                    (None, Some(m)) => (p, m),
                    (Some(m), None) => (q, m),
                    _ => return None,
                };
                let n = low_ones(m & t.mask())?;
                return (to > 0 && to + n < bits).then_some(Join::Placed { x: p, to, n });
            }
            _ => return None,
        }
        if x == y {
            return None;
        }
        let sides = [(x, y), (y, x)];
        let sides = &sides[..1 + commutes as usize];
        if matches!(op, Bin::Or | Bin::Xor | Bin::Add)
            && let (Some(p), Some(q)) = (self.shift_by(x, t, uses), self.shift_by(y, t, uses))
        {
            for ((up, high, a), (down, low, b)) in [(p, q), (q, p)] {
                if (up, down) == (Bin::Shl, Bin::Shr) && a + b == bits {
                    return Some(Join::Across { high, low, k: b });
                }
            }
        }
        for &(x, y) in sides {
            let Some((by, y, k)) = self.shift_by(y, t, uses) else {
                continue;
            };
            let has = match op {
                Bin::And | Bin::Or | Bin::Xor => true,
                Bin::Add | Bin::Sub => by != Bin::Rotr,
                _ => false,
            };
            if has {
                return Some(Join::Shifted { x, y, by, k });
            }
        }
        for &(a, v) in sides {
            let Some(d) = made(v) else { continue };
            match (op, f.op(d)) {
                (Bin::Add | Bin::Sub, &Op::Bin(Bin::Mul, x, y)) => {
                    let (x, y) = (self.rv(x), self.rv(y));
                    if konst(x).is_none() && konst(y).is_none() {
                        return Some(Join::Product { a, x, y });
                    }
                }
                (Bin::And | Bin::Or | Bin::Xor, &Op::Un(Un::Not, y)) => {
                    let y = self.rv(y);
                    if konst(y).is_none() {
                        return Some(Join::Inverted { x: a, y });
                    }
                }
                (Bin::And | Bin::Or, &Op::Bin(Bin::Xor, p, q)) => {
                    let (p, q) = (self.rv(p), self.rv(q));
                    if konst(q) == Some(t.mask()) && konst(p).is_none() {
                        return Some(Join::Inverted { x: a, y: p });
                    }
                }
                _ => {}
            }
        }
        None
    }
}
