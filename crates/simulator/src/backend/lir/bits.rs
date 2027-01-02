//! Bits computed one by one and then put side by side, as a loop over the
//! bits of a word does, computed as whole words instead. Lanes wider than a
//! bit, such as the bytes a mask chooses, go the same way.

use super::{Func, Item, Op, V, eval};
use crate::HashMap;

/// A concatenation of fewer lanes of one width is left alone.
const LEAST: usize = 4;
/// How deep the lanes are followed, and how often per concatenation.
const DEPTH: usize = 24;
const STEPS: usize = 400;

/// What a lane does, once the ways of writing it are made alike.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Kind {
    And,
    Or,
    Xor,
    Not,
    Select,
}

struct Pass<'a> {
    f: &'a mut Func,
    /// Per value, how many live ones and writes take it.
    uses: Vec<u32>,
    seen: HashMap<Vec<V>, V>,
    steps: usize,
}

impl Func {
    /// Needs every value in the body to be live.
    pub(super) fn bits_to_words(&mut self) {
        let wide = |it: &Item| match it {
            Item::Def(v) => match self.op(*v) {
                Op::Cat(p) => p.len() >= LEAST,
                Op::And(..) => self.coded(*v).is_some(),
                _ => false,
            },
            _ => false,
        };
        if !self.body.iter().any(wide) {
            return;
        }
        let mut uses = vec![0; self.vals.len()];
        let mut ored = vec![false; self.vals.len()];
        for it in &self.body {
            match *it {
                Item::Def(v) => {
                    for a in self.op(v).args() {
                        uses[a as usize] += 1;
                        ored[a as usize] = matches!(self.op(v), Op::Or(..));
                    }
                }
                Item::Write(_, v) => uses[v as usize] += 1,
                _ => {}
            }
        }
        let old = std::mem::take(&mut self.body);
        // Only what the new body has already made may be found again.
        self.gvn.clear();
        let mut p = Pass {
            f: self,
            uses,
            seen: HashMap::default(),
            steps: 0,
        };
        let mut changed = false;
        for it in old {
            if let Item::Def(v) = it {
                let op = p.f.op(v).clone();
                if let Op::Cat(parts) = &op
                    && parts.len() >= LEAST
                {
                    changed |= p.concatenation(v, parts);
                }
                // The end of a chain takes in the rest of it.
                if matches!(op, Op::Or(..)) && !(ored[v as usize] && p.uses[v as usize] == 1) {
                    changed |= p.encoder(v);
                }
                let op = p.f.op(v).clone();
                if !matches!(op, Op::Read(_) | Op::Load(..)) {
                    let w = p.f.w(v);
                    p.f.gvn.insert((op, w), v);
                }
            }
            p.f.body.push(it);
        }
        self.dce();
        if changed {
            self.renumber();
        }
    }

    /// The bit and the constant of a `v` that is the constant where the bit is
    /// set, else zero.
    fn coded(&self, v: V) -> Option<(V, u64)> {
        let bit = |v: V| match *self.op(v) {
            Op::Sext(c) if self.w(c) == 1 => Some(c),
            _ => None,
        };
        let (c, k) = match *self.op(v) {
            Op::And(a, b) => match (bit(a), bit(b)) {
                (Some(c), _) if self.konst(b).is_some() => (c, b),
                (_, Some(c)) if self.konst(a).is_some() => (c, a),
                _ => return None,
            },
            _ => return None,
        };
        (self.w(v) <= 64).then(|| (c, self.konst(k).unwrap()[0]))
    }

    /// Numbers the values in the order of the body, which holds all the live
    /// ones.
    fn renumber(&mut self) {
        let mut to: Vec<Option<V>> = vec![None; self.vals.len()];
        let (mut vals, mut kz) = (Vec::new(), Vec::new());
        for it in &mut self.body {
            match it {
                Item::Def(v) => {
                    let mut inst = self.vals[*v as usize].clone();
                    inst.op.each_arg(|a| *a = to[*a as usize].unwrap());
                    kz.push(std::mem::take(&mut self.kz[*v as usize]));
                    to[*v as usize] = Some(vals.len() as V);
                    *v = vals.len() as V;
                    vals.push(inst);
                }
                Item::Write(_, v) => *v = to[*v as usize].unwrap(),
                _ => {}
            }
        }
        self.vals = vals;
        self.kz = kz;
        self.gvn.clear();
        self.mem = Default::default();
        for (c, all) in &mut self.groups {
            all.retain(|x| to[x.0 as usize].is_some());
            for (v, t, e) in all.iter_mut() {
                for x in [v, t, e] {
                    *x = to[*x as usize].unwrap();
                }
            }
            if !all.is_empty() {
                *c = to[*c as usize].unwrap();
            }
        }
        let of = std::mem::take(&mut self.group_of);
        self.group_of = of
            .into_iter()
            .filter_map(|(v, g)| Some((to[v as usize]?, g)))
            .collect();
    }
}

impl Pass<'_> {
    /// About how many instructions `v` takes, its operands aside.
    fn cost(&self, v: V) -> i64 {
        let n = eval::nw(self.f.w(v)) as i64;
        match self.f.op(v) {
            Op::Const(_) | Op::Read(_) | Op::Zext(_) => 0,
            Op::Cat(p) => 2 * self.runs(p).len() as i64,
            Op::RedAnd(_) | Op::Eq(..) | Op::Ult(..) | Op::Slt(..) => 2 * n,
            Op::Shl(..) | Op::Lshr(..) | Op::Ashr(..) => 3 * n,
            Op::Select(..) => 2 * n,
            _ => n,
        }
    }

    /// Counts one more use of `v`, and returns the cost of what that makes
    /// live.
    fn hold(&mut self, v: V) -> i64 {
        let mut cost = 0;
        let mut stack = vec![v];
        self.uses.resize(self.f.vals.len(), 0);
        while let Some(v) = stack.pop() {
            self.uses[v as usize] += 1;
            if self.uses[v as usize] == 1 {
                cost += self.cost(v);
                stack.extend(self.f.op(v).args());
            }
        }
        cost
    }

    /// The opposite of `hold`.
    fn release(&mut self, v: V) -> i64 {
        let mut cost = 0;
        let mut stack = vec![v];
        while let Some(v) = stack.pop() {
            self.uses[v as usize] -= 1;
            if self.uses[v as usize] == 0 {
                cost += self.cost(v);
                stack.extend(self.f.op(v).args());
            }
        }
        cost
    }

    /// Computes the lanes among `parts` of `v` as words where that is
    /// cheaper.
    fn concatenation(&mut self, v: V, parts: &[V]) -> bool {
        let mut now = Vec::with_capacity(parts.len());
        let mut changed = false;
        for lanes in parts
            .chunk_by(|&a, &b| self.f.w(a) == self.f.w(b))
            .map(<[V]>::to_vec)
            .collect::<Vec<_>>()
        {
            let w = self.f.w(lanes[0]);
            let made = |p: &&V| !matches!(self.f.op(**p), Op::Extract(..) | Op::Const(_));
            if lanes.len() < LEAST || w > 64 || lanes.iter().filter(made).count() < LEAST - 1 {
                now.extend(lanes);
                continue;
            }
            self.steps = 0;
            let x = self.lanes(&lanes, w, 0);
            // As a part, `x` takes what placing one does.
            let added = self.hold(x) + 2;
            let before = 2 * self.runs(&lanes).len() as i64;
            let freed: i64 = lanes.iter().map(|&a| self.release(a)).sum();
            if before + freed > added + 1 {
                changed = true;
                now.push(x);
            } else {
                for &a in &lanes {
                    self.hold(a);
                }
                self.release(x);
                now.extend(lanes);
            }
        }
        if changed {
            let new = self.f.cat(&now);
            self.take_over(v, new);
            for a in now {
                self.release(a);
            }
        }
        changed
    }

    /// Has `v` be `new`, whose operands it then uses.
    fn take_over(&mut self, v: V, new: V) {
        let op = match self.f.op(new) {
            // Storage may have changed since.
            Op::Read(_) | Op::Load(..) => Op::Zext(new),
            op => op.clone(),
        };
        for a in op.args() {
            self.hold(a);
        }
        self.f.vals[v as usize].op = op;
    }

    /// Has `v` take over the operation of `new`, which computes the same,
    /// where that is cheaper.
    fn replace(&mut self, v: V, new: V) -> bool {
        let added = self.hold(new);
        let before = self.cost(v);
        let args = self.f.op(v).args();
        let freed: i64 = args.iter().map(|&a| self.release(a)).sum();
        let better = new != v && before + freed > added + 1;
        if better {
            self.take_over(v, new);
        } else {
            for a in args {
                self.hold(a);
            }
        }
        self.release(new);
        better
    }

    /// Computes each bit of a number chosen by many bits from all of those at
    /// once, instead of merging one constant after another.
    fn encoder(&mut self, v: V) -> bool {
        let w = self.f.w(v);
        let (mut coded, mut rest) = (Vec::new(), Vec::new());
        let mut stack = vec![v];
        while let Some(x) = stack.pop() {
            match *self.f.op(x) {
                Op::Or(a, b) if x == v || self.uses[x as usize] == 1 => stack.extend([a, b]),
                _ => match self.f.coded(x) {
                    Some(c) => coded.push(c),
                    None => rest.push(x),
                },
            }
        }
        if coded.len() < LEAST {
            return false;
        }
        coded.sort_unstable_by_key(|&(c, _)| self.field(c));
        let bits: Vec<V> = coded.iter().map(|x| x.0).collect();
        let all = self.side_by_side(&bits);
        let n = bits.len() as u32;
        let digits: Vec<V> = (0..w)
            .map(|b| {
                let mut mask = eval::zero(n);
                for (i, &(_, k)) in coded.iter().enumerate() {
                    mask[i / 64] |= (k >> b & 1) << (i % 64);
                }
                let mask = self.f.cnst(mask, n);
                let some = self.f.mk(Op::And(all, mask), n);
                self.f.mk(Op::RedOr(some), 1)
            })
            .collect();
        let mut new = self.f.cat(&digits);
        for x in rest {
            new = self.f.mk(Op::Or(new, x), w);
        }
        self.replace(v, new)
    }

    /// The bits `v` is taken from: a value and the first of them.
    fn field(&self, v: V) -> (V, u32) {
        match *self.f.op(v) {
            Op::Extract(x, lo) => (x, lo),
            _ => (v, 0),
        }
    }

    /// Runs of parts that are one value, constants, or neighbouring fields.
    fn runs(&self, ys: &[V]) -> Vec<Run> {
        let mut out: Vec<Run> = Vec::new();
        for (i, &y) in ys.iter().enumerate() {
            if let Some(r) = out.last_mut() {
                let first = ys[r.from];
                let c = |v| self.f.konst(v).is_some();
                let n = (i - r.from) as u32;
                let (a, b) = (self.field(first), self.field(y));
                let w = self.f.w(y);
                let one = (n == 1 || r.same) && y == first;
                let next = (n == 1 || !r.same)
                    && self.f.w(first) == w
                    && !c(y)
                    && a.0 == b.0
                    && b.1 == a.1 + n * w;
                if (c(first) && c(y)) || one || next {
                    r.n += 1;
                    r.same = one && !c(y);
                    continue;
                }
            }
            out.push(Run {
                from: i,
                n: 1,
                same: false,
            });
        }
        out
    }

    /// `ys`, each `w` bits wide, side by side.
    fn lanes(&mut self, ys: &[V], w: u32, depth: usize) -> V {
        if let Some(&v) = self.seen.get(ys) {
            return v;
        }
        let v = self.make(ys, w, depth);
        self.seen.insert(ys.to_vec(), v);
        v
    }

    fn make(&mut self, ys: &[V], w: u32, depth: usize) -> V {
        self.steps += 1;
        let n = ys.len();
        let runs = self.runs(ys);
        if runs.len() == 1 || depth > DEPTH || self.steps > STEPS {
            return self.side_by_side(ys);
        }
        if w == 1
            && let Some(v) = self.prefixes(ys).or_else(|| self.decoded(ys))
        {
            return v;
        }
        if w == 8 {
            let bit = |&y: &V| match *self.f.op(y) {
                Op::Sext(c) if self.f.w(c) == 1 => Some(c),
                _ => None,
            };
            if let Some(c) = ys.iter().map(bit).collect::<Option<Vec<V>>>() {
                let c = self.lanes(&c, 1, depth + 1);
                return self.spread(c, w);
            }
        }
        let mut count: HashMap<Kind, usize> = HashMap::default();
        for &y in ys {
            if let Some(k) = self.kind(y, w) {
                *count.entry(k).or_default() += 1;
            }
        }
        let order = [Kind::And, Kind::Or, Kind::Xor, Kind::Not, Kind::Select];
        let most = order
            .into_iter()
            .max_by_key(|k| count.get(k).copied().unwrap_or(0));
        let Some(k) = most.filter(|k| 4 * count.get(k).copied().unwrap_or(0) >= 3 * n) else {
            return self.side_by_side(ys);
        };
        let mut rows: Vec<Vec<V>> = Vec::with_capacity(n);
        for &y in ys {
            let mut row = self.row(y, w, k);
            if matches!(k, Kind::And | Kind::Or | Kind::Xor)
                && let Some(last) = rows.last()
            {
                let straight = self.alike(last[0], row[0], 3) + self.alike(last[1], row[1], 3);
                let turned = self.alike(last[0], row[1], 3) + self.alike(last[1], row[0], 3);
                if turned > straight {
                    row.swap(0, 1);
                }
            }
            rows.push(row);
        }
        let column = |i: usize| rows.iter().map(|r| r[i]).collect::<Vec<V>>();
        let all = n as u32 * w;
        if k == Kind::Select {
            let c = column(0);
            let one = c.iter().all(|&x| x == c[0]);
            // Bytes have a cheap mask of their own.
            if !one && w != 1 && w != 8 {
                return self.side_by_side(ys);
            }
            let (a, b) = (column(1), column(2));
            let a = self.lanes(&a, w, depth + 1);
            let b = self.lanes(&b, w, depth + 1);
            if one {
                return self.f.mk(Op::Select(c[0], a, b), all);
            }
            let c = self.lanes(&c, 1, depth + 1);
            let m = self.spread(c, w);
            let not = self.f.mk(Op::Not(m), all);
            let a = self.f.mk(Op::And(a, m), all);
            let b = self.f.mk(Op::And(b, not), all);
            return self.f.mk(Op::Or(a, b), all);
        }
        let a = column(0);
        let a = self.lanes(&a, w, depth + 1);
        if k == Kind::Not {
            return self.f.mk(Op::Not(a), all);
        }
        let b = column(1);
        let b = self.lanes(&b, w, depth + 1);
        let op = match k {
            Kind::And => Op::And(a, b),
            Kind::Or => Op::Or(a, b),
            _ => Op::Xor(a, b),
        };
        self.f.mk(op, all)
    }

    /// Each bit of `c` repeated over a lane of `w` bits, one or eight.
    fn spread(&mut self, c: V, w: u32) -> V {
        if w == 1 {
            return c;
        }
        let n = self.f.w(c);
        let mut words = Vec::new();
        for lo in (0..n).step_by(8) {
            let k = (n - lo).min(8);
            let bits = self.f.mk(Op::Extract(c, lo), k);
            let bits = self.f.mk(Op::Zext(bits), 64);
            let mut word = |x: u64| self.f.cnst(vec![x], 64);
            let ones = word(0x0101_0101_0101_0101);
            let own = word(0x8040_2010_0804_0201);
            let carry = word(0x7f7f_7f7f_7f7f_7f7f);
            let full = word(0xff);
            let x = self.f.mk(Op::Mul(bits, ones), 64);
            let x = self.f.mk(Op::And(x, own), 64);
            let x = self.f.mk(Op::Add(x, carry), 64);
            let seven = self.f.cnst(vec![7], 64);
            let x = self.f.mk(Op::Lshr(x, seven), 64);
            let x = self.f.mk(Op::And(x, ones), 64);
            let x = self.f.mk(Op::Mul(x, full), 64);
            words.push(self.f.mk(Op::Extract(x, 0), 8 * k));
        }
        self.f.cat(&words)
    }

    /// The runs of `ys` put together.
    fn side_by_side(&mut self, ys: &[V]) -> V {
        let w = self.f.w(ys[0]);
        let mut parts = Vec::new();
        for r in self.runs(ys) {
            let first = ys[r.from];
            if r.n > 1 && !r.same && self.f.konst(first).is_none() {
                let (x, lo) = self.field(first);
                parts.push(self.f.mk(Op::Extract(x, lo), w * r.n as u32));
            } else {
                parts.extend_from_slice(&ys[r.from..r.from + r.n]);
            }
        }
        self.f.cat(&parts)
    }

    fn kind(&self, y: V, w: u32) -> Option<Kind> {
        Some(match *self.f.op(y) {
            Op::And(..) => Kind::And,
            Op::Or(..) => Kind::Or,
            Op::Xor(..) => Kind::Xor,
            Op::Not(_) => Kind::Not,
            Op::Eq(a, _) if self.f.w(a) == 1 => Kind::Not,
            Op::Select(_, a, b) if w == 1 => match self.f.konst(a).or_else(|| self.f.konst(b)) {
                Some([1]) => Kind::Or,
                Some(_) => Kind::And,
                None => Kind::Select,
            },
            Op::Select(..) => Kind::Select,
            _ => return None,
        })
    }

    /// The operands that make `y` an operation of kind `k`.
    fn row(&mut self, y: V, w: u32, k: Kind) -> Vec<V> {
        let zero = self.f.zero(w);
        if self.kind(y, w) != Some(k) {
            let ones = self.f.cnst(eval::ones(w), w);
            return match k {
                Kind::And => vec![y, ones],
                Kind::Or | Kind::Xor => vec![y, zero],
                Kind::Not => vec![self.f.mk(Op::Not(y), w)],
                Kind::Select => {
                    let one = self.f.cnst(vec![1], 1);
                    vec![one, y, y]
                }
            };
        }
        match *self.f.op(y) {
            Op::And(a, b) | Op::Or(a, b) | Op::Xor(a, b) => vec![a, b],
            Op::Not(a) => vec![a],
            Op::Eq(a, b) => vec![self.f.mk(Op::Xor(a, b), 1)],
            Op::Select(c, a, b) if k != Kind::Select => {
                let known = self.f.konst(a).map(|x| x[0]);
                let (c, x) = match known {
                    Some(1) => (c, b),
                    Some(_) => (self.f.mk(Op::Not(c), 1), b),
                    None if k == Kind::Or => (self.f.mk(Op::Not(c), 1), a),
                    None => (c, a),
                };
                vec![c, x]
            }
            Op::Select(c, a, b) => vec![c, a, b],
            _ => unreachable!(),
        }
    }

    /// How much two values look like lanes of one computation.
    fn alike(&self, a: V, b: V, depth: usize) -> i32 {
        if a == b {
            return 4;
        }
        let (x, y) = (self.f.op(a), self.f.op(b));
        if std::mem::discriminant(x) != std::mem::discriminant(y) {
            return 0;
        }
        match (x, y) {
            (Op::Extract(p, i), Op::Extract(q, j)) => {
                (if p == q { 4 } else { 1 }) + (i == j) as i32
            }
            (Op::Const(_), Op::Const(_)) => 2,
            (Op::Read(p), Op::Read(q)) => 1 + (p.nb == q.nb) as i32,
            _ if depth == 0 => 1,
            _ => {
                let (p, q) = (x.args(), y.args());
                let pairs = p.iter().zip(&q);
                1 + pairs
                    .map(|(&a, &b)| self.alike(a, b, depth - 1))
                    .sum::<i32>()
            }
        }
    }

    /// Lanes that say whether all, or any, of the bits below them are set.
    fn prefixes(&mut self, ys: &[V]) -> Option<V> {
        let field = |v: V| match *self.f.op(v) {
            Op::RedAnd(x) => Some((true, self.field(x), self.f.w(x))),
            Op::RedOr(x) => Some((false, self.field(x), self.f.w(x))),
            _ => None,
        };
        let last = ys.len() - 1;
        let (and, at, most) = field(ys[last])?;
        // The lane testing no bits at all may be the first one here.
        let none = most.checked_sub(last as u32)?;
        if most > 63 {
            return None;
        }
        for (i, &y) in ys.iter().enumerate() {
            let n = none + i as u32;
            let good = match n {
                0 => self.f.konst(y) == Some(&[and as u64][..]),
                1 => self.f.w(y) == 1 && self.field(y) == at,
                _ => field(y) == Some((and, at, n)),
            };
            if !good {
                return None;
            }
        }
        let mut m = self.f.mk(Op::Extract(at.0, at.1), most);
        if !and {
            m = self.f.mk(Op::Not(m), most);
        }
        // Adding one flips the ones at the bottom and the zero above them.
        let m = self.f.mk(Op::Zext(m), most + 1);
        let one = self.f.cnst(vec![1], most + 1);
        let up = self.f.mk(Op::Add(m, one), most + 1);
        let mut t = self.f.mk(Op::Xor(m, up), most + 1);
        if !and {
            t = self.f.mk(Op::Not(t), most + 1);
        }
        Some(self.f.mk(Op::Extract(t, none), ys.len() as u32))
    }

    /// Lanes comparing one value with one constant after another.
    fn decoded(&mut self, ys: &[V]) -> Option<V> {
        let test = |v: V| match *self.f.op(v) {
            Op::Eq(a, b) => match (self.f.konst(a), self.f.konst(b)) {
                (Some(c), None) => Some((b, c)),
                (None, Some(c)) => Some((a, c)),
                _ => None,
            },
            _ => None,
        };
        let (x, first) = test(ys[0])?;
        let (w, first) = (self.f.w(x), first[0]);
        if w > 64 || ys.len() > 64 {
            return None;
        }
        for (i, &y) in ys.iter().enumerate() {
            let (z, c) = test(y)?;
            if z != x || Some(c[0]) != first.checked_add(i as u64) {
                return None;
            }
        }
        let one = self.f.cnst(vec![1], 64);
        let mut by = x;
        if first != 0 {
            let first = self.f.cnst(vec![first], w);
            by = self.f.mk(Op::Sub(x, first), w);
        }
        let by = self.f.mk(Op::Zext(by), 64);
        let bit = self.f.mk(Op::Shl(one, by), 64);
        Some(self.f.mk(Op::Extract(bit, 0), ys.len() as u32))
    }
}

struct Run {
    from: usize,
    n: usize,
    /// All of them are one value, rather than one field after another.
    same: bool,
}

#[cfg(all(
    test,
    all(
        any(target_os = "linux", target_os = "macos", windows),
        any(target_arch = "x86_64", target_arch = "aarch64")
    )
))]
mod tests {
    use super::super::{Loc, tests::run_native};
    use super::*;

    struct Rng(u64);

    impl Rng {
        fn below(&mut self, n: u32) -> u32 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            (self.0 >> 32) as u32 % n
        }
    }

    const IN: u32 = 256;
    const OUT: u32 = 64;

    /// Lane `i` of the computation the generator's state stands for.
    fn lane(f: &mut Func, r: &mut Rng, src: &[V], i: u32, n: u32, w: u32, depth: u32) -> V {
        let k = r.below(if depth == 0 { 6 } else { 14 });
        let s = src[r.below(src.len() as u32) as usize];
        let at = r.below(4) * 8;
        let turn = r.below(2) == 0;
        let odd = r.below(9) == 0 && i == r.below(n);
        let mut sub = |f: &mut Func, w| lane(f, r, src, i, n, w, depth.saturating_sub(1));
        let two = |f: &mut Func, sub: &mut dyn FnMut(&mut Func, u32) -> V| {
            let (a, b) = (sub(f, w), sub(f, w));
            if turn && i % 2 == 0 { (b, a) } else { (a, b) }
        };
        if odd {
            return f.mk(Op::Extract(s, at + 3), w);
        }
        match k {
            0..=2 => f.mk(Op::Extract(s, at + i * w), w),
            3 => f.mk(Op::Extract(s, at), w),
            4 if w == 1 && i > 0 => {
                let x = f.mk(Op::Extract(s, at), i);
                let op = if turn { Op::RedAnd(x) } else { Op::RedOr(x) };
                f.mk(op, 1)
            }
            4 => f.cnst(vec![turn as u64], w),
            5 if w == 1 => {
                let x = f.mk(Op::Extract(s, at), 7);
                let c = f.cnst(vec![(at + i) as u64], 7);
                f.mk(Op::Eq(x, c), 1)
            }
            5 => {
                let c = f.mk(Op::Extract(s, at + i), 1);
                f.mk(Op::Sext(c), w)
            }
            6 | 7 => {
                let (a, b) = two(f, &mut sub);
                f.mk(Op::And(a, b), w)
            }
            8 => {
                let (a, b) = two(f, &mut sub);
                f.mk(Op::Or(a, b), w)
            }
            9 => {
                let (a, b) = two(f, &mut sub);
                f.mk(Op::Xor(a, b), w)
            }
            10 => {
                let a = sub(f, w);
                f.mk(Op::Not(a), w)
            }
            11 if w == 1 => {
                let (a, b) = two(f, &mut sub);
                f.mk(Op::Eq(a, b), 1)
            }
            12 => {
                let c = sub(f, 1);
                let a = sub(f, w);
                let k = f.cnst(vec![turn as u64], w);
                let op = if at < 16 {
                    Op::Select(c, k, a)
                } else {
                    Op::Select(c, a, k)
                };
                f.mk(op, w)
            }
            _ => {
                let c = sub(f, 1);
                let (a, b) = two(f, &mut sub);
                f.mk(Op::Select(c, a, b), w)
            }
        }
    }

    fn build(seed: u64) -> Func {
        let loc = |off, nb| Loc { ff: false, off, nb };
        let mut f = Func::default();
        let mut r = Rng(seed);
        let src: Vec<V> = (0..4).map(|k| f.read(loc(64 * k, 64), 512)).collect();
        for out in 0..2 {
            let w = [1, 1, 8][r.below(3) as usize];
            let n = 4 + r.below(if w == 1 { 90 } else { 20 });
            let shape = r.0;
            let mut parts: Vec<V> = (0..n)
                .map(|i| lane(&mut f, &mut Rng(shape), &src, i, n, w, 4))
                .collect();
            if r.below(3) == 0 {
                parts.insert(0, f.mk(Op::Extract(src[0], 9), 5));
            }
            let v = f.cat(&parts);
            let bytes = f.w(v).div_ceil(64) * 8;
            let v = f.mk(Op::Zext(v), 8 * bytes);
            f.write(loc(IN + OUT * out, bytes), v);
            // A lane something else needs too.
            if r.below(3) == 0 {
                let x = parts[r.below(n) as usize];
                let x = f.mk(Op::Zext(x), 64);
                f.write(loc(IN + OUT * out + 56, 8), x);
            }
        }
        f
    }

    #[test]
    fn lanes_as_words_keep_their_values() {
        let mut fewer = 0;
        for seed in 1..3000u64 {
            let seed = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15);
            let (plain, mut f) = (build(seed), build(seed));
            f.finish(&[]);
            fewer += (2 * f.body.len() < plain.body.len()) as u32;
            let mut r = Rng(seed);
            let mut want: Vec<u8> = (0..IN + 2 * OUT)
                .map(|i| match i / 64 % 4 {
                    0 => 0xff >> (r.below(12) / 11),
                    1 => r.below(12) as u8 / 11,
                    _ => r.below(256) as u8,
                })
                .collect();
            let (mut got, mut ran) = (want.clone(), want.clone());
            super::super::interpret(&plain, &mut [0; 8], &mut want);
            super::super::interpret(&f, &mut [0; 8], &mut got);
            assert_eq!(got, want, "seed {seed}");
            assert!(run_native(&f, &mut [0; 8], &mut ran));
            assert_eq!(ran, want, "seed {seed}: emitted code");
        }
        assert!(fewer > 1000, "only {fewer} became words");
    }

    /// Bits taken from here and there, each choosing a constant.
    #[test]
    fn a_number_chosen_by_many_bits_keeps_its_value() {
        let mut fewer = 0;
        for seed in 1..1000u64 {
            let seed = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15);
            let build = || {
                let mut r = Rng(seed);
                let mut f = Func::default();
                let loc = |off, nb| Loc { ff: false, off, nb };
                let src: Vec<V> = (0..2).map(|k| f.read(loc(32 * k, 32), 256)).collect();
                let (w, n) = (1 + r.below(64), 2 + r.below(150));
                let step = 1 + r.below(2);
                let mut sum = f.zero(w);
                let mut kept = None;
                for i in 0..n {
                    let s = src[(r.below(8) == 0) as usize];
                    let c = f.mk(Op::Extract(s, i * step % 256), 1);
                    let c = f.mk(Op::Sext(c), w);
                    let k = match r.below(12) {
                        0 => f.mk(Op::Extract(src[1], i), w),
                        _ => f.cnst(vec![(i as u64 + 1) << (w / 9)], w),
                    };
                    let x = f.mk(Op::And(k, c), w);
                    sum = f.mk(Op::Or(sum, x), w);
                    if r.below(100) == 0 {
                        kept = Some(sum);
                    }
                }
                for (i, v) in [Some(sum), kept].into_iter().flatten().enumerate() {
                    let v = f.mk(Op::Zext(v), 64);
                    f.write(loc(64 + 8 * i as u32, 8), v);
                }
                f
            };
            let (plain, mut f) = (build(), build());
            f.finish(&[]);
            fewer += (2 * f.body.len() < plain.body.len()) as u32;
            let mut r = Rng(seed);
            let sparse = 1 + r.below(3) * 60;
            let mut want: Vec<u8> = (0..80)
                .map(|_| (r.below(sparse) == 0) as u8 * r.below(256) as u8)
                .collect();
            let (mut got, mut ran) = (want.clone(), want.clone());
            super::super::interpret(&plain, &mut [0; 8], &mut want);
            super::super::interpret(&f, &mut [0; 8], &mut got);
            assert_eq!(got, want, "seed {seed}");
            assert!(run_native(&f, &mut [0; 8], &mut ran));
            assert_eq!(ran, want, "seed {seed}: emitted code");
        }
        assert!(fewer > 300, "only {fewer} became words");
    }

    /// What a comparison under a mask of trailing ones becomes.
    #[test]
    fn a_masked_match_takes_few_operations() {
        let mut f = Func::default();
        let mut word = |off| {
            f.read(
                Loc {
                    ff: false,
                    off,
                    nb: 4,
                },
                32,
            )
        };
        let (m, d, x) = (word(0), word(4), word(8));
        let on = f.mk(Op::Extract(x, 31), 1);
        let one = f.cnst(vec![1], 1);
        let lanes: Vec<V> = (0..32)
            .map(|i| {
                let a = f.mk(Op::Extract(d, i), 1);
                let b = f.mk(Op::Extract(x, i), 1);
                let same = f.mk(Op::Eq(a, b), 1);
                if i == 0 {
                    return f.mk(Op::Or(on, same), 1);
                }
                let low = f.mk(Op::Extract(m, 0), i);
                let low = f.mk(Op::RedAnd(low), 1);
                let c = f.mk(Op::And(on, low), 1);
                f.mk(Op::Select(c, one, same), 1)
            })
            .collect();
        let v = f.cat(&lanes);
        let v = f.mk(Op::RedAnd(v), 1);
        let v = f.mk(Op::Zext(v), 8);
        f.write(
            Loc {
                ff: false,
                off: 12,
                nb: 1,
            },
            v,
        );
        f.finish(&[]);
        assert!(f.body.len() < 24, "{} values", f.body.len());
    }
}
