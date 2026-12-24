//! A low-level IR for the native backend, below the simulation IR.
//!
//! Values are SSA, of any width, held as normalized 64-bit words. Storage is
//! addressed by byte ranges of the ff and comb buffers, which never alias
//! each other, so forwarding a write to a later read, and dropping a write a
//! later one covers, are exact. A field write is an `Insert` into the value
//! of its variable, so the writes of one variable fold into one store.

mod build;
mod cell;
mod conv;
mod emit;
pub mod eval;
mod event;
#[cfg(test)]
mod event_tests;
#[cfg(test)]
mod tests;

pub use cell::{Body, cell};
pub use conv::convert;
pub use emit::emit;
pub use event::{Step, convert_code, convert_event, event, logs_nothing};

use crate::HashMap;
use crate::ir::{ProtoStatement, ProtoSystemFunctionCall};
use eval::nw;
use std::collections::BTreeMap;

/// `VERYL_LIR=0` has the native backend take Cranelift's IR for everything.
pub fn enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| {
        crate::backend::native::enabled() && std::env::var("VERYL_LIR").as_deref() != Ok("0")
    })
}

/// `VERYL_LIR_EVENT=0` keeps events off the LIR.
pub fn events_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    enabled() && *ON.get_or_init(|| std::env::var("VERYL_LIR_EVENT").as_deref() != Ok("0"))
}

/// Whether the conversion knows this kind of statement; it may still decline
/// the statement for its shape. A `$finish` is only for an event run as a
/// `whole`, after which the simulator looks for one.
pub fn may_convert(s: &ProtoStatement, whole: bool) -> bool {
    let all = |b: &[ProtoStatement]| b.iter().all(|s| may_convert(s, whole));
    match s {
        ProtoStatement::Assign(_) | ProtoStatement::AssignDynamic(_) => true,
        ProtoStatement::Break => true,
        ProtoStatement::SystemFunctionCall(
            ProtoSystemFunctionCall::Display { .. } | ProtoSystemFunctionCall::Write { .. },
        ) => true,
        ProtoStatement::SystemFunctionCall(ProtoSystemFunctionCall::Finish) => whole,
        ProtoStatement::If(x) => all(&x.true_side) && all(&x.false_side),
        ProtoStatement::Case(x) => x.arms.iter().all(|a| all(&a.body)) && all(&x.default),
        ProtoStatement::For(x) => all(&x.body),
        ProtoStatement::SequentialBlock(b) => all(b),
        _ => false,
    }
}

pub fn diag() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("VERYL_LIR_DIAG").is_ok())
}

pub type V = u32;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Loc {
    pub ff: bool,
    pub off: u32,
    pub nb: u32,
}

impl Loc {
    pub fn overlaps(&self, o: &Loc) -> bool {
        self.ff == o.ff && self.off < o.off + o.nb && o.off < self.off + self.nb
    }

    fn covers(&self, o: &Loc) -> bool {
        self.ff == o.ff && self.off <= o.off && o.off + o.nb <= self.off + self.nb
    }
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Op {
    Const(Box<[u64]>),
    Read(Loc),
    /// The element at byte `stride * index` of the range, as wide as the
    /// value; the index keeps the element inside the range.
    Load(Loc, V, u32),
    /// The `w` bits of the operand from bit `lo`.
    Extract(V, u32),
    /// The first operand with the bits from `lo` replaced by the second.
    Insert(V, u32, V),
    Zext(V),
    Sext(V),
    /// The parts side by side, the first at bit 0.
    Cat(Box<[V]>),
    And(V, V),
    Or(V, V),
    Xor(V, V),
    Not(V),
    Add(V, V),
    Sub(V, V),
    Mul(V, V),
    /// Quotient and remainder of values of at most 64 bits; zero where the
    /// divisor is, and the dividend where a signed quotient overflows.
    Udiv(V, V),
    Urem(V, V),
    Sdiv(V, V),
    Srem(V, V),
    /// The first operand, of at most 64 bits, to the power of the second, of
    /// 64 bits.
    Pow(V, V),
    /// Shifts by the value of the second operand, saturated.
    Shl(V, V),
    Lshr(V, V),
    Ashr(V, V),
    Eq(V, V),
    Ult(V, V),
    Slt(V, V),
    RedOr(V),
    RedAnd(V),
    RedXor(V),
    Select(V, V, V),
    /// Word `idx` of the first operand; the index is below its word count.
    Word(V, V),
    /// The counter of a loop, told apart by number. Event code only.
    Var(u32),
}

impl Op {
    /// The storage the value comes from.
    pub fn reads(&self) -> Option<Loc> {
        match *self {
            Op::Read(l) | Op::Load(l, ..) => Some(l),
            _ => None,
        }
    }

    pub fn args(&self) -> Vec<V> {
        use Op::*;
        match *self {
            Const(_) | Read(_) | Var(_) => vec![],
            Load(_, i, _) => vec![i],
            Cat(ref p) => p.to_vec(),
            Extract(a, _) | Zext(a) | Sext(a) | Not(a) | RedOr(a) | RedAnd(a) | RedXor(a) => {
                vec![a]
            }
            Insert(a, _, b)
            | And(a, b)
            | Or(a, b)
            | Xor(a, b)
            | Add(a, b)
            | Sub(a, b)
            | Mul(a, b)
            | Udiv(a, b)
            | Urem(a, b)
            | Sdiv(a, b)
            | Srem(a, b)
            | Pow(a, b)
            | Word(a, b)
            | Shl(a, b)
            | Lshr(a, b)
            | Ashr(a, b)
            | Eq(a, b)
            | Ult(a, b)
            | Slt(a, b) => vec![a, b],
            Select(a, b, c) => vec![a, b, c],
        }
    }
}

#[derive(Clone, Debug)]
pub struct Inst {
    pub op: Op,
    pub w: u32,
}

#[derive(Clone, Copy, Debug)]
pub enum Item {
    Def(V),
    Write(Loc, V),
    /// Writes an element of an array. Event code only.
    WriteAt(At, V),
    /// Code run by a condition, or again and again. Event code only.
    Region(u32),
    /// Logs a write of the bytes to flip-flop storage. Event code only.
    Push(Push),
    /// `Push` of an element; the flag is `Push::wide`. Event code only.
    PushAt(At, V, bool),
    /// Leaves the innermost loop. Event code only.
    Break,
    /// The output of `Func::prints` at this index. Event code only.
    Print(u32),
}

/// The `nb` bytes at byte `stride * i` of `all`, which the index keeps inside.
#[derive(Clone, Copy, Debug)]
pub struct At {
    pub all: Loc,
    pub i: V,
    pub stride: u32,
    pub nb: u32,
}

/// A logged write of `v` to the bytes `to`.
#[derive(Clone, Copy, Debug)]
pub struct Push {
    pub to: Loc,
    pub v: V,
    /// Which of the two logs takes it: each commits in its own order, so all
    /// writes of one variable go to one.
    pub wide: bool,
}

/// A `$display`, `$write` or `$finish`.
pub struct Print {
    pub format: Box<str>,
    /// The values, each with its width and whether it is signed.
    pub args: Vec<(V, u32, bool)>,
    /// The kind `veryl_aot_sysfn_print` takes.
    pub kind: u32,
}

/// The code of an `Item::Region`.
pub struct Region {
    pub kind: Kind,
    pub sides: Vec<Vec<Item>>,
    /// What any side writes.
    pub writes: Vec<Loc>,
    /// What a loop's body may read.
    pub reads: Vec<Loc>,
}

/// How a region's sides run.
pub enum Kind {
    /// The first side where the value is set, else the second.
    If(V),
    /// The side of the first condition that holds, else the last one. A
    /// table names the side per value of a selector, the last one past it.
    Case {
        conds: Vec<V>,
        table: Option<(V, Vec<u32>)>,
    },
    /// The one side while `cond` holds, `var` starting at `init` and
    /// becoming `next` after each run.
    Loop { var: V, init: V, cond: V, next: V },
}

impl Kind {
    /// The values it needs itself.
    fn roots(&self) -> Vec<V> {
        match self {
            Kind::If(c) => vec![*c],
            Kind::Case { conds, table } => {
                let sel = table.iter().map(|t| t.0);
                conds.iter().copied().chain(sel).collect()
            }
            Kind::Loop {
                init, cond, next, ..
            } => vec![*init, *cond, *next],
        }
    }
}

/// What each range of storage holds, by range.
#[derive(Clone, Default)]
struct Mem {
    map: BTreeMap<(bool, u32, u32), V>,
    longest: u32,
    /// The entries changed since the outermost open side of a region began,
    /// as they were, while one is open.
    undo: Vec<(Loc, Option<V>)>,
    sides: u32,
}

impl Mem {
    fn get(&self, l: &Loc) -> Option<V> {
        self.map.get(&(l.ff, l.off, l.nb)).copied()
    }

    fn overlapping(&self, l: &Loc) -> Vec<(Loc, V)> {
        let from = l.off.saturating_sub(self.longest);
        self.map
            .range((l.ff, from, 0)..(l.ff, l.off + l.nb, 0))
            .map(|(&(ff, off, nb), &v)| (Loc { ff, off, nb }, v))
            .filter(|(m, _)| m.overlaps(l))
            .collect()
    }

    fn set(&mut self, l: Loc, v: Option<V>) {
        let k = (l.ff, l.off, l.nb);
        self.longest = self.longest.max(l.nb);
        let old = match v {
            Some(v) => self.map.insert(k, v),
            None => self.map.remove(&k),
        };
        if self.sides > 0 {
            self.undo.push((l, old));
        }
    }

    fn forget(&mut self, l: &Loc) {
        for (m, _) in self.overlapping(l) {
            self.set(m, None);
        }
    }

    fn open(&mut self) -> usize {
        self.sides += 1;
        self.undo.len()
    }

    /// Restores what was known at the matching `open`.
    fn close(&mut self, mark: usize) {
        while self.undo.len() > mark {
            let (l, old) = self.undo.pop().unwrap();
            match old {
                Some(v) => self.map.insert((l.ff, l.off, l.nb), v),
                None => self.map.remove(&(l.ff, l.off, l.nb)),
            };
        }
        self.sides -= 1;
    }
}

#[derive(Default)]
pub struct Func {
    pub vals: Vec<Inst>,
    /// Per value, the bits known to be zero.
    kz: Vec<Vec<u64>>,
    pub body: Vec<Item>,
    gvn: HashMap<(Op, u32), V>,
    /// What each range of storage holds now, when known.
    mem: Mem,
    /// Per enclosing branch, the ranges it wrote. A branch's writes stay in
    /// `mem` and reach storage only when the branches merge.
    frames: Vec<Vec<Loc>>,
    /// Set when a branch wrote part of a range it then read or wrote whole:
    /// the result is not exact, and the function must not be used.
    pub inexact: bool,
    /// The selects each merge made, `(select, taken, other)` under one
    /// condition: the emitter may run the two sides as branches.
    pub groups: Vec<Group>,
    pub group_of: HashMap<V, usize>,
    pub regions: Vec<Region>,
    pub prints: Vec<Print>,
}

/// A merge's condition and its `(select, taken, other)` triples.
pub type Group = (V, Vec<(V, V, V)>);

/// The storage state a branch starts from.
pub struct Entry(Mem);

impl Func {
    pub fn w(&self, v: V) -> u32 {
        self.vals[v as usize].w
    }

    pub fn op(&self, v: V) -> &Op {
        &self.vals[v as usize].op
    }

    pub fn konst(&self, v: V) -> Option<&[u64]> {
        match self.op(v) {
            Op::Const(c) => Some(c),
            _ => None,
        }
    }

    /// The 64 bits from `start` of `v`'s known-zero mask; bits outside the
    /// value are known zero.
    fn kz_window(&self, v: V, start: i64) -> u64 {
        let w = self.w(v) as i64;
        let kz = &self.kz[v as usize];
        let mut out = eval::window(kz, start);
        for i in 0..64 {
            let b = start + i;
            if b < 0 || b >= w {
                out |= 1 << i;
            }
        }
        out
    }

    /// Word `j` of `v`'s known-zero mask.
    pub fn kz_word(&self, v: V, j: usize) -> u64 {
        self.kz_window(v, 64 * j as i64)
    }

    /// Whether bits `[a, b)` of `v` are known zero.
    pub fn zero_range(&self, v: V, a: u32, b: u32) -> bool {
        let mut s = a;
        while s < b {
            let n = (b - s).min(64);
            let m = if n == 64 { !0 } else { (1u64 << n) - 1 };
            if self.kz_window(v, s as i64) & m != m {
                return false;
            }
            s += n;
        }
        true
    }

    pub fn cnst(&mut self, words: Vec<u64>, w: u32) -> V {
        let words = eval::norm(words, w);
        self.intern(Op::Const(words.into_boxed_slice()), w)
    }

    pub fn zero(&mut self, w: u32) -> V {
        self.cnst(eval::zero(w), w)
    }

    fn intern(&mut self, op: Op, w: u32) -> V {
        if let Some(&v) = self.gvn.get(&(op.clone(), w)) {
            return v;
        }
        let kz = self.known_zero(&op, w);
        let v = self.vals.len() as V;
        self.vals.push(Inst { op: op.clone(), w });
        self.kz.push(kz);
        self.body.push(Item::Def(v));
        self.gvn.insert((op, w), v);
        v
    }

    fn known_zero(&self, op: &Op, w: u32) -> Vec<u64> {
        let n = nw(w);
        let win = |v: V, start: i64| -> Vec<u64> {
            (0..n)
                .map(|j| self.kz_window(v, start + 64 * j as i64))
                .collect()
        };
        let r = match *op {
            Op::Const(ref c) => c.iter().map(|x| !x).collect(),
            Op::Extract(v, lo) => win(v, lo as i64),
            Op::Zext(v) => win(v, 0),
            Op::Insert(b, lo, x) => {
                let kb = win(b, 0);
                let kx = win(x, 0);
                eval::insert(&kb, lo, &kx, self.w(x))
            }
            Op::Cat(ref parts) => {
                let mut r = vec![!0u64; n];
                let mut lo = 0;
                for &p in parts.iter() {
                    let pw = self.w(p);
                    r = eval::insert(&r, lo, &win(p, 0), pw);
                    lo += pw;
                }
                r
            }
            Op::And(a, b) => eval::or(&win(a, 0), &win(b, 0)),
            Op::Or(a, b) | Op::Xor(a, b) => eval::and(&win(a, 0), &win(b, 0)),
            Op::Select(_, a, b) => eval::and(&win(a, 0), &win(b, 0)),
            _ => vec![0; n],
        };
        eval::norm(r, w)
    }

    /// Makes `op` of width `w`, simplified.
    pub fn mk(&mut self, op: Op, w: u32) -> V {
        if let Some(c) = self.fold(&op, w) {
            return self.cnst(c, w);
        }
        match self.simplify(op, w) {
            Ok(v) => v,
            Err(op) => self.intern(op, w),
        }
    }

    fn fold(&self, op: &Op, w: u32) -> Option<Vec<u64>> {
        if matches!(op, Op::Const(_) | Op::Read(_) | Op::Load(..) | Op::Var(_)) {
            return None;
        }
        let args: Option<Vec<&[u64]>> = op.args().iter().map(|&a| self.konst(a)).collect();
        let args = args?;
        let ws: Vec<u32> = op.args().iter().map(|&a| self.w(a)).collect();
        Some(eval_op(op, w, &args, &ws))
    }

    fn simplify(&mut self, op: Op, w: u32) -> Result<V, Op> {
        use Op::*;
        match op {
            Extract(v, lo) => {
                let vw = self.w(v);
                if lo == 0 && w == vw {
                    return Ok(v);
                }
                if self.zero_range(v, lo, lo + w) {
                    return Ok(self.zero(w));
                }
                match *self.op(v) {
                    Extract(u, lo2) => return Ok(self.mk(Extract(u, lo + lo2), w)),
                    Zext(u) | Sext(u) if lo + w <= self.w(u) => {
                        return Ok(self.mk(Extract(u, lo), w));
                    }
                    Zext(u) if lo < self.w(u) => {
                        let uw = self.w(u);
                        let e = self.mk(Extract(u, lo), uw - lo);
                        return Ok(self.mk(Zext(e), w));
                    }
                    Insert(b, ilo, x) => {
                        let xw = self.w(x);
                        if ilo <= lo && lo + w <= ilo + xw {
                            return Ok(self.mk(Extract(x, lo - ilo), w));
                        }
                        if lo + w <= ilo || ilo + xw <= lo {
                            return Ok(self.mk(Extract(b, lo), w));
                        }
                    }
                    Cat(ref parts) => {
                        let mut plo = 0;
                        for &p in parts.iter() {
                            let pw = self.w(p);
                            if plo <= lo && lo + w <= plo + pw {
                                return Ok(self.mk(Extract(p, lo - plo), w));
                            }
                            plo += pw;
                        }
                    }
                    _ => {}
                }
                Err(Extract(v, lo))
            }
            Zext(v) => {
                if self.w(v) == w {
                    return Ok(v);
                }
                if let Zext(u) = *self.op(v) {
                    return Ok(self.mk(Zext(u), w));
                }
                Err(Zext(v))
            }
            Sext(v) => {
                let vw = self.w(v);
                if vw == w {
                    return Ok(v);
                }
                if self.zero_range(v, vw - 1, vw) {
                    return Ok(self.mk(Zext(v), w));
                }
                Err(Sext(v))
            }
            Insert(b, lo, x) => {
                let xw = self.w(x);
                if lo == 0 && xw == w {
                    return Ok(x);
                }
                if let Insert(b2, lo2, x2) = *self.op(b)
                    && lo <= lo2
                    && lo2 + self.w(x2) <= lo + xw
                {
                    return Ok(self.mk(Insert(b2, lo, x), w));
                }
                if let Extract(u, elo) = *self.op(x)
                    && elo == lo
                    && u == b
                {
                    return Ok(b);
                }
                Err(Insert(b, lo, x))
            }
            And(a, b) => {
                let (a, b) = order(a, b);
                if a == b {
                    return Ok(a);
                }
                for (p, q) in [(a, b), (b, a)] {
                    if let Some(c) = self.konst(q) {
                        if eval::is_zero(c) {
                            return Ok(q);
                        }
                        let c = c.to_vec();
                        let all = (0..nw(w)).all(|j| self.kz_window(p, 64 * j as i64) | c[j] == !0);
                        if all {
                            return Ok(p);
                        }
                    }
                }
                Err(And(a, b))
            }
            Or(a, b) | Xor(a, b) => {
                let is_or = matches!(op, Or(..));
                let (a, b) = order(a, b);
                if a == b {
                    return Ok(if is_or { a } else { self.zero(w) });
                }
                for (p, q) in [(a, b), (b, a)] {
                    if self.konst(q).is_some_and(eval::is_zero) {
                        return Ok(p);
                    }
                }
                Err(if is_or { Or(a, b) } else { Xor(a, b) })
            }
            Add(a, b) | Mul(a, b) | Eq(a, b) => {
                let (a, b) = order(a, b);
                if matches!(op, Eq(..)) && a == b {
                    return Ok(self.cnst(vec![1], 1));
                }
                if matches!(op, Eq(..)) && self.w(a) == 1 {
                    for (p, q) in [(a, b), (b, a)] {
                        if let Some(c) = self.konst(q) {
                            return Ok(if c[0] == 1 { p } else { self.mk(Not(p), 1) });
                        }
                    }
                }
                if matches!(op, Add(..)) {
                    for (p, q) in [(a, b), (b, a)] {
                        if self.konst(q).is_some_and(eval::is_zero) {
                            return Ok(p);
                        }
                    }
                }
                Err(match op {
                    Add(..) => Add(a, b),
                    Mul(..) => Mul(a, b),
                    _ => Eq(a, b),
                })
            }
            Shl(v, a) | Lshr(v, a) | Ashr(v, a) => {
                let Some(amt) = self.konst(a).map(eval::amount) else {
                    return Err(op);
                };
                if amt == 0 {
                    return Ok(v);
                }
                if amt >= w as u64 && !matches!(op, Ashr(..)) {
                    return Ok(self.zero(w));
                }
                let k = amt.min(w as u64 - 1) as u32;
                let e = match op {
                    Shl(..) => {
                        let e = self.mk(Extract(v, 0), w - k);
                        let z = self.zero(w);
                        self.mk(Insert(z, k, e), w)
                    }
                    Lshr(..) => {
                        let e = self.mk(Extract(v, k), w - k);
                        self.mk(Zext(e), w)
                    }
                    _ if amt >= w as u64 => {
                        let s = self.mk(Extract(v, w - 1), 1);
                        self.mk(Sext(s), w)
                    }
                    _ => {
                        let e = self.mk(Extract(v, k), w - k);
                        self.mk(Sext(e), w)
                    }
                };
                Ok(e)
            }
            Udiv(a, b) | Urem(a, b) => {
                let k = self.konst(b).map(|c| c[0]).filter(|k| k.is_power_of_two());
                let Some(k) = k.map(|k| k.trailing_zeros()) else {
                    return Err(op);
                };
                if matches!(op, Udiv(..)) {
                    let k = self.cnst(vec![k as u64], 64);
                    return Ok(self.mk(Lshr(a, k), w));
                }
                if k == 0 {
                    return Ok(self.zero(w));
                }
                let e = self.mk(Extract(a, 0), k);
                Ok(self.mk(Zext(e), w))
            }
            Pow(a, b) if self.konst(a).is_some_and(|c| c[0] == 2) => {
                let one = self.cnst(vec![1], w);
                Ok(self.mk(Shl(one, b), w))
            }
            Word(x, i) => {
                let xw = self.w(x);
                let Some(i) = self.konst(i).map(|c| c[0] as u32) else {
                    return Err(op);
                };
                let e = self.mk(Extract(x, 64 * i), (xw - 64 * i).min(64));
                Ok(self.mk(Zext(e), 64))
            }
            RedOr(a) | RedAnd(a) | RedXor(a) if self.w(a) == 1 => Ok(a),
            RedOr(a) => match *self.op(a) {
                Zext(x) | Sext(x) => Ok(self.mk(RedOr(x), 1)),
                _ => Err(RedOr(a)),
            },
            Not(a) => match *self.op(a) {
                Not(x) => Ok(x),
                _ => Err(Not(a)),
            },
            Select(c, a, b) => {
                if a == b {
                    return Ok(a);
                }
                if let Not(x) = *self.op(c) {
                    return Ok(self.mk(Select(x, b, a), w));
                }
                if let Some(cv) = self.konst(c) {
                    return Ok(if eval::is_zero(cv) { b } else { a });
                }
                Err(Select(c, a, b))
            }
            op => Err(op),
        }
    }

    /// The parts side by side, the first at bit 0.
    pub fn cat(&mut self, parts: &[V]) -> V {
        let mut flat = Vec::with_capacity(parts.len());
        for &p in parts {
            match self.op(p) {
                Op::Cat(inner) => flat.extend(inner.iter().copied()),
                _ => flat.push(p),
            }
        }
        // A run of one value repeated is a sign extension of a bit, or a
        // multiplication by a pattern of ones.
        let mut runs: Vec<V> = Vec::with_capacity(flat.len());
        let mut i = 0;
        while i < flat.len() {
            let p = flat[i];
            let mut k = 1;
            while i + k < flat.len() && flat[i + k] == p {
                k += 1;
            }
            let pw = self.w(p);
            let rw = pw * k as u32;
            if k > 1 && pw == 1 {
                runs.push(self.mk(Op::Sext(p), rw));
            } else if k > 1 && rw <= 64 {
                let pattern = (0..k).fold(0u64, |acc, j| acc | 1 << (j as u32 * pw));
                let x = self.mk(Op::Zext(p), rw);
                let c = self.cnst(vec![pattern], rw);
                runs.push(self.mk(Op::Mul(x, c), rw));
            } else {
                runs.extend(std::iter::repeat_n(p, k));
            }
            i += k;
        }
        let flat = runs;
        if flat.len() == 1 {
            return flat[0];
        }
        let w = flat.iter().map(|&p| self.w(p)).sum();
        self.mk(Op::Cat(flat.into_boxed_slice()), w)
    }

    /// Reads a variable of `width` bits; storage keeps the bits above a
    /// variable's width zero. Known values of overlapping ranges are laid
    /// over what storage holds.
    pub fn read(&mut self, loc: Loc, width: u32) -> V {
        if let Some(v) = self.mem.get(&loc) {
            return v;
        }
        let parts = self.mem.overlapping(&loc);
        if parts.is_empty() {
            if self.frames.iter().flatten().any(|l| l.overlaps(&loc)) {
                self.inexact = true;
            }
            let v = self.raw_read(loc, width);
            self.mem.set(loc, Some(v));
            return v;
        }
        let mut covered = vec![false; loc.nb as usize];
        for (l, _) in &parts {
            let (a, b) = (l.off.max(loc.off), (l.off + l.nb).min(loc.off + loc.nb));
            covered[(a - loc.off) as usize..(b - loc.off) as usize].fill(true);
        }
        let base = if covered.iter().all(|&c| c) {
            self.zero(loc.nb * 8)
        } else {
            self.raw_read(loc, width)
        };
        let v = self.overlay(base, loc, &parts);
        self.mem.set(loc, Some(v));
        v
    }

    fn raw_read(&mut self, loc: Loc, width: u32) -> V {
        let v = self.vals.len() as V;
        let w = loc.nb * 8;
        self.vals.push(Inst {
            op: Op::Read(loc),
            w,
        });
        let above = eval::not(&eval::ones(width.min(w)), w);
        self.kz.push(eval::norm(above, w));
        self.body.push(Item::Def(v));
        v
    }

    /// `base`, the value of `at`, with the bytes of `parts` that fall in it
    /// put in place, later parts over earlier ones.
    fn overlay(&mut self, base: V, at: Loc, parts: &[(Loc, V)]) -> V {
        let mut v = base;
        for &(l, x) in parts {
            if !l.overlaps(&at) {
                continue;
            }
            let (a, b) = (l.off.max(at.off), (l.off + l.nb).min(at.off + at.nb));
            let piece = if a == l.off && b == l.off + l.nb {
                x
            } else {
                self.mk(Op::Extract(x, 8 * (a - l.off)), 8 * (b - a))
            };
            v = self.mk(Op::Insert(v, 8 * (a - at.off), piece), at.nb * 8);
        }
        v
    }

    /// The ranges no other one covers.
    fn maximal(locs: &[Loc]) -> Vec<Loc> {
        locs.iter()
            .copied()
            .filter(|l| !locs.iter().any(|m| m != l && m.covers(l)))
            .collect()
    }

    /// Whether storage holds the current bytes of `l`: no open branch has
    /// written them.
    pub fn stored(&self, l: &Loc) -> bool {
        !self.frames.iter().flatten().any(|x| x.overlaps(l))
    }

    /// Reads the `w`-bit element at byte `stride * idx` of `region`; `idx`
    /// must keep it inside.
    pub fn load(&mut self, region: Loc, idx: V, stride: u32, w: u32) -> V {
        debug_assert_eq!(w % 8, 0);
        if let Some(i) = self.konst(idx) {
            let i = i.first().copied().unwrap_or(0) as u32;
            let loc = Loc {
                ff: region.ff,
                off: region.off + i * stride,
                nb: w / 8,
            };
            return self.read(loc, w);
        }
        if self.frames.iter().flatten().any(|l| l.overlaps(&region)) {
            self.inexact = true;
        }
        let v = self.vals.len() as V;
        self.vals.push(Inst {
            op: Op::Load(region, idx, stride),
            w,
        });
        self.kz.push(eval::zero(w));
        self.body.push(Item::Def(v));
        v
    }

    pub fn write(&mut self, loc: Loc, v: V) {
        debug_assert_eq!(self.w(v), loc.nb * 8);
        // Inside a branch the writes have not reached storage, so a range
        // this one covers only in part keeps its value, updated.
        for (l, x) in self.mem.overlapping(&loc) {
            if !self.frames.is_empty() && !loc.covers(&l) {
                let x = self.overlay(x, l, &[(loc, v)]);
                self.mem.set(l, Some(x));
            } else {
                self.mem.set(l, None);
            }
        }
        self.mem.set(loc, Some(v));
        match self.frames.last_mut() {
            Some(top) => {
                if !top.contains(&loc) {
                    top.push(loc);
                }
            }
            None => self.body.push(Item::Write(loc, v)),
        }
    }

    /// Writes an element at a runtime index; outside any open branch.
    fn write_at(&mut self, at: At, v: V) {
        debug_assert!(self.frames.is_empty());
        if let Some(l) = self.element(&at) {
            return self.write(l, v);
        }
        self.mem.forget(&at.all);
        self.body.push(Item::WriteAt(at, v));
    }

    /// The bytes of `at` where its index is known.
    fn element(&self, at: &At) -> Option<Loc> {
        let i = self.konst(at.i)?[0] as u32;
        Some(Loc {
            off: at.all.off + i * at.stride,
            nb: at.nb,
            ..at.all
        })
    }

    /// Opens a branch: its writes are held until `merge`.
    pub fn begin(&mut self) -> Entry {
        self.frames.push(Vec::new());
        Entry(self.mem.clone())
    }

    /// Closes a branch, returning what it wrote, and restores the state it
    /// started from. Storage reads it made stay known: nothing reached
    /// storage in between.
    pub fn end(&mut self, entry: &Entry) -> Vec<(Loc, V)> {
        let locs = self.frames.pop().expect("unbalanced branch");
        let out: Vec<(Loc, V)> = Self::maximal(&locs)
            .into_iter()
            .map(|l| (l, self.read(l, l.nb * 8)))
            .collect();
        let mut mem = entry.0.clone();
        for (&(ff, off, nb), &v) in &self.mem.map {
            let l = Loc { ff, off, nb };
            if matches!(self.op(v), Op::Read(r) if *r == l)
                && !locs.iter().any(|d| d.overlaps(&l))
                && mem.overlapping(&l).is_empty()
            {
                mem.set(l, Some(v));
            }
        }
        self.mem = mem;
        out
    }

    /// Writes each range either branch wrote: `t`'s value where `c` is set,
    /// `e`'s otherwise, and what the range held before where a branch left
    /// it alone.
    pub fn merge(&mut self, c: V, t: &[(Loc, V)], e: &[(Loc, V)]) {
        debug_assert_eq!(self.w(c), 1);
        // A select drops the inversion of its condition, and has to stay
        // recognizable as this merge's.
        if let Op::Not(x) = *self.op(c) {
            return self.merge(x, e, t);
        }
        let mut all: Vec<Loc> = t.iter().map(|x| x.0).collect();
        for &(l, _) in e {
            if !all.contains(&l) {
                all.push(l);
            }
        }
        // Ranges may overlap; each one's value on a side is that side's
        // final bytes, so writing them in turn agrees where they meet.
        let locs = Self::maximal(&all);
        let vals: Vec<(V, V)> = locs
            .iter()
            .map(|l| {
                let side = |s: &[(Loc, V)], f: &mut Self| match s.iter().find(|x| x.0 == *l) {
                    Some(x) => x.1,
                    None => {
                        let base = f.read(*l, l.nb * 8);
                        f.overlay(base, *l, s)
                    }
                };
                (side(t, self), side(e, self))
            })
            .collect();
        let mut made = Vec::new();
        for (l, (a, b)) in locs.into_iter().zip(vals) {
            let (v, sel) = self.select_changed(c, a, b, l.nb * 8);
            made.push(Some(sel));
            self.write(l, v);
        }
        self.group(c, &made);
    }

    /// Lets the emitter run the sides of `made`, selects under `c`, as
    /// branches.
    fn group(&mut self, c: V, made: &[Option<V>]) {
        // As `mk` turns the select around.
        let c = match *self.op(c) {
            Op::Not(x) => x,
            _ => c,
        };
        let mut group = Vec::new();
        for &v in made.iter().flatten() {
            if let Op::Select(k, t, e) = *self.op(v)
                && k == c
                && !self.group_of.contains_key(&v)
            {
                self.group_of.insert(v, self.groups.len());
                group.push((v, t, e));
            }
        }
        if !group.is_empty() {
            self.groups.push((c, group));
        }
    }

    /// The `w`-bit values `v` stands on, each with the bits it may differ
    /// in from `v`, as a bit range: inserts, and zero extensions or
    /// truncations at bit 0, are seen through.
    fn bases(&self, v: V, w: u32) -> Vec<(V, u32, u32)> {
        let mut out = vec![(v, w, 0)];
        let (mut x, mut lo, mut hi) = (v, w, 0);
        loop {
            let (next, a, b) = match *self.op(x) {
                Op::Insert(base, at, y) => (base, at, (at + self.w(y)).min(w)),
                Op::Zext(u) => (u, w, 0),
                Op::Extract(u, 0) => {
                    let (xw, uw) = (self.w(x), self.w(u).min(w));
                    if xw < uw && !self.zero_range(u, xw, uw) {
                        (u, xw, uw)
                    } else {
                        (u, w, 0)
                    }
                }
                _ => return out,
            };
            if a < b {
                lo = lo.min(a);
                hi = hi.max(b);
            }
            x = next;
            out.push((x, lo, hi));
        }
    }

    /// `Select(c, a, b)` of `w` bits where the two differ only within some
    /// bits of a value both stand on: the select covers those bits alone.
    /// Returns the value and the select.
    fn select_changed(&mut self, c: V, a: V, b: V, w: u32) -> (V, V) {
        let whole = |f: &mut Self| {
            let v = f.mk(Op::Select(c, a, b), w);
            (v, v)
        };
        let theirs: HashMap<V, (u32, u32)> = self
            .bases(b, w)
            .into_iter()
            .map(|(x, lo, hi)| (x, (lo, hi)))
            .collect();
        let Some((base, lo, hi)) = self
            .bases(a, w)
            .into_iter()
            .find_map(|(x, lo, hi)| theirs.get(&x).map(|&(l2, h2)| (x, lo.min(l2), hi.max(h2))))
        else {
            return whole(self);
        };
        if lo >= hi {
            return (a, a);
        }
        if lo == 0 && hi == w {
            return whole(self);
        }
        let (ta, tb) = (
            self.mk(Op::Extract(a, lo), hi - lo),
            self.mk(Op::Extract(b, lo), hi - lo),
        );
        let sel = self.mk(Op::Select(c, ta, tb), hi - lo);
        let bw = self.w(base);
        let base = if bw == w {
            base
        } else if bw < w {
            self.mk(Op::Zext(base), w)
        } else {
            self.mk(Op::Extract(base, 0), w)
        };
        (self.mk(Op::Insert(base, lo, sel), w), sel)
    }

    /// Drops what nothing observes: writes a later write covers with no read
    /// between, writes to `dead_at_exit` ranges nothing in here reads from
    /// the buffer, and the values only those fed.
    pub fn finish(&mut self, dead_at_exit: &[Loc]) {
        self.dce();
        let reads: Vec<Loc> = self
            .body
            .iter()
            .filter_map(|it| match it {
                Item::Def(v) => self.op(*v).reads(),
                _ => None,
            })
            .collect();
        let mut dead: Vec<Loc> = dead_at_exit
            .iter()
            .filter(|d| !reads.iter().any(|r| r.overlaps(d)))
            .copied()
            .collect();
        let mut keep = vec![true; self.body.len()];
        for i in (0..self.body.len()).rev() {
            match self.body[i] {
                Item::Write(loc, _) => {
                    if dead.iter().any(|d| d.covers(&loc)) {
                        keep[i] = false;
                    } else {
                        dead.push(loc);
                    }
                }
                Item::WriteAt(..)
                | Item::Region(_)
                | Item::Push(_)
                | Item::PushAt(..)
                | Item::Break
                | Item::Print(_) => {
                    unreachable!("cells have no regions")
                }
                Item::Def(v) => {
                    if let Some(l) = self.op(v).reads() {
                        dead.retain(|d| !d.overlaps(&l));
                    }
                }
            }
        }
        let mut k = keep.into_iter();
        self.body.retain(|_| k.next().unwrap());
        self.dce();
    }

    fn dce(&mut self) {
        let mut live = vec![false; self.vals.len()];
        let mut stack: Vec<V> = self
            .body
            .iter()
            .filter_map(|it| match it {
                Item::Write(_, v) => Some(*v),
                _ => None,
            })
            .collect();
        while let Some(v) = stack.pop() {
            if std::mem::replace(&mut live[v as usize], true) {
                continue;
            }
            stack.extend(self.op(v).args());
        }
        self.body.retain(|it| match it {
            Item::Def(v) => live[*v as usize],
            _ => true,
        });
    }
}

fn order(a: V, b: V) -> (V, V) {
    if a <= b { (a, b) } else { (b, a) }
}

/// Evaluates `op` of width `w` on operand words `a` of widths `ws`.
pub fn eval_op(op: &Op, w: u32, a: &[&[u64]], ws: &[u32]) -> Vec<u64> {
    use Op::*;
    match *op {
        Const(ref c) => c.to_vec(),
        Read(_) | Load(..) | Var(_) => unreachable!(),
        Udiv(..) => eval::udiv(a[0], a[1]),
        Urem(..) => eval::urem(a[0], a[1]),
        Sdiv(..) => eval::sdiv(a[0], a[1], w),
        Srem(..) => eval::srem(a[0], a[1], w),
        Pow(..) => eval::pow(a[0], a[1], w),
        Word(..) => vec![a[0][a[1][0] as usize]],
        Extract(_, lo) => eval::extract(a[0], lo, w),
        Insert(_, lo, _) => eval::insert(a[0], lo, a[1], ws[1]),
        Zext(_) => eval::zext(a[0], w),
        Sext(_) => eval::sext(a[0], ws[0], w),
        Cat(_) => {
            let mut r = eval::zero(w);
            let mut lo = 0;
            for (x, &xw) in a.iter().zip(ws) {
                r = eval::insert(&r, lo, x, xw);
                lo += xw;
            }
            r
        }
        And(..) => eval::and(a[0], a[1]),
        Or(..) => eval::or(a[0], a[1]),
        Xor(..) => eval::xor(a[0], a[1]),
        Not(_) => eval::not(a[0], w),
        Add(..) => eval::add(a[0], a[1], w),
        Sub(..) => eval::sub(a[0], a[1], w),
        Mul(..) => eval::mul(a[0], a[1], w),
        Shl(..) => eval::shl(a[0], w, eval::amount(a[1])),
        Lshr(..) => eval::lshr(a[0], w, eval::amount(a[1])),
        Ashr(..) => eval::ashr(a[0], w, eval::amount(a[1])),
        Eq(..) => eval::from_bool(a[0] == a[1]),
        Ult(..) => eval::from_bool(eval::ult(a[0], a[1])),
        Slt(..) => eval::from_bool(eval::slt(a[0], a[1], ws[0])),
        RedOr(_) => eval::from_bool(!eval::is_zero(a[0])),
        RedAnd(_) => eval::from_bool(a[0] == eval::ones(ws[0]).as_slice()),
        RedXor(_) => eval::from_bool(a[0].iter().map(|x| x.count_ones()).sum::<u32>() % 2 == 1),
        Select(..) => {
            if eval::is_zero(a[0]) {
                a[2].to_vec()
            } else {
                a[1].to_vec()
            }
        }
    }
}

/// Runs `f` on the buffers: the reference semantics.
pub fn interpret(f: &Func, ff: &mut [u8], comb: &mut [u8]) {
    let mut vals: Vec<Vec<u64>> = vec![Vec::new(); f.vals.len()];
    for it in &f.body {
        match *it {
            Item::Def(v) => {
                let inst = &f.vals[v as usize];
                vals[v as usize] = match inst.op {
                    Op::Read(_) | Op::Load(..) => {
                        let l = match inst.op {
                            Op::Load(r, i, stride) => Loc {
                                ff: r.ff,
                                off: r.off + vals[i as usize][0] as u32 * stride,
                                nb: inst.w / 8,
                            },
                            _ => inst.op.reads().unwrap(),
                        };
                        let buf: &[u8] = if l.ff { ff } else { comb };
                        let bytes = &buf[l.off as usize..(l.off + l.nb) as usize];
                        let mut words = vec![0u64; nw(l.nb * 8)];
                        for (i, b) in bytes.iter().enumerate() {
                            words[i / 8] |= (*b as u64) << (8 * (i % 8));
                        }
                        words
                    }
                    ref op => {
                        let args: Vec<&[u64]> = op
                            .args()
                            .iter()
                            .map(|&a| vals[a as usize].as_slice())
                            .collect();
                        let ws: Vec<u32> = op.args().iter().map(|&a| f.w(a)).collect();
                        eval_op(op, inst.w, &args, &ws)
                    }
                };
            }
            Item::WriteAt(..)
            | Item::Region(_)
            | Item::Push(_)
            | Item::PushAt(..)
            | Item::Break
            | Item::Print(_) => {
                unreachable!("cells have no regions")
            }
            Item::Write(l, v) => {
                let buf: &mut [u8] = if l.ff { ff } else { comb };
                for i in 0..l.nb as usize {
                    buf[l.off as usize + i] = (vals[v as usize][i / 8] >> (8 * (i % 8))) as u8;
                }
            }
        }
    }
}
