//! Simulation IR to LIR. Each expression carries the width and signedness
//! the interpreter's value would have at that point, and every operation
//! resizes its operands exactly as `Op::eval_value_*` does.

use super::{At, Func, Item, Loc, Op as L, V};
use crate::ir::sir;
use crate::ir::variable::native_bytes;
use crate::ir::{Op, Value, VarOffset};

#[derive(Clone, Copy)]
pub(super) struct T {
    v: V,
    /// The bits that are x or z, where some may be; a set value bit under
    /// one is z.
    x: Option<V>,
    w: u32,
    signed: bool,
}

/// An operand before it is sized: the unsized all-ones/all-zeros literal
/// has width 0 and fills whatever width it is expanded to.
#[derive(Clone, Copy)]
pub(super) enum E {
    Val(T),
    Fill { bit: bool, xz: bool, signed: bool },
}

pub(super) struct Conv {
    pub(super) f: Func,
    /// Storage and values have x and z bits, a variable's right after its
    /// value.
    pub(super) four: bool,
    /// Event code: a field of a wide variable is read and written by the
    /// words it touches.
    by_word: bool,
    /// The latest push of the value and of the x and z bits of a variable
    /// with its own next slot: its place in the body, the words its value
    /// came from, and the bytes it logs.
    pub(super) last_push: [Option<(usize, Loc, u32, u32)>; 2],
    /// Loop counters handed out.
    pub(super) counters: u32,
    /// How many loops the statement at hand is in.
    pub(super) loops: u32,
    /// Whether this is an event the simulator runs as a whole.
    pub(super) whole: bool,
    /// Whether statements stay behind their gates.
    pub(super) gates: bool,
}

/// The words bits `[lo, hi]` of the variable at `l` touch, and the first
/// bit of them.
fn touched_words(l: Loc, lo: u32, hi: u32) -> (Loc, u32) {
    let (a, b) = (lo / 64, hi / 64);
    let l = Loc {
        off: l.off + 8 * a,
        nb: 8 * (b - a + 1),
        ..l
    };
    (l, 64 * a)
}

/// The window of a runtime bit select, in a value raised by the elements
/// below the first so that no position is negative: window bit `j` is bit
/// `q + j` there, and counts only within the `span` bits from `lo`.
struct Geometry {
    /// Set where the index is not known: the window is nowhere.
    lost: Option<V>,
    q: V,
    lo: V,
    span: u32,
    below: u32,
    lim: u32,
    win: u32,
    /// An index in range has its whole window count.
    exact: bool,
    /// The window lies inside one word.
    inside: bool,
}

/// What `window` takes words of.
#[derive(Clone, Copy)]
enum Src {
    At(Loc),
    Val(V),
}

/// Where an assignment lands: a variable, or an element of an array.
#[derive(Clone, Copy)]
pub(super) struct Dest {
    /// The variable, or the array's first element.
    l: Loc,
    /// Where a flip-flop commits it.
    log: Option<u32>,
    /// The element's index, the distance between elements, and the bytes
    /// they span.
    at: Option<(V, u32, u32)>,
    wide: bool,
    /// Whether this is where the x and z bits go.
    xz: bool,
}

/// Where the x and z bits of the variable at `l` are.
pub(super) fn beside(l: Loc) -> Loc {
    Loc {
        off: l.off + l.nb,
        ..l
    }
}

impl Dest {
    fn beside(&self) -> Dest {
        Dest {
            l: beside(self.l),
            log: self.log.map(|o| o + self.l.nb),
            xz: true,
            ..*self
        }
    }
}

struct Place {
    q: V,
    valid: V,
    below: u32,
    a: u32,
    win: u32,
}

pub(super) type R<X> = Result<X, &'static str>;

fn words(v: &num_bigint::BigUint) -> Vec<u64> {
    v.to_u64_digits()
}

fn value_words(value: &Value) -> (Vec<u64>, Vec<u64>) {
    match value {
        Value::U64(x) => (vec![x.payload], vec![x.mask_xz]),
        Value::BigUint(x) => (words(x.payload()), words(x.mask_xz())),
    }
}

/// The widest value shifted by a runtime amount word by word; the code grows
/// with the width, so past it the shift goes through a window in memory.
const MAX_SHIFTED: u32 = 512;

/// Converts a straight-line statement list, or names the first statement
/// or expression the LIR does not cover.
pub fn convert(stmts: &[sir::Statement], four: bool) -> Result<Func, &'static str> {
    let mut c = Conv {
        by_word: false,
        ..Conv::event(four)
    };
    for s in stmts {
        c.stmt(s)?;
    }
    if c.f.inexact {
        return Err("partial write in a branch");
    }
    Ok(c.f)
}

/// A concatenation of nothing.
fn empty(e: &sir::Expression) -> bool {
    matches!(e, sir::Expression::Concatenation { elements, .. }
        if elements.iter().all(|(x, n, _)| *n == 0 || empty(x)))
}

fn loc(o: &VarOffset, nb: usize) -> R<Loc> {
    let off = u32::try_from(o.raw()).map_err(|_| "offset")?;
    // An address in the code is a signed 32-bit distance.
    if off as usize + 2 * nb > i32::MAX as usize {
        return Err("offset");
    }
    Ok(Loc {
        ff: o.is_ff(),
        off,
        nb: nb as u32,
    })
}

impl Conv {
    pub(super) fn event(four: bool) -> Self {
        Conv {
            f: Func::default(),
            four,
            by_word: true,
            last_push: [None; 2],
            counters: 0,
            loops: 0,
            whole: false,
            gates: false,
        }
    }

    pub(super) fn stmt(&mut self, s: &sir::Statement) -> R<()> {
        match s {
            sir::Statement::SequentialBlock(b) | sir::Statement::Gated(_, b) => self.block(b),
            sir::Statement::Assign(a) => {
                let logged = a.dst.is_ff() && !a.comb_direct;
                if logged && !self.by_word {
                    return Err("ff store");
                }
                let value = self.rhs(&a.expr, a.rhs_select, a.dst_width)?;
                let nb = native_bytes(a.dst_width);
                let cur = VarOffset::Ff(a.dst_ff_current_offset);
                let d = Dest {
                    l: loc(&a.dst, nb)?,
                    log: match logged {
                        true => Some(loc(&cur, nb)?.off),
                        false => None,
                    },
                    at: None,
                    wide: nb > 16,
                    xz: false,
                };
                self.store(&d, a.dst_width as u32, value, a.select, &a.dynamic_select)
            }
            sir::Statement::AssignDynamic(a) => {
                if !self.by_word {
                    return Err("dynamic store");
                }
                let nb = native_bytes(a.dst_width);
                let n = a.dst_num_elements;
                let stride = u32::try_from(a.dst_stride).map_err(|_| "array layout")?;
                if n == 0 || (stride as usize) < nb {
                    return Err("array layout");
                }
                let all = (stride as usize)
                    .checked_mul(n - 1)
                    .and_then(|x| x.checked_add(nb))
                    .and_then(|x| u32::try_from(x).ok())
                    .ok_or("array layout")?;
                let value = self.rhs(&a.expr, a.rhs_select, a.dst_width)?;
                let ie = self.expr(&a.dst_index_expr)?;
                let idx = self.sized(ie)?;
                let (inr, ix) = self.bounded(idx, n as u64);
                let cur = VarOffset::Ff(a.dst_ff_current_base_offset);
                let d = Dest {
                    l: loc(&a.dst_base, nb)?,
                    log: match a.dst_base.is_ff() && !a.comb_direct {
                        true => Some(loc(&cur, nb)?.off),
                        false => None,
                    },
                    at: Some((ix, stride, all)),
                    wide: nb > 16,
                    xz: false,
                };
                self.when(inr, |s| {
                    s.store(&d, a.dst_width as u32, value, a.select, &a.dynamic_select)
                })
            }
            sir::Statement::If(i) => {
                let c = match &i.cond {
                    Some(c) => {
                        let e = self.expr(c)?;
                        self.truth(e)?
                    }
                    None => self.f.zero(1),
                };
                self.branch(c, &i.true_side, |s| s.block(&i.false_side))
            }
            sir::Statement::Case(cs) => self.case(&cs.arms, &cs.default),
            sir::Statement::For(_) => Err("for"),
            _ => Err("statement"),
        }
    }

    /// The low `w` bits of `e`, none of them x or z.
    pub(super) fn known_bits(&mut self, e: &sir::Expression, w: u32) -> R<V> {
        let e = self.expr(e)?;
        let t = self.expand(e, w, false)?;
        if t.x.is_some_and(|x| !self.f.zero_range(x, 0, t.w)) {
            return Err("unknown bits");
        }
        Ok(self.resize(t.v, t.w, w))
    }

    /// The value an assignment stores, and whether a wider variable takes it
    /// sign-extended.
    fn rhs(
        &mut self,
        e: &sir::Expression,
        select: Option<(usize, usize)>,
        dst_width: usize,
    ) -> R<(E, bool)> {
        if dst_width == 0 {
            return Err("zero width");
        }
        let value = self.expr(e)?;
        let Some((beg, end)) = select else {
            return Ok((value, e.store_sign_extend_from(dst_width).is_some()));
        };
        if beg < end {
            return Err("reversed select");
        }
        let v = self.sized(value)?;
        let v = self.expand(E::Val(v), v.w.max(beg as u32 + 1), false)?;
        let w = (beg - end + 1) as u32;
        Ok((E::Val(self.field(v, end as u32, w, false)), false))
    }

    /// Assigns to the variable or element `d` of `w` bits, or to some of
    /// its bits.
    fn store(
        &mut self,
        d: &Dest,
        w: u32,
        (value, sign_extend): (E, bool),
        select: Option<(usize, usize)>,
        dynamic: &Option<Box<sir::DynamicBitSelect>>,
    ) -> R<()> {
        let nb = d.l.nb;
        let whole = (0, nb - 1);
        let value = match value {
            E::Fill { .. } => self.expand(value, w, false)?,
            E::Val(t) if sign_extend && t.w < w => self.expand(value, w, true)?,
            E::Val(t) => t,
        };
        let vw = value.w;
        let mut planes = vec![(*d, value.v)];
        if self.four {
            let x = match value.x {
                Some(x) => x,
                None => self.f.zero(vw),
            };
            planes.push((d.beside(), x));
        }
        if let Some(s) = dynamic {
            if self.by_word && nb > 8 {
                return self.window_store(&planes, w, vw, s);
            }
            let mut place = None;
            for (d, v) in &planes {
                let raw = self.part(d, 0, nb, w);
                let p = match place.take() {
                    Some(p) => p,
                    None => {
                        let g = self.geometry(s, w)?;
                        self.place(&g).ok_or("wide dynamic select store")?
                    }
                };
                let full = self.dstore(raw, w, (*v, vw), &p);
                place = Some(p);
                self.finish_store(d, full, 0, whole);
            }
            return Ok(());
        }
        if let Some((beg, end)) = select {
            if beg < end || end as u32 >= w {
                return Ok(());
            }
            let beg = (beg as u32).min(w - 1);
            let end = end as u32;
            for (d, v) in &planes {
                let piece = self.resize(*v, vw, beg - end + 1);
                if self.by_word && nb > 8 {
                    let (l, at) = touched_words(d.l, end, beg);
                    let off = l.off - d.l.off;
                    let cur = self.part(d, off, l.nb, (w - at).min(l.nb * 8));
                    let new = self.f.mk(L::Insert(cur, end - at, piece), l.nb * 8);
                    self.finish_store(d, new, off, (end / 8, beg / 8));
                    continue;
                }
                let raw = self.part(d, 0, nb, w);
                let cur = self.f.mk(L::Extract(raw, 0), w);
                let stored = self.f.mk(L::Insert(cur, end, piece), w);
                let full = self.f.mk(L::Zext(stored), nb * 8);
                self.finish_store(d, full, 0, whole);
            }
            return Ok(());
        }
        for (d, v) in &planes {
            let stored = self.resize(*v, vw, w);
            let full = self.f.mk(L::Zext(stored), nb * 8);
            self.finish_store(d, full, 0, whole);
        }
        Ok(())
    }

    fn finish_store(&mut self, d: &Dest, new: V, off: u32, changed: (u32, u32)) {
        if self.by_word {
            self.put(d, off, new, changed);
        } else {
            self.f.write(d.l, new);
        }
    }

    fn block(&mut self, stmts: &[sir::Statement]) -> R<()> {
        for s in stmts {
            self.stmt(s)?;
        }
        Ok(())
    }

    /// Runs both sides and keeps, per written range, the taken side's value:
    /// nothing a statement here computes can trap, so computing the side not
    /// taken changes nothing.
    fn branch(
        &mut self,
        c: V,
        taken: &[sir::Statement],
        other: impl FnOnce(&mut Self) -> R<()>,
    ) -> R<()> {
        let entry = self.f.begin();
        self.block(taken)?;
        let t = self.f.end(&entry);
        let entry = self.f.begin();
        other(self)?;
        let e = self.f.end(&entry);
        self.f.merge(c, &t, &e);
        Ok(())
    }

    /// The first arm whose condition holds runs, else the default.
    fn case(&mut self, arms: &[sir::CaseArm], default: &[sir::Statement]) -> R<()> {
        let Some((arm, rest)) = arms.split_first() else {
            return self.block(default);
        };
        let e = self.expr(&arm.cond)?;
        let c = self.truth(e)?;
        self.branch(c, &arm.body, |s| s.case(rest, default))
    }

    /// An index in at most 64 bits, all of them set where it needs more.
    fn saturated(&mut self, idx: T) -> T {
        if idx.w <= 64 {
            return idx;
        }
        let high = self.f.mk(L::Extract(idx.v, 64), idx.w - 64);
        let far = self.f.mk(L::RedOr(high), 1);
        let ones = self.k64(!0);
        let low = self.f.mk(L::Extract(idx.v, 0), 64);
        let lost = self.unknown(&idx);
        T {
            v: self.f.mk(L::Select(far, ones, low), 64),
            x: lost.map(|x| self.f.mk(L::Zext(x), 64)),
            w: 64,
            ..idx
        }
    }

    /// An index below `n`: whether it is (when it may not be), and the index
    /// as 64 bits, zero where it is not.
    fn bounded(&mut self, idx: T, n: u64) -> (Option<V>, V) {
        let fits = idx.w < 64 && (1u64 << idx.w) <= n;
        let ix = self.resize(idx.v, idx.w, 64);
        let known = self.unknown(&idx).map(|x| self.f.mk(L::Not(x), 1));
        if fits {
            return (known, ix);
        }
        let mut nw = vec![n];
        nw.resize(super::eval::nw(idx.w), 0);
        let nc = self.f.cnst(super::eval::norm(nw, idx.w), idx.w);
        let mut c = self.f.mk(L::Ult(idx.v, nc), 1);
        if let Some(k) = known {
            c = self.f.mk(L::And(c, k), 1);
        }
        let z = self.f.zero(64);
        (Some(c), self.f.mk(L::Select(c, ix, z), 64))
    }

    /// `x` shifted by a 64-bit `amt`, saturated, for any width: bits within
    /// a word move through the double-word shifts, then whole words by one
    /// select per bit of the word distance.
    fn shift(&mut self, op: fn(V, V) -> L, x: V, amt: V, w: u32) -> V {
        if w <= 64 || self.f.konst(amt).is_some() {
            return self.f.mk(op(x, amt), w);
        }
        let left = matches!(op(x, amt), L::Shl(..));
        let arith = matches!(op(x, amt), L::Ashr(..));
        let n = w.div_ceil(64);
        // A right shift takes its fill from above: work on whole words.
        let aw = n * 64;
        if w > MAX_SHIFTED {
            // A window on the value with its fill beside it.
            let lim = self.k64(aw as u64);
            let near = self.f.mk(L::Ult(amt, lim), 1);
            let amt = self.f.mk(L::Select(near, amt, lim), 64);
            let zero = self.f.zero(aw);
            let (both, q) = if left {
                let x = self.resize(x, w, aw);
                let q = self.f.mk(L::Sub(lim, amt), 64);
                (self.f.cat(&[zero, x]), q)
            } else if arith {
                (self.f.mk(L::Sext(x), 2 * aw), amt)
            } else {
                (self.f.mk(L::Zext(x), 2 * aw), amt)
            };
            let v = self.window(Src::Val(both), 2 * aw, q, aw, false);
            return self.f.mk(L::Extract(v, 0), w);
        }
        let mut cur = if arith {
            self.f.mk(L::Sext(x), aw)
        } else {
            self.resize(x, w, aw)
        };
        let fill = if arith {
            let top = self.f.mk(L::Extract(x, w - 1), 1);
            self.f.mk(L::Sext(top), 64)
        } else {
            self.f.zero(64)
        };
        let k = self.f.cnst(vec![63], 64);
        let s = self.f.mk(L::And(amt, k), 64);
        let k = self.f.cnst(vec![64], 64);
        let back = self.f.mk(L::Sub(k, s), 64);
        let words = |c: &mut Self, v: V| -> Vec<V> {
            (0..n).map(|j| c.f.mk(L::Extract(v, 64 * j), 64)).collect()
        };
        let old = words(self, cur);
        let at = |old: &[V], j: i64| {
            if (0..n as i64).contains(&j) {
                old[j as usize]
            } else {
                fill
            }
        };
        let mut new = Vec::new();
        for j in 0..n as i64 {
            let (near, far) = if left {
                let a = self.f.mk(L::Shl(at(&old, j), s), 64);
                (a, self.f.mk(L::Lshr(at(&old, j - 1), back), 64))
            } else {
                let a = self.f.mk(L::Lshr(at(&old, j), s), 64);
                (a, self.f.mk(L::Shl(at(&old, j + 1), back), 64))
            };
            new.push(self.f.mk(L::Or(near, far), 64));
        }
        cur = self.f.cat(&new);
        let mut bit = 0;
        while (1u32 << bit) < n {
            let c = self.f.mk(L::Extract(amt, 6 + bit), 1);
            let old = words(self, cur);
            let d = 1i64 << bit;
            let moved: Vec<V> = (0..n as i64)
                .map(|j| at(&old, if left { j - d } else { j + d }))
                .collect();
            let moved = self.f.cat(&moved);
            cur = self.f.mk(L::Select(c, moved, cur), aw);
            bit += 1;
        }
        let lim = self.f.cnst(vec![64u64 << bit], 64);
        let near = self.f.mk(L::Ult(amt, lim), 1);
        let all = self.f.cat(&vec![fill; n as usize]);
        let cur = self.f.mk(L::Select(near, cur, all), aw);
        self.f.mk(L::Extract(cur, 0), w)
    }

    /// `win` bits of the `lim`-bit value in `src` from bit `q`,
    /// which is below `lim`; past its end they are zero.  Only the words the
    /// window can touch are read.
    fn window(&mut self, src: Src, lim: u32, q: V, win: u32, aligned: bool) -> V {
        let n = match src {
            Src::At(at) => at.nb / 8,
            Src::Val(v) => self.f.w(v).div_ceil(64),
        };
        let word = |s: &mut Self, i: V| match src {
            Src::At(at) => s.f.load(at, i, 8, 64),
            Src::Val(v) => s.f.mk(L::Word(v, i), 64),
        };
        let k = self.f.cnst(vec![6], 64);
        let first = self.f.mk(L::Lshr(q, k), 64);
        let k = self.f.cnst(vec![63], 64);
        let s = self.f.mk(L::And(q, k), 64);
        let k = self.f.cnst(vec![64], 64);
        let back = self.f.mk(L::Sub(k, s), 64);
        let out = win.div_ceil(64);
        // A window that may start inside a word can reach one more.
        let need = if aligned {
            out
        } else {
            (win + 63).div_ceil(64)
        };
        let need = need.min(lim.div_ceil(64));
        let zero = self.f.zero(64);
        let words: Vec<V> = (0..need)
            .map(|j| {
                let k = self.f.cnst(vec![j as u64], 64);
                let i = self.f.mk(L::Add(first, k), 64);
                if j == 0 {
                    return word(self, i);
                }
                let k = self.f.cnst(vec![n as u64], 64);
                let c = self.f.mk(L::Ult(i, k), 1);
                let i = self.f.mk(L::Select(c, i, zero), 64);
                let x = word(self, i);
                self.f.mk(L::Select(c, x, zero), 64)
            })
            .collect();
        let parts: Vec<V> = (0..out as usize)
            .map(|j| {
                let lo = words.get(j).copied().unwrap_or(zero);
                let lo = self.f.mk(L::Lshr(lo, s), 64);
                match words.get(j + 1) {
                    Some(&hi) if !aligned => {
                        let hi = self.f.mk(L::Shl(hi, back), 64);
                        self.f.mk(L::Or(lo, hi), 64)
                    }
                    _ => lo,
                }
            })
            .collect();
        let v = self.f.cat(&parts);
        self.f.mk(L::Extract(v, 0), win)
    }

    /// The low `k` bits set, in an `a`-bit value.
    fn ones(&mut self, k: u32, a: u32) -> V {
        let mut w = super::eval::ones(k.min(a));
        w.resize(super::eval::nw(a), 0);
        self.f.cnst(w, a)
    }

    /// Where the window of `d` lies for its index, in a value of `lim` bits.
    fn geometry(&mut self, d: &sir::DynamicBitSelect, lim: u32) -> R<Geometry> {
        let ew = u32::try_from(d.elem_width).map_err(|_| "wide select")?;
        let n = u32::try_from(d.num_elements).map_err(|_| "wide select")?;
        let adj = u32::try_from(d.low_adjust).map_err(|_| "wide select")?;
        let win = u32::try_from(d.window).map_err(|_| "wide select")?;
        if ew == 0 || win == 0 || n == 0 || lim == 0 {
            return Err("zero width");
        }
        let below = adj.checked_mul(ew).ok_or("wide select")?;
        let end = d.limit.unwrap_or(lim);
        if end == 0 || (d.limit.is_some() && d.row_elements.is_some()) {
            return Err("limited select");
        }
        lim.checked_add(below).ok_or("wide select")?;
        let ie = self.expr(&d.index_expr)?;
        let idx = self.sized(ie)?;
        let idx = self.saturated(idx);
        let lost = self.unknown(&idx);
        let ix = self.resize(idx.v, idx.w, 64);
        let times_ew = |s: &mut Self, x: V| {
            if ew == 1 {
                x
            } else {
                let k = s.k64(ew as u64);
                s.f.mk(L::Mul(x, k), 64)
            }
        };
        let (q, lo, span) = match d.row_elements {
            None => {
                // Past the elements the window leaves the span; only a
                // product that wraps needs the index clamped first.
                let ebits = 32 - (ew - 1).leading_zeros();
                let ix = if idx.w + ebits <= 64 {
                    ix
                } else {
                    let lim = self.k64((adj + n) as u64);
                    let c = self.f.mk(L::Ult(ix, lim), 1);
                    self.f.mk(L::Select(c, ix, lim), 64)
                };
                let q = times_ew(self, ix);
                let elems = ew.checked_mul(n).ok_or("wide select")?;
                (q, self.k64(below as u64), elems.min(lim).min(end))
            }
            Some(row) => {
                let row = u32::try_from(row).map_err(|_| "wide select")?;
                let stride = (row + adj).next_power_of_two();
                let erow = ew.checked_mul(row).ok_or("wide select")?;
                let k = self.k64((stride - 1) as u64);
                let within = self.f.mk(L::And(ix, k), 64);
                let k = self.k64(stride.trailing_zeros() as u64);
                let r = self.f.mk(L::Lshr(ix, k), 64);
                let k = self.k64(erow as u64);
                let start = self.f.mk(L::Mul(r, k), 64);
                let off = times_ew(self, within);
                let q = self.f.mk(L::Add(start, off), 64);
                let k = self.k64(below as u64);
                let lo = self.f.mk(L::Add(start, k), 64);
                let fits = idx.w < 64 && (1u64 << idx.w) <= n as u64;
                let q = if fits {
                    q
                } else {
                    let nc = self.k64(n as u64);
                    let c = self.f.mk(L::Ult(ix, nc), 1);
                    let far = self.k64(1 << 40);
                    self.f.mk(L::Select(c, q, far), 64)
                };
                (q, lo, erow)
            }
        };
        let whole = d.row_elements.is_none() && adj == 0 && win <= ew;
        Ok(Geometry {
            lost,
            q,
            lo,
            span,
            below,
            lim,
            win,
            exact: whole && ew.checked_mul(n).is_some_and(|x| x <= lim.min(end)),
            inside: whole && 64u32.is_multiple_of(ew),
        })
    }

    /// The bits that count as a value, or `None` when that is too wide to
    /// shift.
    fn place(&mut self, g: &Geometry) -> Option<Place> {
        let a = g.lim + g.below;
        if a > MAX_SHIFTED {
            return None;
        }
        let m = self.ones(g.span, a);
        let mut valid = self.shift(L::Shl, m, g.lo, a);
        if let Some(c) = g.lost {
            let none = self.f.zero(a);
            valid = self.f.mk(L::Select(c, none, valid), a);
        }
        Some(Place {
            q: g.q,
            valid,
            below: g.below,
            a,
            win: g.win,
        })
    }

    /// The bits of the window that count: whether there are any, the first
    /// one's position in the variable, the end of them, and how many bits
    /// of the window come before.
    fn clip(&mut self, g: &Geometry) -> (V, V, V, V) {
        let (lt, sel) = (
            |s: &mut Self, a, b| s.f.mk(L::Ult(a, b), 1),
            |s: &mut Self, c, a, b| s.f.mk(L::Select(c, a, b), 64),
        );
        let zero = self.k64(0);
        let (beg, skip) = if self.f.konst(g.lo).is_some_and(super::eval::is_zero) {
            (g.q, zero)
        } else {
            let c = lt(self, g.q, g.lo);
            let beg = sel(self, c, g.lo, g.q);
            (beg, self.f.mk(L::Sub(beg, g.q), 64))
        };
        let k = self.k64(g.span as u64);
        let mut end = self.f.mk(L::Add(g.lo, k), 64);
        let top = self.k64((g.lim + g.below) as u64);
        if self.f.konst(end).is_none() {
            let c = lt(self, end, top);
            end = sel(self, c, end, top);
        }
        let k = self.k64(g.win as u64);
        let last = self.f.mk(L::Add(g.q, k), 64);
        let c = lt(self, last, end);
        let end = sel(self, c, last, end);
        let mut any = lt(self, beg, end);
        if let Some(c) = g.lost {
            let k = self.f.mk(L::Not(c), 1);
            any = self.f.mk(L::And(any, k), 1);
        }
        let k = self.k64(g.below as u64);
        let beg = self.f.mk(L::Sub(beg, k), 64);
        let end = self.f.mk(L::Sub(end, k), 64);
        (any, beg, end, skip)
    }

    /// The low `w` bits of an expression's value, zero where a bit of it is
    /// x or z.
    pub(super) fn truncated(&mut self, e: E, w: u32) -> R<V> {
        let t = self.sized(e)?;
        let v = self.resize(t.v, t.w, w);
        Ok(match self.unknown(&t) {
            Some(c) => {
                let zero = self.f.zero(w);
                self.f.mk(L::Select(c, zero, v), w)
            }
            None => v,
        })
    }

    fn k64(&mut self, x: u64) -> V {
        self.f.cnst(vec![x], 64)
    }

    /// `DynamicBitSelect::read_value` on `src` and its x and z bits, the
    /// variable stored at `at` when known.
    fn dsel(
        &mut self,
        src: (V, Option<V>),
        at: Option<Loc>,
        d: &sir::DynamicBitSelect,
    ) -> R<(V, Option<V>)> {
        let ew = u32::try_from(d.elem_width).map_err(|_| "wide select")?;
        let n = u32::try_from(d.num_elements).map_err(|_| "wide select")?;
        let total = match d.row_elements {
            None => n,
            Some(row) => {
                let row = u32::try_from(row).map_err(|_| "wide select")?;
                let adj = u32::try_from(d.low_adjust).map_err(|_| "wide select")?;
                n / (row + adj).next_power_of_two() * row
            }
        };
        let lim = ew.checked_mul(total).ok_or("wide select")?;
        let sw = self.f.w(src.0);
        if self.four && lim > sw {
            return Err("select past storage");
        }
        let win = u32::try_from(d.window).map_err(|_| "wide select")?;
        let at = at.filter(|at| {
            at.nb % 8 == 0 && self.f.stored(at) && (!self.four || self.f.stored(&beside(*at)))
        });
        // Each plane, the x and z bits last, with where it is stored.
        let mut planes = vec![(src.0, at)];
        planes.extend(src.1.map(|x| (x, at.map(beside))));
        // The bits of the window that count, where some may not.
        let valid;
        let mut out = Vec::new();
        if lim > 64
            && lim == sw
            && d.limit.is_none_or(|end| lim <= end)
            && d.row_elements.is_none()
            && d.low_adjust == 0
            && win > 0
            && at.is_some()
        {
            let ie = self.expr(&d.index_expr)?;
            let idx = self.sized(ie)?;
            let (inr, ix) = self.bounded(idx, n as u64);
            let whole = win == ew && (matches!(ew, 8 | 16 | 32) || ew.is_multiple_of(64));
            for (_, at) in planes {
                let at = at.expect("stored");
                let el = if whole {
                    let region = Loc { nb: lim / 8, ..at };
                    self.f.load(region, ix, ew / 8, ew)
                } else {
                    let k = self.f.cnst(vec![ew as u64], 64);
                    let q = self.f.mk(L::Mul(ix, k), 64);
                    let aligned = win <= ew && 64u32.is_multiple_of(ew);
                    self.window(Src::At(at), lim, q, win, aligned)
                };
                out.push(match inr {
                    Some(c) => {
                        let z = self.f.zero(win);
                        self.f.mk(L::Select(c, el, z), win)
                    }
                    None => el,
                });
            }
            // A window past the end counts only up to it.
            valid = if !self.four {
                None
            } else if win > ew {
                let k = self.k64(ew as u64);
                let q = self.f.mk(L::Mul(ix, k), 64);
                let lim = self.k64(lim as u64);
                let left = self.f.mk(L::Sub(lim, q), 64);
                let m = self.low_bits(left, win);
                Some(match inr {
                    Some(c) => {
                        let z = self.f.zero(win);
                        self.f.mk(L::Select(c, m, z), win)
                    }
                    None => m,
                })
            } else {
                inr.map(|c| self.f.mk(L::Sext(c), win))
            };
            return self.selected(out, valid);
        }
        let g = self.geometry(d, lim)?;
        if let Some(p) = self.place(&g) {
            for (src, _) in planes {
                let x = self.resize(src, sw, sw.min(lim));
                let x = self.resize(x, sw.min(lim), p.a);
                let k = self.f.cnst(vec![p.below as u64], 64);
                let x = self.shift(L::Shl, x, k, p.a);
                let x = self.f.mk(L::And(x, p.valid), p.a);
                let r = self.shift(L::Lshr, x, p.q, p.a);
                out.push(self.resize(r, p.a, p.win));
            }
            valid = self.four.then(|| {
                let m = self.shift(L::Lshr, p.valid, p.q, p.a);
                self.resize(m, p.a, p.win)
            });
        } else {
            let (any, beg, end, skip) = self.clip(&g);
            let zero = self.k64(0);
            let from = self.f.mk(L::Select(any, beg, zero), 64);
            let mut kept = None;
            for (src, at) in planes {
                let src = match at {
                    Some(at) if lim <= at.nb * 8 => Src::At(at),
                    _ => Src::Val(self.resize(src, sw, lim)),
                };
                let mut x = self.window(src, lim, from, win, g.inside);
                if !g.exact {
                    let len = self.f.mk(L::Sub(end, beg), 64);
                    let m = self.low_bits(len, win);
                    x = self.f.mk(L::And(x, m), win);
                    x = self.shift(L::Shl, x, skip, win);
                    kept = Some(m);
                }
                let z = self.f.zero(win);
                out.push(self.f.mk(L::Select(any, x, z), win));
            }
            valid = self.four.then(|| match kept {
                Some(m) => {
                    let m = self.shift(L::Shl, m, skip, win);
                    let z = self.f.zero(win);
                    self.f.mk(L::Select(any, m, z), win)
                }
                None => self.f.mk(L::Sext(any), win),
            });
        }
        self.selected(out, valid)
    }

    /// The window read from each plane, all x where `valid` is clear.
    fn selected(&mut self, out: Vec<V>, valid: Option<V>) -> R<(V, Option<V>)> {
        let x = match (self.four, valid) {
            (false, _) => None,
            (true, None) => out.get(1).copied(),
            (true, Some(m)) => {
                let win = self.f.w(m);
                let gone = self.f.mk(L::Not(m), win);
                let x = out.get(1).copied();
                self.or_xz(x, Some(gone), win)
            }
        };
        Ok((out[0], x))
    }

    /// The low `n` bits set, of `w`.
    fn low_bits(&mut self, n: V, w: u32) -> V {
        let ones = self.ones(w, w);
        let m = self.shift(L::Shl, ones, n, w);
        self.f.mk(L::Not(m), w)
    }

    /// `AssignStatement` through a runtime window: the window's bits of the
    /// value replace those of the variable they land on.
    fn dstore(&mut self, raw: V, dst_width: u32, (v, vw): (V, u32), p: &Place) -> V {
        let nb = self.f.w(raw);
        let cur = self.f.mk(L::Extract(raw, 0), dst_width);
        let cur = self.resize(cur, dst_width, p.a);
        let k = self.f.cnst(vec![p.below as u64], 64);
        let cur = self.shift(L::Shl, cur, k, p.a);
        let kw = p.win.min(p.a);
        let m = self.ones(kw, p.a);
        let m = self.shift(L::Shl, m, p.q, p.a);
        let m = self.f.mk(L::And(m, p.valid), p.a);
        let v = self.resize(v, vw, kw);
        let v = self.resize(v, kw, p.a);
        let v = self.shift(L::Shl, v, p.q, p.a);
        let keep = self.f.mk(L::Not(m), p.a);
        let kept = self.f.mk(L::And(cur, keep), p.a);
        let put = self.f.mk(L::And(v, m), p.a);
        let new = self.f.mk(L::Or(kept, put), p.a);
        let new = self.f.mk(L::Extract(new, p.below), dst_width);
        self.f.mk(L::Zext(new), nb)
    }

    /// Bytes `[off, off + nb)` of `d`, of which `bits` bits may be set.
    fn part(&mut self, d: &Dest, off: u32, nb: u32, bits: u32) -> V {
        let l = Loc {
            off: d.l.off + off,
            nb,
            ..d.l
        };
        match d.at {
            None => self.f.read(l, bits),
            Some((i, stride, all)) => {
                let region = Loc { nb: all - off, ..l };
                self.f.load(region, i, stride, nb * 8)
            }
        }
    }

    /// Stores `new` to the bytes of `d` from `off`, of which the ones in
    /// `changed` may differ.
    fn put(&mut self, d: &Dest, off: u32, new: V, changed: (u32, u32)) {
        let Some((i, stride, all)) = d.at else {
            let log = d.log.map(|off| Loc { off, ..d.l });
            return self.assign(d, log, new, off, changed);
        };
        let at = |base: u32, nb: u32| At {
            all: Loc {
                off: base + off,
                nb: all - off,
                ..d.l
            },
            i,
            stride,
            nb,
        };
        let nb = self.f.w(new) / 8;
        if d.log != Some(d.l.off) {
            self.f.write_at(at(d.l.off, nb), new);
        }
        if let Some(cur) = d.log {
            let item = Item::PushAt(at(cur, nb), new, d.wide);
            self.f.body.push(item);
        }
    }

    /// The `nb`-byte element at `stride * i` bytes of `d`.
    fn sub(&mut self, d: &Dest, i: V, stride: u32, nb: u32) -> Dest {
        let (i, stride, all) = match d.at {
            None => (i, stride, d.l.nb),
            Some((j, outer, all)) => {
                let k = self.k64(outer as u64);
                let a = self.f.mk(L::Mul(j, k), 64);
                let k = self.k64(stride as u64);
                let b = self.f.mk(L::Mul(i, k), 64);
                (self.f.mk(L::Add(a, b), 64), 1, all)
            }
        };
        Dest {
            l: Loc { nb, ..d.l },
            at: Some((i, stride, all)),
            ..*d
        }
    }

    /// Runs `code` where `c` holds, or always.
    fn when(&mut self, c: Option<V>, code: impl FnOnce(&mut Self) -> R<()>) -> R<()> {
        match c {
            Some(c) => self.region(c, code, |_| Ok(())),
            None => code(self),
        }
    }

    /// `dstore` on a variable of several words, touching only the words the
    /// window reaches: each of `planes` takes its value of `vw` bits.
    fn window_store(
        &mut self,
        planes: &[(Dest, V)],
        dst_width: u32,
        vw: u32,
        s: &sir::DynamicBitSelect,
    ) -> R<()> {
        let g = self.geometry(s, dst_width)?;
        let win = g.win;
        let planes: Vec<(Dest, V)> = planes
            .iter()
            .map(|&(d, v)| (d, self.resize(v, vw, win)))
            .collect();
        let ew = s.elem_width as u32;
        if g.exact && ew.is_multiple_of(64) {
            let ie = self.expr(&s.index_expr)?;
            let idx = self.sized(ie)?;
            let (inr, ix) = self.bounded(idx, s.num_elements as u64);
            let nb = win.div_ceil(64) * 8;
            let planes: Vec<(Dest, V)> = planes
                .iter()
                .map(|&(d, v)| (self.sub(&d, ix, ew / 8, nb), v))
                .collect();
            return self.when(inr, |s| {
                for (e, value) in &planes {
                    let old = s.part(e, 0, nb, nb * 8);
                    let new = s.f.mk(L::Insert(old, 0, *value), nb * 8);
                    s.put(e, 0, new, (0, nb - 1));
                }
                Ok(())
            });
        }
        let (any, beg, end, skip) = self.clip(&g);
        let planes: Vec<(Dest, V)> = planes
            .iter()
            .map(|&(d, v)| (d, self.shift(L::Lshr, v, skip, win)))
            .collect();
        let k = self.k64(6);
        let first = self.f.mk(L::Lshr(beg, k), 64);
        let k = self.k64(63);
        let s = self.f.mk(L::And(beg, k), 64);
        let n = if g.inside {
            1
        } else {
            ((win + 62) / 64 + 1).min(planes[0].0.l.nb / 8)
        };
        self.when(Some(any), |c| {
            c.window_words(&planes, (first, s, end), &g, 0, n)
        })
    }

    /// Stores the words of the window from the `j`th on, the values of
    /// `planes` moved up by `s` bits from word `first`.
    fn window_words(
        &mut self,
        planes: &[(Dest, V)],
        (first, s, end): (V, V, V),
        g: &Geometry,
        j: u32,
        n: u32,
    ) -> R<()> {
        let win = g.win;
        let k = self.k64(64);
        let back = self.f.mk(L::Sub(k, s), 64);
        // Word `j` of a value of the window's width, moved up.
        let moved = |c: &mut Self, x: V| {
            let word = |c: &mut Self, j: u32| {
                if 64 * j >= win {
                    return c.k64(0);
                }
                let e = c.f.mk(L::Extract(x, 64 * j), (win - 64 * j).min(64));
                c.f.mk(L::Zext(e), 64)
            };
            let near = word(c, j);
            let near = c.f.mk(L::Shl(near, s), 64);
            if j == 0 {
                return near;
            }
            let far = word(c, j - 1);
            let far = c.f.mk(L::Lshr(far, back), 64);
            c.f.mk(L::Or(near, far), 64)
        };
        let k = self.k64(j as u64);
        let i = self.f.mk(L::Add(first, k), 64);
        let m = if g.exact {
            let ones = self.ones(win, win);
            moved(self, ones)
        } else {
            let k = self.k64(6);
            let at = self.f.mk(L::Shl(i, k), 64);
            let left = self.f.mk(L::Sub(end, at), 64);
            let one = self.k64(1);
            let m = self.f.mk(L::Shl(one, left), 64);
            let m = self.f.mk(L::Sub(m, one), 64);
            if j == 0 {
                let ones = self.k64(!0);
                let low = self.f.mk(L::Shl(ones, s), 64);
                self.f.mk(L::And(m, low), 64)
            } else {
                m
            }
        };
        for (d, src) in planes {
            let v = moved(self, *src);
            let e = self.sub(d, i, 8, 8);
            let old = self.part(&e, 0, 8, 64);
            let keep = self.f.mk(L::Not(m), 64);
            let old = self.f.mk(L::And(old, keep), 64);
            let v = self.f.mk(L::And(v, m), 64);
            let new = self.f.mk(L::Or(old, v), 64);
            self.put(&e, 0, new, (0, 7));
        }
        if j + 1 == n {
            return Ok(());
        }
        let k = self.k64(j as u64 + 1);
        let i = self.f.mk(L::Add(first, k), 64);
        let k = self.k64(6);
        let at = self.f.mk(L::Shl(i, k), 64);
        let more = self.f.mk(L::Ult(at, end), 1);
        self.when(Some(more), |c| {
            c.window_words(planes, (first, s, end), g, j + 1, n)
        })
    }

    /// Stores `new` to the bytes of the variable `d` from `at`, of which
    /// the ones in `changed` may differ; `log` is where a flip-flop commits.
    fn assign(&mut self, d: &Dest, log: Option<Loc>, new: V, at: u32, changed: (u32, u32)) {
        let l = d.l;
        let part = |l: Loc| Loc {
            off: l.off + at,
            nb: self.f.w(new) / 8,
            ..l
        };
        let to = part(l);
        let Some(cur) = log else {
            return self.f.write(to, new);
        };
        let from = part(cur);
        // Without a slot of its own for the next value, reads in the event
        // see the current one.
        if l != cur {
            self.f.write(to, new);
        }
        self.push(cur, from, new, changed, (l != cur, d.xz));
    }

    /// Logs the `changed` bytes of the variable at `var`; `from` are the
    /// bytes `new` holds. Where `new` has every write so far, it takes over
    /// the push of neighbouring bytes just before.
    fn push(&mut self, var: Loc, from: Loc, new: V, changed: (u32, u32), (all, xz): (bool, bool)) {
        let (mut lo, mut hi) = changed;
        if all
            && let Some((i, words, a, b)) = self.last_push[xz as usize]
            && words == from
            && a <= hi + 1
            && lo <= b + 1
            && self.f.body[i..]
                .iter()
                .all(|it| matches!(it, Item::Def(_) | Item::Write(..) | Item::Push(_)))
        {
            lo = lo.min(a);
            hi = hi.max(b);
            self.f.body.remove(i);
            if let Some(other) = &mut self.last_push[!xz as usize]
                && other.0 > i
            {
                other.0 -= 1;
            }
        }
        self.last_push[xz as usize] = all.then_some((self.f.body.len(), from, lo, hi));
        let wide = var.nb > 16;
        let (start, nb) = if wide {
            (lo, hi - lo + 1)
        } else {
            crate::write_log::log_window_for_span(lo as usize, hi as usize, var.nb as usize)
                .map_or((0, var.nb), |(s, n)| (s as u32, n as u32))
        };
        let to = Loc {
            off: var.off + start,
            nb,
            ..var
        };
        // A window past the words at hand is the variable's own bytes.
        let v = if from.off <= to.off && to.off + nb <= from.off + from.nb {
            self.f.mk(L::Extract(new, 8 * (to.off - from.off)), 8 * nb)
        } else {
            unreachable!("a window of the bytes changed lies in their words")
        };
        self.f.body.push(Item::Push(super::Push { to, v, wide }));
    }

    /// Truncates or zero-extends to exactly `w` bits.
    fn resize(&mut self, v: V, vw: u32, w: u32) -> V {
        if vw >= w {
            self.f.mk(L::Extract(v, 0), w)
        } else {
            self.f.mk(L::Zext(v), w)
        }
    }

    fn sized(&mut self, e: E) -> R<T> {
        match e {
            E::Val(t) => Ok(t),
            E::Fill { .. } => Err("unsized literal"),
        }
    }

    /// `Value::expand`: never narrows; sign-extends only a signed value
    /// expanded with `use_sign`.
    fn expand(&mut self, e: E, w: u32, use_sign: bool) -> R<T> {
        match e {
            E::Fill { bit, xz, .. } => {
                if w == 0 {
                    return Err("zero width");
                }
                Ok(T {
                    v: match bit {
                        true => self.ones(w, w),
                        false => self.f.zero(w),
                    },
                    x: (self.four && xz).then(|| self.ones(w, w)),
                    w,
                    signed: false,
                })
            }
            E::Val(t) if t.w >= w => Ok(t),
            E::Val(t) => {
                let ext = t.signed && use_sign;
                let mut wider = |v| {
                    let op = if ext { L::Sext(v) } else { L::Zext(v) };
                    self.f.mk(op, w)
                };
                Ok(T {
                    v: wider(t.v),
                    x: t.x.map(wider),
                    w,
                    signed: ext,
                })
            }
        }
    }

    /// `w` bits of `t` from bit `lo`.
    fn field(&mut self, t: T, lo: u32, w: u32, signed: bool) -> T {
        let mut part = |v| self.f.mk(L::Extract(v, lo), w);
        T {
            v: part(t.v),
            x: t.x.map(part),
            w,
            signed,
        }
    }

    /// `t` truncated or zero-extended to `w` bits.
    fn fit(&mut self, t: T, w: u32) -> T {
        T {
            v: self.resize(t.v, t.w, w),
            x: t.x.map(|x| self.resize(x, t.w, w)),
            w,
            ..t
        }
    }

    /// `x`, unless none of its bits can be set.
    fn some_xz(&self, x: V) -> Option<V> {
        (!self.f.zero_range(x, 0, self.f.w(x))).then_some(x)
    }

    fn or_xz(&mut self, a: Option<V>, b: Option<V>, w: u32) -> Option<V> {
        match (a, b) {
            (Some(a), Some(b)) => Some(self.f.mk(L::Or(a, b), w)),
            (a, b) => a.or(b),
        }
    }

    /// Whether some bit of `t` is x or z, where one can be.
    fn unknown(&mut self, t: &T) -> Option<V> {
        let x = self.some_xz(t.x?)?;
        Some(self.f.mk(L::RedOr(x), 1))
    }

    fn either_unknown(&mut self, a: &T, b: &T) -> Option<V> {
        let (a, b) = (self.unknown(a), self.unknown(b));
        self.or_xz(a, b, 1)
    }

    /// `v` with the bits set in `x` cleared.
    fn known(&mut self, v: V, x: Option<V>) -> V {
        let Some(x) = x else { return v };
        let w = self.f.w(v);
        let keep = self.f.mk(L::Not(x), w);
        self.f.mk(L::And(v, keep), w)
    }

    /// The bits known to be the same in both, and where there are none.
    fn common_bits(&mut self, a: &T, b: &T) -> (V, V) {
        let x = self.or_xz(a.x, b.x, a.w);
        let differ = self.f.mk(L::Xor(a.v, b.v), a.w);
        let differ = match x {
            Some(x) => self.f.mk(L::Or(differ, x), a.w),
            None => differ,
        };
        (self.known(a.v, Some(differ)), differ)
    }

    /// `t`, or all x where `c` is set.
    fn all_x(&mut self, t: T, c: Option<V>) -> T {
        let Some(c) = c else { return t };
        let m = self.f.mk(L::Sext(c), t.w);
        T {
            v: self.known(t.v, Some(m)),
            x: self.or_xz(t.x, Some(m), t.w),
            ..t
        }
    }

    /// One bit, x where `x` is set.
    fn bit_to(&mut self, b: V, x: Option<V>, w: usize) -> R<E> {
        let w = (w as u32).max(1);
        let b = self.known(b, x);
        let t = T {
            v: b,
            x,
            w: 1,
            signed: false,
        };
        Ok(E::Val(self.fit(t, w)))
    }

    /// Whether some bit is known to be set.
    pub(super) fn truth(&mut self, e: E) -> R<V> {
        let t = self.expand(e, 1, false)?;
        let v = self.known(t.v, t.x);
        Ok(self.f.mk(L::RedOr(v), 1))
    }

    /// Whether some bit is not known to be clear.
    fn maybe(&mut self, t: &T) -> V {
        let v = match t.x {
            Some(x) => self.f.mk(L::Or(t.v, x), t.w),
            None => t.v,
        };
        self.f.mk(L::RedOr(v), 1)
    }

    /// The bytes `l` of the variable at `var`, of which `bits` bits may be
    /// set.
    fn read_part(&mut self, l: Loc, var: Loc, bits: u32) -> T {
        T {
            v: self.f.read(l, bits),
            x: self.four.then(|| {
                let off = l.off + var.nb;
                self.f.read(Loc { off, ..l }, bits)
            }),
            w: l.nb * 8,
            signed: false,
        }
    }

    pub(super) fn expr(&mut self, e: &sir::Expression) -> R<E> {
        let mut r = self.operation(e)?;
        // An operator's result is as signed as its context says, whatever its
        // operands were: a cast is only noted there.
        if let sir::Expression::Unary { expr_context, .. }
        | sir::Expression::Binary { expr_context, .. }
        | sir::Expression::Ternary { expr_context, .. } = e
            && let E::Val(t) = &mut r
        {
            t.signed = expr_context.signed;
        }
        Ok(r)
    }

    fn operation(&mut self, e: &sir::Expression) -> R<E> {
        match e {
            sir::Expression::Variable {
                var_offset,
                select,
                dynamic_select,
                width,
                var_full_width,
                expr_context,
            } => {
                let read_width = match (select, dynamic_select) {
                    (_, Some(_)) => *var_full_width,
                    (Some((beg, _)), None) => (*var_full_width).max(*width).max(beg + 1),
                    (None, None) => (*var_full_width).max(*width),
                };
                let nb = native_bytes(read_width);
                if nb != native_bytes(*var_full_width) {
                    return Err("read past variable");
                }
                let l = loc(var_offset, nb)?;
                if self.by_word
                    && nb > 8
                    && dynamic_select.is_none()
                    && let Some((beg, end)) = *select
                    && beg >= end
                    && beg < nb * 8
                {
                    let (end, w) = (end as u32, (beg - end + 1) as u32);
                    let var = l;
                    let (l, at) = touched_words(l, end, beg as u32);
                    let bits = (*var_full_width as u32).saturating_sub(at).min(l.nb * 8);
                    let raw = self.read_part(l, var, bits);
                    return Ok(E::Val(self.field(raw, end - at, w, expr_context.signed)));
                }
                let raw = self.read_part(l, l, *var_full_width as u32);
                if let Some(d) = dynamic_select {
                    let (v, x) = self.dsel((raw.v, raw.x), Some(l), d)?;
                    if self.f.w(v) as usize != *width {
                        return Err("dynamic select width");
                    }
                    return Ok(E::Val(T {
                        v,
                        x,
                        w: *width as u32,
                        signed: expr_context.signed,
                    }));
                }
                let (lo, w) = match select {
                    None => {
                        if width != var_full_width {
                            return Err("narrow read");
                        }
                        (0, *width as u32)
                    }
                    Some((beg, end)) => {
                        if beg < end || *beg >= nb * 8 {
                            return Err("select past storage");
                        }
                        (*end as u32, (beg - end + 1) as u32)
                    }
                };
                if w == 0 {
                    return Err("zero width");
                }
                Ok(E::Val(self.field(raw, lo, w, expr_context.signed)))
            }
            sir::Expression::Value { value, .. } => {
                // Two-state code takes the payload of x and z bits.
                let w = value.width() as u32;
                let (p, m) = value_words(value);
                let some = |w: &[u64]| w.first().is_some_and(|&x| x != 0);
                if w == 0 {
                    return Ok(E::Fill {
                        bit: some(&p),
                        xz: some(&m),
                        signed: value.signed(),
                    });
                }
                Ok(E::Val(T {
                    v: self.f.cnst(p, w),
                    x: (self.four && value.is_xz()).then(|| self.f.cnst(m, w)),
                    w,
                    signed: value.signed(),
                }))
            }
            sir::Expression::Unary {
                op,
                x,
                expr_context,
                ..
            } => {
                let width = expr_context.width as u32;
                let signed = expr_context.signed;
                let xe = self.expr(x)?;
                match op {
                    Op::Add => Ok(E::Val(self.expand(xe, width, signed)?)),
                    Op::Sub | Op::BitNot => {
                        let t = self.expand(xe, width, signed)?;
                        let lost = self.unknown(&t);
                        let t = self.fit(t, width);
                        if *op == Op::Sub {
                            let z = self.f.zero(t.w);
                            let v = self.f.mk(L::Sub(z, t.v), t.w);
                            let t = T { v, x: None, ..t };
                            return Ok(E::Val(self.all_x(t, lost)));
                        }
                        let v = self.f.mk(L::Not(t.v), t.w);
                        let v = self.known(v, t.x);
                        Ok(E::Val(T { v, ..t }))
                    }
                    Op::BitAnd
                    | Op::BitNand
                    | Op::BitOr
                    | Op::BitNor
                    | Op::LogicNot
                    | Op::BitXor
                    | Op::BitXnor => {
                        let t = self.sized(xe)?;
                        let lost = self.unknown(&t);
                        // Set where the known bits settle the result.
                        let mut settled = None;
                        let r = match op {
                            Op::BitAnd | Op::BitNand => {
                                let v = match t.x {
                                    Some(x) => self.f.mk(L::Or(t.v, x), t.w),
                                    None => t.v,
                                };
                                L::RedAnd(v)
                            }
                            Op::BitOr | Op::BitNor | Op::LogicNot => L::RedOr(self.known(t.v, t.x)),
                            _ => L::RedXor(t.v),
                        };
                        let mut b = self.f.mk(r, 1);
                        if lost.is_some() {
                            settled = match op {
                                Op::BitAnd | Op::BitNand => Some(self.f.mk(L::Not(b), 1)),
                                Op::BitOr | Op::BitNor | Op::LogicNot => Some(b),
                                _ => None,
                            };
                        }
                        let x = lost.map(|c| self.known(c, settled));
                        if matches!(op, Op::BitNand | Op::BitNor | Op::LogicNot | Op::BitXnor) {
                            b = self.f.mk(L::Not(b), 1);
                        }
                        self.bit_to(b, x, expr_context.width)
                    }
                    _ => Err("unary op"),
                }
            }
            sir::Expression::Binary {
                x,
                op,
                y,
                expr_context,
                ..
            } => self.binary(x, *op, y, expr_context),
            sir::Expression::Resize {
                x,
                width,
                sign_extend,
                expr_context,
            } => {
                let w = *width as u32;
                if w == 0 {
                    return Err("zero width");
                }
                let xe = match self.expr(x)? {
                    E::Val(t) => E::Val(T {
                        signed: *sign_extend,
                        ..t
                    }),
                    f => f,
                };
                let t = self.expand(xe, w, *sign_extend)?;
                Ok(E::Val(self.field(t, 0, w, expr_context.signed)))
            }
            sir::Expression::Concatenation {
                elements,
                expr_context,
                ..
            } => {
                let mut parts = Vec::new();
                for (x, repeat, width) in elements {
                    if *repeat == 0 || *width == 0 || empty(x) {
                        continue;
                    }
                    let t = self.expr(x)?;
                    let t = self.sized(t)?;
                    for _ in 0..*repeat {
                        parts.push(t);
                    }
                }
                if parts.is_empty() {
                    return Err("empty concatenation");
                }
                parts.reverse();
                let values: Vec<V> = parts.iter().map(|t| t.v).collect();
                let v = self.f.cat(&values);
                let x = parts.iter().any(|t| t.x.is_some()).then(|| {
                    let xs: Vec<V> = parts
                        .iter()
                        .map(|t| t.x.unwrap_or_else(|| self.f.zero(t.w)))
                        .collect();
                    self.f.cat(&xs)
                });
                Ok(E::Val(T {
                    v,
                    x,
                    w: self.f.w(v),
                    signed: expr_context.signed,
                }))
            }
            sir::Expression::Ternary {
                cond,
                true_expr,
                false_expr,
                width,
                ..
            } => {
                let both_signed =
                    true_expr.expr_context().signed && false_expr.expr_context().signed;
                let c = self.expr(cond)?;
                let c = self.expand(c, 1, false)?;
                let lost = self.unknown(&c);
                let c = self.truth(E::Val(c))?;
                let width = *width as u32;
                let t = self.expr(true_expr)?;
                let f = self.expr(false_expr)?;
                let grow = |s: &mut Self, e: E| -> R<T> {
                    match e {
                        E::Val(t) if t.w >= width => Ok(t),
                        e => s.expand(e, width, both_signed),
                    }
                };
                let t = grow(self, t)?;
                let f = grow(self, f)?;
                if t.w != f.w {
                    return Err("ternary arms differ");
                }
                let from = self.f.vals.len();
                let v = self.f.mk(L::Select(c, t.v, f.v), t.w);
                let x = (t.x.is_some() || f.x.is_some()).then(|| {
                    let [a, b] = [t, f].map(|t| t.x.unwrap_or_else(|| self.f.zero(t.w)));
                    self.f.mk(L::Select(c, a, b), t.w)
                });
                self.f.group(c, [v].into_iter().chain(x), from);
                let (v, x) = match lost {
                    Some(lost) => {
                        let clear = self.f.mk(L::Not(c), 1);
                        let lost = self.f.mk(L::And(lost, clear), 1);
                        let (common, differ) = self.common_bits(&t, &f);
                        let x = x.unwrap_or_else(|| self.f.zero(t.w));
                        let v = self.f.mk(L::Select(lost, common, v), t.w);
                        (v, Some(self.f.mk(L::Select(lost, differ, x), t.w)))
                    }
                    None => (v, x),
                };
                Ok(E::Val(T {
                    v,
                    x,
                    w: t.w,
                    signed: t.signed && f.signed,
                }))
            }
            sir::Expression::DynamicVariable {
                base_offset,
                stride,
                element_native_bytes: enb,
                index_expr,
                num_elements: n,
                select,
                dynamic_select,
                width,
                expr_context,
            } => {
                let (stride, enb, n) = (*stride, *enb, *n);
                if stride <= 0 || (stride as usize) < enb || n == 0 {
                    return Err("array layout");
                }
                if !(matches!(enb, 1 | 2 | 4) || enb % 8 == 0) {
                    return Err("array element size");
                }
                let stride = u32::try_from(stride).map_err(|_| "array layout")?;
                let span = (stride as usize)
                    .checked_mul(n - 1)
                    .and_then(|x| x.checked_add(enb))
                    .ok_or("array layout")?;
                let region = loc(base_offset, span)?;
                let ie = self.expr(index_expr)?;
                let idx = self.sized(ie)?;
                let (inr, ix) = self.bounded(idx, n as u64);
                let ebits = enb as u32 * 8;
                let el = self.f.load(region, ix, stride, ebits);
                let xz = Loc {
                    off: region.off + enb as u32,
                    ..region
                };
                let el = T {
                    v: el,
                    x: self.four.then(|| self.f.load(xz, ix, stride, ebits)),
                    w: ebits,
                    signed: false,
                };
                let w = *width as u32;
                let (lo, bits) = match (select, dynamic_select) {
                    (_, Some(d)) => (0, d.window as u32),
                    (Some((beg, end)), None) => {
                        if beg < end || *beg as u32 >= ebits {
                            return Err("select past storage");
                        }
                        (*end as u32, (beg - end + 1) as u32)
                    }
                    (None, None) => {
                        if w > ebits {
                            return Err("read past variable");
                        }
                        (0, w)
                    }
                };
                if bits != w || w == 0 {
                    return Err("dynamic variable width");
                }
                let signed = expr_context.signed;
                let t = match dynamic_select {
                    Some(d) => {
                        let (v, x) = self.dsel((el.v, el.x), None, d)?;
                        T { v, x, w, signed }
                    }
                    None => self.field(el, lo, w, signed),
                };
                let Some(c) = inr else {
                    return Ok(E::Val(t));
                };
                let z = self.f.zero(w);
                Ok(E::Val(T {
                    v: self.f.mk(L::Select(c, t.v, z), w),
                    x: t.x.map(|x| {
                        let all = self.ones(w, w);
                        self.f.mk(L::Select(c, x, all), w)
                    }),
                    ..t
                }))
            }
            _ => Err("expression"),
        }
    }

    fn binary(
        &mut self,
        x: &sir::Expression,
        op: Op,
        y: &sir::Expression,
        ctx: &sir::ExpressionContext,
    ) -> R<E> {
        let width = ctx.width as u32;
        let signed = ctx.binary_operand_signed(op, x.expr_context(), y.expr_context());
        if width == 0 {
            return Err("zero width");
        }
        match op {
            Op::EqWildcard | Op::NeWildcard if !self.four => {
                if let sir::Expression::Value { value, .. } = y
                    && value.is_xz()
                {
                    return self.wildcard(x, op, value, ctx.width);
                }
            }
            _ => {}
        }
        let xe = self.expr(x)?;
        let ye = self.expr(y)?;
        let ew = |e: &E| match e {
            E::Val(t) => t.w,
            E::Fill { .. } => 0,
        };
        let es = |e: &E| match e {
            E::Val(t) => t.signed,
            E::Fill { signed, .. } => *signed,
        };
        match op {
            Op::Add | Op::Sub | Op::Mul => {
                let a = self.expand(xe, width, signed)?;
                let b = self.expand(ye, width, signed)?;
                let lost = self.either_unknown(&a, &b);
                let a = self.resize(a.v, a.w, width);
                let b = self.resize(b.v, b.w, width);
                let v = self.f.mk(
                    match op {
                        Op::Add => L::Add(a, b),
                        Op::Sub => L::Sub(a, b),
                        _ => L::Mul(a, b),
                    },
                    width,
                );
                let t = T {
                    v,
                    x: None,
                    w: width,
                    signed,
                };
                Ok(E::Val(self.all_x(t, lost)))
            }
            Op::BitAnd | Op::BitOr | Op::BitXor | Op::BitXnor => {
                let a = self.expand(xe, width, signed)?;
                let b = self.expand(ye, width, signed)?;
                let ta = self.fit(a, width);
                let tb = self.fit(b, width);
                let (a, b) = (ta.v, tb.v);
                let v = match op {
                    Op::BitAnd => self.f.mk(L::And(a, b), width),
                    Op::BitOr => self.f.mk(L::Or(a, b), width),
                    Op::BitXor => self.f.mk(L::Xor(a, b), width),
                    _ => {
                        let x = self.f.mk(L::Xor(a, b), width);
                        self.f.mk(L::Not(x), width)
                    }
                };
                let x = self.bits_xz(op, &ta, &tb);
                Ok(E::Val(T {
                    v: self.known(v, x),
                    x,
                    w: width,
                    signed: false,
                }))
            }
            Op::Eq | Op::Ne | Op::EqWildcard | Op::NeWildcard => {
                let xyw = ew(&xe).max(ew(&ye));
                let eq_signed = es(&xe) && es(&ye);
                let a = self.expand(xe, xyw, eq_signed)?;
                let b = self.expand(ye, xyw, eq_signed)?;
                if a.w != b.w {
                    return Err("compare widths");
                }
                let ne = matches!(op, Op::Ne | Op::NeWildcard);
                let either = self.or_xz(a.x, b.x, xyw);
                let either = either.and_then(|x| self.some_xz(x));
                let Some(either) = either else {
                    let mut r = self.f.mk(L::Eq(a.v, b.v), 1);
                    if ne {
                        r = self.f.mk(L::Not(r), 1);
                    }
                    return self.bit_to(r, None, ctx.width);
                };
                let d = self.f.mk(L::Xor(a.v, b.v), xyw);
                let d = self.known(d, Some(either));
                let differ = self.f.mk(L::RedOr(d), 1);
                // The x and z bits on the right of a wildcard match.
                let open = match op {
                    Op::Eq | Op::Ne => Some(either),
                    _ => a.x.map(|x| self.known(x, b.x)),
                };
                let x = open.map(|m| {
                    let lost = self.f.mk(L::RedOr(m), 1);
                    self.known(lost, Some(differ))
                });
                let r = match ne {
                    true => differ,
                    false => self.f.mk(L::Not(differ), 1),
                };
                self.bit_to(r, x, ctx.width)
            }
            Op::Less | Op::LessEq | Op::Greater | Op::GreaterEq => {
                let xyw = ew(&xe).max(ew(&ye));
                let a = self.expand(xe, xyw, signed)?;
                let b = self.expand(ye, xyw, signed)?;
                if a.w != b.w {
                    return Err("compare widths");
                }
                let lt = |s: &mut Self, p: V, q: V| {
                    if signed {
                        s.f.mk(L::Slt(p, q), 1)
                    } else {
                        s.f.mk(L::Ult(p, q), 1)
                    }
                };
                let r = match op {
                    Op::Less => lt(self, a.v, b.v),
                    Op::Greater => lt(self, b.v, a.v),
                    Op::LessEq => {
                        let g = lt(self, b.v, a.v);
                        self.f.mk(L::Not(g), 1)
                    }
                    _ => {
                        let l = lt(self, a.v, b.v);
                        self.f.mk(L::Not(l), 1)
                    }
                };
                let lost = self.either_unknown(&a, &b);
                self.bit_to(r, lost, ctx.width)
            }
            Op::LogicAnd | Op::LogicOr => {
                let ta = self.expand(xe, 1, false)?;
                let tb = self.expand(ye, 1, false)?;
                let a = self.truth(E::Val(ta))?;
                let b = self.truth(E::Val(tb))?;
                let join = |s: &mut Self, a, b| {
                    let op = if op == Op::LogicAnd {
                        L::And(a, b)
                    } else {
                        L::Or(a, b)
                    };
                    s.f.mk(op, 1)
                };
                let r = join(self, a, b);
                let x = self.either_unknown(&ta, &tb).map(|_| {
                    let (a, b) = (self.maybe(&ta), self.maybe(&tb));
                    let may = join(self, a, b);
                    self.known(may, Some(r))
                });
                self.bit_to(r, x, ctx.width)
            }
            Op::LogicShiftL | Op::ArithShiftL | Op::LogicShiftR | Op::ArithShiftR => {
                let a = self.expand(xe, width, signed)?;
                // The bits a wider operand shifts in count.
                let full = match op {
                    Op::LogicShiftR | Op::ArithShiftR => a.w,
                    _ => width,
                };
                let a = self.fit(a, full);
                let amt = self.sized(ye)?;
                let lost = self.unknown(&amt);
                let by = if amt.w <= 64 || self.f.konst(amt.v).is_some() {
                    self.resize(amt.v, amt.w, amt.w.max(64))
                } else {
                    let hi = self.f.mk(L::Extract(amt.v, 64), amt.w - 64);
                    let hi = self.f.mk(L::RedOr(hi), 1);
                    let lo = self.resize(amt.v, amt.w, 64);
                    let far = self.f.cnst(vec![!0], 64);
                    self.f.mk(L::Select(hi, far, lo), 64)
                };
                let (by_op, over, s): (fn(V, V) -> L, _, _) = match op {
                    Op::LogicShiftL => (L::Shl, width, false),
                    Op::ArithShiftL => (L::Shl, width, a.signed),
                    Op::LogicShiftR => (L::Lshr, full, false),
                    _ if signed => (L::Ashr, full, a.signed),
                    _ => (L::Lshr, full, a.signed),
                };
                let v = self.shift(by_op, a.v, by, over);
                let x = a.x.and_then(|x| self.some_xz(x));
                let t = T {
                    v,
                    x: x.map(|x| self.shift(by_op, x, by, over)),
                    w: over,
                    signed: s,
                };
                let t = self.fit(t, width);
                Ok(E::Val(self.all_x(t, lost)))
            }
            Op::Div | Op::Rem => {
                let a = self.expand(xe, width, signed)?;
                let b = self.expand(ye, width, signed)?;
                if a.w > 64 || b.w > 64 || a.w != b.w {
                    return Err("wide division");
                }
                let mut lost = self.either_unknown(&a, &b);
                if self.four {
                    // Division by zero is x.
                    let d = self.resize(b.v, b.w, width);
                    let some = self.f.mk(L::RedOr(d), 1);
                    let none = self.f.mk(L::Not(some), 1);
                    if !self.f.konst(none).is_some_and(super::eval::is_zero) {
                        lost = self.or_xz(lost, Some(none), 1);
                    }
                }
                let v = self.f.mk(
                    match (op, signed) {
                        (Op::Div, false) => L::Udiv(a.v, b.v),
                        (Op::Div, true) => L::Sdiv(a.v, b.v),
                        (_, false) => L::Urem(a.v, b.v),
                        (_, true) => L::Srem(a.v, b.v),
                    },
                    a.w,
                );
                let v = self.resize(v, a.w, width);
                let t = T {
                    v,
                    x: None,
                    w: width,
                    signed,
                };
                Ok(E::Val(self.all_x(t, lost)))
            }
            Op::Pow => {
                let a = self.expand(xe, width, signed)?;
                let b = self.sized(ye)?;
                if a.w > 64 || b.w > 64 {
                    return Err("wide power");
                }
                let mut lost = self.either_unknown(&a, &b);
                let one = self.f.cnst(vec![1], a.w);
                let n = self.resize(b.v, b.w, 64);
                let mut v = self.f.mk(L::Pow(a.v, n), a.w);
                if b.signed {
                    // To a negative power only one and minus one are not zero.
                    let zero = self.f.zero(a.w);
                    let unit = self.f.mk(L::Eq(a.v, one), 1);
                    let mut r = self.f.mk(L::Select(unit, one, zero), a.w);
                    // A base as wide as its context keeps its own sign there.
                    if a.signed {
                        let ones = self.f.mk(L::Not(zero), a.w);
                        let minus = self.f.mk(L::Eq(a.v, ones), 1);
                        let odd = self.f.mk(L::Extract(b.v, 0), 1);
                        let p = self.f.mk(L::Select(odd, ones, one), a.w);
                        r = self.f.mk(L::Select(minus, p, r), a.w);
                    }
                    let neg = self.f.mk(L::Extract(b.v, b.w - 1), 1);
                    v = self.f.mk(L::Select(neg, r, v), a.w);
                    if self.four {
                        // Zero to a negative power is x.
                        let some = self.f.mk(L::RedOr(a.v), 1);
                        let c = self.known(neg, Some(some));
                        lost = self.or_xz(lost, Some(c), 1);
                    }
                }
                let v = self.resize(v, a.w, width);
                let t = T {
                    v,
                    x: None,
                    w: width,
                    signed: a.signed,
                };
                Ok(E::Val(self.all_x(t, lost)))
            }
            _ => Err("binary op"),
        }
    }

    /// The bits of a bitwise operation of `a` and `b` that are x: a known
    /// bit of one operand settles an `and` or `or`.
    fn bits_xz(&mut self, op: Op, a: &T, b: &T) -> Option<V> {
        let (ax, bx) = [a.x, b.x].map(|x| x.and_then(|x| self.some_xz(x))).into();
        let w = a.w;
        let mut x = self.or_xz(ax, bx, w)?;
        if matches!(op, Op::BitXor | Op::BitXnor) {
            return Some(x);
        }
        for (t, own) in [(a, ax), (b, bx)] {
            // The bits of `t` that leave the result to the other operand.
            let v = match op {
                Op::BitAnd => t.v,
                _ => self.f.mk(L::Not(t.v), w),
            };
            let v = match own {
                Some(m) => self.f.mk(L::Or(v, m), w),
                None => v,
            };
            x = self.f.mk(L::And(x, v), w);
        }
        Some(x)
    }

    /// `x ==? y` with x/z bits in the literal `y`: those bits compare equal.
    fn wildcard(&mut self, x: &sir::Expression, op: Op, y: &Value, width: usize) -> R<E> {
        let xe = self.expr(x)?;
        let xt = self.sized(xe)?;
        let xyw = xt.w.max(y.width() as u32);
        let eq_signed = xt.signed && y.signed();
        let a = self.expand(E::Val(xt), xyw, eq_signed)?;
        let y = y.expand(xyw as usize, eq_signed);
        if y.width() as u32 != xyw {
            return Err("compare widths");
        }
        let (p, m) = value_words(&y);
        let keep: Vec<u64> = super::eval::not(&super::eval::norm(m, xyw), xyw);
        let p = super::eval::and(&super::eval::norm(p, xyw), &keep);
        let k = self.f.cnst(keep, xyw);
        let masked = self.f.mk(L::And(a.v, k), xyw);
        let pc = self.f.cnst(p, xyw);
        let mut r = self.f.mk(L::Eq(masked, pc), 1);
        if op == Op::NeWildcard {
            r = self.f.mk(L::Not(r), 1);
        }
        self.bit_to(r, None, width)
    }
}
