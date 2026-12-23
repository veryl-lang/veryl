//! Drops the work on bits nobody reads.
//!
//! The lowering computes in 64 bits and masks what it makes. Going from the
//! uses back, this finds the bits of each value that anything depends on: a
//! mask that clears no such bit is the value itself, and a sum of which only
//! the low half counts is made in 32 bits, which clears the rest. A pair of
//! shifts that extends a sign becomes the extension.

use super::wir::*;
use super::*;

pub fn enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("VERYL_NATIVE_NARROW").as_deref() != Ok("0"))
}

/// Every bit up to the highest of `d`.
fn up_to(d: u64) -> u64 {
    if d == 0 {
        0
    } else {
        u64::MAX >> d.leading_zeros()
    }
}

/// Every bit from the lowest of `d`.
fn from(d: u64) -> u64 {
    if d == 0 {
        0
    } else {
        u64::MAX << d.trailing_zeros()
    }
}

fn constant(f: &Func, v: Value) -> Option<u64> {
    match f.def(v) {
        Def::Inst(i) => match *f.op(i) {
            Op::Const(c) => Some(c & f.ty(v).mask()),
            _ => None,
        },
        _ => None,
    }
}

/// The bits of `i`'s operands that the bits `d` of its result depend on.
fn operands(f: &Func, i: Inst, d: u64, mut read: impl FnMut(Value, u64)) {
    let k = |v: Value| constant(f, v);
    match *f.op(i) {
        Op::Store {
            bytes, val, base, ..
        } => {
            read(val, u64::MAX >> (64 - 8 * bytes as u32));
            read(base, u64::MAX);
        }
        Op::Bin(op, x, y) => {
            let bits = f.ty(f.result(i)).bits();
            let n = k(y).map(|c| (c % bits as u64) as u32);
            match op {
                Bin::And => {
                    read(x, d & k(y).unwrap_or(u64::MAX));
                    read(y, d & k(x).unwrap_or(u64::MAX));
                }
                Bin::Or => {
                    read(x, d & !k(y).unwrap_or(0));
                    read(y, d & !k(x).unwrap_or(0));
                }
                Bin::Xor => {
                    read(x, d);
                    read(y, d);
                }
                Bin::Add | Bin::Sub | Bin::Mul => {
                    read(x, up_to(d));
                    read(y, up_to(d));
                }
                Bin::Shl => {
                    read(x, n.map_or(up_to(d), |n| d >> n));
                    read(y, u64::MAX);
                }
                Bin::Shr => {
                    read(x, n.map_or(from(d), |n| d << n));
                    read(y, u64::MAX);
                }
                Bin::Sar => {
                    let sign = 1u64 << (bits - 1);
                    read(x, n.map_or(from(d), |n| d << n) | sign);
                    read(y, u64::MAX);
                }
                Bin::Rotr => {
                    read(x, u64::MAX);
                    read(y, u64::MAX);
                }
            }
        }
        Op::Un(op, x) => match op {
            Un::Neg => read(x, up_to(d)),
            Un::Not | Un::Zext | Un::Trunc => read(x, d),
            Un::Sext => read(x, d | 1 << (f.ty(x).bits() - 1)),
            Un::Bswap => read(x, d.swap_bytes()),
            Un::Popcnt | Un::Ctz => read(x, u64::MAX),
        },
        Op::Select(c, x, y) => {
            read(c, u64::MAX);
            read(x, d);
            read(y, d);
        }
        ref op => op.args().into_iter().for_each(|v| read(v, u64::MAX)),
    }
}

/// The bits of each value something depends on.
fn demanded(f: &Func) -> IdMap<Value, u64> {
    let mut want: IdMap<Value, u64> = IdMap::default();
    loop {
        // Uses come after what they use, except along an edge back.
        let mut back = false;
        let mut grew = false;
        let mut done: IdSet<Block> = IdSet::default();
        for &b in f.blocks().iter().rev() {
            for &i in f.insts(b).iter().rev() {
                let d = match f.results(i).first() {
                    Some(r) if !f.op(i).is_effect() => match want.get(r) {
                        Some(&d) if d != 0 => d,
                        _ => continue,
                    },
                    _ => u64::MAX,
                };
                let mut read = |v: Value, bits: u64| {
                    let w = want.at(v);
                    let new = *w | bits & f.ty(v).mask();
                    grew |= new != *w;
                    *w = new;
                };
                operands(f, i, d, &mut read);
                for e in f.op(i).edges() {
                    back |= !done.contains(&e.to);
                    for (&a, p) in e.args.iter().zip(f.params(e.to)) {
                        let d = want.get(p).copied().unwrap_or(0);
                        let w = want.at(a);
                        let new = *w | d & f.ty(a).mask();
                        grew |= new != *w;
                        *w = new;
                    }
                }
            }
            done.insert(b);
        }
        if !back || !grew {
            return want;
        }
    }
}

/// What `(from << n) >> n` with the sign takes `from` for: a value of the
/// type returned.
fn extended(f: &Func, shl: Value, n: Option<u64>) -> Option<(Inst, Value, Ty)> {
    let Def::Inst(s) = f.def(shl) else {
        return None;
    };
    let Op::Bin(Bin::Shl, from, by) = *f.op(s) else {
        return None;
    };
    let ty = match n? {
        56 => Ty::I8,
        48 => Ty::I16,
        32 => Ty::I32,
        _ => return None,
    };
    (constant(f, by) == n).then_some((s, from, ty))
}

/// Puts constants where an instruction can hold them: on the right of a
/// compare, and one where an operation repeats with two. A select between 1
/// and 0 is a compare.
fn settle_constants(f: &mut Func) {
    let mut new: Vec<(u64, Ty)> = Vec::new();
    // What to do with each constant once made: the instruction's first
    // operand stays.
    let mut then: Vec<(Inst, Op)> = Vec::new();
    for b in f.blocks().to_vec() {
        for i in f.insts(b).to_vec() {
            match *f.op(i) {
                Op::Cmp(cond, x, y) if constant(f, x).is_some() && constant(f, y).is_none() => {
                    f.set(i, Op::Cmp(cond.swapped(), y, x));
                }
                Op::Bin(op @ (Bin::And | Bin::Or | Bin::Xor | Bin::Add), x, y) => {
                    let (x, c) = match (constant(f, x), constant(f, y)) {
                        (None, Some(c)) => (x, c),
                        (Some(c), None) => (y, c),
                        _ => continue,
                    };
                    let ty = f.ty(f.result(i));
                    // The chain's start, so that a longer one folds at once.
                    let (mut from, mut all) = (x, c);
                    while let Def::Inst(d) = f.def(from)
                        && let Op::Bin(inner, p, q) = *f.op(d)
                        && inner == op
                        && f.ty(from) == ty
                    {
                        let (p, k) = match (constant(f, p), constant(f, q)) {
                            (None, Some(k)) => (p, k),
                            (Some(k), None) => (q, k),
                            _ => break,
                        };
                        all = match op {
                            Bin::And => all & k,
                            Bin::Or => all | k,
                            Bin::Xor => all ^ k,
                            _ => all.wrapping_add(k),
                        };
                        from = p;
                    }
                    if from != x {
                        new.push((all & ty.mask(), ty));
                        then.push((i, Op::Bin(op, from, from)));
                    }
                }
                Op::Select(c, x, y) => {
                    let cond = match (constant(f, x), constant(f, y)) {
                        (Some(1), Some(0)) => Cond::Ne,
                        (Some(0), Some(1)) => Cond::Eq,
                        _ => continue,
                    };
                    new.push((0, f.ty(c)));
                    then.push((i, Op::Cmp(cond, c, c)));
                }
                _ => {}
            }
        }
    }
    let made = f.constants(&new);
    for ((i, op), k) in then.into_iter().zip(made) {
        f.set(
            i,
            match op {
                Op::Bin(op, x, _) => Op::Bin(op, x, k),
                Op::Cmp(cond, x, _) => Op::Cmp(cond, x, k),
                op => op,
            },
        );
    }
}

/// Rewrites what makes bits nobody reads; returns how much.
pub fn run(f: &mut Func) -> usize {
    settle_constants(f);
    let want = demanded(f);
    let mut uses: IdMap<Value, u32> = IdMap::default();
    for &b in f.blocks() {
        for &i in f.insts(b) {
            let edges = f.op(i).edges().iter().flat_map(|e| &e.args);
            for v in f.op(i).args().iter().chain(edges) {
                *uses.at(*v) += 1;
            }
        }
    }
    let once = |v: Value| uses.get(&v) == Some(&1);
    let mut n = 0;
    for b in f.blocks().to_vec() {
        for i in f.insts(b).to_vec() {
            let Some(&r) = f.results(i).first() else {
                continue;
            };
            let Op::Bin(op, x, y) = *f.op(i) else {
                continue;
            };
            let d = want.get(&r).copied().unwrap_or(0);
            if d == 0 || f.ty(r) != Ty::I64 {
                continue;
            }
            let (kx, ky) = (constant(f, x), constant(f, y));
            match op {
                Bin::And if ky.is_some_and(|m| d & !m == 0) => f.set(i, Op::Un(Un::Zext, x)),
                Bin::And if kx.is_some_and(|m| d & !m == 0) => f.set(i, Op::Un(Un::Zext, y)),
                Bin::Add | Bin::Sub | Bin::Mul if d & !Ty::I32.mask() == 0 => f.retype(r, Ty::I32),
                Bin::Sar => {
                    let Some((shl, from, ty)) = extended(f, x, ky) else {
                        continue;
                    };
                    let load = match f.def(from) {
                        Def::Inst(l) => Some((l, f.op(l).clone())),
                        _ => None,
                    };
                    if d & !ty.mask() == 0 {
                        f.set(i, Op::Un(Un::Zext, from));
                    } else if once(x)
                        && once(from)
                        && f.ty(from) == Ty::I64
                        && let Some((
                            l,
                            Op::Load {
                                bytes,
                                signed: false,
                                base,
                                off,
                            },
                        )) = load
                        && bytes as u32 == ty.bytes()
                    {
                        let signed = true;
                        f.set(
                            l,
                            Op::Load {
                                bytes,
                                signed,
                                base,
                                off,
                            },
                        );
                        f.set(i, Op::Un(Un::Zext, from));
                    } else if once(x) {
                        f.set(shl, Op::Un(Un::Trunc, from));
                        f.retype(x, ty);
                        f.set(i, Op::Un(Un::Sext, x));
                    } else {
                        continue;
                    }
                }
                _ => continue,
            }
            n += 1;
        }
    }
    n
}
