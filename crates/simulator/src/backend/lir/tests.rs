use super::emit::emit;
use super::*;
use crate::backend::native::build::Words;

/// A small deterministic generator, so a failure reproduces.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

fn rand_width(r: &mut Rng) -> u32 {
    match r.below(4) {
        0 => 1 + r.below(8) as u32,
        1 => 1 + r.below(64) as u32,
        2 => 65 + r.below(64) as u32,
        _ => 1 + r.below(200) as u32,
    }
}

/// Builds random programs on values read from the buffer, tracking each
/// value's expected words with the unsimplified semantics, and checks the
/// simplified, store-forwarded and dead-store-eliminated program computes
/// the same buffer.
#[test]
fn simplified_programs_keep_their_meaning() {
    let mut inexact = 0;
    let mut native = 0;
    for seed in 1..400u64 {
        let mut r = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
        let mut buf = vec![0u8; 256];
        for b in buf.iter_mut() {
            *b = r.next() as u8;
        }
        let mut f = Func::default();
        let mut vals: Vec<(V, Vec<u64>)> = Vec::new();
        let mut mem = buf.clone();
        // Open branches: entry, condition, condition's value, storage at
        // entry, and the taken side's writes and storage once it closed.
        type Open = (Entry, V, bool, Vec<u8>, Option<(Vec<(Loc, V)>, Vec<u8>)>);
        let mut open: Vec<Open> = Vec::new();
        let read_mem = |mem: &[u8], l: Loc| -> Vec<u64> {
            let mut w = vec![0u64; nw(l.nb * 8)];
            for i in 0..l.nb as usize {
                w[i / 8] |= (mem[l.off as usize + i] as u64) << (8 * (i % 8));
            }
            w
        };
        for _ in 0..40 {
            if let Some((v, x)) = vals.last() {
                assert_eq!(eval::norm(x.clone(), f.w(*v)), *x, "seed {seed}");
            }
            let pick = |r: &mut Rng, vals: &Vec<(V, Vec<u64>)>| {
                vals[r.below(vals.len() as u64) as usize].clone()
            };
            let k = if vals.is_empty() { 0 } else { r.below(21) };
            match k {
                14..=16 => {
                    let top_else = open.last().is_some_and(|o| o.4.is_some());
                    if k == 14 && open.len() < 3 {
                        let (c, cx) = pick(&mut r, &vals);
                        let c = f.mk(Op::RedOr(c), 1);
                        let entry = f.begin();
                        open.push((entry, c, !eval::is_zero(&cx), mem.clone(), None));
                    } else if let Some(o) = open.last_mut() {
                        if !top_else {
                            let t = f.end(&o.0);
                            o.4 = Some((t, std::mem::replace(&mut mem, o.3.clone())));
                            o.0 = f.begin();
                        } else {
                            let (entry, c, cv, _, taken) = open.pop().unwrap();
                            let e = f.end(&entry);
                            let (t, tmem) = taken.unwrap();
                            f.merge(c, &t, &e);
                            if cv {
                                mem = tmem;
                            }
                        }
                    }
                    continue;
                }
                17 => {
                    let (a, ax) = pick(&mut r, &vals);
                    let (b, bx) = pick(&mut r, &vals);
                    let w = f.w(a).min(f.w(b));
                    let (a, b) = (f.mk(Op::Extract(a, 0), w), f.mk(Op::Extract(b, 0), w));
                    let (ax, bx) = (eval::extract(&ax, 0, w), eval::extract(&bx, 0, w));
                    let ops = [
                        Op::Mul(a, b),
                        Op::Udiv(a, b),
                        Op::Urem(a, b),
                        Op::Sdiv(a, b),
                        Op::Srem(a, b),
                    ];
                    if w <= 64 {
                        let top = eval::top_mask(w);
                        let d = match r.below(4) {
                            0 => top - r.below(3).min(top),
                            1 => 1 + r.below(100),
                            _ => bx[0] >> r.below(w as u64),
                        };
                        let d = (d & top).max(1);
                        let k = f.cnst(vec![d], w);
                        for op in [Op::Udiv(a, k), Op::Urem(a, k)] {
                            let e = eval_op(&op, w, &[&ax, &[d]], &[w, w]);
                            let v = f.mk(op, w);
                            vals.push((v, e));
                        }
                    }
                    let n = if w <= 64 { 5 } else { 1 };
                    let op = ops[r.below(n) as usize].clone();
                    let e = eval_op(&op, w, &[&ax, &bx], &[w, w]);
                    let v = f.mk(op, w);
                    vals.push((v, e));
                    if w <= 64 {
                        let two = r.below(2) == 0;
                        let a = if two && w > 1 { f.cnst(vec![2], w) } else { a };
                        let ax = if two && w > 1 { vec![2] } else { ax };
                        let b = f.mk(Op::Zext(b), 64);
                        let e = eval_op(&Op::Pow(a, b), w, &[&ax, &bx], &[w, 64]);
                        let v = f.mk(Op::Pow(a, b), w);
                        vals.push((v, e));
                    }
                }
                18 => {
                    let (x, xx) = pick(&mut r, &vals);
                    let (i, ix) = pick(&mut r, &vals);
                    let n = f.w(x).div_ceil(64);
                    let i = f.mk(Op::Extract(i, 0), 1);
                    let i = f.mk(Op::Zext(i), 64);
                    let ix = if n > 1 { ix[0] & 1 } else { 0 };
                    let i = if n > 1 { i } else { f.zero(64) };
                    let v = f.mk(Op::Word(x, i), 64);
                    vals.push((v, vec![xx[ix as usize]]));
                }
                0 | 1 => {
                    let nb = [1u32, 2, 4, 8, 16, 24][r.below(6) as usize];
                    let off = (r.below(8) * 24 + r.below(2) * r.below(24)) as u32;
                    let l = Loc { ff: false, off, nb };
                    let v = f.read(l, nb * 8);
                    vals.push((v, read_mem(&mem, l)));
                }
                2 => {
                    let w = rand_width(&mut r);
                    let words: Vec<u64> = (0..nw(w)).map(|_| r.next()).collect();
                    let words = eval::norm(words, w);
                    let v = f.cnst(words.clone(), w);
                    vals.push((v, words));
                }
                3 => {
                    let (v, x) = pick(&mut r, &vals);
                    let vw = f.w(v);
                    let lo = r.below(vw as u64) as u32;
                    let w = 1 + r.below((vw - lo) as u64) as u32;
                    let e = f.mk(Op::Extract(v, lo), w);
                    vals.push((e, eval::extract(&x, lo, w)));
                }
                4 => {
                    let (b, bx) = pick(&mut r, &vals);
                    let (x, xx) = pick(&mut r, &vals);
                    let bw = f.w(b);
                    let xw = f.w(x).min(bw);
                    let x2 = f.mk(Op::Extract(x, 0), xw);
                    let xx = eval::extract(&xx, 0, xw);
                    let lo = r.below((bw - xw + 1) as u64) as u32;
                    let v = f.mk(Op::Insert(b, lo, x2), bw);
                    vals.push((v, eval::insert(&bx, lo, &xx, xw)));
                }
                5 => {
                    let (v, x) = pick(&mut r, &vals);
                    let vw = f.w(v);
                    let w = vw + r.below(100) as u32;
                    if r.below(2) == 0 {
                        let e = f.mk(Op::Zext(v), w);
                        vals.push((e, eval::zext(&x, w)));
                    } else {
                        let e = f.mk(Op::Sext(v), w);
                        vals.push((e, eval::sext(&x, vw, w)));
                    }
                }
                6 => {
                    let (h, hx) = pick(&mut r, &vals);
                    let (l, lx) = pick(&mut r, &vals);
                    let w = f.w(h) + f.w(l);
                    let lw = f.w(l);
                    let v = if r.below(3) == 0 {
                        let k = 1 + r.below(5) as usize;
                        let parts = vec![l; k];
                        let w = lw * k as u32;
                        let mut e = eval::zero(w);
                        for j in 0..k {
                            e = eval::insert(&e, lw * j as u32, &lx, lw);
                        }
                        let v = f.cat(&parts);
                        vals.push((v, e));
                        continue;
                    } else {
                        f.cat(&[l, h])
                    };
                    vals.push((v, eval::concat(&hx, &lx, lw, w)));
                }
                // Fields of one value in another order.
                19 | 20 => {
                    let (a, ax) = pick(&mut r, &vals);
                    let aw = f.w(a);
                    let mut from: Vec<(u32, u32)> = Vec::new();
                    if k == 19 {
                        let w = [24, 32, 64][r.below(3) as usize].min(aw);
                        let lo = r.below((aw - w + 1) as u64) as u32;
                        let lo = if r.below(2) == 0 { lo / 32 * 32 } else { lo };
                        let by = r.below(w as u64) as u32;
                        from.extend([(lo + by, w - by), (lo, by)]);
                    } else {
                        let n = (aw / 8).min(1 + r.below(12) as u32);
                        let lo = r.below((aw - 8 * n + 1) as u64) as u32;
                        let lo = if r.below(4) > 0 { lo / 8 * 8 } else { lo };
                        from.extend((0..n).rev().map(|i| (lo + 8 * i, 8)));
                    }
                    from.retain(|p| p.1 > 0);
                    if r.below(2) == 0 {
                        from.insert(0, (0, 1 + r.below(aw.min(40) as u64) as u32));
                    }
                    if r.below(4) == 0 && !from.is_empty() {
                        let i = r.below(from.len() as u64) as usize;
                        from[i].0 = 0;
                    }
                    let w: u32 = from.iter().map(|p| p.1).sum();
                    if w == 0 || w > 256 {
                        continue;
                    }
                    let mut parts = Vec::new();
                    let (mut e, mut to) = (vec![0; nw(w)], 0);
                    for (lo, n) in from {
                        parts.push(f.mk(Op::Extract(a, lo), n));
                        e = eval::insert(&e, to, &eval::extract(&ax, lo, n), n);
                        to += n;
                    }
                    let v = f.cat(&parts);
                    vals.push((v, e));
                }
                7..=9 => {
                    let (a, ax) = pick(&mut r, &vals);
                    let (b, bx) = pick(&mut r, &vals);
                    let w = f.w(a);
                    let b2 = if f.w(b) >= w {
                        f.mk(Op::Extract(b, 0), w)
                    } else {
                        f.mk(Op::Zext(b), w)
                    };
                    let bx = if bx.len() >= nw(w) && f.w(b) >= w {
                        eval::extract(&bx, 0, w)
                    } else {
                        eval::zext(&bx, w)
                    };
                    let ops = [
                        Op::And(a, b2),
                        Op::Or(a, b2),
                        Op::Xor(a, b2),
                        Op::Add(a, b2),
                        Op::Sub(a, b2),
                        Op::Eq(a, b2),
                        Op::Ult(a, b2),
                        Op::Slt(a, b2),
                        Op::Select(a, a, b2),
                    ];
                    let mut op = ops[r.below(ops.len() as u64) as usize].clone();
                    if let Op::Select(..) = op {
                        let c = f.mk(Op::RedOr(a), 1);
                        op = Op::Select(c, a, b2);
                    }
                    let ow = match op {
                        Op::Eq(..) | Op::Ult(..) | Op::Slt(..) => 1,
                        _ => w,
                    };
                    let expect = eval_op(&op, ow, &[&ax, &bx, &bx], &[w, w, w]);
                    let expect = if let Op::Select(..) = op {
                        if eval::is_zero(&ax) {
                            bx.clone()
                        } else {
                            ax.clone()
                        }
                    } else {
                        expect
                    };
                    let v = f.mk(op, ow);
                    vals.push((v, expect));
                }
                10 => {
                    let (a, ax) = pick(&mut r, &vals);
                    let w = f.w(a);
                    let amt = r.below(w as u64 + 3);
                    let c = f.cnst(vec![amt], 64);
                    let (op, e) = match r.below(3) {
                        0 => (Op::Shl(a, c), eval::shl(&ax, w, amt)),
                        1 => (Op::Lshr(a, c), eval::lshr(&ax, w, amt)),
                        _ => (Op::Ashr(a, c), eval::ashr(&ax, w, amt)),
                    };
                    let v = f.mk(op, w);
                    vals.push((v, e));
                }
                11 => {
                    let (a, ax) = pick(&mut r, &vals);
                    let w = f.w(a);
                    let (op, e) = match r.below(4) {
                        0 => (Op::Not(a), eval::not(&ax, w)),
                        1 => (Op::RedOr(a), eval::from_bool(!eval::is_zero(&ax))),
                        2 => (Op::RedAnd(a), eval::from_bool(ax == eval::ones(w))),
                        _ => (
                            Op::RedXor(a),
                            eval::from_bool(
                                ax.iter().map(|x| x.count_ones()).sum::<u32>() % 2 == 1,
                            ),
                        ),
                    };
                    let ow = if matches!(op, Op::Not(_)) { w } else { 1 };
                    let v = f.mk(op, ow);
                    vals.push((v, e));
                }
                _ => {
                    let nb = [1u32, 2, 4, 8, 16, 24][r.below(6) as usize];
                    let off = (r.below(8) * 24 + r.below(2) * r.below(24)) as u32;
                    let l = Loc { ff: false, off, nb };
                    let (v, x) = pick(&mut r, &vals);
                    let full = if f.w(v) >= nb * 8 {
                        f.mk(Op::Extract(v, 0), nb * 8)
                    } else {
                        f.mk(Op::Zext(v), nb * 8)
                    };
                    let x = if x.len() * 64 >= (nb * 8) as usize {
                        eval::extract(&x, 0, nb * 8)
                    } else {
                        eval::zext(&x, nb * 8)
                    };
                    // Half the writes replace only some bits of what is there.
                    let (full, x) = if r.below(2) == 0 {
                        let lo = r.below((nb * 8) as u64) as u32;
                        let w = 1 + r.below((nb * 8 - lo).min(64) as u64) as u32;
                        let piece = f.mk(Op::Extract(full, 0), w);
                        let cur = f.read(l, nb * 8);
                        let v = f.mk(Op::Insert(cur, lo, piece), nb * 8);
                        let old = read_mem(&mem, l);
                        (v, eval::insert(&old, lo, &eval::extract(&x, 0, w), w))
                    } else {
                        (full, x)
                    };
                    f.write(l, full);
                    for i in 0..nb as usize {
                        mem[off as usize + i] = (x[i / 8] >> (8 * (i % 8))) as u8;
                    }
                }
            }
            let (v, x) = vals.last().unwrap();
            assert_eq!(
                eval::norm(x.clone(), f.w(*v)),
                *x,
                "seed {seed}: expectation not normalized"
            );
        }
        while let Some((entry, c, cv, emem, taken)) = open.pop() {
            let x = f.end(&entry);
            let (t, e, tmem, smem) = match taken {
                Some((t, tmem)) => (t, x, tmem, mem.clone()),
                None => (x, Vec::new(), mem.clone(), emem),
            };
            f.merge(c, &t, &e);
            mem = if cv { tmem } else { smem };
        }
        if f.inexact {
            inexact += 1;
            continue;
        }
        f.finish(&[]);
        let mut got = buf.clone();
        let mut ff = vec![0u8; 8];
        interpret(&f, &mut ff, &mut got);
        assert_eq!(got, mem, "seed {seed}");
        let mut ran = buf.clone();
        if run_native(&f, &mut ff, &mut ran) {
            assert_eq!(ran, mem, "seed {seed}: emitted code");
            native += 1;
        }
    }
    #[cfg(all(
        any(target_os = "linux", target_os = "macos", windows),
        any(target_arch = "x86_64", target_arch = "aarch64")
    ))]
    assert!(native > 300, "only {native} programs compiled");
    assert_eq!(inexact, 0, "programs that were not exact");
}

/// Each merge here takes the previous one's value on both sides, so making
/// a side's values inside the side would double the code per level.
#[test]
fn nested_merges_emit_linear_code() {
    let depth = 24;
    let mut f = Func::default();
    let l = Loc {
        ff: false,
        off: 0,
        nb: 8,
    };
    for k in 0..depth {
        let c = f.read(
            Loc {
                ff: false,
                off: 8 + k,
                nb: 1,
            },
            8,
        );
        let c = f.mk(Op::RedOr(c), 1);
        let v = f.read(l, 64);
        let one = f.cnst(vec![1], 64);
        let e = f.begin();
        f.write(l, v);
        let t = f.end(&e);
        let e = f.begin();
        let w = f.mk(Op::Add(v, one), 64);
        f.write(l, w);
        let x = f.end(&e);
        f.merge(c, &t, &x);
    }
    f.finish(&[]);
    let (mut b, [ff, comb, ..]) = Words::new();
    emit(&f, ff, comb, &mut b);
    let zero = b.word(0);
    let func = b.finish(Some(zero));
    let insts: usize = func.blocks().iter().map(|&b| func.insts(b).len()).sum();
    assert!(insts < 40 * depth as usize, "{insts} instructions");
}

fn bytes(off: u32, nb: u32) -> Loc {
    Loc { ff: false, off, nb }
}

/// A long `case` of arms that share values, some with arms far below: every
/// arm stores what it should, and the code grows with the arms alone.
#[test]
fn a_long_chain_of_arms_emits_linear_code() {
    const ARMS: u32 = 300;
    let mut f = Func::default();
    let sel = f.read(bytes(0, 2), 16);
    let x = f.read(bytes(8, 8), 64);
    let shared: Vec<V> = (0..ARMS / 10)
        .map(|k| {
            let k = f.cnst(vec![k as u64 | 1 << 40], 64);
            f.mk(Op::Mul(x, k), 64)
        })
        .collect();
    let outs = [bytes(16, 8), bytes(24, 8)];
    let mut open = Vec::new();
    for k in 0..ARMS {
        let n = f.cnst(vec![k as u64], 16);
        let c = f.mk(Op::Eq(sel, n), 1);
        let entry = f.begin();
        let own = f.cnst(vec![k as u64 * 3], 64);
        let a = f.mk(Op::Add(x, own), 64);
        let b = f.mk(Op::Xor(a, shared[(k * 7 % (ARMS / 10)) as usize]), 64);
        f.write(outs[0], a);
        f.write(outs[1], b);
        let taken = f.end(&entry);
        open.push((c, taken, f.begin()));
    }
    while let Some((c, taken, entry)) = open.pop() {
        let rest = f.end(&entry);
        f.merge(c, &taken, &rest);
    }
    f.finish(&[]);
    let (mut b, [ff, comb, ..]) = Words::new();
    emit(&f, ff, comb, &mut b);
    let zero = b.word(0);
    let func = b.finish(Some(zero));
    let insts: usize = func.blocks().iter().map(|&b| func.insts(b).len()).sum();
    assert!(insts < 20 * ARMS as usize, "{insts} instructions");
    for pick in [0, 1, 77, ARMS - 1, ARMS, 0xffff] {
        let mut buf: Vec<u8> = (0..32).map(|i| i * 7 + 1).collect();
        buf[..2].copy_from_slice(&(pick as u16).to_le_bytes());
        let mut want = buf.clone();
        let mut ff = vec![0u8; 8];
        interpret(&f, &mut ff, &mut want);
        if run_native(&f, &mut ff, &mut buf) {
            assert_eq!(buf, want, "arm {pick}");
        }
    }
}

/// Bits put back together are the word read before a write to it, not what
/// it holds by then.
#[test]
fn bits_of_an_overwritten_word_are_the_ones_read() {
    let build = || {
        let mut f = Func::default();
        let a = f.read(bytes(0, 1), 8);
        let (one, zero) = (f.cnst(vec![1], 1), f.cnst(vec![0], 1));
        let k = f.cnst(vec![0x55], 8);
        f.write(bytes(0, 1), k);
        let bits: Vec<V> = (0..8)
            .map(|i| {
                let c = f.mk(Op::Extract(a, i), 1);
                f.mk(Op::Select(c, one, zero), 1)
            })
            .collect();
        let v = f.cat(&bits);
        f.write(bytes(1, 1), v);
        f
    };
    let mut f = build();
    f.finish(&[]);
    let (mut want, mut got) = (vec![0xc3u8; 8], vec![0xc3u8; 8]);
    let mut ran = want.clone();
    interpret(&build(), &mut [0; 8], &mut want);
    interpret(&f, &mut [0; 8], &mut got);
    assert_eq!(got, want);
    if run_native(&f, &mut [0; 8], &mut ran) {
        assert_eq!(ran, want, "emitted code");
    }
}

/// Emits `f` in the word IR, runs that on a copy of the buffers and its
/// machine code on the buffers themselves; false where there is none.
#[cfg(all(
    any(target_os = "linux", target_os = "macos", windows),
    any(target_arch = "x86_64", target_arch = "aarch64")
))]
pub(super) fn run_native(f: &Func, ff: &mut [u8], comb: &mut [u8]) -> bool {
    use crate::backend::native::runs::{Runs, made_up};
    use crate::backend::native::{generate, wir_tests};
    let (mut b, [pf, pc, ..]) = Words::new();
    emit(f, pf, pc, &mut b);
    let zero = b.word(0);
    let func = b.finish(Some(zero));
    let (mut ff2, mut comb2) = (ff.to_vec(), comb.to_vec());
    // SAFETY: the program only touches the two buffers within the ranges it
    // names.
    unsafe {
        let args = [ff2.as_mut_ptr() as u64, comb2.as_mut_ptr() as u64, 0, 0];
        wir_tests::eval(&func, args);
    }
    // Every other program as if its branches were known.
    let made_up = made_up(&func, ff.iter().map(|&x| x as u64).sum());
    let runs = match ff.first() {
        Some(x) if x % 2 == 0 => Runs::Known(&made_up),
        _ => Runs::Unknown,
    };
    let Some(code) = generate(func.clone(), runs) else {
        return false;
    };
    let (at, _keep) = crate::backend::code_memory::place(&code, &[]).unwrap();
    // SAFETY: the code is a complete function of this signature that only
    // touches the two buffers within the ranges the program names.
    unsafe {
        let (ff, comb) = (ff.as_mut_ptr(), comb.as_mut_ptr());
        crate::backend::FuncPtr::new(at).call(ff, comb, std::ptr::null_mut(), 0);
    }
    assert!(
        ff2 == ff && comb2 == comb,
        "the machine code strays from\n{func}"
    );
    true
}

#[cfg(not(all(
    any(target_os = "linux", target_os = "macos", windows),
    any(target_arch = "x86_64", target_arch = "aarch64")
)))]
pub(super) fn run_native(_: &Func, _: &mut [u8], _: &mut [u8]) -> bool {
    false
}

/// A merge's stores move up to its first write; a read of a later one's
/// bytes, used after the merge, must still see what was there before.
#[test]
fn sunk_stores_follow_earlier_reads() {
    let mut f = Func::default();
    let l1 = Loc {
        ff: false,
        off: 0,
        nb: 8,
    };
    let l2 = Loc {
        ff: false,
        off: 8,
        nb: 8,
    };
    let l3 = Loc {
        ff: false,
        off: 16,
        nb: 8,
    };
    let lc = Loc {
        ff: false,
        off: 24,
        nb: 1,
    };
    let r = f.read(l2, 64);
    let c = f.read(lc, 8);
    let c = f.mk(Op::RedOr(c), 1);
    let entry = f.begin();
    let k1 = f.cnst(vec![0x1111], 64);
    let k2 = f.cnst(vec![0x2222], 64);
    f.write(l1, k1);
    f.write(l2, k2);
    let t = f.end(&entry);
    let entry = f.begin();
    let e = f.end(&entry);
    f.merge(c, &t, &e);
    f.write(l3, r);
    f.finish(&[]);
    for cv in [0u8, 1] {
        let mut buf: Vec<u8> = (0..32).map(|i| i as u8 + 0x40).collect();
        buf[24] = cv;
        let mut want = buf.clone();
        let mut ff = vec![0u8; 8];
        interpret(&f, &mut ff, &mut want);
        assert_eq!(want[16..24], buf[8..16]);
        let mut ran = buf.clone();
        if run_native(&f, &mut ff, &mut ran) {
            assert_eq!(ran, want, "c={cv}");
        }
    }
}

/// One side writes a value cut short and zero-extended, the other the same
/// value cut at the range's width: they differ above the cut.
#[test]
fn merge_sees_through_truncation() {
    let mut f = Func::default();
    let src = Loc {
        ff: false,
        off: 0,
        nb: 16,
    };
    let dst = Loc {
        ff: false,
        off: 16,
        nb: 8,
    };
    let lc = Loc {
        ff: false,
        off: 24,
        nb: 1,
    };
    let v = f.read(src, 128);
    let c = f.read(lc, 8);
    let c = f.mk(Op::RedOr(c), 1);
    let entry = f.begin();
    let short = f.mk(Op::Extract(v, 0), 32);
    let short = f.mk(Op::Zext(short), 64);
    f.write(dst, short);
    let t = f.end(&entry);
    let entry = f.begin();
    let long = f.mk(Op::Extract(v, 0), 64);
    f.write(dst, long);
    let e = f.end(&entry);
    f.merge(c, &t, &e);
    f.finish(&[]);
    for cv in [0u8, 1] {
        let mut buf: Vec<u8> = (0..32).map(|i| i as u8 + 0x40).collect();
        buf[24] = cv;
        let mut want = buf.clone();
        want[16..24].copy_from_slice(&buf[0..8]);
        if cv == 1 {
            want[20..24].fill(0);
        }
        let mut got = buf.clone();
        let mut ff = vec![0u8; 8];
        interpret(&f, &mut ff, &mut got);
        assert_eq!(got, want, "c={cv}");
        let mut ran = buf.clone();
        if run_native(&f, &mut ff, &mut ran) {
            assert_eq!(ran, want, "c={cv}: emitted code");
        }
    }
}

#[test]
fn merge_under_an_inverted_condition_is_a_group() {
    let mut f = Func::default();
    let loc = |off| Loc {
        ff: false,
        off,
        nb: 1,
    };
    let c = f.read(loc(0), 8);
    let c = f.mk(Op::RedOr(c), 1);
    let n = f.mk(Op::Not(c), 1);
    let v = f.read(loc(1), 8);
    let entry = f.begin();
    f.write(loc(2), v);
    let t = f.end(&entry);
    let entry = f.begin();
    let e = f.end(&entry);
    f.merge(n, &t, &e);
    assert_eq!(f.groups.len(), 1);
    assert_eq!(f.groups[0].0, c);
}
