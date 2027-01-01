//! An interpreter of the word IR, and tests of what is computed over it.

use super::wir::*;
use crate::{HashMap, HashSet};

thread_local! {
    /// The blocks the last `eval` ran, in order.
    static RUNS: std::cell::RefCell<Vec<Block>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// A `helper_fn`, or a function of the target under test.
#[cfg(target_arch = "x86_64")]
type Helper = unsafe extern "sysv64" fn(u64, u64, u64, u64, u64, u64) -> u64;
#[cfg(not(target_arch = "x86_64"))]
type Helper = unsafe extern "C" fn(u64, u64, u64, u64, u64, u64) -> u64;

/// Runs `f` as its machine code would, on memory itself.
///
/// # Safety
/// Every address `f` makes from `args` must be good for what it does there,
/// and every callee must be a function of the words it is given.
pub unsafe fn eval(f: &Func, args: [u64; 4]) -> Option<u64> {
    RUNS.take();
    let mut v: HashMap<Value, u64> = HashMap::default();
    let mut slots: Vec<Vec<u64>> = f
        .slots
        .iter()
        .map(|s| vec![!0; s.0.div_ceil(8) as usize])
        .collect();
    v.extend(f.params(f.entry()).iter().copied().zip(args));
    let mut b = f.entry();
    'block: loop {
        RUNS.with_borrow_mut(|r| r.push(b));
        for &i in f.insts(b) {
            let at = |x: &Value| v[x];
            let sx = |x: u64, t: Ty| ((x << (64 - t.bits())) as i64) >> (64 - t.bits());
            let out = match f.op(i) {
                Op::Const(c) => *c,
                Op::Bin(op, x, y) => {
                    let t = f.ty(f.result(i));
                    let (x, y) = (at(x), at(y));
                    let n = y as u32 % t.bits();
                    match op {
                        Bin::And => x & y,
                        Bin::Or => x | y,
                        Bin::Xor => x ^ y,
                        Bin::Add => x.wrapping_add(y),
                        Bin::Sub => x.wrapping_sub(y),
                        Bin::Mul => x.wrapping_mul(y),
                        Bin::Mulh => ((x as u128 * y as u128) >> 64) as u64,
                        Bin::Udiv => x.checked_div(y).unwrap_or(0),
                        Bin::Shl => x << n,
                        Bin::Shr => x >> n,
                        Bin::Sar => (sx(x, t) >> n) as u64,
                        Bin::Rotr if t == Ty::I32 => (x as u32).rotate_right(n) as u64,
                        Bin::Rotr => x.rotate_right(n),
                    }
                }
                Op::Un(op, x) => {
                    let t = f.ty(*x);
                    let x = at(x);
                    match op {
                        Un::Neg => x.wrapping_neg(),
                        Un::Not => !x,
                        Un::Popcnt => x.count_ones() as u64,
                        Un::Ctz => x.trailing_zeros().min(t.bits()) as u64,
                        Un::Bswap => x.swap_bytes(),
                        Un::Zext | Un::Trunc => x,
                        Un::Sext => sx(x, t) as u64,
                    }
                }
                Op::Cmp(c, x, y) => c.holds(at(x), at(y), f.ty(*x).bits()) as u64,
                Op::Select(c, x, y) => at(if at(c) != 0 { x } else { y }),
                Op::Load {
                    bytes,
                    signed,
                    base,
                    off,
                } => {
                    let mut w = [0u8; 8];
                    let n = *bytes as usize;
                    let p = at(base).wrapping_add(*off as i64 as u64) as *const u8;
                    // SAFETY: the caller's promise.
                    unsafe { p.copy_to(w.as_mut_ptr(), n) };
                    let x = u64::from_le_bytes(w);
                    match (signed, bytes) {
                        (false, _) | (_, 8) => x,
                        (_, 1) => x as u8 as i8 as u64,
                        (_, 2) => x as u16 as i16 as u64,
                        _ => x as u32 as i32 as u64,
                    }
                }
                Op::Store {
                    bytes,
                    val,
                    base,
                    off,
                } => {
                    let w = at(val).to_le_bytes();
                    let p = at(base).wrapping_add(*off as i64 as u64) as *mut u8;
                    // SAFETY: the caller's promise.
                    unsafe { p.copy_from(w.as_ptr(), *bytes as usize) };
                    continue;
                }
                Op::Offset(x, k) => at(x).wrapping_add(*k as i64 as u64),
                Op::Symbol(Symbol::Data(n)) => f.data.as_ptr() as u64 + *n as u64,
                Op::Symbol(s) => crate::backend::code_memory::address(*s),
                Op::SlotAddr(s, o) => slots[s.0 as usize].as_mut_ptr() as u64 + *o as u64,
                Op::Call(all, _) => {
                    let a: Vec<u64> = all.iter().map(at).collect();
                    // Each is in a register, which a function of fewer ignores.
                    let mut given = [0; 6];
                    given[..a.len() - 1].copy_from_slice(&a[1..]);
                    let [x, y, z, u, w, n] = given;
                    // SAFETY: the caller's promise.
                    unsafe { std::mem::transmute::<u64, Helper>(a[0])(x, y, z, u, w, n) }
                }
                Op::Jump(_) | Op::Br(..) | Op::Table(..) => {
                    let e = match f.op(i) {
                        Op::Jump(e) => e,
                        Op::Br(c, es) => &es[(at(c) == 0) as usize],
                        Op::Table(x, es) => es.get(at(x) as usize + 1).unwrap_or(&es[0]),
                        _ => unreachable!(),
                    };
                    let args: Vec<u64> = e.args.iter().map(at).collect();
                    v.extend(f.params(e.to).iter().copied().zip(args));
                    b = e.to;
                    continue 'block;
                }
                Op::Return(x) => return x.as_ref().map(at),
                Op::Other(why) => panic!("{why}"),
            };
            if let &[r] = f.results(i) {
                v.insert(r, out & f.ty(r).mask());
            }
        }
        unreachable!("a block without an end");
    }
}

/// The blocks reachable from the entry without passing through `without`.
fn reach(f: &Func, without: Option<Block>) -> HashSet<Block> {
    let mut seen = HashSet::default();
    let mut stack = vec![f.entry()];
    while let Some(b) = stack.pop() {
        if Some(b) != without && seen.insert(b) {
            stack.extend(f.edges_of(b).iter().map(|e| e.to));
        }
    }
    seen
}

#[test]
fn dominators_are_those_on_every_path() {
    let mut x = 0x9e37_79b9_7f4a_7c15u64;
    let mut below = |n: usize| {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        (x >> 32) as usize % n
    };
    for _ in 0..500 {
        let n = 2 + below(9);
        let mut f = Func::default();
        let blocks: Vec<Block> = (0..n).map(|_| f.new_block()).collect();
        blocks.iter().for_each(|&b| f.place(b));
        for &b in &blocks {
            let c = f.push(b, Op::Const(1), Some(Ty::I64));
            let c = f.result(c);
            let kind = below(4);
            let mut edge = || Edge {
                to: blocks[1 + below(n - 1)],
                args: vec![],
            };
            let op = match kind {
                0 => Op::Return(None),
                1 => Op::Jump(edge()),
                2 => Op::Table(c, vec![edge(), edge(), edge()]),
                _ => Op::Br(c, Box::new([edge(), edge()])),
            };
            f.push(b, op, None);
        }
        let cfg = Cfg::new(&f);
        let all = reach(&f, None);
        let dom = |a: Block, b: Block| a == b || !reach(&f, Some(a)).contains(&b);
        for &b in &all {
            for &a in &all {
                assert_eq!(cfg.dominates(a, b), dom(a, b), "{a:?} {b:?}\n{f}");
            }
            let mut want: Vec<Block> = blocks
                .iter()
                .copied()
                .filter(|&p| f.edges_of(p).iter().any(|e| e.to == b))
                .collect();
            want.sort();
            assert_eq!(cfg.preds(b), want, "{b:?}\n{f}");
            match cfg.idom(b) {
                None => assert_eq!(b, f.entry()),
                Some(d) => {
                    assert!(d != b && dom(d, b));
                    assert!(all.iter().all(|&a| a == b || !dom(a, b) || dom(a, d)));
                    assert!(cfg.children(d).contains(&b));
                }
            }
        }
    }
}

#[cfg(all(
    any(target_os = "linux", target_os = "macos", windows),
    any(target_arch = "x86_64", target_arch = "aarch64")
))]
pub use checked::{Checked, map};

#[cfg(all(
    any(target_os = "linux", target_os = "macos", windows),
    any(target_arch = "x86_64", target_arch = "aarch64")
))]
mod checked {
    use super::super::Target;
    use super::super::here::calls;

    pub fn map(code: &[u8]) -> memmap2::Mmap {
        crate::backend::code_memory::alone(code, |_, _| ()).unwrap()
    }

    /// Calls functions of any target, and sees that they give back the
    /// registers they must.
    pub struct Checked {
        pub target: &'static Target,
        stub: memmap2::Mmap,
        caller: memmap2::Mmap,
    }

    impl Checked {
        pub fn new(target: &'static Target) -> Self {
            let [stub, caller] = [calls::checker(target), calls::caller(target)].map(|c| map(&c));
            Self {
                target,
                stub,
                caller,
            }
        }

        /// Runs generated code on its four words.
        ///
        /// # Safety
        /// `f` must be made for the target, and good for these arguments.
        pub unsafe fn run(&self, f: *const u8, [a, b, c, d]: [u64; 4]) -> u64 {
            // SAFETY: the caller's contract.
            unsafe { self.call(self.caller.as_ptr(), [a, b, c, d, f as u64]) }
        }

        /// # Safety
        /// `f` must be a way into generated code, good for these arguments.
        pub unsafe fn call(&self, f: *const u8, args: [u64; 5]) -> u64 {
            #[cfg(target_arch = "x86_64")]
            type Stub = unsafe extern "sysv64" fn(*const u8, *const u64, *mut u64) -> u64;
            #[cfg(not(target_arch = "x86_64"))]
            type Stub = unsafe extern "C" fn(*const u8, *const u64, *mut u64) -> u64;
            let mut kept = [0u64; calls::KEPT];
            // SAFETY: made for this signature.
            let r = unsafe {
                let stub = std::mem::transmute::<*const u8, Stub>(self.stub.as_ptr());
                stub(f, args.as_ptr(), kept.as_mut_ptr())
            };
            assert_eq!(kept, calls::sentinels(self.target), "{:?}", self.target);
            r
        }
    }
}

/// Code made for a random program computes what the program says.
#[test]
#[cfg(all(
    any(target_os = "linux", target_os = "macos", windows),
    any(target_arch = "x86_64", target_arch = "aarch64")
))]
fn machine_code_keeps_the_meaning() {
    use super::generate_for;
    use super::here::{TARGETS, calls};
    use super::runs::{Runs, made_up};
    use crate::backend::code_memory::place;
    const WORDS: usize = 12;
    // Buffers of 48 KB, some of them reached from far outside.
    const SIZE: usize = 6000;
    let near = [0, 0, 0, 4000, 33_000, 33_001, 36_866, 40_004];
    let biases = [0, 0, 5000, -100_000, 0x0123_4560, 0x4000_0001];
    let hosts: Vec<_> = TARGETS
        .iter()
        .map(|t| (Checked::new(t), map(&calls::hostile(t))))
        .collect();
    let mut seed = 0x2545_f491_4f6c_dd1du64;
    let mut rand = |n: usize| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed >> 32) as usize % n
    };
    for round in 0..1500u64 {
        let mut f = Func::default();
        f.data = (0..64).map(|_| rand(256) as u8).collect();
        let entry = f.new_block();
        f.place(entry);
        let [input, output, ..] = [(); 4].map(|_| f.param(entry, Ty::I64));
        let mut b = entry;
        let mut words: Vec<Value> = Vec::new();
        let mut stored = 0;
        let bias = [(); 2].map(|_| biases[rand(6)]);
        let mut callees: Vec<Inst> = Vec::new();
        // Often past a page, which a frame may have to be grown by.
        let slot = Slot(0);
        f.slots.push(([8, 200, 5000, 20000][rand(4)], 3));
        let room = f.slots[0].0 as i32;
        let inst = |f: &mut Func, b: Block, op: Op, ty: Ty| {
            let i = f.push(b, op, Some(ty));
            f.result(i)
        };
        for step in 0..10 + rand(50) {
            let konst = match rand(6) {
                0 => rand(3) as u64,
                1 => u64::MAX >> rand(64),
                2 => u64::MAX << rand(64),
                3 => 0xffff_ffff,
                4 => !(0xffu64 << (8 * rand(8))),
                _ => (rand(1 << 31) as u64) << rand(33),
            };
            let k = inst(&mut f, b, Op::Const(konst), Ty::I64);
            let any = |words: &[Value], rand: &mut dyn FnMut(usize) -> usize| {
                if words.is_empty() || rand(4) == 0 {
                    k
                } else {
                    words[words.len() - 1 - rand(words.len().min(14))]
                }
            };
            let (x, y) = (any(&words, &mut rand), any(&words, &mut rand));
            let bins = [
                Bin::And,
                Bin::Or,
                Bin::Xor,
                Bin::Add,
                Bin::Sub,
                Bin::Mul,
                Bin::Mulh,
                Bin::Udiv,
            ];
            if step > 3 && rand(8) == 0 {
                let c = f.push(b, Op::Const(calls::mix as *const () as u64), Some(Ty::I64));
                callees.push(c);
                let mut all = vec![f.result(c)];
                all.extend((0..6).map(|_| any(&words, &mut rand)));
                words.push(inst(&mut f, b, Op::Call(all, Changes::Any), Ty::I64));
            }
            if rand(8) == 0 {
                let at = Symbol::Data(8 * rand(8) as u32);
                let base = inst(&mut f, b, Op::Symbol(at), Ty::I64);
                let load = Op::Load {
                    bytes: 8,
                    signed: false,
                    base,
                    off: 0,
                };
                words.push(inst(&mut f, b, load, Ty::I64));
            }
            if step > 3 && rand(8) == 0 {
                let off = [0, room - 8][rand(2)];
                let base = inst(&mut f, b, Op::SlotAddr(slot, off), Ty::I64);
                let (bytes, val, signed) = (8, x, false);
                let store = Op::Store {
                    bytes,
                    val,
                    base,
                    off: 0,
                };
                f.push(b, store, None);
                let load = Op::Load {
                    bytes,
                    signed,
                    base,
                    off: 0,
                };
                words.push(inst(&mut f, b, load, Ty::I64));
            }
            if step > 3 && rand(6) == 0 {
                // A place picked by a value.
                let m = inst(&mut f, b, Op::Const(0x7f8), Ty::I64);
                let n = inst(&mut f, b, Op::Bin(Bin::And, x, m), Ty::I64);
                let base = inst(&mut f, b, Op::Bin(Bin::Add, input, n), Ty::I64);
                let load = Op::Load {
                    bytes: 1 << rand(4),
                    signed: rand(2) == 0,
                    base,
                    off: bias[0] + near[rand(8)],
                };
                words.push(inst(&mut f, b, load, Ty::I64));
            }
            if step > 3 && rand(4) == 0 {
                // Work at a narrower width, by amounts past it too.
                let ty = [Ty::I8, Ty::I16, Ty::I32][rand(3)];
                let ops = [
                    Bin::Shl,
                    Bin::Shr,
                    Bin::Sar,
                    Bin::Add,
                    Bin::Sub,
                    Bin::Mul,
                    Bin::Xor,
                    Bin::Rotr,
                ];
                let op = ops[rand(7 + (ty == Ty::I32) as usize)];
                let [p, q] = [x, y].map(|v| inst(&mut f, b, Op::Un(Un::Trunc, v), ty));
                let r = inst(&mut f, b, Op::Bin(op, p, q), ty);
                let r = match rand(4) {
                    0 => inst(&mut f, b, Op::Un(Un::Neg, r), ty),
                    1 => inst(&mut f, b, Op::Un(Un::Not, r), ty),
                    _ => r,
                };
                let conds = [Cond::Slt, Cond::Sge, Cond::Ult, Cond::Ugt, Cond::Eq];
                let wider = [Un::Zext, Un::Sext][rand(2)];
                words.push(match rand(3) {
                    0 => {
                        let c = inst(&mut f, b, Op::Cmp(conds[rand(5)], r, p), Ty::I8);
                        inst(&mut f, b, Op::Select(c, x, y), Ty::I64)
                    }
                    _ => inst(&mut f, b, Op::Un(wider, r), Ty::I64),
                });
                let count = [Un::Popcnt, Un::Ctz, Un::Bswap][rand(3)];
                words.push(inst(&mut f, b, Op::Un(count, x), Ty::I64));
            }
            if step > 3 && rand(2) == 0 {
                // Shapes a machine may have one instruction for.
                let ty = [Ty::I64, Ty::I32][rand(2)];
                let bits = ty.bits() as usize;
                let [p, q] = [x, y].map(|v| match ty {
                    Ty::I64 => v,
                    _ => inst(&mut f, b, Op::Un(Un::Trunc, v), ty),
                });
                let k = 1 + rand(bits - 1);
                let mask = ty.mask() >> rand(bits);
                let [k, rest, mask, ones] = [k as u64, (bits - k) as u64, mask, ty.mask()]
                    .map(|c| inst(&mut f, b, Op::Const(c), ty));
                let mut bin = |op, x, y| inst(&mut f, b, Op::Bin(op, x, y), ty);
                let shift = [Bin::Shl, Bin::Shr, Bin::Sar, Bin::Rotr][rand(4)];
                let r = match rand(7) {
                    0 | 1 => {
                        let s = bin(shift, p, k);
                        let (l, r) = [(q, s), (s, q)][rand(2)];
                        bin(bins[rand(5)], l, r)
                    }
                    2 => {
                        let s = bin(shift, p, k);
                        bin(Bin::And, s, mask)
                    }
                    3 => {
                        let low = bin(Bin::And, p, mask);
                        bin(Bin::Shl, low, k)
                    }
                    4 => {
                        let (up, down) = (bin(Bin::Shl, p, k), bin(Bin::Shr, q, rest));
                        bin([Bin::Or, Bin::Add, Bin::Xor][rand(3)], up, down)
                    }
                    5 => {
                        let not = bin(Bin::Xor, p, ones);
                        bin(bins[rand(3)], q, not)
                    }
                    _ => {
                        let m = bin(Bin::Mul, p, q);
                        let (l, r) = [(q, m), (m, q)][rand(2)];
                        bin([Bin::Add, Bin::Sub][rand(2)], l, r)
                    }
                };
                words.push(match ty {
                    Ty::I64 => r,
                    _ => inst(&mut f, b, Op::Un(Un::Zext, r), Ty::I64),
                });
            }
            let v = match rand(9) {
                _ if step < 3 => {
                    let bytes = 1 << rand(4);
                    let off = bias[0] + near[rand(8)] + 8 * rand(WORDS) as i32;
                    let signed = false;
                    let base = input;
                    let load = Op::Load {
                        bytes,
                        signed,
                        base,
                        off,
                    };
                    inst(&mut f, b, load, Ty::I64)
                }
                0..=2 => inst(&mut f, b, Op::Bin(bins[rand(8)], x, y), Ty::I64),
                3 => inst(&mut f, b, Op::Bin(bins[rand(4)], x, k), Ty::I64),
                4 => {
                    let n = [8, 16, 32, 48, 56, 1 + rand(63)][rand(6)] as u64;
                    let n = inst(&mut f, b, Op::Const(n), Ty::I64);
                    let up = inst(&mut f, b, Op::Bin(Bin::Shl, x, n), Ty::I64);
                    let down = [Bin::Shr, Bin::Sar][rand(2)];
                    inst(&mut f, b, Op::Bin(down, up, n), Ty::I64)
                }
                5 | 6 => {
                    let conds = [Cond::Eq, Cond::Ne, Cond::Ult, Cond::Uge, Cond::Slt];
                    let c = Op::Cmp(conds[rand(5)], x, y);
                    let c = inst(&mut f, b, c, Ty::I8);
                    let (t, e) = match rand(3) {
                        0 => {
                            let ends = [1, 0].map(|n| inst(&mut f, b, Op::Const(n), Ty::I64));
                            (ends[rand(2)], ends[rand(2)])
                        }
                        _ => (any(&words, &mut rand), any(&words, &mut rand)),
                    };
                    inst(&mut f, b, Op::Select(c, t, e), Ty::I64)
                }
                7 => {
                    let off = bias[0] + near[rand(8)] + 8 * rand(WORDS) as i32;
                    let load = Op::Load {
                        bytes: 1 << rand(4),
                        signed: rand(2) == 0,
                        base: input,
                        off,
                    };
                    inst(&mut f, b, load, Ty::I64)
                }
                _ => {
                    // Two ways to a block that stores what each brought.
                    let c = inst(&mut f, b, Op::Cmp(Cond::Ult, x, k), Ty::I8);
                    let (side, join) = (f.new_block(), f.new_block());
                    let p = f.param(join, Ty::I64);
                    let to = |to, args| Edge { to, args };
                    let both = [to(side, vec![]), to(join, vec![y])];
                    f.push(b, Op::Br(c, Box::new(both)), None);
                    f.place(side);
                    let other = Op::Bin(bins[rand(8)], x, y);
                    let other = inst(&mut f, side, other, Ty::I64);
                    if rand(2) == 0 {
                        let store = Op::Store {
                            bytes: 8,
                            val: other,
                            base: output,
                            off: bias[1] + 8 * 63,
                        };
                        f.push(side, store, None);
                    }
                    f.push(side, Op::Jump(to(join, vec![other])), None);
                    f.place(join);
                    b = join;
                    p
                }
            };
            words.push(v);
            if rand(3) == 0 {
                let store = Op::Store {
                    bytes: 1 << rand(4),
                    val: v,
                    base: output,
                    off: bias[1] + near[rand(8)] + 8 * stored,
                };
                f.push(b, store, None);
                stored += 1;
            }
        }
        let sum = words.iter().copied().reduce(|x, y| {
            let op = Op::Bin(Bin::Xor, x, y);
            inst(&mut f, b, op, Ty::I64)
        });
        f.push(b, Op::Return(sum), None);

        let input: Vec<u64> = (0..SIZE)
            .map(|_| match rand(4) {
                0 => rand(3) as u64,
                1 => u64::MAX - rand(3) as u64,
                _ => (rand(1 << 32) as u64) << 32 | rand(1 << 32) as u64,
            })
            .collect();
        let mut want = vec![0u64; SIZE];
        let far = bias.map(|b| b as i64 as u64);
        let at = (input.as_ptr() as u64).wrapping_sub(far[0]);
        // SAFETY: the program reads and writes only within the two.
        let w = unsafe {
            eval(
                &f,
                [at, (want.as_mut_ptr() as u64).wrapping_sub(far[1]), 0, 0],
            )
        }
        .unwrap();
        let ran = RUNS.take();
        for (check, callee) in &hosts {
            let (t, mut f) = (check.target, f.clone());
            for &c in &callees {
                let named = Op::Symbol(Symbol::Given(0));
                let known = Op::Const(callee.as_ptr() as u64);
                f.set(c, if round % 2 == 0 { named } else { known });
            }
            let made_up = made_up(&f, round);
            for k in 0..2 {
                let runs = [Runs::Unknown, Runs::Known(&made_up), Runs::Count];
                let runs = runs[(round as usize / 2 + k) % 3];
                let made = generate_for(f.clone(), runs, t).expect("compiles");
                let (code, _keep) = place(&made, &[callee.as_ptr() as u64]).unwrap();
                let mut got = vec![0u64; SIZE];
                let to = (got.as_mut_ptr() as u64).wrapping_sub(far[1]);
                // SAFETY: as above.
                let g = unsafe { check.run(code, [at, to, 0, 0]) };
                assert_eq!(w, g, "round {round} {t:?}\n{f}");
                assert!(want == got, "round {round} {t:?}\n{f}");
                if let Some(counters) = &made.counters {
                    let mut n = counters.read();
                    ran.iter().for_each(|b| n[b.0 as usize] -= 1);
                    assert!(n.iter().all(|&n| n == 0), "round {round} {t:?}\n{f}");
                }
            }
        }
    }
}
