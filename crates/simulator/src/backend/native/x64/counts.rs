//! Bit counts for processors without instructions for them, in arithmetic
//! any processor has.

use super::super::wir::{Bin, Block, Func, Inst, Op, Ty, Un, Value};

struct At<'a> {
    f: &'a mut Func,
    b: Block,
    out: Vec<Inst>,
}

impl At<'_> {
    fn op(&mut self, op: Op) -> Value {
        let i = self.f.make(op, Some(Ty::I64), self.b);
        self.out.push(i);
        self.f.result(i)
    }

    fn bin(&mut self, op: Bin, a: Value, b: Value) -> Value {
        self.op(Op::Bin(op, a, b))
    }

    fn with(&mut self, op: Bin, a: Value, k: u64) -> Value {
        let k = self.op(Op::Const(k));
        self.bin(op, a, k)
    }

    /// The number of bits set in `x`: sums over ever wider fields, the last
    /// of them made by a multiplication.
    fn ones(&mut self, x: Value) -> Value {
        const PAIRS: u64 = 0x5555_5555_5555_5555;
        const NIBBLES: u64 = 0x3333_3333_3333_3333;
        const BYTES: u64 = 0x0f0f_0f0f_0f0f_0f0f;
        let high = self.with(Bin::Shr, x, 1);
        let high = self.with(Bin::And, high, PAIRS);
        let x = self.bin(Bin::Sub, x, high);
        let high = self.with(Bin::Shr, x, 2);
        let high = self.with(Bin::And, high, NIBBLES);
        let low = self.with(Bin::And, x, NIBBLES);
        let x = self.bin(Bin::Add, low, high);
        let high = self.with(Bin::Shr, x, 4);
        let x = self.bin(Bin::Add, x, high);
        let x = self.with(Bin::And, x, BYTES);
        let x = self.with(Bin::Mul, x, 0x0101_0101_0101_0101);
        self.with(Bin::Shr, x, 56)
    }
}

fn is_count(f: &Func, i: Inst) -> bool {
    matches!(f.op(i), Op::Un(Un::Popcnt | Un::Ctz, _))
}

/// Replaces every count.
pub fn run(f: &mut Func) {
    for b in f.blocks().to_vec() {
        if !f.insts(b).iter().any(|&i| is_count(f, i)) {
            continue;
        }
        let insts = f.insts(b).to_vec();
        let mut at = At {
            f: &mut *f,
            b,
            out: Vec::with_capacity(insts.len()),
        };
        for i in insts {
            let &Op::Un(op @ (Un::Popcnt | Un::Ctz), x) = at.f.op(i) else {
                at.out.push(i);
                continue;
            };
            // The zeros of a narrow value are refused with or without one.
            if op == Un::Ctz && at.f.ty(x) != Ty::I64 {
                at.out.push(i);
                continue;
            }
            let x = match at.f.ty(x) {
                Ty::I64 => x,
                _ => at.op(Op::Un(Un::Zext, x)),
            };
            let x = if op == Un::Ctz {
                // The bits below the lowest one set.
                let below = at.with(Bin::Sub, x, 1);
                let clear = at.op(Op::Un(Un::Not, x));
                at.bin(Bin::And, below, clear)
            } else {
                x
            };
            let n = at.ones(x);
            let as_result = match at.f.ty(at.f.result(i)) {
                Ty::I64 => Un::Zext,
                _ => Un::Trunc,
            };
            at.f.set(i, Op::Un(as_result, n));
            at.out.push(i);
        }
        let out = at.out;
        f.reorder(b, out);
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::wir_tests::eval;
    use super::*;

    #[test]
    fn a_count_without_its_instruction_is_the_same() {
        let words = [0, 1, !0, 1 << 63, 0x8000_0001, 0xfedc_ba98_7654_3210];
        for (op, ty) in [
            (Un::Popcnt, Ty::I8),
            (Un::Popcnt, Ty::I32),
            (Un::Popcnt, Ty::I64),
            (Un::Ctz, Ty::I64),
        ] {
            for x in words.into_iter().chain((0..64).map(|k| !0 << k)) {
                let mut f = Func::default();
                let b = f.new_block();
                f.place(b);
                let args = [0; 4].map(|_| f.param(b, Ty::I64));
                let mut v = args[0];
                if ty != Ty::I64 {
                    let i = f.push(b, Op::Un(Un::Trunc, v), Some(ty));
                    v = f.result(i);
                }
                let i = f.push(b, Op::Un(op, v), Some(ty));
                let mut r = f.result(i);
                if ty != Ty::I64 {
                    let i = f.push(b, Op::Un(Un::Zext, r), Some(Ty::I64));
                    r = f.result(i);
                }
                f.push(b, Op::Return(Some(r)), None);
                let y = x & ty.mask();
                let want = match op {
                    Un::Popcnt => y.count_ones(),
                    _ => y.trailing_zeros(),
                };
                run(&mut f);
                let left = f.insts(b).iter().filter(|&&i| is_count(&f, i)).count();
                assert_eq!(left, 0);
                // SAFETY: the function reads no memory.
                let got = unsafe { eval(&f, [x, 0, 0, 0]) };
                assert_eq!(got, Some(want as u64), "{op:?} {ty:?} {x:#x}\n{f}");
            }
        }
    }
}
