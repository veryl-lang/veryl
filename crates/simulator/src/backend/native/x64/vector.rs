//! `pack` in AVX registers.

use super::super::pack::{Held, Node, Tree};
use super::*;

impl Emitter<'_, '_> {
    pub(super) fn emit_pack(&mut self, i: Inst) {
        let c = self.c;
        let pack = &c.packs[&i];
        let n = pack.lanes();
        let x = self.vector(&pack.trees[0], n, &mut Vec::new());
        let (base, _, disp) = c.addr[&i];
        let b = self.reg_of(base, S2);
        self.a.vmovdqu_store(n == 4, Mem::new(b, disp), x);
    }

    /// Sets the zero flag when every word a branch looks at is zero.
    pub(super) fn emit_pack_test(&mut self, i: Inst) {
        let pack = &self.c.packs[&i];
        let wide = pack.trees.iter().any(|t| t.lanes.len() == 4);
        let mut busy = Vec::new();
        let mut any: Option<X> = None;
        for t in &pack.trees {
            let x = self.vector(t, t.lanes.len(), &mut busy);
            any = Some(self.or_into(any, x, wide, &mut busy));
        }
        for &v in &pack.rest {
            let r = self.reg_of(v, S1);
            let x = self.vectors.take(&busy);
            self.a.vmovq(x, r);
            any = Some(self.or_into(any, x, wide, &mut busy));
        }
        let x = any.expect("a test has trees");
        self.a.vptest(wide, x);
    }

    /// `any | x` in a register of its own, the only one left in `busy`.
    /// Two lanes stand for four, the upper ones zero.
    fn or_into(&mut self, any: Option<X>, x: X, wide: bool, busy: &mut Vec<X>) -> X {
        let Some(any) = any else {
            busy.push(x);
            return x;
        };
        busy.push(x);
        let to = self.vectors.take(busy);
        self.a.vbit(Alu::Or, wide, to, any, Rm::X(x));
        busy.clear();
        busy.push(to);
        to
    }

    /// Evaluates `t` into a register, leaving those in `busy` alone.
    fn vector(&mut self, t: &Tree, n: usize, busy: &mut Vec<X>) -> X {
        let wide = n == 4;
        let held = t.held();
        if let Some(x) = self.vectors.find(&held) {
            return x;
        }
        let kept = busy.len();
        let x = match &t.node {
            Node::Load(base, disp) => {
                let b = self.reg_of(*base, S2);
                let x = self.vectors.take(busy);
                self.a.vmovdqu_load(wide, x, Mem::new(b, *disp));
                x
            }
            Node::Const(k) if k.iter().all(|&k| k == 0) => {
                let x = self.vectors.take(busy);
                self.a.vbit(Alu::Xor, false, x, x, Rm::X(x));
                x
            }
            Node::Const(k) => {
                let l = self.literal(k);
                let x = self.vectors.take(busy);
                self.a.vmovdqu_literal(wide, x, l);
                x
            }
            Node::Splat(v) => {
                let r = self.reg_of(*v, S1);
                let x = self.vectors.take(busy);
                self.a.vsplat(wide, x, r);
                x
            }
            Node::Gather => {
                let x = self.gather(&t.lanes[..2], busy);
                if wide {
                    busy.push(x);
                    let y = self.gather(&t.lanes[2..], busy);
                    self.a.vinsert_high(x, x, y);
                }
                x
            }
            Node::Shift(s, a, k) => {
                let a = self.vector(a, n, busy);
                busy.push(a);
                let x = self.vectors.take(busy);
                self.a.vshift(shift_of(*s), wide, x, a, *k);
                x
            }
            Node::Bit(op, a, b) => {
                let a = self.vector(a, n, busy);
                busy.push(a);
                let rm = self.operand(b, n, busy);
                if let Rm::X(b) = rm {
                    busy.push(b);
                }
                let x = self.vectors.take(busy);
                self.a.vbit(alu_of(*op).expect("bitwise"), wide, x, a, rm);
                x
            }
            // The mask is set where the second arm is taken.
            Node::Select(c, a, b) if a.is_zero() || b.is_zero() => {
                let m = self.is_zero(*c, busy);
                busy.push(m);
                let arm = if a.is_zero() { b } else { a };
                let rm = self.operand(arm, n, busy);
                if let Rm::X(x) = rm {
                    busy.push(x);
                }
                let x = self.vectors.take(busy);
                if a.is_zero() {
                    self.a.vbit(Alu::And, wide, x, m, rm);
                } else {
                    self.a.vandn(wide, x, m, rm);
                }
                x
            }
            Node::Select(c, a, b) => {
                let a = self.vector(a, n, busy);
                busy.push(a);
                let b = self.vector(b, n, busy);
                busy.push(b);
                let m = self.is_zero(*c, busy);
                busy.push(m);
                let x = self.vectors.take(busy);
                self.a.vblend(wide, x, a, b, m);
                x
            }
        };
        busy.truncate(kept);
        self.vectors.regs.push((x, held));
        x
    }

    /// Two integer registers in a vector register that `vectors` does not
    /// know of yet.
    fn gather(&mut self, v: &[Value], busy: &[X]) -> X {
        let x = self.vectors.take(busy);
        let r = self.reg_of(v[0], S1);
        self.a.vmovq(x, r);
        let r = self.reg_of(v[1], S1);
        self.a.vpinsrq_high(x, x, r);
        x
    }

    fn operand(&mut self, t: &Tree, n: usize, busy: &mut Vec<X>) -> Rm {
        match &t.node {
            Node::Load(base, disp) => match self.vectors.find(&Held::Lanes(t.lanes.clone())) {
                Some(x) => Rm::X(x),
                None => Rm::M(Mem::new(self.reg_of(*base, S2), *disp)),
            },
            Node::Const(k) if k.iter().any(|&k| k != 0) => Rm::L(self.literal(k)),
            _ => Rm::X(self.vector(t, n, busy)),
        }
    }

    /// The mask of scalar `c` being zero, in all four lanes.
    fn is_zero(&mut self, c: Value, busy: &mut Vec<X>) -> X {
        if let Some(x) = self.vectors.find(&Held::IsZero(c)) {
            return x;
        }
        let zero = Tree {
            lanes: vec![],
            node: Node::Const(vec![0; 4]),
        };
        let z = self.vector(&zero, 4, busy);
        busy.push(z);
        let r = self.reg_of(c, S1);
        let x = self.vectors.take(busy);
        busy.pop();
        self.a.vsplat(true, x, r);
        self.a.vcmpeq(x, x, z);
        self.vectors.regs.push((x, Held::IsZero(c)));
        x
    }

    /// The label of a constant placed after the code.
    fn literal(&mut self, k: &[u64]) -> Label {
        if let Some(e) = self.literals.iter().find(|e| e.0 == k) {
            return e.1;
        }
        let l = self.a.new_label();
        self.literals.push((k.to_vec(), l));
        l
    }

    pub(super) fn emit_literals(&mut self) {
        for (k, l) in std::mem::take(&mut self.literals) {
            self.a.bind(l);
            for w in k {
                self.a.code.extend_from_slice(&w.to_le_bytes());
            }
        }
    }
}
