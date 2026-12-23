//! Splits 128-bit values into pairs of 64-bit words, so a function holding a
//! few of them still compiles here instead of going back to Cranelift whole.
//! Returns `false` when an operation on a 128-bit value has no split form
//! below; the function is then left for Cranelift.

use crate::HashMap;
use cranelift::codegen::cursor::{Cursor, FuncCursor};
use cranelift::codegen::dominator_tree::DominatorTree;
use cranelift::codegen::flowgraph::ControlFlowGraph;
use cranelift::codegen::ir::{
    Function, Inst, InstBuilder, InstructionData, Opcode, Value, condcodes::IntCC, types,
};

pub fn enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("VERYL_NATIVE_I128").as_deref() != Ok("0"))
}

fn is128(func: &Function, v: Value) -> bool {
    func.dfg.value_type(v) == types::I128
}

/// Whether any value the function names is 128 bits wide.
pub fn present(func: &Function) -> bool {
    func.layout.blocks().any(|b| {
        func.dfg.block_params(b).iter().any(|&v| is128(func, v))
            || func.layout.block_insts(b).any(|i| {
                func.dfg.inst_results(i).iter().any(|&v| is128(func, v))
                    || func.dfg.inst_values(i).any(|v| is128(func, v))
            })
    })
}

type Pair = (Value, Value);

struct Split<'f> {
    func: &'f mut Function,
    pairs: HashMap<Value, Pair>,
}

impl Split<'_> {
    fn pair(&self, v: Value) -> Option<Pair> {
        self.pairs.get(&self.func.dfg.resolve_aliases(v)).copied()
    }

    /// The constant a 64-bit-or-narrower value is, through `iconst`.
    fn konst(&self, v: Value) -> Option<u64> {
        let v = self.func.dfg.resolve_aliases(v);
        let d = self.func.dfg.value_def(v).inst()?;
        match self.func.dfg.insts[d] {
            InstructionData::UnaryImm {
                opcode: Opcode::Iconst,
                imm,
            } => Some(imm.bits() as u64),
            _ => None,
        }
    }

    /// The low word of a shift amount, whatever its width.
    fn amount(&mut self, at: Inst, v: Value) -> Option<Value> {
        if let Some((lo, _)) = self.pair(v) {
            return Some(lo);
        }
        let t = self.func.dfg.value_type(v);
        let mut pos = FuncCursor::new(self.func).at_inst(at);
        Some(match t {
            types::I64 => v,
            types::I8 | types::I16 | types::I32 => pos.ins().uextend(types::I64, v),
            _ => return None,
        })
    }

    fn alias(&mut self, inst: Inst, new: Value) {
        let old = self.func.dfg.first_result(inst);
        self.func.dfg.detach_inst_results(inst);
        self.func.dfg.change_to_alias(old, new);
    }

    fn shift(&mut self, at: Inst, op: Opcode, (lo, hi): Pair, amt: Value) -> Option<Pair> {
        let k = self.konst(amt);
        let amt = self.amount(at, amt)?;
        let mut pos = FuncCursor::new(self.func).at_inst(at);
        if let Some(k) = k {
            let k = (k & 127) as i64;
            let z = pos.ins().iconst(types::I64, 0);
            return Some(match (op, k) {
                (_, 0) => (lo, hi),
                (Opcode::Ushr, 1..=63) => {
                    let l = pos.ins().ushr_imm_u(lo, k);
                    let c = pos.ins().ishl_imm_u(hi, 64 - k);
                    (pos.ins().bor(l, c), pos.ins().ushr_imm_u(hi, k))
                }
                (Opcode::Ushr, _) => (pos.ins().ushr_imm_u(hi, k - 64), z),
                (Opcode::Sshr, 1..=63) => {
                    let l = pos.ins().ushr_imm_u(lo, k);
                    let c = pos.ins().ishl_imm_u(hi, 64 - k);
                    (pos.ins().bor(l, c), pos.ins().sshr_imm_u(hi, k))
                }
                (Opcode::Sshr, _) => (
                    pos.ins().sshr_imm_u(hi, k - 64),
                    pos.ins().sshr_imm_u(hi, 63),
                ),
                (Opcode::Ishl, 1..=63) => {
                    let h = pos.ins().ishl_imm_u(hi, k);
                    let c = pos.ins().ushr_imm_u(lo, 64 - k);
                    (pos.ins().ishl_imm_u(lo, k), pos.ins().bor(h, c))
                }
                (Opcode::Ishl, _) => (z, pos.ins().ishl_imm_u(lo, k - 64)),
                _ => return None,
            });
        }
        // `x >> 1 >> (63 - s)` is `x >> (64 - s)`, and 0 when `s` is 0.
        let k = pos.ins().band_imm_u(amt, 127);
        let s = pos.ins().band_imm_u(k, 63);
        let c63 = pos.ins().iconst(types::I64, 63);
        let inv = pos.ins().isub(c63, s);
        let big = pos
            .ins()
            .icmp_imm_u(IntCC::UnsignedGreaterThanOrEqual, k, 64);
        let z = pos.ins().iconst(types::I64, 0);
        Some(match op {
            Opcode::Ushr | Opcode::Sshr => {
                let l = pos.ins().ushr(lo, s);
                let c = pos.ins().ishl_imm_u(hi, 1);
                let c = pos.ins().ishl(c, inv);
                let lo_small = pos.ins().bor(l, c);
                let (hi_s, fill) = if op == Opcode::Ushr {
                    (pos.ins().ushr(hi, s), z)
                } else {
                    (pos.ins().sshr(hi, s), pos.ins().sshr_imm_u(hi, 63))
                };
                (
                    pos.ins().select(big, hi_s, lo_small),
                    pos.ins().select(big, fill, hi_s),
                )
            }
            Opcode::Ishl => {
                let h = pos.ins().ishl(hi, s);
                let c = pos.ins().ushr_imm_u(lo, 1);
                let c = pos.ins().ushr(c, inv);
                let hi_small = pos.ins().bor(h, c);
                let lo_s = pos.ins().ishl(lo, s);
                (
                    pos.ins().select(big, z, lo_s),
                    pos.ins().select(big, lo_s, hi_small),
                )
            }
            _ => return None,
        })
    }

    fn compare(&mut self, at: Inst, cc: IntCC, (a0, a1): Pair, (b0, b1): Pair) -> Value {
        let mut pos = FuncCursor::new(self.func).at_inst(at);
        match cc {
            IntCC::Equal | IntCC::NotEqual => {
                let x = pos.ins().bxor(a0, b0);
                let y = pos.ins().bxor(a1, b1);
                let o = pos.ins().bor(x, y);
                pos.ins().icmp_imm_u(cc, o, 0)
            }
            _ => {
                let strict = match cc {
                    IntCC::UnsignedLessThanOrEqual => IntCC::UnsignedLessThan,
                    IntCC::UnsignedGreaterThanOrEqual => IntCC::UnsignedGreaterThan,
                    IntCC::SignedLessThanOrEqual => IntCC::SignedLessThan,
                    IntCC::SignedGreaterThanOrEqual => IntCC::SignedGreaterThan,
                    c => c,
                };
                let hi = pos.ins().icmp(strict, a1, b1);
                let lo = pos.ins().icmp(cc.unsigned(), a0, b0);
                let same = pos.ins().icmp(IntCC::Equal, a1, b1);
                pos.ins().select(same, lo, hi)
            }
        }
    }

    /// Rewrites `inst`; `false` when it has no split form.
    fn inst(&mut self, inst: Inst) -> bool {
        let data = self.func.dfg.insts[inst];
        let results: Vec<Value> = self.func.dfg.inst_results(inst).to_vec();
        let wide_out = results.iter().any(|&v| is128(self.func, v));
        let wide_in = self.func.dfg.inst_values(inst).any(|v| is128(self.func, v));
        if !wide_out && !wide_in {
            return true;
        }
        let i64t = types::I64;
        let out: Option<Pair> = match data {
            InstructionData::Load {
                opcode: Opcode::Load,
                arg,
                flags,
                offset,
            } => {
                let o: i32 = offset.into();
                let flags = self.func.dfg.mem_flags[flags];
                let mut pos = FuncCursor::new(self.func).at_inst(inst);
                let lo = pos.ins().load(i64t, flags, arg, o);
                let hi = pos.ins().load(i64t, flags, arg, o + 8);
                Some((lo, hi))
            }
            InstructionData::Store {
                opcode: Opcode::Store,
                args,
                flags,
                offset,
            } => {
                let Some((lo, hi)) = self.pair(args[0]) else {
                    return false;
                };
                let o: i32 = offset.into();
                let flags = self.func.dfg.mem_flags[flags];
                let mut pos = FuncCursor::new(self.func).at_inst(inst);
                pos.ins().store(flags, lo, args[1], o);
                pos.ins().store(flags, hi, args[1], o + 8);
                self.func.layout.remove_inst(inst);
                return true;
            }
            InstructionData::Unary { opcode, arg } => {
                let t = self.func.dfg.value_type(arg);
                match opcode {
                    Opcode::Uextend | Opcode::Sextend if t.bits() <= 64 => {
                        let mut pos = FuncCursor::new(self.func).at_inst(inst);
                        let lo = if t == i64t {
                            arg
                        } else if opcode == Opcode::Uextend {
                            pos.ins().uextend(i64t, arg)
                        } else {
                            pos.ins().sextend(i64t, arg)
                        };
                        let hi = if opcode == Opcode::Uextend {
                            pos.ins().iconst(i64t, 0)
                        } else {
                            pos.ins().sshr_imm_u(lo, 63)
                        };
                        Some((lo, hi))
                    }
                    Opcode::Ireduce => {
                        let Some((lo, _)) = self.pair(arg) else {
                            return false;
                        };
                        let rt = self.func.dfg.value_type(results[0]);
                        let v = if rt == i64t {
                            lo
                        } else {
                            let mut pos = FuncCursor::new(self.func).at_inst(inst);
                            pos.ins().ireduce(rt, lo)
                        };
                        self.alias(inst, v);
                        self.func.layout.remove_inst(inst);
                        return true;
                    }
                    Opcode::Isplit => {
                        let Some((lo, hi)) = self.pair(arg) else {
                            return false;
                        };
                        let [r0, r1] = [results[0], results[1]];
                        self.func.dfg.detach_inst_results(inst);
                        self.func.dfg.change_to_alias(r0, lo);
                        self.func.dfg.change_to_alias(r1, hi);
                        self.func.layout.remove_inst(inst);
                        return true;
                    }
                    Opcode::Bnot => {
                        let Some((lo, hi)) = self.pair(arg) else {
                            return false;
                        };
                        let mut pos = FuncCursor::new(self.func).at_inst(inst);
                        Some((pos.ins().bnot(lo), pos.ins().bnot(hi)))
                    }
                    Opcode::Ineg => {
                        let Some((lo, hi)) = self.pair(arg) else {
                            return false;
                        };
                        let mut pos = FuncCursor::new(self.func).at_inst(inst);
                        let z = pos.ins().iconst(i64t, 0);
                        let l = pos.ins().isub(z, lo);
                        let borrow = pos.ins().icmp_imm_u(IntCC::NotEqual, lo, 0);
                        let borrow = pos.ins().uextend(i64t, borrow);
                        let h = pos.ins().isub(z, hi);
                        Some((l, pos.ins().isub(h, borrow)))
                    }
                    _ => return false,
                }
            }
            InstructionData::Binary {
                opcode: Opcode::Iconcat,
                args,
            } => Some((args[0], args[1])),
            InstructionData::Binary { opcode, args } => {
                let Some(a) = self.pair(args[0]) else {
                    return false;
                };
                match opcode {
                    Opcode::Ushr | Opcode::Ishl | Opcode::Sshr => {
                        let Some(p) = self.shift(inst, opcode, a, args[1]) else {
                            return false;
                        };
                        Some(p)
                    }
                    _ => {
                        let Some(c) = self.pair(args[1]) else {
                            return false;
                        };
                        let mut pos = FuncCursor::new(self.func).at_inst(inst);
                        match opcode {
                            Opcode::Band => {
                                Some((pos.ins().band(a.0, c.0), pos.ins().band(a.1, c.1)))
                            }
                            Opcode::Bor => Some((pos.ins().bor(a.0, c.0), pos.ins().bor(a.1, c.1))),
                            Opcode::Bxor => {
                                Some((pos.ins().bxor(a.0, c.0), pos.ins().bxor(a.1, c.1)))
                            }
                            Opcode::Iadd => {
                                let l = pos.ins().iadd(a.0, c.0);
                                let carry = pos.ins().icmp(IntCC::UnsignedLessThan, l, a.0);
                                let carry = pos.ins().uextend(i64t, carry);
                                let h = pos.ins().iadd(a.1, c.1);
                                Some((l, pos.ins().iadd(h, carry)))
                            }
                            Opcode::Isub => {
                                let l = pos.ins().isub(a.0, c.0);
                                let borrow = pos.ins().icmp(IntCC::UnsignedLessThan, a.0, c.0);
                                let borrow = pos.ins().uextend(i64t, borrow);
                                let h = pos.ins().isub(a.1, c.1);
                                Some((l, pos.ins().isub(h, borrow)))
                            }
                            _ => return false,
                        }
                    }
                }
            }
            InstructionData::IntCompare { cond, args, .. } => {
                let (Some(a), Some(c)) = (self.pair(args[0]), self.pair(args[1])) else {
                    return false;
                };
                let v = self.compare(inst, cond, a, c);
                self.alias(inst, v);
                self.func.layout.remove_inst(inst);
                return true;
            }
            InstructionData::Ternary {
                opcode: Opcode::Select,
                args,
            } => {
                let (Some(a), Some(c)) = (self.pair(args[1]), self.pair(args[2])) else {
                    return false;
                };
                let mut pos = FuncCursor::new(self.func).at_inst(inst);
                let cond = match self.pairs.get(&args[0]) {
                    Some(&(l, h)) => pos.ins().bor(l, h),
                    None if is128(pos.func, args[0]) => return false,
                    None => args[0],
                };
                Some((
                    pos.ins().select(cond, a.0, c.0),
                    pos.ins().select(cond, a.1, c.1),
                ))
            }
            InstructionData::Brif { arg, .. } => {
                let Some((lo, hi)) = self.pair(arg) else {
                    return false;
                };
                let mut pos = FuncCursor::new(self.func).at_inst(inst);
                let c = pos.ins().bor(lo, hi);
                self.func.dfg.inst_args_mut(inst)[0] = c;
                return true;
            }
            _ => return false,
        };
        let Some(p) = out else {
            return false;
        };
        if results.len() != 1 || !wide_out {
            return false;
        }
        self.pairs.insert(results[0], p);
        self.func.layout.remove_inst(inst);
        true
    }
}

/// Splits every 128-bit value of `func`; `false` leaves the function
/// unusable here (it may be half rewritten), so callers work on a copy.
pub fn run(func: &mut Function) -> bool {
    if func
        .layout
        .blocks()
        .any(|b| func.dfg.block_params(b).iter().any(|&v| is128(func, v)))
    {
        return false;
    }
    let cfg = ControlFlowGraph::with_function(func);
    let dt = DominatorTree::with_function(func, &cfg);
    let order: Vec<_> = dt.cfg_rpo().copied().collect();
    let mut s = Split {
        func,
        pairs: HashMap::default(),
    };
    for b in order {
        let insts: Vec<Inst> = s.func.layout.block_insts(b).collect();
        for i in insts {
            if !s.inst(i) {
                if std::env::var("VERYL_NATIVE_I128_DIAG").is_ok() {
                    eprintln!("[i128] {}", s.func.dfg.display_inst(i));
                }
                return false;
            }
        }
    }
    !present(s.func)
}
