//! Cranelift IR to the word IR, for what is not lowered to it directly.
//! Values, instructions and blocks keep their numbers.

use super::wir::{self, Bin, Cond, Def, Edge, Op, Ty, Un};
use cranelift::codegen::ir::{
    Block, BlockArg, BlockCall, Function, Inst, InstructionData, Opcode, Type, Value, ValueDef,
    condcodes::IntCC, types,
};

fn ty(t: Type) -> Option<Ty> {
    Some(match t {
        types::I8 => Ty::I8,
        types::I16 => Ty::I16,
        types::I32 => Ty::I32,
        types::I64 => Ty::I64,
        _ => return None,
    })
}

pub fn cond(cc: IntCC) -> Cond {
    match cc {
        IntCC::Equal => Cond::Eq,
        IntCC::NotEqual => Cond::Ne,
        IntCC::UnsignedLessThan => Cond::Ult,
        IntCC::UnsignedLessThanOrEqual => Cond::Ule,
        IntCC::UnsignedGreaterThan => Cond::Ugt,
        IntCC::UnsignedGreaterThanOrEqual => Cond::Uge,
        IntCC::SignedLessThan => Cond::Slt,
        IntCC::SignedLessThanOrEqual => Cond::Sle,
        IntCC::SignedGreaterThan => Cond::Sgt,
        IntCC::SignedGreaterThanOrEqual => Cond::Sge,
    }
}

struct Reader<'f> {
    f: &'f Function,
}

impl Reader<'_> {
    fn v(&self, v: Value) -> wir::Value {
        wir::Value(self.f.dfg.resolve_aliases(v).as_u32())
    }

    fn edge(&self, bc: &BlockCall) -> Result<Edge, String> {
        let pool = &self.f.dfg.value_lists;
        let args = bc.args(pool).map(|a| match a {
            BlockArg::Value(v) => Ok(self.v(v)),
            _ => Err("block arg kind".to_string()),
        });
        Ok(Edge {
            to: wir::Block(bc.block(pool).as_u32()),
            args: args.collect::<Result<_, _>>()?,
        })
    }

    fn op(&self, i: Inst) -> Result<Op, String> {
        let dfg = &self.f.dfg;
        let d = &dfg.insts[i];
        let op = d.opcode();
        let other = || Ok(Op::Other(format!("opcode {op}")));
        let results = dfg.inst_results(i);
        if results.len() > 1 {
            return Ok(Op::Other("call shape".into()));
        }
        if dfg
            .inst_args(i)
            .iter()
            .chain(results)
            .any(|&v| ty(dfg.value_type(v)).is_none())
        {
            return Ok(Op::Other("wide type".into()));
        }
        let t = results.first().and_then(|&r| ty(dfg.value_type(r)));
        Ok(match *d {
            InstructionData::UnaryImm { imm, .. } if op == Opcode::Iconst => {
                Op::Const(imm.bits() as u64 & t.expect("makes a value").mask())
            }
            InstructionData::Binary { args, .. } => {
                let b = match op {
                    Opcode::Band => Bin::And,
                    Opcode::Bor => Bin::Or,
                    Opcode::Bxor => Bin::Xor,
                    Opcode::Iadd => Bin::Add,
                    Opcode::Isub => Bin::Sub,
                    Opcode::Imul => Bin::Mul,
                    Opcode::Ishl => Bin::Shl,
                    Opcode::Ushr => Bin::Shr,
                    Opcode::Sshr => Bin::Sar,
                    _ => return other(),
                };
                Op::Bin(b, self.v(args[0]), self.v(args[1]))
            }
            InstructionData::Unary { arg, .. } => {
                let u = match op {
                    Opcode::Ineg => Un::Neg,
                    Opcode::Bnot => Un::Not,
                    Opcode::Popcnt => Un::Popcnt,
                    Opcode::Ctz => Un::Ctz,
                    Opcode::Uextend => Un::Zext,
                    Opcode::Sextend => Un::Sext,
                    Opcode::Ireduce => Un::Trunc,
                    _ => return other(),
                };
                Op::Un(u, self.v(arg))
            }
            InstructionData::IntCompare { cond: cc, args, .. } => {
                Op::Cmp(cond(cc), self.v(args[0]), self.v(args[1]))
            }
            InstructionData::Ternary { args, .. } if op == Opcode::Select => {
                Op::Select(self.v(args[0]), self.v(args[1]), self.v(args[2]))
            }
            InstructionData::Load { arg, offset, .. } => {
                let (bytes, signed) = match op {
                    Opcode::Load => (t.expect("makes a value").bytes() as u8, false),
                    Opcode::Uload8 => (1, false),
                    Opcode::Uload16 => (2, false),
                    Opcode::Uload32 => (4, false),
                    Opcode::Sload8 => (1, true),
                    Opcode::Sload16 => (2, true),
                    Opcode::Sload32 => (4, true),
                    _ => return other(),
                };
                Op::Load {
                    bytes,
                    signed,
                    base: self.v(arg),
                    off: offset.into(),
                }
            }
            InstructionData::Store { args, offset, .. } => {
                let bytes = match op {
                    Opcode::Store => dfg.value_type(args[0]).bytes() as u8,
                    Opcode::Istore8 => 1,
                    Opcode::Istore16 => 2,
                    Opcode::Istore32 => 4,
                    _ => return other(),
                };
                Op::Store {
                    bytes,
                    val: self.v(args[0]),
                    base: self.v(args[1]),
                    off: offset.into(),
                }
            }
            InstructionData::StackAddr {
                stack_slot, offset, ..
            } => Op::SlotAddr(wir::Slot(stack_slot.as_u32()), offset.into()),
            InstructionData::CallIndirect { ref args, .. } => {
                let args = args.as_slice(&dfg.value_lists);
                Op::Call(args.iter().map(|&a| self.v(a)).collect())
            }
            InstructionData::Jump {
                ref destination, ..
            } => Op::Jump(self.edge(destination)?),
            InstructionData::Brif {
                arg, ref blocks, ..
            } => Op::Br(
                self.v(arg),
                Box::new([self.edge(&blocks[0])?, self.edge(&blocks[1])?]),
            ),
            InstructionData::BranchTable { arg, table, .. } => {
                let edges = dfg.jump_tables[table].all_branches().iter();
                Op::Table(
                    self.v(arg),
                    edges.map(|e| self.edge(e)).collect::<Result<_, _>>()?,
                )
            }
            _ if op == Opcode::Return => {
                let args = dfg.inst_args(i);
                if args.len() > 1 {
                    return Err("returns".into());
                }
                Op::Return(args.first().map(|&v| self.v(v)))
            }
            _ => return other(),
        })
    }
}

/// `f` in the word IR, or why it has no such form.
pub fn read(f: &Function) -> Result<wir::Func, String> {
    let sig = &f.signature;
    if sig.params.len() != 4 || sig.params.iter().any(|p| p.value_type != types::I64) {
        return Err("signature".into());
    }
    if sig.returns.len() > 1 || sig.returns.iter().any(|p| p.value_type != types::I64) {
        return Err("returns".into());
    }
    let r = Reader { f };
    let mut w = wir::Reading::new(f.dfg.num_insts(), f.dfg.num_values(), f.dfg.num_blocks());
    let mut slots: Vec<_> = f.sized_stack_slots.iter().collect();
    slots.sort_by_key(|(s, _)| s.as_u32());
    w.slots(slots.iter().map(|(_, d)| (d.size, d.align_shift)).collect());
    let id = |b: Block| wir::Block(b.as_u32());
    for b in f.layout.blocks() {
        w.place(id(b));
        for (n, &v) in f.dfg.block_params(b).iter().enumerate() {
            let t = ty(f.dfg.value_type(v)).ok_or("wide type")?;
            debug_assert!(matches!(f.dfg.value_def(v), ValueDef::Param(..)));
            w.param(id(b), wir::Value(v.as_u32()), t, Def::Param(id(b), n));
        }
        for i in f.layout.block_insts(b) {
            let op = r.op(i)?;
            // A value too wide is one of an instruction without a form.
            let result = match f.dfg.inst_results(i) {
                [v] => Some((
                    wir::Value(v.as_u32()),
                    ty(f.dfg.value_type(*v)).unwrap_or(Ty::I64),
                )),
                _ => None,
            };
            w.inst(id(b), wir::Inst(i.as_u32()), op, result);
        }
    }
    Ok(w.done())
}

/// `func` with every unsigned division and remainder by a power-of-two
/// constant turned into a shift or a mask, or `None` when it has none.
pub fn pow2_division(func: &Function) -> Option<Function> {
    use cranelift::codegen::cursor::{Cursor, FuncCursor};
    use cranelift::codegen::ir::InstBuilder;
    let divisor = |f: &Function, v: Value| -> Option<u64> {
        let d = f.dfg.value_def(f.dfg.resolve_aliases(v)).inst()?;
        match f.dfg.insts[d] {
            InstructionData::UnaryImm {
                opcode: Opcode::Iconst,
                imm,
            } => Some(imm.bits() as u64 & ty(f.dfg.value_type(v))?.mask())
                .filter(|k| k.is_power_of_two()),
            _ => None,
        }
    };
    let sites: Vec<(Inst, Opcode, Value, u64)> = func
        .layout
        .blocks()
        .flat_map(|b| func.layout.block_insts(b))
        .filter_map(|i| match func.dfg.insts[i] {
            InstructionData::Binary {
                opcode: op @ (Opcode::Udiv | Opcode::Urem),
                args,
            } if func.dfg.value_type(args[0]).bits() <= 64 => {
                Some((i, op, args[0], divisor(func, args[1])?))
            }
            _ => None,
        })
        .collect();
    if sites.is_empty() {
        return None;
    }
    let mut f = func.clone();
    for (i, op, x, k) in sites {
        let t = f.dfg.value_type(x);
        let mut pos = FuncCursor::new(&mut f).at_inst(i);
        let c = if op == Opcode::Urem {
            pos.ins().iconst(t, (k - 1) as i64)
        } else {
            pos.ins().iconst(t, k.trailing_zeros() as i64)
        };
        if op == Opcode::Urem {
            f.replace(i).band(x, c);
        } else {
            f.replace(i).ushr(x, c);
        }
    }
    Some(f)
}
