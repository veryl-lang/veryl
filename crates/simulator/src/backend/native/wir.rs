//! The word IR the code generator reads: values of at most 64 bits in SSA
//! form, over basic blocks with parameters. A value narrower than 64 bits is
//! held zero-extended. An addition, subtraction or multiplication of 32 bits
//! reads the low halves of its operands, whatever they hold above.

use crate::HashSet;
use smallvec::SmallVec;
use std::fmt;

macro_rules! id {
    ($($name:ident)*) => {$(
        #[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
        pub struct $name(pub u32);
    )*};
}
id!(Value Inst Block Slot);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Ty {
    I8,
    I16,
    I32,
    I64,
}

impl Ty {
    pub fn bytes(self) -> u32 {
        match self {
            Ty::I8 => 1,
            Ty::I16 => 2,
            Ty::I32 => 4,
            Ty::I64 => 8,
        }
    }

    pub fn bits(self) -> u32 {
        8 * self.bytes()
    }

    pub fn mask(self) -> u64 {
        u64::MAX >> (64 - self.bits())
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Bin {
    And,
    Or,
    Xor,
    Add,
    Sub,
    Mul,
    /// The upper 64 bits of an unsigned product of 128.
    Mulh,
    /// Of unsigned 64 bits; zero where the divisor is.
    Udiv,
    /// Shift amounts count modulo the width.
    Shl,
    Shr,
    Sar,
    /// To the right, of 32 or 64 bits.
    Rotr,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Un {
    Neg,
    Not,
    Popcnt,
    /// The bytes of 64 bits in reverse.
    Bswap,
    Zext,
    Sext,
    Trunc,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Cond {
    Eq,
    Ne,
    Ult,
    Ule,
    Ugt,
    Uge,
    Slt,
    Sle,
    Sgt,
    Sge,
}

impl Cond {
    /// The condition with the operands the other way round.
    pub fn swapped(self) -> Cond {
        match self {
            Cond::Eq | Cond::Ne => self,
            Cond::Ult => Cond::Ugt,
            Cond::Ule => Cond::Uge,
            Cond::Ugt => Cond::Ult,
            Cond::Uge => Cond::Ule,
            Cond::Slt => Cond::Sgt,
            Cond::Sle => Cond::Sge,
            Cond::Sgt => Cond::Slt,
            Cond::Sge => Cond::Sle,
        }
    }

    pub fn signed(self) -> bool {
        matches!(self, Cond::Slt | Cond::Sle | Cond::Sgt | Cond::Sge)
    }

    /// Whether it holds between two values of `bits` bits.
    pub fn holds(self, a: u64, b: u64, bits: u32) -> bool {
        let s = |x: u64| ((x << (64 - bits)) as i64) >> (64 - bits);
        match self {
            Cond::Eq => a == b,
            Cond::Ne => a != b,
            Cond::Ult => a < b,
            Cond::Ule => a <= b,
            Cond::Ugt => a > b,
            Cond::Uge => a >= b,
            Cond::Slt => s(a) < s(b),
            Cond::Sle => s(a) <= s(b),
            Cond::Sgt => s(a) > s(b),
            Cond::Sge => s(a) >= s(b),
        }
    }
}

/// An address code uses that is known once the code is in its place.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Symbol {
    Sdiv,
    Srem,
    Pow,
    WideMul,
    Print,
    DirtySink,
    HierRun,
    HierRunBatch,
    /// An `entry::Caller`, for a call of generated code.
    Caller,
    /// The `n`th address given by who puts the code in its place.
    Given(u32),
    /// So far into the function's `data`.
    Data(u32),
    /// Where the function counts the runs of its blocks.
    Counters,
}

/// A way to a block, with the values of its parameters.
#[derive(Clone, Debug, Hash)]
pub struct Edge {
    pub to: Block,
    pub args: Vec<Value>,
}

/// The memory a call may write.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum Changes {
    Any,
    /// Only what the function reaches through this parameter of its own.
    Param(usize),
}

#[derive(Clone, Debug, Hash)]
pub enum Op {
    Const(u64),
    Bin(Bin, Value, Value),
    Un(Un, Value),
    Cmp(Cond, Value, Value),
    /// The second operand where the first is nonzero, else the third.
    Select(Value, Value, Value),
    Load {
        bytes: u8,
        signed: bool,
        base: Value,
        off: i32,
    },
    /// The low `bytes` of `val`.
    Store {
        bytes: u8,
        val: Value,
        base: Value,
        off: i32,
    },
    SlotAddr(Slot, i32),
    Symbol(Symbol),
    /// The operand plus a constant: an address to reach others from.
    Offset(Value, i32),
    /// The callee's address, then its arguments, and what it changes.
    Call(Vec<Value>, Changes),
    Jump(Edge),
    /// The first edge where the value is nonzero.
    Br(Value, Box<[Edge; 2]>),
    /// Edge `n + 1` for the value `n`, or the first past the last.
    Table(Value, Vec<Edge>),
    Return(Option<Value>),
    /// Something the word IR has no form for.
    Other(String),
}

impl Op {
    pub fn is_load(&self) -> bool {
        matches!(self, Op::Load { .. })
    }

    /// A load that zero-extends what it reads.
    pub fn is_plain_load(&self) -> bool {
        matches!(self, Op::Load { signed: false, .. })
    }

    pub fn is_store(&self) -> bool {
        matches!(self, Op::Store { .. })
    }

    pub fn is_call(&self) -> bool {
        matches!(self, Op::Call(..))
    }

    /// The bytes a load or store moves, else 0.
    pub fn width(&self) -> i32 {
        match *self {
            Op::Load { bytes, .. } | Op::Store { bytes, .. } => bytes as i32,
            _ => 0,
        }
    }

    /// Whether it does more than make its result.
    pub fn is_effect(&self) -> bool {
        matches!(
            self,
            Op::Store { .. }
                | Op::Call(..)
                | Op::Jump(_)
                | Op::Br(..)
                | Op::Table(..)
                | Op::Return(_)
        )
    }

    /// The operands, without the values edges carry.
    pub fn args(&self) -> SmallVec<Value, 4> {
        match self {
            Op::Const(_)
            | Op::SlotAddr(..)
            | Op::Symbol(_)
            | Op::Jump(_)
            | Op::Return(None)
            | Op::Other(_) => SmallVec::new(),
            &Op::Bin(_, a, b) | &Op::Cmp(_, a, b) => SmallVec::from([a, b]),
            &Op::Un(_, a)
            | &Op::Offset(a, _)
            | &Op::Br(a, _)
            | &Op::Table(a, _)
            | &Op::Return(Some(a)) => SmallVec::from([a]),
            &Op::Select(c, a, b) => SmallVec::from([c, a, b]),
            &Op::Load { base, .. } => SmallVec::from([base]),
            &Op::Store { val, base, .. } => SmallVec::from([val, base]),
            Op::Call(args, _) => args.iter().copied().collect(),
        }
    }

    pub fn edges(&self) -> &[Edge] {
        match self {
            Op::Jump(e) => std::slice::from_ref(e),
            Op::Br(_, es) => &es[..],
            Op::Table(_, es) => es,
            _ => &[],
        }
    }
}

/// Where a value comes from.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum Def {
    Inst(Inst),
    Param(Block, usize),
}

#[derive(Clone, Default, Hash)]
struct BlockData {
    params: Vec<Value>,
    insts: Vec<Inst>,
}

#[derive(Clone, Hash)]
struct InstData {
    op: Op,
    result: Option<Value>,
    block: Option<Block>,
}

/// A function of four words, and a fifth in a cell. Blocks run in the order they are placed where
/// one falls through to the next.
#[derive(Clone, Default, Hash)]
pub struct Func {
    insts: Vec<InstData>,
    values: Vec<(Ty, Def)>,
    blocks: Vec<BlockData>,
    order: Vec<Block>,
    /// Stack memory: bytes and the shift of its alignment.
    pub slots: Vec<(u32, u8)>,
    /// Bytes that go with the code.
    pub data: Vec<u8>,
}

impl Func {
    pub fn op(&self, i: Inst) -> &Op {
        &self.insts[i.0 as usize].op
    }

    pub fn ty(&self, v: Value) -> Ty {
        self.values[v.0 as usize].0
    }

    pub fn def(&self, v: Value) -> Def {
        self.values[v.0 as usize].1
    }

    /// The value an instruction makes, as a slice of at most one.
    pub fn results(&self, i: Inst) -> &[Value] {
        self.insts[i.0 as usize].result.as_slice()
    }

    pub fn result(&self, i: Inst) -> Value {
        self.insts[i.0 as usize].result.expect("makes a value")
    }

    pub fn params(&self, b: Block) -> &[Value] {
        &self.blocks[b.0 as usize].params
    }

    pub fn insts(&self, b: Block) -> &[Inst] {
        &self.blocks[b.0 as usize].insts
    }

    pub fn block_of(&self, i: Inst) -> Option<Block> {
        self.insts[i.0 as usize].block
    }

    /// The blocks in use, the entry first.
    pub fn blocks(&self) -> &[Block] {
        &self.order
    }

    pub fn entry(&self) -> Block {
        self.order[0]
    }

    pub fn new_block(&mut self) -> Block {
        self.blocks.push(BlockData::default());
        Block(self.blocks.len() as u32 - 1)
    }

    /// Whether no block is there twice.
    pub fn places_blocks_once(&self) -> bool {
        let mut seen = vec![false; self.blocks.len()];
        let mut blocks = self.order.iter();
        blocks.all(|b| !std::mem::replace(&mut seen[b.0 as usize], true))
    }

    /// Leaves out the blocks no path from the entry leads to.
    pub fn drop_unreachable(&mut self) {
        let mut seen = vec![false; self.blocks.len()];
        let mut stack = vec![self.entry()];
        while let Some(b) = stack.pop() {
            if !std::mem::replace(&mut seen[b.0 as usize], true) {
                stack.extend(self.edges_of(b).iter().map(|e| e.to));
            }
        }
        self.order.retain(|b| seen[b.0 as usize]);
    }

    pub fn place(&mut self, b: Block) {
        self.order.push(b);
    }

    fn value(&mut self, ty: Ty, def: Def) -> Value {
        self.values.push((ty, def));
        Value(self.values.len() as u32 - 1)
    }

    pub fn param(&mut self, b: Block, ty: Ty) -> Value {
        let n = self.blocks[b.0 as usize].params.len();
        let v = self.value(ty, Def::Param(b, n));
        self.blocks[b.0 as usize].params.push(v);
        v
    }

    /// An instruction of `block` still to be put in its place.
    pub fn make(&mut self, op: Op, ty: Option<Ty>, block: Block) -> Inst {
        let i = Inst(self.insts.len() as u32);
        let result = ty.map(|t| self.value(t, Def::Inst(i)));
        self.insts.push(InstData {
            op,
            result,
            block: Some(block),
        });
        i
    }

    /// Adds an instruction at the end of `b`, making a value of type `ty`.
    pub fn push(&mut self, b: Block, op: Op, ty: Option<Ty>) -> Inst {
        let i = self.make(op, ty, b);
        self.blocks[b.0 as usize].insts.push(i);
        i
    }

    /// Makes `i` do something else for the same result.
    pub fn set(&mut self, i: Inst, op: Op) {
        self.insts[i.0 as usize].op = op;
    }

    /// Constants, made ahead of everything else.
    pub fn constants(&mut self, cs: &[(u64, Ty)]) -> Vec<Value> {
        let b = self.entry();
        let made: Vec<Inst> = cs
            .iter()
            .map(|&(c, ty)| self.make(Op::Const(c), Some(ty), b))
            .collect();
        self.blocks[b.0 as usize]
            .insts
            .splice(..0, made.iter().copied());
        made.iter().map(|&i| self.result(i)).collect()
    }

    pub fn retype(&mut self, v: Value, ty: Ty) {
        self.values[v.0 as usize].0 = ty;
    }

    /// Makes `insts` the code of `b`: what it holds now, and new ones.
    pub fn reorder(&mut self, b: Block, insts: Vec<Inst>) {
        self.blocks[b.0 as usize].insts = insts;
    }

    /// Takes the last instruction off `b`.
    pub fn pop(&mut self, b: Block) {
        if let Some(i) = self.blocks[b.0 as usize].insts.pop() {
            self.insts[i.0 as usize].block = None;
        }
    }

    /// Moves `i` to the end of `b`.
    pub fn move_to(&mut self, i: Inst, b: Block) {
        if let Some(from) = self.insts[i.0 as usize].block {
            self.blocks[from.0 as usize].insts.retain(|&x| x != i);
        }
        self.insts[i.0 as usize].block = Some(b);
        self.blocks[b.0 as usize].insts.push(i);
    }

    /// Takes `gone` and what is left in them out of the function.
    pub fn remove(&mut self, gone: &HashSet<Block>) {
        for b in gone {
            for i in std::mem::take(&mut self.blocks[b.0 as usize].insts) {
                self.insts[i.0 as usize].block = None;
            }
        }
        self.order.retain(|x| !gone.contains(x));
    }

    pub fn edges_of(&self, b: Block) -> &[Edge] {
        match self.insts(b).last() {
            Some(&t) => self.op(t).edges(),
            None => &[],
        }
    }
}

/// Builds a function whose values, instructions and blocks come numbered.
pub struct Reading(Func);

impl Reading {
    pub fn new(insts: usize, values: usize, blocks: usize) -> Reading {
        let none = InstData {
            op: Op::Other("unplaced".into()),
            result: None,
            block: None,
        };
        Reading(Func {
            insts: vec![none; insts],
            values: vec![(Ty::I64, Def::Inst(Inst(0))); values],
            blocks: vec![BlockData::default(); blocks],
            ..Default::default()
        })
    }

    pub fn slots(&mut self, slots: Vec<(u32, u8)>) {
        self.0.slots = slots;
    }

    pub fn place(&mut self, b: Block) {
        self.0.place(b);
    }

    pub fn param(&mut self, b: Block, v: Value, ty: Ty, def: Def) {
        self.0.values[v.0 as usize] = (ty, def);
        self.0.blocks[b.0 as usize].params.push(v);
    }

    pub fn inst(&mut self, b: Block, i: Inst, op: Op, result: Option<(Value, Ty)>) {
        if let Some((v, ty)) = result {
            self.0.values[v.0 as usize] = (ty, Def::Inst(i));
        }
        self.0.insts[i.0 as usize] = InstData {
            op,
            result: result.map(|r| r.0),
            block: Some(b),
        };
        self.0.blocks[b.0 as usize].insts.push(i);
    }

    pub fn done(self) -> Func {
        self.0
    }
}

/// The blocks leading to each block, and the tree of dominators.
pub struct Cfg {
    preds: Vec<Vec<Block>>,
    idom: Vec<Option<Block>>,
    kids: Vec<Vec<Block>>,
    /// The place in reverse post-order.
    at: Vec<Option<u32>>,
    /// The places in a walk down the tree of a reachable block and of the
    /// last one below it.
    below: Vec<Option<(u32, u32)>>,
}

impl Cfg {
    pub fn new(f: &Func) -> Cfg {
        let n = f.blocks.len();
        let mut preds: Vec<Vec<Block>> = vec![Vec::new(); n];
        let mut from: Vec<Block> = f.order.clone();
        from.sort_by_key(|&b| f.insts(b).last().copied());
        for b in from {
            for e in f.edges_of(b) {
                let p = &mut preds[e.to.0 as usize];
                if p.last() != Some(&b) {
                    p.push(b);
                }
            }
        }
        let mut c = Cfg {
            preds,
            idom: vec![None; n],
            kids: vec![Vec::new(); n],
            at: vec![None; n],
            below: vec![None; n],
        };
        if f.order.is_empty() {
            return c;
        }
        let mut rpo = Vec::with_capacity(f.order.len());
        let mut seen = vec![false; n];
        let mut stack = vec![(f.entry(), false)];
        while let Some((b, left)) = stack.pop() {
            if left {
                rpo.push(b);
                continue;
            }
            if std::mem::replace(&mut seen[b.0 as usize], true) {
                continue;
            }
            stack.push((b, true));
            // The first successor ends up first in the post-order.
            let next = f.edges_of(b).iter().rev().map(|e| (e.to, false));
            stack.extend(next.filter(|e| !seen[e.0.0 as usize]));
        }
        rpo.reverse();
        for (k, &b) in rpo.iter().enumerate() {
            c.at[b.0 as usize] = Some(k as u32);
        }
        let mut changed = true;
        while changed {
            changed = false;
            for &b in &rpo[1..] {
                let mut d: Option<Block> = None;
                for &p in &c.preds[b.0 as usize] {
                    if p != rpo[0] && c.idom[p.0 as usize].is_none() {
                        continue;
                    }
                    d = Some(d.map_or(p, |d| c.common(d, p)));
                }
                if c.idom[b.0 as usize] != d {
                    c.idom[b.0 as usize] = d;
                    changed = true;
                }
            }
        }
        for &b in &rpo {
            if let Some(d) = c.idom[b.0 as usize] {
                c.kids[d.0 as usize].push(b);
            }
        }
        let mut walked = 0;
        let mut stack = vec![(f.entry(), None)];
        while let Some((b, first)) = stack.pop() {
            match first {
                Some(k) => c.below[b.0 as usize] = Some((k, walked - 1)),
                None => {
                    stack.push((b, Some(walked)));
                    walked += 1;
                    stack.extend(c.kids[b.0 as usize].iter().map(|&k| (k, None)));
                }
            }
        }
        c
    }

    /// The nearest block dominating both.
    pub fn common(&self, mut a: Block, mut b: Block) -> Block {
        let at = |b: Block| self.at[b.0 as usize];
        while a != b {
            while at(a) > at(b) {
                a = self.idom[a.0 as usize].expect("not the entry");
            }
            while at(b) > at(a) {
                b = self.idom[b.0 as usize].expect("not the entry");
            }
        }
        a
    }

    pub fn preds(&self, b: Block) -> &[Block] {
        &self.preds[b.0 as usize]
    }

    pub fn idom(&self, b: Block) -> Option<Block> {
        self.idom[b.0 as usize]
    }

    /// The blocks `b` immediately dominates, in reverse post-order.
    pub fn children(&self, b: Block) -> &[Block] {
        &self.kids[b.0 as usize]
    }

    pub fn dominates(&self, a: Block, b: Block) -> bool {
        match (self.below[a.0 as usize], self.below[b.0 as usize]) {
            (Some((first, last)), Some((at, _))) => (first..=last).contains(&at),
            _ => a == b,
        }
    }
}

impl fmt::Display for Func {
    fn fmt(&self, out: &mut fmt::Formatter) -> fmt::Result {
        for &b in &self.order {
            writeln!(out, "b{} {:?}:", b.0, self.params(b))?;
            for &i in self.insts(b) {
                match self.results(i) {
                    [v] => writeln!(out, "  {v:?}: {:?} = {:?}", self.ty(*v), self.op(i))?,
                    _ => writeln!(out, "  {:?}", self.op(i))?,
                }
            }
        }
        Ok(())
    }
}
