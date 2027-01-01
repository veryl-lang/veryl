//! Writes functions of the word IR.

use super::wir::{self, Bin, Changes, Cond, Edge, Op, Slot, Symbol, Ty, Un, Value};

/// A function being written, one block at a time. Values are 64 bits wide,
/// except the result of `cmp`, which is a byte, and what is named otherwise.
pub struct Words {
    f: wir::Func,
    at: wir::Block,
}

impl Words {
    /// A function of four words, and its parameters.
    pub fn new() -> (Words, [Value; 4]) {
        let mut f = wir::Func::default();
        let at = f.new_block();
        f.place(at);
        let params = [(); 4].map(|_| f.param(at, Ty::I64));
        (Words { f, at }, params)
    }

    /// What a cell finds of its dirty word past its four words: the bits its
    /// caller has yet to run.
    pub fn fifth(&mut self) -> Value {
        self.f.param(self.at, Ty::I64)
    }

    pub fn ret(&mut self, result: Option<Value>) {
        self.f.push(self.at, Op::Return(result), None);
    }

    pub fn finish(mut self, result: Option<Value>) -> wir::Func {
        self.ret(result);
        self.f.drop_unreachable();
        self.f
    }

    pub fn make(&mut self, op: Op, ty: Ty) -> Value {
        let i = self.f.push(self.at, op, Some(ty));
        self.f.result(i)
    }

    pub fn br_to(&mut self, c: Value, yes: Edge, no: Edge) {
        self.f.push(self.at, Op::Br(c, Box::new([yes, no])), None);
    }

    pub fn word(&mut self, x: u64) -> Value {
        self.make(Op::Const(x), Ty::I64)
    }

    pub fn word32(&mut self, x: u32) -> Value {
        self.make(Op::Const(x as u64), Ty::I32)
    }

    /// The low half of `a`, as 32 bits.
    pub fn low32(&mut self, a: Value) -> Value {
        self.make(Op::Un(Un::Trunc, a), Ty::I32)
    }

    pub fn bin(&mut self, op: Bin, a: Value, b: Value) -> Value {
        let ty = self.f.ty(a);
        self.make(Op::Bin(op, a, b), ty)
    }

    pub fn un(&mut self, op: Un, a: Value) -> Value {
        self.make(Op::Un(op, a), Ty::I64)
    }

    pub fn cmp(&mut self, cond: Cond, a: Value, b: Value) -> Value {
        self.make(Op::Cmp(cond, a, b), Ty::I8)
    }

    pub fn select(&mut self, c: Value, a: Value, b: Value) -> Value {
        let ty = self.f.ty(a);
        self.make(Op::Select(c, a, b), ty)
    }

    /// `bytes` bytes, zero-extended.
    pub fn load(&mut self, bytes: u32, base: Value, off: i32) -> Value {
        let load = Op::Load {
            bytes: bytes as u8,
            signed: false,
            base,
            off,
        };
        self.make(load, Ty::I64)
    }

    /// Four bytes, as 32 bits.
    pub fn load32(&mut self, base: Value, off: i32) -> Value {
        let load = Op::Load {
            bytes: 4,
            signed: false,
            base,
            off,
        };
        self.make(load, Ty::I32)
    }

    /// The low `bytes` bytes of `v`.
    pub fn store(&mut self, bytes: u32, val: Value, base: Value, off: i32) {
        let store = Op::Store {
            bytes: bytes as u8,
            val,
            base,
            off,
        };
        self.f.push(self.at, store, None);
    }

    /// Fresh stack memory.
    pub fn slot(&mut self, bytes: u32) -> Slot {
        self.f.slots.push((bytes, 3));
        Slot(self.f.slots.len() as u32 - 1)
    }

    pub fn addr(&mut self, s: Slot) -> Value {
        self.make(Op::SlotAddr(s, 0), Ty::I64)
    }

    pub fn symbol(&mut self, s: Symbol) -> Value {
        self.make(Op::Symbol(s), Ty::I64)
    }

    /// Keeps `words` with the code and returns where, past `Symbol::Data(0)`.
    pub fn table_of(&mut self, words: &[u64]) -> u32 {
        let data = &mut self.f.data;
        data.resize(data.len().next_multiple_of(8), 0);
        let at = data.len() as u32;
        data.extend(words.iter().flat_map(|w| w.to_le_bytes()));
        at
    }

    /// Text kept with the code.
    pub fn text(&mut self, s: &str) -> Value {
        let at = self.f.data.len() as u32;
        self.f.data.extend(s.as_bytes());
        self.symbol(Symbol::Data(at))
    }

    /// Calls `f` on `args` and the 32-bit `n`.
    pub fn call(&mut self, f: Symbol, args: &[Value], n: u32, ret: bool) -> Option<Value> {
        let n = self.word32(n);
        let f = self.symbol(f);
        let mut all = args.to_vec();
        all.push(n);
        self.call_at(f, &all, ret)
    }

    /// Calls the function whose address is `f`.
    pub fn call_at(&mut self, f: Value, args: &[Value], ret: bool) -> Option<Value> {
        let i = self.push_call(f, args, Changes::Any, ret.then_some(Ty::I64));
        ret.then(|| self.f.result(i))
    }

    /// Calls the function whose address is `f`, which writes only what this
    /// one reaches through its parameter `n`.
    pub fn call_changing(&mut self, n: usize, f: Value, args: &[Value]) {
        self.push_call(f, args, Changes::Param(n), None);
    }

    fn push_call(
        &mut self,
        f: Value,
        args: &[Value],
        changes: Changes,
        ty: Option<Ty>,
    ) -> wir::Inst {
        let mut all = vec![f];
        all.extend(args);
        self.f.push(self.at, Op::Call(all, changes), ty)
    }

    pub fn block(&mut self) -> wir::Block {
        self.f.new_block()
    }

    pub fn param(&mut self, b: wir::Block) -> Value {
        self.f.param(b, Ty::I64)
    }

    /// To the first block where `c` is nonzero, else to the second.
    pub fn br(&mut self, c: Value, yes: wir::Block, no: wir::Block) {
        let to = |to| Edge { to, args: vec![] };
        self.br_to(c, to(yes), to(no));
    }

    /// To block `n + 1` for the 32-bit value `n`, or the first past the last.
    pub fn table(&mut self, x: Value, to: impl IntoIterator<Item = wir::Block>) {
        let edges = to.into_iter().map(|to| Edge { to, args: vec![] });
        self.f.push(self.at, Op::Table(x, edges.collect()), None);
    }

    pub fn jump(&mut self, to: wir::Block, args: &[Value]) {
        let args = args.to_vec();
        self.f.push(self.at, Op::Jump(Edge { to, args }), None);
    }

    /// Goes on in `b`.
    pub fn enter(&mut self, b: wir::Block) {
        self.f.place(b);
        self.at = b;
    }
}

/// Operations with a constant of the first operand's type.
#[cfg(test)]
impl Words {
    fn like(&mut self, a: Value, k: u64) -> Value {
        let ty = self.f.ty(a);
        self.make(Op::Const(k & ty.mask()), ty)
    }

    pub fn imm(&mut self, op: Bin, a: Value, k: u64) -> Value {
        let k = self.like(a, k);
        self.bin(op, a, k)
    }

    pub fn cmp_imm(&mut self, cond: Cond, a: Value, k: u64) -> Value {
        let k = self.like(a, k);
        self.cmp(cond, a, k)
    }
}

/// Whether a register moves `nb` bytes at once.
pub fn is_unit(nb: u32) -> bool {
    matches!(nb, 1 | 2 | 4 | 8)
}
