//! Prototype native code generator (local experiment, not for upstream).
//!
//! Takes the word IR and emits machine code, with a linear-scan register
//! allocator. The passes here know the machine only by its `target`; what
//! picks and encodes its instructions is in `x64` and `a64`. What the JIT
//! lowering builds as Cranelift IR is read into the word IR first; a
//! function using anything it has no form for is refused and the caller
//! falls back to Cranelift. `VERYL_NATIVE_PROTO=0` disables it;
//! `VERYL_NATIVE_PROTO_DIAG=1` reports every refusal on stderr.

mod a64;
mod alloc;
pub mod cell;
#[cfg(all(
    test,
    any(target_os = "linux", target_os = "macos", windows),
    any(target_arch = "x86_64", target_arch = "aarch64")
))]
mod cell_tests;
pub mod census;
mod clif;
mod counts;
mod home;
mod ids;
mod ifconv;
mod narrow;
mod pack;
mod sched;
mod target;
mod wide128;
pub mod wir;
#[cfg(test)]
pub mod wir_tests;
mod x64;

use crate::{HashMap, HashSet};
use alloc::Interval;
use cranelift::codegen::ir::Function;
use ids::{IdMap, IdSet};
use smallvec::{SmallVec, smallvec};
use target::{Isa, R, Target, W, X, size};
use wir::{Bin, Block, Cfg, Cond, Def, Edge, Func, Inst, Op, Slot, Symbol, Ty, Un, Value};

// The module whose code this process can run, for the tests.
#[cfg(all(
    test,
    any(target_os = "linux", target_os = "macos", windows),
    target_arch = "aarch64"
))]
use a64 as here;
#[cfg(all(
    test,
    any(target_os = "linux", target_os = "macos", windows),
    target_arch = "x86_64"
))]
use x64 as here;

pub fn host() -> &'static Target {
    if cfg!(target_arch = "aarch64") {
        a64::host()
    } else {
        x64::host()
    }
}

/// Whether this backend generates the machine code, which it does wherever it
/// can: `VERYL_NATIVE_PROTO=0` leaves it to Cranelift.
pub fn enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| {
        std::env::var("VERYL_NATIVE_PROTO").as_deref() != Ok("0")
            && (x64::supported() || a64::supported())
    })
}

/// One write-log reserve on entry instead of a capacity check per push.
pub fn log_reserve() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("VERYL_NATIVE_RESERVE").as_deref() != Ok("0"))
}

/// Dataflow cells keep their cell-local comb values in registers.
pub fn cell_locals() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| enabled() && std::env::var("VERYL_NATIVE_LOCALS").as_deref() != Ok("0"))
}

fn diag() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("VERYL_NATIVE_PROTO_DIAG").as_deref() == Ok("1"))
}

/// Code, and where it holds which address.
type Assembled = (Vec<u8>, Vec<(usize, Symbol)>);

/// A function's machine code, still to be put in its place.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Code {
    pub bytes: Vec<u8>,
    /// Where it holds which address.
    pub symbols: Vec<(u32, Symbol)>,
    /// Where `bytes` holds what `Symbol::Data` counts from.
    pub data: u32,
    /// What it was made from, for `VERYL_DIAG_CODE_DIR`.
    pub text: Option<String>,
}

impl Code {
    fn new((mut bytes, symbols): Assembled, data: &[u8]) -> Code {
        if !data.is_empty() {
            bytes.resize(bytes.len().next_multiple_of(8), 0);
        }
        let at = bytes.len() as u32;
        bytes.extend(data);
        Code {
            bytes,
            symbols: symbols.into_iter().map(|(o, s)| (o as u32, s)).collect(),
            data: at,
            text: None,
        }
    }
}

/// How much of the code an address takes up.
pub fn address_bytes() -> usize {
    if cfg!(target_arch = "aarch64") { 16 } else { 8 }
}

/// What the code depends on besides what it is made from.
pub fn machine() -> impl std::hash::Hash {
    (
        std::env::consts::ARCH,
        std::env::consts::OS,
        x64::counts(),
        x64::vectors(),
    )
}

/// Writes the address `to` where `code` holds one, at `at`.
pub fn set_address(code: &mut [u8], at: usize, to: u64) {
    if cfg!(target_arch = "aarch64") {
        for k in 0..4 {
            let w = &mut code[at + 4 * k..][..4];
            let old = u32::from_le_bytes([w[0], w[1], w[2], w[3]]) & !(0xffff << 5);
            let half = (to >> (16 * k)) as u16 as u32;
            w.copy_from_slice(&(old | half << 5).to_le_bytes());
        }
    } else {
        code[at..at + 8].copy_from_slice(&to.to_le_bytes());
    }
}

/// How a function is called.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Abi {
    /// The platform's.
    Outer,
    /// The settle loop's own (`cell`).
    Cell,
}

/// A function called through the platform's ABI.
pub fn compile(func: &Function) -> Option<Code> {
    compile_as(func, Abi::Outer, host())
}

/// A dataflow cell, called as `cell` describes.
pub fn compile_cell(func: &Function) -> Option<Code> {
    compile_as(func, Abi::Cell, host())
}

fn compile_as(func: &Function, abi: Abi, target: &'static Target) -> Option<Code> {
    let refused = |why: &str| {
        if diag() {
            eprintln!("[native-proto] refused: {why}");
        }
    };
    let split;
    let mut func = func;
    if wide128::enabled() && wide128::present(func) {
        let mut f = func.clone();
        if !wide128::run(&mut f) {
            refused("i128 op");
            return None;
        }
        split = f;
        func = &split;
    }
    let divided;
    if let Some(f) = clif::pow2_division(func) {
        divided = f;
        func = &divided;
    }
    match clif::read(func) {
        Ok(f) => generate_for(f, abi, target),
        Err(e) => {
            refused(&e);
            None
        }
    }
}

/// The machine code of a function in the word IR.
pub fn generate(func: Func, abi: Abi) -> Option<Code> {
    generate_for(func, abi, host())
}

fn generate_for(mut func: Func, abi: Abi, target: &'static Target) -> Option<Code> {
    if ifconv::enabled() {
        let n = ifconv::run(&mut func);
        if n > 0 && diag() {
            eprintln!("[native-proto] ifconv {n}");
        }
    }
    if narrow::enabled() {
        let n = narrow::run(&mut func);
        if n > 0 && diag() {
            eprintln!("[native-proto] narrow {n}");
        }
    }
    if target.isa == Isa::X64 && !x64::counts() {
        counts::run(&mut func);
    }
    match Compiler::new(&func, abi, target).run() {
        Ok(code) => {
            if diag() {
                eprintln!("[native-proto] ok {} bytes", code.bytes.len());
            }
            Some(code)
        }
        Err(e) => {
            if diag() {
                eprintln!("[native-proto] refused: {e}");
            }
            None
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Loc {
    Reg(R),
    Stack(i32),
    Const(u64),
    /// An icmp consumed by the next instruction through the flags.
    Flags,
}

/// Where a spilled value that has no slot is read back from.
#[derive(Clone, Copy)]
enum Home {
    /// Memory past a register.
    Mem(R, i32, W),
    /// It is made again: so much past a value.
    Offset(Value, i32),
}

/// Slot numbers from here on are offsets into the block of a cell's caller.
const PARAM_SLOTS: i32 = 1 << 24;
/// And from here on indices into `homes`, which are never written.
const HOME_SLOTS: i32 = 1 << 28;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Region {
    Param(Value),
    Other,
    /// Not an address: an offset, or some other number.
    Number,
    /// Anywhere.
    Unknown,
}

fn call_keep() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("VERYL_NATIVE_CALL_KEEP").as_deref() == Ok("1"))
}

fn join_reuse() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("VERYL_NATIVE_JOIN").as_deref() != Ok("0"))
}

fn alias_split() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("VERYL_NATIVE_ALIAS").as_deref() != Ok("0"))
}

/// How a brif or select tests its condition.
#[derive(Clone, Copy, PartialEq)]
enum Test {
    /// The value is nonzero.
    Value(Value),
    /// The compare is made at the test, against a constant.
    Cmp(Inst),
    /// The value has one of these bits set.
    Bits(Value, u64),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Pure {
    Bin(Bin),
    Un(Un),
    Cmp(Cond),
    Select,
}

/// What an instruction reads: seldom more.
type Operands = SmallVec<[Value; 4]>;
type PureKey = (Pure, Ty, [Option<(bool, u64)>; 3], i64);
/// What a load of so many bytes, sign-extended or not, reads at a place.
type LoadTable = HashMap<((u8, bool), Ty, Value, i32), (Value, i32)>;

struct Compiler<'a> {
    f: &'a Func,
    target: &'static Target,
    blocks: Vec<Block>,
    pos: IdMap<Inst, u32>,
    block_start: IdMap<Block, u32>,
    block_end: IdMap<Block, u32>,
    loc: IdMap<Value, Loc>,
    consts: IdMap<Value, u64>,
    fused: IdSet<Value>,
    intervals: Vec<Interval>,
    call_pos: Vec<u32>,
    used_callee: Vec<R>,
    spill_slots: i32,
    slot_of: HashMap<Value, i32>,
    /// A spilled value's register over its uses in one block, from the
    /// first use to past the last: `(start, end, register)`.
    split: HashMap<(Value, Block), (u32, u32, R)>,
    /// Spilled values whose split starts at their definition: `true` when
    /// the slot must also be written for uses past the split.
    split_def: HashMap<Value, bool>,
    stack_slot_off: HashMap<Slot, i32>,
    frame_bytes: i32,
    abi: Abi,
    /// The registers to hand out, in order of preference.
    regs: Vec<R>,
    /// The frame is addressed from the stack pointer: nothing moves it
    /// between the prologue and the epilogue, and the frame register is one
    /// more to hand out.
    leaf: bool,
    /// The frame is left below the stack pointer.
    red_zone: bool,
    /// Where the outer caller's vector registers are saved.
    vectors_at: Option<i32>,
    interval_of: IdMap<Value, usize>,
    preds: IdMap<Block, Vec<Block>>,
    /// Where spilled values without a slot are read back from.
    homes: Vec<Home>,
    /// The value an access out of its base's reach goes by instead, and how
    /// far past the base that is.
    anchor: IdMap<Inst, (Value, i32)>,
    /// Where the frame keeps registers over a call.
    saves_at: i32,
    /// Where a cell loads a parameter it is not given in a register.
    param_from: HashMap<Value, u32>,
    /// The cell overwrites the register of its FF or comb base.
    restore: Vec<R>,
    live: IdMap<Block, Vec<Inst>>,
    nuses: IdMap<Value, u32>,
    subst: IdMap<Value, Value>,
    known_bits: IdMap<Value, u32>,
    addr: IdMap<Inst, (Value, Option<Value>, i32)>,
    rmw: IdMap<Inst, (Bin, Value)>,
    absorbed: IdSet<Inst>,
    /// Stores doing the work of a whole group, whose place `addr` holds.
    packs: HashMap<Inst, pack::Pack>,
    /// Instructions reading an operand from memory, and the load of it they
    /// take in.
    folded: IdMap<Inst, Inst>,
    /// The load a select takes one side from in memory.
    arm: IdMap<Inst, Inst>,
    cond: IdMap<Inst, Value>,
    /// The conditions made at their tests rather than from a value.
    tests: IdMap<Inst, Test>,
    /// The brifs and selects taking their other side when `cond` holds.
    inverted: IdSet<Inst>,
}

fn size_of(t: Ty) -> W {
    size(t.bytes() as u8)
}

fn fits_i32(x: u64) -> bool {
    (x as i64) >= i32::MIN as i64 && (x as i64) <= i32::MAX as i64
}

impl<'a> Compiler<'a> {
    fn new(f: &'a Func, abi: Abi, target: &'static Target) -> Self {
        Self {
            f,
            target,
            blocks: f.blocks().to_vec(),
            pos: IdMap::default(),
            block_start: IdMap::default(),
            block_end: IdMap::default(),
            loc: IdMap::default(),
            consts: IdMap::default(),
            fused: IdSet::default(),
            intervals: Vec::new(),
            call_pos: Vec::new(),
            used_callee: Vec::new(),
            spill_slots: 0,
            slot_of: HashMap::default(),
            split: HashMap::default(),
            split_def: HashMap::default(),
            stack_slot_off: HashMap::default(),
            frame_bytes: 0,
            abi,
            regs: Vec::new(),
            leaf: false,
            red_zone: false,
            vectors_at: None,
            interval_of: IdMap::default(),
            preds: IdMap::default(),
            homes: Vec::new(),
            anchor: IdMap::default(),
            saves_at: 0,
            param_from: HashMap::default(),
            restore: Vec::new(),
            live: IdMap::default(),
            nuses: IdMap::default(),
            subst: IdMap::default(),
            known_bits: IdMap::default(),
            addr: IdMap::default(),
            rmw: IdMap::default(),
            absorbed: IdSet::default(),
            packs: HashMap::default(),
            folded: IdMap::default(),
            arm: IdMap::default(),
            cond: IdMap::default(),
            tests: IdMap::default(),
            inverted: IdSet::default(),
        }
    }

    fn rv(&self, v: Value) -> Value {
        *self.subst.get(&v).unwrap_or(&v)
    }

    /// The values an instruction's edges carry.
    fn edge_args(&self, i: Inst) -> impl Iterator<Item = Value> {
        self.f
            .op(i)
            .edges()
            .iter()
            .flat_map(|e| &e.args)
            .map(|&v| self.rv(v))
    }

    /// The tested value of a brif or select, seen through zero extensions,
    /// which do not change whether it is zero.
    fn cond_of(&self, i: Inst) -> Value {
        if let Some(&v) = self.cond.get(&i) {
            return v;
        }
        match *self.f.op(i) {
            Op::Br(c, _) | Op::Select(c, ..) => self.rv(c),
            _ => unreachable!(),
        }
    }

    fn peel_cond(&mut self) {
        let f = self.f;
        let mut cond = IdMap::default();
        let mut inverted = IdSet::default();
        let is = |v: Value, k: u64| self.consts.get(&self.rv(v)) == Some(&k);
        for insts in self.live.values() {
            for &i in insts {
                let (Op::Br(a, _) | Op::Select(a, ..)) = *f.op(i) else {
                    continue;
                };
                let mut v = self.rv(a);
                while let Def::Inst(d) = f.def(v)
                    && !self.consts.contains_key(&v)
                {
                    let (x, flip) = match *f.op(d) {
                        Op::Un(Un::Zext, x) => (x, false),
                        Op::Cmp(cc @ (Cond::Eq | Cond::Ne), x, y) if is(y, 0) => {
                            (x, cc == Cond::Eq)
                        }
                        Op::Bin(Bin::Xor, x, y) if is(y, 1) && self.kb(x) <= 1 => (x, true),
                        _ => break,
                    };
                    v = self.rv(x);
                    if flip && !inverted.remove(&i) {
                        inverted.insert(i);
                    }
                }
                cond.insert(i, v);
            }
        }
        // A condition that only tests read is made at each of them, when that
        // takes no more registers: from one value and constants.
        self.cond = cond;
        self.inverted = inverted;
        let uses = self.use_counts();
        let mut tested: IdMap<Value, u32> = IdMap::default();
        for &v in self.cond.values() {
            *tested.at(v) += 1;
        }
        let mut tests = IdMap::default();
        for (i, &v) in self.cond.iter() {
            if uses.get(&v) == tested.get(&v)
                && let Some(t) = self.test_of(v)
            {
                tests.insert(i, t);
            }
        }
        self.tests = tests;
    }

    /// `v != 0` as a test of what `v` is made from.
    fn test_of(&self, v: Value) -> Option<Test> {
        let f = self.f;
        if self.consts.contains_key(&v) {
            return None;
        }
        let d = self.def_of(v)?;
        let konst = |v: Value| self.consts.get(&self.rv(v)).copied();
        match *f.op(d) {
            Op::Cmp(_, x, y) => {
                let c = konst(y)?;
                (konst(x).is_none() && c <= i32::MAX as u64).then_some(Test::Cmp(d))
            }
            Op::Bin(Bin::And, x, y) => {
                let m = konst(y)?;
                let x = self.rv(x);
                if self.consts.contains_key(&x) {
                    return None;
                }
                let one = |x: Value, m: u64| {
                    (m <= i32::MAX as u64 || m.is_power_of_two()).then_some(Test::Bits(x, m))
                };
                // The bits as they stand before a shift down.
                if let Some(s) = self.def_of(x)
                    && let Op::Bin(Bin::Shr, from, by) = *f.op(s)
                    && let Some(k) = konst(by)
                    && k < f.ty(x).bits() as u64
                    && m.leading_zeros() as u64 >= k
                    && !self.consts.contains_key(&self.rv(from))
                    && let Some(t) = one(self.rv(from), m << k)
                {
                    return Some(t);
                }
                one(x, m)
            }
            _ => None,
        }
    }

    /// Orders blocks so that a successor falls through where possible: the
    /// not-taken side of a brif, else any unplaced successor. What is left
    /// aside follows in the order it was met, as it will run.
    fn order_blocks(&self) -> Vec<Block> {
        let f = self.f;
        let entry = self.blocks[0];
        let mut placed: IdSet<Block> = IdSet::default();
        let mut order = vec![entry];
        placed.insert(entry);
        let mut pending: std::collections::VecDeque<Block> = Default::default();
        let succs = |b: Block| -> Vec<Block> {
            let Some(&t) = self.live[&b].last() else {
                return vec![];
            };
            let mut v: Vec<Block> = f.op(t).edges().iter().map(|e| e.to).collect();
            if matches!(f.op(t), Op::Br(..)) {
                v.reverse();
            }
            v
        };
        loop {
            let last = *order.last().unwrap();
            let ss = succs(last);
            for &s in ss.iter().rev() {
                if !placed.contains(&s) {
                    pending.push_back(s);
                }
            }
            let next = ss
                .iter()
                .copied()
                .find(|s| !placed.contains(s))
                .or_else(|| {
                    while let Some(p) = pending.pop_front() {
                        if !placed.contains(&p) {
                            return Some(p);
                        }
                    }
                    None
                });
            match next {
                Some(b) => {
                    placed.insert(b);
                    order.push(b);
                }
                None => break,
            }
        }
        for &b in &self.blocks {
            if !placed.contains(&b) {
                order.push(b);
            }
        }
        order
    }

    /// What a store writes: only the low bytes count, so a truncation or a
    /// mask that keeps them all is seen through.
    fn store_val(&self, i: Inst, v: Value) -> Value {
        let f = self.f;
        let w = f.op(i).width() as u32 * 8;
        let mut v = self.rv(v);
        while !self.consts.contains_key(&v)
            && let Some(d) = self.def_of(v)
        {
            v = match *f.op(d) {
                Op::Un(Un::Trunc, x) if f.ty(v).bits() >= w => self.rv(x),
                Op::Bin(Bin::And, x, y) if w < 64 => {
                    let low = (1u64 << w) - 1;
                    let keeps =
                        |m: Value| self.consts.get(&self.rv(m)).is_some_and(|c| c & low == low);
                    if keeps(y) {
                        self.rv(x)
                    } else if keeps(x) {
                        self.rv(y)
                    } else {
                        break;
                    }
                }
                _ => break,
            };
        }
        v
    }

    /// The values a brif or select reads to test its condition.
    fn test_uses(&self, i: Inst) -> Operands {
        match self.tests.get(&i) {
            Some(&Test::Cmp(d)) => self.args(d),
            Some(&Test::Bits(v, _)) => smallvec![v],
            _ => smallvec![self.cond_of(i)],
        }
    }

    /// Value operands of an instruction, excluding branch arguments.
    fn uses(&self, i: Inst) -> Operands {
        let mut us = self.value_uses(i);
        if let Some(l) = self.folded.get(&i) {
            let lv = self.f.result(*l);
            us.retain(|v| *v != lv);
            match self.addr.get(l) {
                Some(&(base, idx, _)) => {
                    us.push(base);
                    us.extend(idx);
                }
                None => us.extend(self.args(*l)),
            }
        }
        if let Some(l) = self.arm.get(&i) {
            let lv = self.f.result(*l);
            us.retain(|v| *v != lv);
            let &(base, idx, _) = &self.addr[l];
            us.push(base);
            us.extend(idx);
        }
        us
    }

    fn value_uses(&self, i: Inst) -> Operands {
        if self.absorbed.contains(&i) {
            return smallvec![];
        }
        if let Some(p) = self.packs.get(&i) {
            return p.uses.iter().copied().collect();
        }
        if let Some(&(base, idx, _)) = self.addr.get(&i) {
            let mut v = match *self.f.op(i) {
                Op::Store { val, .. } => match self.rmw.get(&i) {
                    Some(&(_, y)) => smallvec![y],
                    None => smallvec![self.store_val(i, val)],
                },
                _ => smallvec![],
            };
            v.push(base);
            v.extend(idx);
            v.extend(self.anchor.get(&i).map(|a| a.0));
            return v;
        }
        match *self.f.op(i) {
            Op::Br(..) => self.test_uses(i),
            Op::Select(_, x, y) => {
                let mut v = self.test_uses(i);
                v.extend([self.rv(x), self.rv(y)]);
                v
            }
            Op::Store { val, base, .. } => smallvec![self.store_val(i, val), self.rv(base)],
            _ => self.args(i),
        }
    }

    /// The operands as written, less the values edges carry.
    fn args(&self, i: Inst) -> Operands {
        let mut v = self.f.op(i).args();
        v.iter_mut().for_each(|v| *v = self.rv(*v));
        v
    }

    /// Constant folding, algebraic identities, known-bits masking and value
    /// numbering. Pure values are reused within dominator scope; a load
    /// is reused until a store that may overlap it or a call, and its table
    /// flows into a block whose only predecessor is its immediate dominator.
    fn fold(&mut self) {
        let f = self.f;
        let cfg = Cfg::new(f);
        let mut pure: HashMap<PureKey, Value> = HashMap::default();
        let mut undo: Vec<Vec<PureKey>> = Vec::new();
        let mut load_out: HashMap<Block, LoadTable> = HashMap::default();
        // Preorder walk of the dominator tree; `None` closes a scope.
        let mut stack: Vec<Option<Block>> = vec![Some(f.entry())];
        while let Some(item) = stack.pop() {
            let Some(b) = item else {
                for k in undo.pop().unwrap() {
                    pure.remove(&k);
                }
                continue;
            };
            let mut added: Vec<PureKey> = Vec::new();
            let mut loads: LoadTable = match (cfg.preds(b), cfg.idom(b)) {
                ([p], Some(d)) if *p == d => load_out.get(&d).cloned().unwrap_or_default(),
                (_, Some(d)) if join_reuse() => match load_out.get(&d) {
                    Some(t) => self.join_table(&cfg, d, b, t),
                    None => LoadTable::default(),
                },
                _ => LoadTable::default(),
            };
            for &i in f.insts(b) {
                self.fold_inst(i, &mut pure, &mut added, &mut loads);
            }
            load_out.insert(b, loads);
            undo.push(added);
            stack.push(None);
            for &c in cfg.children(b).iter().rev() {
                stack.push(Some(c));
            }
        }
    }

    /// Value-numbering key of an operand: constants by value, since the
    /// lowering materializes a fresh `iconst` for every use.
    fn call_clobber(&self, loads: &mut LoadTable, i: Inst) {
        if self.is_log_grow(i) {
            // The write log's grow-and-push helper touches only the log:
            // its header and the entry pools it reaches through pointers.
            let log = self.region(self.f.params(self.blocks[0])[2]);
            loads.retain(|k, _| {
                let r = self.region(k.2);
                r != log && matches!(r, Region::Param(_))
            });
            return;
        }
        if !call_keep() {
            loads.clear();
            return;
        }
        // Measurement only: assume a call writes nothing but what its
        // pointer arguments and loaded pointers reach.
        let passed: Vec<Region> = self.args(i).iter().map(|&a| self.region(a)).collect();
        loads.retain(|k, _| match self.region(k.2) {
            Region::Param(p) => !passed.contains(&Region::Param(p)),
            _ => false,
        });
    }

    /// A call through the write log header's grow-and-push pointer.
    fn is_log_grow(&self, i: Inst) -> bool {
        use crate::ir::write_log::{
            WRITE_LOG_OFFSET_GROW_PUSH_NARROW, WRITE_LOG_OFFSET_GROW_PUSH_WIDE,
            WRITE_LOG_OFFSET_RESERVE,
        };
        let f = self.f;
        let params = f.params(self.blocks[0]);
        if params.len() < 3 {
            return false;
        }
        let Op::Call(args) = f.op(i) else {
            return false;
        };
        let callee = self.rv(args[0]);
        let Def::Inst(d) = f.def(callee) else {
            return false;
        };
        let Op::Load {
            bytes: 8,
            base,
            off: o,
            ..
        } = *f.op(d)
        else {
            return false;
        };
        self.rv(base) == params[2]
            && (o == WRITE_LOG_OFFSET_GROW_PUSH_NARROW
                || o == WRITE_LOG_OFFSET_GROW_PUSH_WIDE
                || o == WRITE_LOG_OFFSET_RESERVE)
    }

    /// `select(x >= C, C, x)` or `select(x < C, x, C)` where `x` never
    /// exceeds `C`: the clamp is `x`.
    fn clamp_arm(&self, args: [Value; 3]) -> Option<Value> {
        let f = self.f;
        let Def::Inst(d) = f.def(self.rv(args[0])) else {
            return None;
        };
        let Op::Cmp(cond, x, cv) = *f.op(d) else {
            return None;
        };
        let (x, cv) = (self.rv(x), self.rv(cv));
        let c = *self.consts.get(&cv)?;
        let (t, e) = (self.rv(args[1]), self.rv(args[2]));
        let is_c = |v: Value| self.consts.get(&v) == Some(&c);
        let ok = match cond {
            Cond::Uge => is_c(t) && e == x,
            Cond::Ult => t == x && is_c(e),
            _ => false,
        };
        let bx = self.kb(x);
        let max = if bx >= 64 { u64::MAX } else { (1u64 << bx) - 1 };
        (ok && max <= c).then_some(x)
    }

    /// Drops the loads a store of `w` bytes at `base + o` may overwrite.
    /// Each entry parameter points into its own buffer, and a pointer
    /// loaded from memory never points into one of them.
    fn clobber(&self, loads: &mut LoadTable, base: Value, o: i32, w: i32) {
        let rs = self.region(base);
        loads.retain(|k, (_, lw)| {
            if k.2 == base {
                return k.3 + *lw <= o || o + w <= k.3;
            }
            match (rs, self.region(k.2)) {
                (Region::Param(p), Region::Param(q)) => p != q,
                (Region::Other, Region::Param(_)) | (Region::Param(_), Region::Other) => {
                    alias_split()
                }
                _ => false,
            }
        });
    }

    /// The load table on entry to a join: the immediate dominator's, less
    /// whatever the blocks on the paths from it may overwrite.
    fn join_table(&self, cfg: &Cfg, d: Block, b: Block, from: &LoadTable) -> LoadTable {
        let f = self.f;
        let mut seen: HashSet<Block> = HashSet::default();
        let mut stack: Vec<Block> = cfg.preds(b).to_vec();
        let mut t = from.clone();
        while let Some(x) = stack.pop() {
            if x == d || !seen.insert(x) {
                continue;
            }
            if seen.len() > 256 {
                return LoadTable::default();
            }
            for &i in f.insts(x) {
                match *f.op(i) {
                    Op::Store {
                        bytes, base, off, ..
                    } => self.clobber(&mut t, self.rv(base), off, bytes as i32),
                    Op::Call(_) => self.call_clobber(&mut t, i),
                    _ => {}
                }
            }
            if t.is_empty() {
                return t;
            }
            stack.extend(cfg.preds(x));
        }
        t
    }

    /// The buffer an address points into: an entry parameter plus
    /// offsets, or a pointer that was itself loaded from memory.
    fn region(&self, v: Value) -> Region {
        let v = self.rv(v);
        if self.is_param(v) {
            return Region::Param(v);
        }
        match self.f.def(v) {
            Def::Inst(d) => match *self.f.op(d) {
                Op::Bin(Bin::Add, x, y) => match (self.region(x), self.region(y)) {
                    (r, Region::Number) | (Region::Number, r) => r,
                    _ => Region::Unknown,
                },
                Op::Load { bytes: 8, .. } => Region::Other,
                // A baked address points at a static, never into an entry
                // parameter's buffer.
                Op::Const(_) if self.f.ty(v) == Ty::I64 => Region::Other,
                Op::Symbol(_) => Region::Other,
                Op::Select(_, x, y) => match (self.region(x), self.region(y)) {
                    (a, b) if a == b => a,
                    _ => Region::Unknown,
                },
                Op::Call(_) | Op::SlotAddr(..) => Region::Unknown,
                // The lowering adds offsets to addresses and does nothing
                // else with them.
                _ => Region::Number,
            },
            _ => Region::Unknown,
        }
    }

    fn is_param(&self, v: Value) -> bool {
        matches!(self.f.def(v), Def::Param(b, _) if b == self.blocks[0])
    }

    fn key_of(&self, v: Value) -> (bool, u64) {
        let v = self.rv(v);
        match self.consts.get(&v) {
            Some(&c) => (true, c),
            None => (false, v.0 as u64),
        }
    }

    fn kb(&self, v: Value) -> u32 {
        let v = self.rv(v);
        if let Some(&c) = self.consts.get(&v) {
            return 64 - c.leading_zeros();
        }
        self.known_bits
            .get(&v)
            .copied()
            .unwrap_or(self.f.ty(v).bits())
    }

    fn fold_inst(
        &mut self,
        i: Inst,
        pure: &mut HashMap<PureKey, Value>,
        added: &mut Vec<PureKey>,
        loads: &mut LoadTable,
    ) {
        let f = self.f;
        match *f.op(i) {
            Op::Store {
                bytes,
                val: v,
                base,
                off,
            } => {
                let (val, base) = (self.rv(v), self.rv(base));
                self.clobber(loads, base, off, bytes as i32);
                let t = f.ty(v);
                // A narrow store of a value that already fits reads back as
                // that value.
                if bytes as u32 == t.bytes() || self.kb(val) <= 8 * bytes as u32 {
                    loads.insert(((bytes, false), t, base, off), (val, bytes as i32));
                }
                return;
            }
            Op::Call(_) => {
                self.call_clobber(loads, i);
                return;
            }
            _ => {}
        }
        let Some(&r) = f.results(i).first() else {
            return;
        };
        let t = f.ty(r);
        let bits = t.bits();
        let m = t.mask();
        let k = |c: &Self, v: Value| c.consts.get(&c.rv(v)).copied();
        let mut val: Option<u64> = None;
        let mut alias: Option<Value> = None;
        let mut known: u32 = bits;
        match *f.op(i) {
            Op::Const(c) => val = Some(c & m),
            Op::Bin(op, x, y) => {
                let (x, y) = (self.rv(x), self.rv(y));
                let (kx, ky) = (k(self, x), k(self, y));
                let (bx, by) = (self.kb(x), self.kb(y));
                let b64 = bits as u64;
                let sx = |a: u64| ((a << (64 - b64)) as i64 >> (64 - b64)) as u64;
                let ones = |n: u32| if n >= 64 { u64::MAX } else { (1u64 << n) - 1 };
                known = match op {
                    Bin::And => bx.min(by),
                    Bin::Or | Bin::Xor => bx.max(by),
                    Bin::Add => (bx.max(by) + 1).min(bits),
                    Bin::Shr => match ky {
                        Some(c) => bx.saturating_sub((c & (b64 - 1)) as u32),
                        None => bx,
                    },
                    Bin::Shl => match ky {
                        Some(c) => (bx + (c & (b64 - 1)) as u32).min(bits),
                        None => bits,
                    },
                    _ => bits,
                };
                if let (Some(a), Some(c)) = (kx, ky) {
                    let v = match op {
                        Bin::And => a & c,
                        Bin::Or => a | c,
                        Bin::Xor => a ^ c,
                        Bin::Add => a.wrapping_add(c),
                        Bin::Sub => a.wrapping_sub(c),
                        Bin::Mul => a.wrapping_mul(c),
                        Bin::Shl => a << (c & (b64 - 1)),
                        Bin::Shr => a >> (c & (b64 - 1)),
                        Bin::Sar => (sx(a) as i64 >> (c & (b64 - 1))) as u64,
                        Bin::Rotr => {
                            let n = c & (b64 - 1);
                            a >> n | a << ((b64 - n) & (b64 - 1))
                        }
                    };
                    val = Some(v & m);
                } else {
                    let zero_y = ky == Some(0);
                    // Its value as this type: a narrow result is held
                    // zero-extended, which a wider operand may not be.
                    let is = |v: Value, b: u32| (b <= bits).then_some(v);
                    let covers = |c: Option<u64>, n: u32| c.is_some_and(|c| c & ones(n) == ones(n));
                    match op {
                        Bin::Or | Bin::Xor | Bin::Add if zero_y => alias = is(x, bx),
                        Bin::Or | Bin::Xor | Bin::Add if kx == Some(0) => alias = is(y, by),
                        Bin::Sub | Bin::Shl | Bin::Shr | Bin::Sar | Bin::Rotr if zero_y => {
                            alias = is(x, bx)
                        }
                        Bin::Shl | Bin::Shr | Bin::Sar if kx == Some(0) => val = Some(0),
                        Bin::Shr if ky.is_some_and(|c| (c & (b64 - 1)) as u32 >= bx) => {
                            val = Some(0)
                        }
                        Bin::And if covers(ky, bx) => alias = Some(x),
                        Bin::And if covers(kx, by) => alias = Some(y),
                        Bin::And if zero_y || kx == Some(0) => val = Some(0),
                        Bin::And | Bin::Or if x == y => alias = Some(x),
                        Bin::Mul if ky == Some(1) => alias = is(x, bx),
                        Bin::Mul if kx == Some(1) => alias = is(y, by),
                        Bin::Mul if zero_y || kx == Some(0) => val = Some(0),
                        _ => {}
                    }
                }
            }
            Op::Un(op @ (Un::Zext | Un::Trunc), x) => {
                let x = self.rv(x);
                known = self.kb(x).min(bits);
                val = k(self, x).map(|a| a & m);
                // Narrow values are held zero-extended.
                if op == Un::Zext || self.kb(x) <= bits {
                    alias = Some(x);
                }
            }
            Op::Select(c, x, y) => {
                if let Some(c) = self.clamp_arm([c, x, y]) {
                    alias = Some(c);
                } else if let Some(c) = k(self, c) {
                    alias = Some(self.rv(if c != 0 { x } else { y }));
                } else if self.rv(x) == self.rv(y) {
                    alias = Some(self.rv(x));
                }
                known = self.kb(x).max(self.kb(y));
            }
            Op::Cmp(cond, x, y) => {
                known = 1;
                let w = f.ty(x).bits();
                let (x, y) = (self.rv(x), self.rv(y));
                match (k(self, x), k(self, y)) {
                    (Some(a), Some(c)) => val = Some(cond.holds(a, c, w) as u64),
                    // The range of a value with known high zero bits decides
                    // some unsigned compares against a constant.
                    (None, Some(0)) if cond == Cond::Ne && self.kb(x) <= 1 => alias = Some(x),
                    (None, Some(c)) => {
                        let bx = self.kb(x);
                        let max = if bx >= 64 { u64::MAX } else { (1u64 << bx) - 1 };
                        val = match cond {
                            Cond::Ult if max < c => Some(1),
                            Cond::Ule if max <= c => Some(1),
                            Cond::Ugt if max <= c => Some(0),
                            Cond::Uge if max < c => Some(0),
                            _ => None,
                        };
                    }
                    _ => {}
                }
            }
            Op::Load {
                bytes,
                signed: false,
                ..
            } => known = 8 * bytes as u32,
            _ => {}
        }
        if let Some(c) = val {
            self.consts.insert(r, c);
            return;
        }
        if let Some(a) = alias {
            self.subst.insert(r, a);
            return;
        }
        if known < bits {
            self.known_bits.insert(r, known);
        }
        let mut number = |c: &Self, op: Pure, args: &[Value], extra: i64| {
            let mut a3 = [None; 3];
            for (a, &v) in a3.iter_mut().zip(args) {
                *a = Some(c.key_of(v));
            }
            let key = (op, t, a3, extra);
            let known = pure.get(&key).copied();
            if known.is_none() {
                pure.insert(key, r);
                added.push(key);
            }
            known
        };
        let found = match *f.op(i) {
            Op::Load {
                bytes,
                signed,
                base,
                off,
            } => {
                let key = ((bytes, signed), t, self.rv(base), off);
                let known = loads.get(&key).map(|e| e.0);
                if known.is_none() {
                    loads.insert(key, (r, bytes as i32));
                }
                known
            }
            Op::Bin(op, x, y) => number(self, Pure::Bin(op), &[x, y], 0),
            // A signed compare depends on its operands' width.
            Op::Cmp(cond, x, y) => number(self, Pure::Cmp(cond), &[x, y], f.ty(x).bits() as i64),
            // So does a sign extension, of a value or a constant that reads
            // the same at several widths.
            Op::Un(Un::Sext, x) => number(self, Pure::Un(Un::Sext), &[x], f.ty(x).bits() as i64),
            Op::Un(op, x) => number(self, Pure::Un(op), &[x], 0),
            Op::Select(c, x, y) => number(self, Pure::Select, &[c, x, y], 0),
            _ => None,
        };
        if let Some(v) = found {
            self.subst.insert(r, v);
        }
    }

    /// Drop side-effect-free instructions whose results nobody reads (the
    /// lowering seeds every function with constants it may not use).
    fn dce(&mut self) {
        let f = self.f;
        let mut live: IdMap<Block, Vec<Inst>> = if self.live.is_empty() {
            self.blocks
                .iter()
                .map(|&b| (b, f.insts(b).to_vec()))
                .collect()
        } else {
            std::mem::take(&mut self.live)
        };
        // Everything the effects need, transitively.
        let mut needed: IdSet<Inst> = IdSet::default();
        let mut work: Vec<Inst> = live
            .values()
            .flatten()
            .copied()
            .filter(|&i| f.op(i).is_effect() && !self.absorbed.contains(&i))
            .collect();
        while let Some(i) = work.pop() {
            if !needed.insert(i) {
                continue;
            }
            let mut used = self.uses(i);
            used.extend(self.edge_args(i));
            work.extend(
                used.into_iter()
                    .filter_map(|v| self.def_of(v))
                    .filter(|d| !needed.contains(d) && !self.absorbed.contains(d)),
            );
        }
        for insts in live.values_mut() {
            insts.retain(|i| needed.contains(i));
        }
        self.live = live;
    }

    fn use_counts(&self) -> IdMap<Value, u32> {
        let mut n: IdMap<Value, u32> = IdMap::default();
        for insts in self.live.values() {
            for &i in insts {
                for v in self.uses(i).into_iter().chain(self.edge_args(i)) {
                    *n.at(v) += 1;
                }
            }
        }
        n
    }

    fn def_of(&self, v: Value) -> Option<Inst> {
        match self.f.def(v) {
            Def::Inst(i) => Some(i),
            _ => None,
        }
    }

    /// The bytes a store writes.
    fn store_width(&self, i: Inst) -> i32 {
        match self.packs.get(&i) {
            Some(p) => 8 * p.lanes() as i32,
            None => self.f.op(i).width(),
        }
    }

    /// Folds address arithmetic into x86 addressing modes and fuses
    /// load-op-store sequences on one location into a memory-destination op.
    fn lower_memory(&mut self) {
        let f = self.f;
        let n = self.use_counts();
        let single = |v: Value| n.get(&v) == Some(&1);
        let iadd_of = |c: &Self, v: Value| -> Option<(Value, Value)> {
            let d = c.def_of(v)?;
            match *f.op(d) {
                Op::Bin(Bin::Add, x, y) => Some((c.rv(x), c.rv(y))),
                _ => None,
            }
        };
        let konst = |c: &Self, v: Value| -> Option<i64> {
            let k = *c.consts.get(&v)? as i64;
            (i32::MIN as i64..=i32::MAX as i64)
                .contains(&k)
                .then_some(k)
        };
        let mut addr = IdMap::default();
        for &b in &self.blocks {
            for &i in &self.live[&b] {
                let (Op::Load { base, off, .. } | Op::Store { base, off, .. }) = *f.op(i) else {
                    continue;
                };
                let (a, off) = (self.rv(base), off as i64);
                if f.ty(a) != Ty::I64 || self.consts.contains_key(&a) {
                    continue;
                }
                let mut base = a;
                let mut idx = None;
                let mut disp = off;
                if single(a)
                    && let Some((x, y)) = iadd_of(self, a)
                {
                    if let Some(k) = konst(self, y) {
                        (base, disp) = (x, disp + k);
                    } else if let Some(k) = konst(self, x) {
                        (base, disp) = (y, disp + k);
                    } else {
                        let inner = |c: &Self, p: Value| -> Option<(Value, i64)> {
                            if !single(p) {
                                return None;
                            }
                            let (u, w) = iadd_of(c, p)?;
                            konst(c, w)
                                .map(|k| (u, k))
                                .or_else(|| konst(c, u).map(|k| (w, k)))
                        };
                        if let Some((u, k)) = inner(self, x) {
                            (base, idx, disp) = (u, Some(y), disp + k);
                        } else if let Some((u, k)) = inner(self, y) {
                            (base, idx, disp) = (u, Some(x), disp + k);
                        } else {
                            (base, idx) = (x, Some(y));
                        }
                    }
                }
                if !(i32::MIN as i64..=i32::MAX as i64).contains(&disp)
                    || self.consts.contains_key(&base)
                    || idx.is_some_and(|v| self.consts.contains_key(&v))
                {
                    (base, idx, disp) = (a, None, off);
                }
                addr.insert(i, (base, idx, disp as i32));
            }
        }
        self.addr = addr;
    }

    fn insts_of(&self, b: Block) -> Vec<Inst> {
        self.live[&b].clone()
    }

    fn run(self) -> Result<Code, String> {
        let grown;
        let mut c = self;
        let isa = c.target.isa;
        c.fold();
        c.dce();
        c.lower_memory();
        if isa == Isa::X64 {
            c.fold_updates();
            if pack::enabled() {
                c.pack();
            }
        }
        c.peel_cond();
        c.dce();
        if sched::enabled() {
            c.schedule();
        }
        if isa == Isa::X64 {
            c.fold_loads();
            c.dce();
        }
        c.blocks = c.order_blocks();
        if isa == Isa::A64
            && let Some(f) = c.make_anchors()
        {
            grown = f;
            c.f = &grown;
        }
        c.analyze()?;
        c.allocate();
        if isa == Isa::X64 {
            c.pass_to_stores();
        }
        let mut kept: HashMap<u32, Vec<(Value, R)>> = HashMap::default();
        for iv in &c.intervals {
            if let Some(&Loc::Reg(r)) = c.loc.get(&iv.v)
                && c.target.caller_saved.contains(&r)
            {
                for p in iv.across(&c.call_pos) {
                    kept.entry(p).or_default().push((iv.v, r));
                }
            }
        }
        match isa {
            Isa::X64 => {
                c.layout_frame();
                Ok(Code::new(x64::emit(&c, kept)?, &c.f.data))
            }
            Isa::A64 => {
                let most = kept.values().map(Vec::len).max();
                c.frame_a64(most.unwrap_or(0) as i32)?;
                Ok(Code::new(a64::emit(&c, kept)?, &c.f.data))
            }
        }
    }
}

#[cfg(all(
    test,
    any(target_os = "linux", target_os = "macos", windows),
    any(target_arch = "x86_64", target_arch = "aarch64")
))]
mod tests {
    use super::*;
    use cranelift::codegen::ir::{
        AbiParam, Signature, UserFuncName, Value, condcodes::IntCC, types,
    };
    use cranelift::codegen::isa::CallConv;
    use cranelift::prelude::{FunctionBuilder, FunctionBuilderContext, InstBuilder, MemFlagsData};

    /// `make(x) != 0 ? 7 : 9`, by a select or by a branch.
    fn choose(branch: bool, make: &dyn Fn(&mut FunctionBuilder, Value) -> Value, x: u64) -> u64 {
        let mut sig = Signature::new(CallConv::SystemV);
        for _ in 0..4 {
            sig.params.push(AbiParam::new(types::I64));
        }
        sig.returns.push(AbiParam::new(types::I64));
        let mut func = Function::with_name_signature(UserFuncName::default(), sig);
        let mut ctx = FunctionBuilderContext::new();
        let mut b = FunctionBuilder::new(&mut func, &mut ctx);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        let v = b.block_params(entry)[0];
        let c = make(&mut b, v);
        let (t, e) = (b.ins().iconst(types::I64, 7), b.ins().iconst(types::I64, 9));
        if branch {
            let (yes, no) = (b.create_block(), b.create_block());
            b.ins().brif(c, yes, &[], no, &[]);
            b.switch_to_block(yes);
            b.ins().return_(&[t]);
            b.switch_to_block(no);
            b.ins().return_(&[e]);
        } else {
            let r = b.ins().select(c, t, e);
            b.ins().return_(&[r]);
        }
        b.seal_all_blocks();
        let code = compile(&func).expect("the function must compile").bytes;
        let buf = crate::backend::code_memory::alone(&code, |_, _| ()).unwrap();
        // SAFETY: a complete function of this signature; it touches no memory
        // but what `x` points at, when `make` loads through it.
        unsafe {
            let call: extern "C" fn(u64, u64, u64, u64) -> u64 = std::mem::transmute(buf.as_ptr());
            call(x, 0, 0, 0)
        }
    }

    #[test]
    fn conditions_hold_wherever_they_are_made() {
        type Make = Box<dyn Fn(&mut FunctionBuilder, Value) -> Value>;
        type Want = Box<dyn Fn(u64) -> bool>;
        let mut shapes: Vec<(String, Make, Want)> = Vec::new();
        for (k, m) in [
            (0, 1u64),
            (3, 1),
            (3, 5),
            (40, 1),
            (40, 6),
            (63, 1),
            (0, 1 << 45),
        ] {
            for flips in 0..4 {
                shapes.push((
                    format!("({k}, {m:#x}) flips {flips}"),
                    Box::new(move |b, x| {
                        let s = b.ins().ushr_imm_u(x, k);
                        let mut v = b.ins().band_imm_u(s, m as i64);
                        if flips & 1 != 0 {
                            v = b.ins().icmp_imm_u(IntCC::Equal, v, 0);
                        }
                        if flips & 2 != 0 {
                            v = b.ins().icmp_imm_u(IntCC::NotEqual, v, 0);
                            v = b.ins().bxor_imm_u(v, 1);
                        }
                        v
                    }),
                    Box::new(move |x| ((x >> k) & m != 0) ^ (flips & 1 != 0) ^ (flips & 2 != 0)),
                ));
            }
        }
        shapes.push((
            "narrow signed".into(),
            Box::new(|b, x| {
                let n = b.ins().ireduce(types::I8, x);
                b.ins().icmp_imm_s(IntCC::SignedLessThan, n, 3)
            }),
            Box::new(|x| (x as u8 as i8) < 3),
        ));
        shapes.push((
            "narrow unsigned".into(),
            Box::new(|b, x| {
                let n = b.ins().ireduce(types::I8, x);
                b.ins().icmp_imm_u(IntCC::UnsignedGreaterThan, n, 2)
            }),
            Box::new(|x| x as u8 > 2),
        ));
        shapes.push((
            "unsigned".into(),
            Box::new(|b, x| b.ins().icmp_imm_u(IntCC::UnsignedGreaterThan, x, 1000)),
            Box::new(|x| x > 1000),
        ));
        let xs = (0..64).flat_map(|k| [1u64 << k, !(1u64 << k)]).chain([
            0,
            u64::MAX,
            2,
            3,
            0x82,
            1000,
            1001,
        ]);
        for x in xs {
            for (name, make, want) in &shapes {
                for branch in [false, true] {
                    let got = choose(branch, make, x);
                    let want = if want(x) { 7 } else { 9 };
                    assert_eq!(got, want, "{name} of {x:#x}, branch {branch}");
                }
            }
        }
    }

    #[test]
    fn signed_loads_extend_the_sign() {
        for (w, want) in [(1, -128i64), (2, -32640), (4, -2139062144)] {
            let mem = [0x8080_8080u32, 0];
            let make = |b: &mut FunctionBuilder, p: Value| {
                let f = MemFlagsData::trusted();
                let x = match w {
                    1 => b.ins().sload8(types::I64, f, p, 0),
                    2 => b.ins().sload16(types::I64, f, p, 0),
                    _ => b.ins().sload32(f, p, 0),
                };
                b.ins().icmp_imm_s(IntCC::Equal, x, want)
            };
            assert_eq!(choose(true, &make, mem.as_ptr() as u64), 7, "{w} bytes");
        }
    }

    /// Sign extensions of one value from different widths are different
    /// values.
    #[test]
    fn sign_extensions_keep_their_source_width() {
        let both = |b: &mut FunctionBuilder, byte: Value, half: Value| {
            let (x, y) = (
                b.ins().sextend(types::I64, byte),
                b.ins().sextend(types::I64, half),
            );
            b.ins().icmp(IntCC::Equal, x, y)
        };
        let konst = |b: &mut FunctionBuilder, _: Value| {
            let byte = b.ins().iconst(types::I8, 0x80);
            let half = b.ins().iconst(types::I16, 0x80);
            both(b, byte, half)
        };
        assert_eq!(choose(true, &konst, 0), 9);
        let narrow = |b: &mut FunctionBuilder, v: Value| {
            let m = b.ins().iconst(types::I64, 0xff);
            let v = b.ins().band(v, m);
            let byte = b.ins().ireduce(types::I8, v);
            let half = b.ins().ireduce(types::I16, v);
            both(b, byte, half)
        };
        assert_eq!(choose(true, &narrow, 0x80), 9);
        assert_eq!(choose(true, &narrow, 0x7f), 7);
    }

    /// A load read in place by the instruction using it gives what the load
    /// would have, at every width, and never moves past a store.
    #[test]
    fn a_folded_load_reads_what_the_load_did() {
        let load = |b: &mut FunctionBuilder, w: i32, p: Value, o: i32| {
            let f = MemFlagsData::trusted();
            match w {
                1 => b.ins().uload8(types::I64, f, p, o),
                2 => b.ins().uload16(types::I64, f, p, o),
                4 => b.ins().uload32(f, p, o),
                _ => b.ins().load(types::I64, f, p, o),
            }
        };
        let words = [
            0u64,
            1,
            0x80,
            0xff,
            0xffff,
            0x8000_0000,
            0xffff_ffff,
            1 << 40,
            u64::MAX,
        ];
        let ccs = [
            IntCC::Equal,
            IntCC::NotEqual,
            IntCC::UnsignedLessThan,
            IntCC::UnsignedGreaterThanOrEqual,
            IntCC::SignedLessThan,
        ];
        let holds = |cc: IntCC, a: u64, b: u64| match cc {
            IntCC::Equal => a == b,
            IntCC::NotEqual => a != b,
            IntCC::UnsignedLessThan => a < b,
            IntCC::UnsignedGreaterThanOrEqual => a >= b,
            _ => (a as i64) < b as i64,
        };
        let pick = |c: bool| if c { 7 } else { 9 };
        for w in [1, 2, 4, 8] {
            let low = u64::MAX >> (64 - 8 * w);
            for x in words {
                for y in words {
                    let mem = [x, y, 0];
                    let p = mem.as_ptr() as u64;
                    let (a, c) = (x & low, y & low);
                    let at = format!("w{w} {x:x} {y:x}");
                    for branch in [false, true] {
                        for cc in ccs {
                            let imm = |b: &mut FunctionBuilder, p: Value| {
                                let l = load(b, w, p, 0);
                                let k = b.ins().iconst(types::I64, y as i64);
                                b.ins().icmp(cc, l, k)
                            };
                            assert_eq!(choose(branch, &imm, p), pick(holds(cc, a, y)), "{at}");
                            let two = |b: &mut FunctionBuilder, p: Value| {
                                let l = load(b, w, p, 0);
                                let m = load(b, w, p, 8);
                                b.ins().icmp(cc, l, m)
                            };
                            assert_eq!(choose(branch, &two, p), pick(holds(cc, a, c)), "{at}");
                        }
                        // Words of different widths, and one operand only
                        // that is a load.
                        for cc in ccs {
                            let mixed = |b: &mut FunctionBuilder, p: Value| {
                                let l = load(b, w, p, 0);
                                let m = load(b, 8, p, 8);
                                b.ins().icmp(cc, l, m)
                            };
                            assert_eq!(choose(branch, &mixed, p), pick(holds(cc, a, y)), "{at}");
                            let second = |b: &mut FunctionBuilder, p: Value| {
                                let l = load(b, w, p, 0);
                                let l = b.ins().bnot(l);
                                let l = b.ins().bnot(l);
                                let k = b.ins().iconst(types::I64, 2);
                                let l = b.ins().ushr(l, k);
                                let m = load(b, w, p, 8);
                                b.ins().icmp(cc, l, m)
                            };
                            let want = pick(holds(cc, a >> 2, c));
                            assert_eq!(choose(branch, &second, p), want, "{at}");
                        }
                        let kept = |b: &mut FunctionBuilder, p: Value| {
                            let l = load(b, 8, p, 0);
                            let k = b.ins().iconst(types::I64, low as i64);
                            let v = b.ins().band(l, k);
                            let five = b.ins().iconst(types::I64, 5);
                            let s = b.ins().select(v, five, v);
                            b.ins().icmp(IntCC::Equal, s, five)
                        };
                        assert_eq!(choose(branch, &kept, p), pick(a != 0), "{at}");
                        let bits = |b: &mut FunctionBuilder, p: Value| {
                            let l = load(b, w, p, 0);
                            let k = b.ins().iconst(types::I64, y as i64);
                            b.ins().band(l, k)
                        };
                        assert_eq!(choose(branch, &bits, p), pick(a & y != 0), "{at}");
                        let value = |b: &mut FunctionBuilder, p: Value| load(b, w, p, 0);
                        assert_eq!(choose(branch, &value, p), pick(a != 0), "{at}");
                    }
                    type Make = fn(&mut FunctionBuilder, Value, Value) -> Value;
                    let ops: [(Make, u64, u64); 5] = [
                        (|b, x, y| b.ins().bxor(x, y), a ^ c, x ^ y),
                        (|b, x, y| b.ins().band(x, y), a & c, x & y),
                        (|b, x, y| b.ins().bor(x, y), a | c, x | y),
                        (
                            |b, x, y| b.ins().iadd(x, y),
                            a.wrapping_add(c),
                            x.wrapping_add(y),
                        ),
                        (
                            |b, x, y| b.ins().isub(x, y),
                            a.wrapping_sub(c),
                            x.wrapping_sub(y),
                        ),
                    ];
                    for (op, want, full) in ops {
                        // The last use of the address: the result may take
                        // its register.
                        let make = |b: &mut FunctionBuilder, p: Value| {
                            let l = load(b, w, p, 0);
                            let m = load(b, w, p, 8);
                            let r = op(b, l, m);
                            let k = b.ins().iconst(types::I64, want as i64);
                            b.ins().icmp(IntCC::Equal, r, k)
                        };
                        assert_eq!(choose(true, &make, p), 7, "{at}");
                        // The other operand lives on, leaving the address's
                        // register the only free one.
                        let kept = |b: &mut FunctionBuilder, p: Value| {
                            let l = load(b, 8, p, 0);
                            let m = load(b, 8, p, 8);
                            let r = op(b, l, m);
                            let s = b.ins().bxor(r, l);
                            let k = b.ins().iconst(types::I64, (full ^ x) as i64);
                            b.ins().icmp(IntCC::Equal, s, k)
                        };
                        assert_eq!(choose(true, &kept, p), 7, "{at}");
                        let flags = |b: &mut FunctionBuilder, p: Value| {
                            let l = load(b, w, p, 0);
                            let m = load(b, w, p, 8);
                            op(b, l, m)
                        };
                        assert_eq!(choose(true, &flags, p), pick(want != 0), "{at}");
                    }
                }
                let mut mem = [x, 0];
                let p = mem.as_mut_ptr() as u64;
                let held = |b: &mut FunctionBuilder, p: Value| {
                    let l = load(b, w, p, 0);
                    let n = b.ins().bnot(l);
                    b.ins().istore8(MemFlagsData::trusted(), n, p, 0);
                    let k = b.ins().iconst(types::I64, (x & low) as i64);
                    b.ins().icmp(IntCC::Equal, l, k)
                };
                assert_eq!(choose(true, &held, p), 7, "w{w} {x:x} past a store");
                assert_eq!(mem[0] as u8, !(x as u8));
            }
        }
    }
}
