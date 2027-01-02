//! The native code generator.
//!
//! Takes the word IR and emits machine code, with a linear-scan register
//! allocator. The passes here know the machine only by its `target`; what
//! picks and encodes its instructions is in `x64` and `a64`. A function
//! using anything it has no form for is refused, and interpreted.
//! `VERYL_SIM_DIAG=native` reports every refusal on stderr.

// Only one of the machines is this one; the other is there to be checked.
#[cfg_attr(not(target_arch = "aarch64"), allow(dead_code))]
mod a64;
mod alloc;
pub(crate) mod build;
#[cfg(all(
    test,
    any(target_os = "linux", target_os = "macos", windows),
    any(target_arch = "x86_64", target_arch = "aarch64")
))]
mod cell_tests;
pub mod entry;
mod home;
mod ids;
mod ifconv;
mod narrow;
pub mod runs;
mod sched;
mod target;
pub mod wir;
#[cfg(test)]
pub mod wir_tests;
#[cfg_attr(target_arch = "aarch64", allow(dead_code))]
mod x64;

use crate::switches::Diag;
use crate::{HashMap, HashSet};
use alloc::Interval;
use ids::{IdMap, IdSet};
use runs::{Counters, Runs};
use smallvec::SmallVec;
use target::{R, Target, W, X, size};
use wir::{Bin, Block, Cfg, Changes, Cond, Def, Edge, Func, Inst, Op, Slot, Symbol, Ty, Un, Value};

#[cfg(target_arch = "aarch64")]
use a64 as here;
#[cfg(not(target_arch = "aarch64"))]
use x64 as here;

pub use here::{ADDRESS_BYTES, host, set_address};

/// Whether there is code for this machine; without it all is interpreted.
pub fn enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(here::supported)
}

/// Whether to say on stderr what gets no code, and why.
pub fn diag() -> bool {
    Diag::Native.on()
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
    /// Where it counts, when it does.
    pub counters: Option<Counters>,
    /// What it was made from, where that is asked for.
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
            counters: None,
            text: None,
        }
    }
}

/// What the code depends on besides what it is made from.
pub fn machine() -> impl std::hash::Hash {
    (
        std::env::consts::ARCH,
        std::env::consts::OS,
        here::features(),
    )
}

/// The machine code of a function in the word IR.
pub fn generate(func: Func, runs: Runs) -> Option<Code> {
    generate_for(func, runs, host())
}

fn generate_for(mut func: Func, runs: Runs, target: &'static Target) -> Option<Code> {
    let known = match runs {
        Runs::Known(n) => Some(n),
        _ => None,
    };
    debug_assert!(func.places_blocks_once());
    // A branch converted has no runs to count.
    let counters = matches!(runs, Runs::Count).then(|| runs::count(&mut func));
    if counters.is_none() {
        ifconv::run(&mut func, known);
    }
    narrow::run(&mut func);
    here::Machine::prepare(&mut func);
    let compiler = Compiler::<here::Machine> {
        runs: known,
        ..Compiler::new(&func, target)
    };
    match compiler.run() {
        Ok(code) => Some(Code { counters, ..code }),
        Err(e) => {
            if diag() {
                eprintln!("[native] refused: {e}");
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
    /// A compare consumed by the next instruction through the flags.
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

/// Slot numbers from here on are offsets into the caller's block.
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

/// How a branch or select tests its condition.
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
type Operands = SmallVec<Value, 4>;
type PureKey = (Pure, Ty, [Option<(bool, u64)>; 3], i64);
/// What a machine adds to the passes all share: how it fits the code to its
/// instructions, and what it chose on the way.
trait Choices: Default {
    /// Replaces what it has no instruction for.
    fn prepare(_: &mut Func) {}

    /// Chooses what does the work of several accesses to memory.
    fn choose(_: &mut Compiler<Self>) {}

    /// Joins operations, their conditions now being known.
    fn join(_: &mut Compiler<Self>) {}

    /// Takes loads into what reads them, in the final order.
    fn take_loads(_: &mut Compiler<Self>) {}

    /// The function with addresses made for several accesses, if any are.
    fn share_addresses(_: &mut Compiler<Self>) -> Option<Func> {
        None
    }

    /// Improves on where values were put.
    fn refine(_: &mut Compiler<Self>) {}

    /// What `i` reads in the form chosen for it, if that is not its own.
    fn operands(c: &Compiler<Self>, i: Inst) -> Option<Operands>;

    /// Has `us`, what `i` reads, name what the loads it took in read.
    fn taken_in(_: &Compiler<Self>, _: Inst, _: &mut Operands) {}

    /// The bytes the store `i` writes, and whether they are its operand's.
    fn stored(c: &Compiler<Self>, i: Inst) -> (i32, bool) {
        (c.f.op(i).width(), true)
    }

    /// Whether the last thing `i` does is set the flags to `v != 0`.
    fn leaves_flags(_: &Compiler<Self>, _: Inst, _: Value) -> bool {
        false
    }

    /// The machine code. `kept` has, per call, the values live across it in
    /// registers the callee may overwrite.
    fn emit(c: Compiler<Self>, kept: Kept) -> Result<Assembled, String>;
}

type Kept = HashMap<u32, Vec<(Value, R)>>;

struct Compiler<'a, M> {
    f: &'a Func,
    /// What only this machine's passes and emitter know.
    own: M,
    /// How often each block runs, where that is known.
    runs: Option<&'a [u64]>,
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
    spill_slots: i32,
    /// A spilled value's register over its uses in one block, from the
    /// first use to past the last: `(start, end, register)`.
    split: HashMap<(Value, Block), (u32, u32, R)>,
    /// Spilled values whose split starts at their definition: `true` when
    /// the slot must also be written for uses past the split.
    split_def: HashMap<Value, bool>,
    stack_slot_off: HashMap<Slot, i32>,
    frame_bytes: i32,
    /// The registers to hand out, in order of preference.
    regs: Vec<R>,
    /// The registers in use at each position, a bit each.
    busy: Vec<u32>,
    /// The frame is addressed from the stack pointer: nothing moves it
    /// between the prologue and the epilogue, and the frame register is one
    /// more to hand out.
    leaf: bool,
    interval_of: IdMap<Value, usize>,
    preds: IdMap<Block, Vec<Block>>,
    /// Where spilled values without a slot are read back from.
    homes: Vec<Home>,
    /// Where a parameter not given in a register is loaded.
    param_from: HashMap<Value, u32>,
    /// The registers of the bases, where the function overwrites them.
    restore: Vec<R>,
    live: IdMap<Block, Vec<Inst>>,
    nuses: IdMap<Value, u32>,
    subst: IdMap<Value, Value>,
    known_bits: IdMap<Value, u32>,
    addr: IdMap<Inst, (Value, Option<Value>, i32)>,
    /// Instructions whose work another does.
    absorbed: IdSet<Inst>,
    cond: IdMap<Inst, Value>,
    /// The conditions made at their tests rather than from a value.
    tests: IdMap<Inst, Test>,
    /// The branches and selects taking their other side when `cond` holds.
    inverted: IdSet<Inst>,
}

fn size_of(t: Ty) -> W {
    size(t.bytes() as u8)
}

fn fits_i32(x: u64) -> bool {
    (x as i64) >= i32::MIN as i64 && (x as i64) <= i32::MAX as i64
}

impl<'a, M: Choices> Compiler<'a, M> {
    fn new(f: &'a Func, target: &'static Target) -> Self {
        Self {
            f,
            own: M::default(),
            runs: None,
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
            spill_slots: 0,
            split: HashMap::default(),
            split_def: HashMap::default(),
            stack_slot_off: HashMap::default(),
            frame_bytes: 0,
            regs: Vec::new(),
            busy: Vec::new(),
            leaf: false,
            interval_of: IdMap::default(),
            preds: IdMap::default(),
            homes: Vec::new(),
            param_from: HashMap::default(),
            restore: Vec::new(),
            live: IdMap::default(),
            nuses: IdMap::default(),
            subst: IdMap::default(),
            known_bits: IdMap::default(),
            addr: IdMap::default(),
            absorbed: IdSet::default(),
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

    /// The tested value of a branch or select, seen through zero extensions,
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

    /// Whether the taken side of the branch ending `b` is the one to put right
    /// after it, for the fewer jumps: an arm put aside takes two each time it
    /// runs, one in place takes one each time it does not.
    fn taken_follows(&self, b: Block, taken: Block, other: Block) -> bool {
        let Some(runs) = self.runs else {
            return false;
        };
        let n = |b| runs::of(runs, b);
        let returns_to = |arm: Block, to: Block| {
            let last = self.live[&arm].last();
            last.is_some_and(|&t| matches!(self.f.op(t), Op::Jump(e) if e.to == to))
        };
        if returns_to(taken, other) {
            2 * n(taken) > n(b).saturating_sub(n(taken))
        } else if returns_to(other, taken) {
            2 * n(other) <= n(b).saturating_sub(n(other))
        } else {
            n(taken) > n(other)
        }
    }

    /// Orders blocks so that a successor falls through where possible: the
    /// not-taken side of a branch unless the runs say otherwise, else any
    /// unplaced successor. What is left aside follows in the order it was
    /// met, as it will run.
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
            if matches!(f.op(t), Op::Br(..)) && !self.taken_follows(b, v[0], v[1]) {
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

    /// The values a branch or select reads to test its condition.
    fn test_uses(&self, i: Inst) -> Operands {
        match self.tests.get(&i) {
            Some(&Test::Cmp(d)) => self.args(d),
            Some(&Test::Bits(v, _)) => SmallVec::from([v]),
            _ => SmallVec::from([self.cond_of(i)]),
        }
    }

    /// Value operands of an instruction, excluding branch arguments.
    fn uses(&self, i: Inst) -> Operands {
        let mut us = self.value_uses(i);
        M::taken_in(self, i, &mut us);
        us
    }

    fn value_uses(&self, i: Inst) -> Operands {
        if self.absorbed.contains(&i) {
            return SmallVec::new();
        }
        if let Some(v) = M::operands(self, i) {
            return v;
        }
        if let Some(v) = self.access_uses(i) {
            return v;
        }
        match *self.f.op(i) {
            Op::Br(..) => self.test_uses(i),
            Op::Select(_, x, y) => {
                let mut v = self.test_uses(i);
                v.extend([self.rv(x), self.rv(y)]);
                v
            }
            Op::Store { val, base, .. } => SmallVec::from([self.rv(val), self.rv(base)]),
            _ => self.args(i),
        }
    }

    /// What a load or store reads whose address is taken apart.
    fn access_uses(&self, i: Inst) -> Option<Operands> {
        let &(base, idx, _) = self.addr.get(&i)?;
        let mut v: Operands = match *self.f.op(i) {
            Op::Store { val, .. } => SmallVec::from([self.rv(val)]),
            _ => SmallVec::new(),
        };
        v.push(base);
        v.extend(idx);
        Some(v)
    }

    /// The operands as written, less the values edges carry.
    fn args(&self, i: Inst) -> Operands {
        let mut v = self.f.op(i).args();
        v.iter_mut().for_each(|v| *v = self.rv(*v));
        v
    }

    /// Constant folding, algebraic identities, known-bits masking and value
    /// numbering, within dominator scope. What memory holds was followed
    /// before there were words.
    fn fold(&mut self) {
        let f = self.f;
        let cfg = Cfg::new(f);
        let mut pure: HashMap<PureKey, Value> = HashMap::default();
        let mut undo: Vec<Vec<PureKey>> = Vec::new();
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
            for &i in f.insts(b) {
                self.fold_inst(i, &mut pure, &mut added);
            }
            undo.push(added);
            stack.push(None);
            for &c in cfg.children(b).iter().rev() {
                stack.push(Some(c));
            }
        }
    }

    /// The buffer an address points into: an entry parameter plus
    /// offsets, or a pointer that was itself loaded from memory.
    fn region(&self, v: Value) -> Region {
        self.region_within(v, &mut 64)
    }

    /// `region`, unknown past `steps` values: those that share operands
    /// have too many paths through them.
    fn region_within(&self, v: Value, steps: &mut u32) -> Region {
        if *steps == 0 {
            return Region::Unknown;
        }
        *steps -= 1;
        let mut region = |v| self.region_within(v, steps);
        let v = self.rv(v);
        if self.is_param(v) {
            return Region::Param(v);
        }
        match self.f.def(v) {
            Def::Inst(d) => match *self.f.op(d) {
                Op::Bin(Bin::Add, x, y) => match (region(x), region(y)) {
                    (r, Region::Number) | (Region::Number, r) => r,
                    _ => Region::Unknown,
                },
                Op::Load { bytes: 8, .. } => Region::Other,
                // A baked address points at a static, never into an entry
                // parameter's buffer.
                Op::Const(_) if self.f.ty(v) == Ty::I64 => Region::Other,
                Op::Symbol(_) => Region::Other,
                Op::Select(_, x, y) => match (region(x), region(y)) {
                    (a, b) if a == b => a,
                    _ => Region::Unknown,
                },
                Op::Call(..) | Op::SlotAddr(..) => Region::Unknown,
                // Addresses are only ever added to, so this is none.
                _ => Region::Number,
            },
            _ => Region::Unknown,
        }
    }

    fn is_param(&self, v: Value) -> bool {
        matches!(self.f.def(v), Def::Param(b, _) if b == self.blocks[0])
    }

    /// What an operand is numbered by: a constant by its value, as each use
    /// may have one of its own.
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

    fn fold_inst(&mut self, i: Inst, pure: &mut HashMap<PureKey, Value>, added: &mut Vec<PureKey>) {
        let f = self.f;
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
                    Bin::Mul => (bx + by).min(bits),
                    Bin::Mulh => (bx + by).saturating_sub(64),
                    Bin::Udiv => bx,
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
                        Bin::Mulh => ((a as u128 * c as u128) >> 64) as u64,
                        Bin::Udiv => a.checked_div(c).unwrap_or(0),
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
                        Bin::Mulh if bx + by <= 64 => val = Some(0),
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
                if let Some(c) = k(self, c) {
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

    /// Folds address arithmetic into the addresses of loads and stores.
    fn lower_memory(&mut self) {
        let f = self.f;
        let n = self.use_counts();
        let single = |v: Value| n.get(&v) == Some(&1);
        let iadd_of = |c: &Self, v: Value| -> Option<(Value, Value)> {
            let d = c.def_of(v)?;
            match *f.op(d) {
                // A narrower one wraps before it is part of an address.
                Op::Bin(Bin::Add, x, y) if f.ty(v) == Ty::I64 => Some((c.rv(x), c.rv(y))),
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
        c.fold();
        c.dce();
        c.lower_memory();
        M::choose(&mut c);
        c.peel_cond();
        c.dce();
        M::join(&mut c);
        c.schedule();
        M::take_loads(&mut c);
        c.blocks = c.order_blocks();
        if let Some(f) = M::share_addresses(&mut c) {
            grown = f;
            c.f = &grown;
        }
        c.analyze()?;
        c.allocate();
        M::refine(&mut c);
        let mut kept = Kept::default();
        for iv in &c.intervals {
            if let Some(&Loc::Reg(r)) = c.loc.get(&iv.v)
                && c.target.caller_saved.contains(&r)
            {
                for p in iv.across(&c.call_pos) {
                    kept.entry(p).or_default().push((iv.v, r));
                }
            }
        }
        let data = &c.f.data;
        Ok(Code::new(M::emit(c, kept)?, data))
    }
}

#[cfg(all(
    test,
    any(target_os = "linux", target_os = "macos", windows),
    any(target_arch = "x86_64", target_arch = "aarch64")
))]
mod tests {
    use super::*;
    use crate::backend::native::build::Words;

    /// The value with its upper bits cut, in a register of that size.
    fn cut(b: &mut Words, x: Value, ty: Ty) -> Value {
        b.make(Op::Un(Un::Trunc, x), ty)
    }

    /// `make(x) != 0 ? 7 : 9`, by a select or by a branch.
    fn choose(branch: bool, make: &dyn Fn(&mut Words, Value) -> Value, x: u64) -> u64 {
        let (mut b, [v, ..]) = Words::new();
        let c = make(&mut b, v);
        let (t, e) = (b.word(7), b.word(9));
        let func = if branch {
            let (yes, no) = (b.block(), b.block());
            b.br(c, yes, no);
            b.enter(yes);
            b.ret(Some(t));
            b.enter(no);
            b.finish(Some(e))
        } else {
            let r = b.select(c, t, e);
            b.finish(Some(r))
        };
        let code = generate(func, Runs::Unknown).expect("the function must compile");
        let buf = crate::backend::code_memory::alone(&code.bytes, |_, _| ()).unwrap();
        // SAFETY: a complete function of this signature; it touches no memory
        // but what `x` points at, when `make` loads through it.
        unsafe {
            let none = std::ptr::null_mut();
            crate::backend::FuncPtr::new(buf.as_ptr()).call(x as *const u8, none, none, 0)
        }
    }

    #[test]
    fn conditions_hold_wherever_they_are_made() {
        type Make = Box<dyn Fn(&mut Words, Value) -> Value>;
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
                        let s = b.imm(Bin::Shr, x, k);
                        let mut v = b.imm(Bin::And, s, m);
                        if flips & 1 != 0 {
                            v = b.cmp_imm(Cond::Eq, v, 0);
                        }
                        if flips & 2 != 0 {
                            v = b.cmp_imm(Cond::Ne, v, 0);
                            v = b.imm(Bin::Xor, v, 1);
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
                let n = cut(b, x, Ty::I8);
                b.cmp_imm(Cond::Slt, n, 3)
            }),
            Box::new(|x| (x as u8 as i8) < 3),
        ));
        shapes.push((
            "narrow unsigned".into(),
            Box::new(|b, x| {
                let n = cut(b, x, Ty::I8);
                b.cmp_imm(Cond::Ugt, n, 2)
            }),
            Box::new(|x| x as u8 > 2),
        ));
        shapes.push((
            "unsigned".into(),
            Box::new(|b, x| b.cmp_imm(Cond::Ugt, x, 1000)),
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
            let make = |b: &mut Words, p: Value| {
                let load = Op::Load {
                    bytes: w,
                    signed: true,
                    base: p,
                    off: 0,
                };
                let x = b.make(load, Ty::I64);
                b.cmp_imm(Cond::Eq, x, want as u64)
            };
            assert_eq!(choose(true, &make, mem.as_ptr() as u64), 7, "{w} bytes");
        }
    }

    /// Sign extensions of one value from different widths are different
    /// values.
    #[test]
    fn sign_extensions_keep_their_source_width() {
        let both = |b: &mut Words, byte: Value, half: Value| {
            let (x, y) = (b.un(Un::Sext, byte), b.un(Un::Sext, half));
            b.cmp(Cond::Eq, x, y)
        };
        let konst = |b: &mut Words, _: Value| {
            let byte = b.make(Op::Const(0x80), Ty::I8);
            let half = b.make(Op::Const(0x80), Ty::I16);
            both(b, byte, half)
        };
        assert_eq!(choose(true, &konst, 0), 9);
        let narrow = |b: &mut Words, v: Value| {
            let m = b.word(0xff);
            let v = b.bin(Bin::And, v, m);
            let byte = cut(b, v, Ty::I8);
            let half = cut(b, v, Ty::I16);
            both(b, byte, half)
        };
        assert_eq!(choose(true, &narrow, 0x80), 9);
        assert_eq!(choose(true, &narrow, 0x7f), 7);
    }

    /// A load read in place by the instruction using it gives what the load
    /// would have, at every width, and never moves past a store.
    #[test]
    fn a_folded_load_reads_what_the_load_did() {
        let load = |b: &mut Words, w: u32, p: Value, o: i32| b.load(w, p, o);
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
        let ccs = [Cond::Eq, Cond::Ne, Cond::Ult, Cond::Uge, Cond::Slt];
        let holds = |cc: Cond, a: u64, b: u64| match cc {
            Cond::Eq => a == b,
            Cond::Ne => a != b,
            Cond::Ult => a < b,
            Cond::Uge => a >= b,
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
                            let imm = |b: &mut Words, p: Value| {
                                let l = load(b, w, p, 0);
                                let k = b.word(y);
                                b.cmp(cc, l, k)
                            };
                            assert_eq!(choose(branch, &imm, p), pick(holds(cc, a, y)), "{at}");
                            let two = |b: &mut Words, p: Value| {
                                let l = load(b, w, p, 0);
                                let m = load(b, w, p, 8);
                                b.cmp(cc, l, m)
                            };
                            assert_eq!(choose(branch, &two, p), pick(holds(cc, a, c)), "{at}");
                        }
                        // Words of different widths, and one operand only
                        // that is a load.
                        for cc in ccs {
                            let mixed = |b: &mut Words, p: Value| {
                                let l = load(b, w, p, 0);
                                let m = load(b, 8, p, 8);
                                b.cmp(cc, l, m)
                            };
                            assert_eq!(choose(branch, &mixed, p), pick(holds(cc, a, y)), "{at}");
                            let second = |b: &mut Words, p: Value| {
                                let l = load(b, w, p, 0);
                                let l = b.un(Un::Not, l);
                                let l = b.un(Un::Not, l);
                                let k = b.word(2);
                                let l = b.bin(Bin::Shr, l, k);
                                let m = load(b, w, p, 8);
                                b.cmp(cc, l, m)
                            };
                            let want = pick(holds(cc, a >> 2, c));
                            assert_eq!(choose(branch, &second, p), want, "{at}");
                        }
                        let kept = |b: &mut Words, p: Value| {
                            let l = load(b, 8, p, 0);
                            let k = b.word(low);
                            let v = b.bin(Bin::And, l, k);
                            let five = b.word(5);
                            let s = b.select(v, five, v);
                            b.cmp(Cond::Eq, s, five)
                        };
                        assert_eq!(choose(branch, &kept, p), pick(a != 0), "{at}");
                        let bits = |b: &mut Words, p: Value| {
                            let l = load(b, w, p, 0);
                            let k = b.word(y);
                            b.bin(Bin::And, l, k)
                        };
                        assert_eq!(choose(branch, &bits, p), pick(a & y != 0), "{at}");
                        let value = |b: &mut Words, p: Value| load(b, w, p, 0);
                        assert_eq!(choose(branch, &value, p), pick(a != 0), "{at}");
                    }
                    type Make = fn(&mut Words, Value, Value) -> Value;
                    let ops: [(Make, u64, u64); 5] = [
                        (|b, x, y| b.bin(Bin::Xor, x, y), a ^ c, x ^ y),
                        (|b, x, y| b.bin(Bin::And, x, y), a & c, x & y),
                        (|b, x, y| b.bin(Bin::Or, x, y), a | c, x | y),
                        (
                            |b, x, y| b.bin(Bin::Add, x, y),
                            a.wrapping_add(c),
                            x.wrapping_add(y),
                        ),
                        (
                            |b, x, y| b.bin(Bin::Sub, x, y),
                            a.wrapping_sub(c),
                            x.wrapping_sub(y),
                        ),
                    ];
                    for (op, want, full) in ops {
                        // The last use of the address: the result may take
                        // its register.
                        let make = |b: &mut Words, p: Value| {
                            let l = load(b, w, p, 0);
                            let m = load(b, w, p, 8);
                            let r = op(b, l, m);
                            let k = b.word(want);
                            b.cmp(Cond::Eq, r, k)
                        };
                        assert_eq!(choose(true, &make, p), 7, "{at}");
                        // The other operand lives on, leaving the address's
                        // register the only free one.
                        let kept = |b: &mut Words, p: Value| {
                            let l = load(b, 8, p, 0);
                            let m = load(b, 8, p, 8);
                            let r = op(b, l, m);
                            let s = b.bin(Bin::Xor, r, l);
                            let k = b.word(full ^ x);
                            b.cmp(Cond::Eq, s, k)
                        };
                        assert_eq!(choose(true, &kept, p), 7, "{at}");
                        let flags = |b: &mut Words, p: Value| {
                            let l = load(b, w, p, 0);
                            let m = load(b, w, p, 8);
                            op(b, l, m)
                        };
                        assert_eq!(choose(true, &flags, p), pick(want != 0), "{at}");
                    }
                }
                let mut mem = [x, 0];
                let p = mem.as_mut_ptr() as u64;
                let held = |b: &mut Words, p: Value| {
                    let l = load(b, w, p, 0);
                    let n = b.un(Un::Not, l);
                    b.store(1, n, p, 0);
                    let k = b.word(x & low);
                    b.cmp(Cond::Eq, l, k)
                };
                assert_eq!(choose(true, &held, p), 7, "w{w} {x:x} past a store");
                assert_eq!(mem[0] as u8, !(x as u8));
            }
        }
    }
}
