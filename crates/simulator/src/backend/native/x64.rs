//! x86-64.
//!
//! The allocator never sees RCX, kept for shift counts, nor R10 and R11,
//! which carry what has no register from one instruction to the next.

mod asm;
pub mod calls;
mod counts;
mod emit;
mod near;
pub mod pack;
mod select;
mod vector;

use super::*;
use crate::switches::Off;
use asm::*;
use emit::Emitter;

const RESULT: R = RAX;
const S1: R = R11;
const S2: R = R10;

/// Where functions find the FF and comb bases.
const FF: R = RDI;
const COMB: R = RSI;

// An address past R12 takes a byte more than past any other.
static SYSV: Target = Target {
    alloc: &[RAX, RDX, R8, R9, RBX, R13, R14, R15, R12, COMB, FF],
    frame: Some(RBP),
    caller_saved: &[RAX, RDX, RSI, RDI, R8, R9],
    callee_saved: &[RBX, R13, R14, R15, R12],
    args: &[RDI, RSI, RDX, RCX, R8, R9],
    red_zone: 128,
    probe: false,
    bases: [FF, COMB],
    keep_bases: Some([R13, RBX]),
};

static WINDOWS: Target = Target {
    red_zone: 0,
    probe: true,
    ..SYSV
};

/// The platforms to try here: Windows needs the pages of a large frame
/// touched.
#[cfg(all(test, target_arch = "x86_64", not(windows)))]
pub static TARGETS: &[&Target] = &[&SYSV, &WINDOWS];
#[cfg(all(test, target_arch = "x86_64", windows))]
pub static TARGETS: &[&Target] = &[&WINDOWS];

pub fn host() -> &'static Target {
    if cfg!(windows) { &WINDOWS } else { &SYSV }
}

/// Whether this process can run what is emitted here.
pub fn supported() -> bool {
    #[cfg(all(
        target_arch = "x86_64",
        any(target_os = "linux", target_os = "macos", windows)
    ))]
    return true;
    #[cfg(not(all(
        target_arch = "x86_64",
        any(target_os = "linux", target_os = "macos", windows)
    )))]
    false
}

/// Whether to do with the instructions every x86-64 processor has.
#[cfg(target_arch = "x86_64")]
fn baseline() -> bool {
    Off::CpuFeatures.on()
}

/// Whether it has the instructions that count and clear bits.
pub fn counts() -> bool {
    #[cfg(target_arch = "x86_64")]
    return !baseline()
        && std::is_x86_feature_detected!("popcnt")
        && std::is_x86_feature_detected!("bmi1");
    #[cfg(not(target_arch = "x86_64"))]
    false
}

/// Whether it has the vector registers `pack` is for.
pub fn vectors() -> bool {
    #[cfg(target_arch = "x86_64")]
    return !baseline() && std::is_x86_feature_detected!("avx2");
    #[cfg(not(target_arch = "x86_64"))]
    false
}

/// What the code depends on besides the instruction set.
pub fn features() -> impl std::hash::Hash {
    (counts(), vectors())
}

/// How much of the code an address takes up.
pub const ADDRESS_BYTES: usize = 8;

/// Writes the address `to` where `code` holds one, at `at`.
pub fn set_address(code: &mut [u8], at: usize, to: u64) {
    code[at..at + 8].copy_from_slice(&to.to_le_bytes());
}

#[derive(Default)]
pub struct Machine {
    /// Stores that update what is there: the operation, and its operand.
    rmw: IdMap<Inst, (Bin, Value)>,
    /// Stores doing the work of a whole group, whose place `addr` holds.
    packs: HashMap<Inst, pack::Pack>,
    /// Instructions reading an operand from memory, and the load of it they
    /// take in.
    folded: IdMap<Inst, Inst>,
    /// The load a select takes one side from in memory.
    arm: IdMap<Inst, Inst>,
    /// The frame is left below the stack pointer.
    red_zone: bool,
}

impl Choices for Machine {
    fn prepare(f: &mut Func) {
        if !counts() {
            counts::run(f);
        }
    }

    fn choose(c: &mut Compiler<Self>) {
        c.fold_updates();
        if vectors() {
            c.pack();
        }
    }

    fn take_loads(c: &mut Compiler<Self>) {
        c.fold_loads();
        c.dce();
    }

    fn refine(c: &mut Compiler<Self>) {
        c.pass_to_stores();
    }

    fn operands(c: &Compiler<Self>, i: Inst) -> Option<Operands> {
        if let Some(p) = c.own.packs.get(&i) {
            return Some(p.uses.iter().copied().collect());
        }
        let &(_, y) = c.own.rmw.get(&i)?;
        let &(base, idx, _) = c.addr.get(&i)?;
        Some([y, base].into_iter().chain(idx).collect())
    }

    fn taken_in(c: &Compiler<Self>, i: Inst, us: &mut Operands) {
        for l in [&c.own.folded, &c.own.arm]
            .into_iter()
            .filter_map(|m| m.get(&i))
        {
            let v = c.f.result(*l);
            us.retain(|u| *u != v);
            match c.addr.get(l) {
                Some(&(base, idx, _)) => {
                    us.push(base);
                    us.extend(idx);
                }
                None => us.extend(c.args(*l)),
            }
        }
    }

    fn stored(c: &Compiler<Self>, i: Inst) -> (i32, bool) {
        match c.own.packs.get(&i) {
            Some(p) => (8 * p.lanes() as i32, false),
            None => (c.f.op(i).width(), !c.own.rmw.contains_key(&i)),
        }
    }

    fn leaves_flags(c: &Compiler<Self>, i: Inst, v: Value) -> bool {
        c.leaves_flags(i, v)
    }

    fn emit(mut c: Compiler<Self>, kept: Kept) -> Result<Assembled, String> {
        c.layout_frame();
        emit::emit(&c, kept)
    }
}

fn alu_of(op: Bin) -> Option<Alu> {
    Some(match op {
        Bin::And => Alu::And,
        Bin::Or => Alu::Or,
        Bin::Xor => Alu::Xor,
        Bin::Add => Alu::Add,
        Bin::Sub => Alu::Sub,
        _ => return None,
    })
}

fn shift_of(op: Bin) -> Shift {
    match op {
        Bin::Shl => Shift::Shl,
        Bin::Shr => Shift::Shr,
        Bin::Rotr => Shift::Ror,
        _ => Shift::Sar,
    }
}
