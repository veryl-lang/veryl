//! x86-64.
//!
//! The allocator never sees RCX, kept for shift counts, nor R10 and R11,
//! which carry what has no register from one instruction to the next.

mod asm;
pub mod calls;
mod emit;
mod select;
mod vector;

use super::*;
use asm::*;
use emit::Emitter;
pub use emit::emit;

const RESULT: R = RAX;
const S1: R = R11;
const S2: R = R10;

/// Where cells find the FF and comb bases.
const FF: R = RDI;
const COMB: R = RSI;

static SYSV: Target = Target {
    isa: Isa::X64,
    alloc: &[RAX, RDX, RSI, RDI, R8, R9, RBX, R12, R13, R14, R15],
    alloc_cell: &[RAX, RDX, R8, R9, RBX, R12, R13, R14, R15, COMB, FF],
    frame: Some(RBP),
    caller_saved: &[RAX, RDX, RSI, RDI, R8, R9],
    callee_saved: &[RBX, R12, R13, R14, R15],
    kept_vectors: 16,
    args: &[RDI, RSI, RDX, RCX, R8, R9],
    shadow: 0,
    red_zone: 128,
    probe: false,
    bases: [FF, COMB],
};

static WIN64: Target = Target {
    isa: Isa::X64,
    alloc: &[RAX, RDX, R8, R9, RBX, RSI, RDI, R12, R13, R14, R15],
    alloc_cell: SYSV.alloc_cell,
    frame: Some(RBP),
    caller_saved: &[RAX, RDX, R8, R9],
    callee_saved: &[RBX, RSI, RDI, R12, R13, R14, R15],
    kept_vectors: 6,
    args: &[RCX, RDX, R8, R9],
    shadow: 32,
    red_zone: 0,
    probe: true,
    bases: [FF, COMB],
};

/// The conventions to try here: Windows needs the pages of a large frame
/// touched, whatever the function is called by.
#[cfg(all(test, target_arch = "x86_64", not(windows)))]
pub static TARGETS: &[&Target] = &[&SYSV, &WIN64];
#[cfg(all(test, target_arch = "x86_64", windows))]
pub static TARGETS: &[&Target] = &[&WIN64];

pub fn host() -> &'static Target {
    if cfg!(windows) { &WIN64 } else { &SYSV }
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
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("VERYL_NATIVE_BASELINE").as_deref() == Ok("1"))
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
