//! AArch64.
//!
//! The allocator never sees X15 and X16, which carry what has no register
//! from one instruction to the next, nor X17, where addresses out of an
//! instruction's reach are made. X18 is the platform's.

mod anchor;
mod asm;
pub mod calls;
mod emit;

use super::*;
use asm::*;
pub use emit::emit;

const RESULT: R = R(0);
const S1: R = R(16);
const S2: R = R(15);
const AT: R = R(17);

macro_rules! regs {
    ($($n:literal)*) => { &[$(R($n)),*] };
}

static AAPCS: Target = Target {
    isa: Isa::A64,
    alloc: regs!(8 9 10 11 12 13 14 7 6 5 4 3 2 1 0 21 22 23 24 25 26 27 28 19 20),
    alloc_cell: regs!(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 21 22 23 24 25 26 27 28 20 19),
    frame: Some(FP),
    caller_saved: regs!(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14),
    callee_saved: regs!(21 22 23 24 25 26 27 28 19 20),
    // Nothing here holds a value in one across an instruction.
    kept_vectors: 32,
    args: regs!(0 1 2 3 4 5 6 7),
    shadow: 0,
    red_zone: 0,
    probe: false,
    bases: [R(19), R(20)],
};

/// Apple has X29 address a frame record at all times.
static APPLE: Target = Target {
    frame: None,
    ..AAPCS
};

/// Windows walks the stack by the frame records X29 leads to.
static WINDOWS: Target = Target {
    frame: None,
    probe: true,
    ..AAPCS
};

/// The conventions to try here. Windows ends the process where a large frame
/// is not touched page by page, so there the others cannot be.
#[cfg(all(test, target_arch = "aarch64", not(windows)))]
pub static TARGETS: &[&Target] = &[&AAPCS, &APPLE, &WINDOWS];
#[cfg(all(test, target_arch = "aarch64", windows))]
pub static TARGETS: &[&Target] = &[&WINDOWS];

pub fn host() -> &'static Target {
    if cfg!(target_os = "macos") {
        &APPLE
    } else if cfg!(windows) {
        &WINDOWS
    } else {
        &AAPCS
    }
}

/// Whether this process can run what is emitted here.
pub fn supported() -> bool {
    cfg!(all(
        target_arch = "aarch64",
        any(target_os = "linux", target_os = "macos", windows)
    ))
}

impl Compiler<'_> {
    pub(super) fn check_a64(&self, i: Inst) -> Result<(), String> {
        match self.f.op(i) {
            Op::Other(why) => Err(why.clone()),
            Op::Un(Un::Ctz, _) if self.f.ty(self.f.result(i)) != Ty::I64 => {
                Err("narrow ctz".into())
            }
            // Platforms differ in how they lay arguments out on the stack.
            Op::Call(all) if all.len() > 1 + self.target.args.len() => {
                Err("arguments on the stack".into())
            }
            _ => Ok(()),
        }
    }

    /// Whether a return is no more than that.
    fn returns_at_once(&self) -> bool {
        self.frame_bytes == 0 && self.restore.is_empty()
    }

    /// The frame, all of it addressed from the stack pointer, which stays
    /// where the prologue puts it: from the bottom the saved registers, the
    /// cells for what lives across a call (`saves` at most), the spill slots
    /// and the stack slots. Past it is the block of a cell's caller.
    pub(super) fn frame_a64(&mut self, saves: i32) -> Result<(), String> {
        let kept = self.used_callee.len() as i32 + !self.leaf as i32;
        self.saves_at = 8 * kept;
        let spills = self.saves_at + 8 * saves;
        let mut top = spills + 8 * self.spill_slots;
        for (k, &(size, align)) in self.f.slots.iter().enumerate() {
            let align = 1i32 << align.max(3);
            if align > 16 {
                return Err("a slot aligned past the stack".into());
            }
            top = (top + align - 1) / align * align;
            self.stack_slot_off.insert(Slot(k as u32), top);
            top += size as i32;
        }
        top = (top + 15) / 16 * 16;
        if top >= 1 << 24 {
            return Err("a frame of 16 MB".into());
        }
        self.frame_bytes = top;
        for l in self.loc.values_mut() {
            if let Loc::Stack(s) = l
                && *s < HOME_SLOTS
            {
                *s = match *s - PARAM_SLOTS {
                    at if at >= 0 => top + at,
                    _ => spills + 8 * *s,
                };
            }
        }
        Ok(())
    }
}
