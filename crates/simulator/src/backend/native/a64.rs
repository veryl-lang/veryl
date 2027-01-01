//! AArch64.
//!
//! The allocator never sees X15 and X16, which carry what has no register
//! from one instruction to the next, nor X17, where addresses out of an
//! instruction's reach are made. X18 is the platform's.

mod anchor;
mod asm;
pub mod calls;
mod emit;
mod join;

use super::*;
use asm::*;
use join::Join;

const RESULT: R = R(0);
const S1: R = R(16);
const S2: R = R(15);
const AT: R = R(17);

macro_rules! regs {
    ($($n:literal)*) => { &[$(R($n)),*] };
}

static AAPCS: Target = Target {
    alloc: regs!(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 21 22 23 24 25 26 27 28 20 19),
    frame: Some(FP),
    caller_saved: regs!(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14),
    callee_saved: regs!(21 22 23 24 25 26 27 28 19 20),
    args: regs!(0 1 2 3 4 5 6 7),
    red_zone: 0,
    probe: false,
    bases: [R(19), R(20)],
    keep_bases: None,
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

/// The platforms to try here. Windows ends the process where a large frame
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

/// What the code depends on besides the instruction set: nothing.
pub fn features() -> impl std::hash::Hash {}

/// How much of the code an address takes up.
pub const ADDRESS_BYTES: usize = 16;

/// Writes the address `to` where `code` holds one, at `at`: in the four
/// instructions that make it.
pub fn set_address(code: &mut [u8], at: usize, to: u64) {
    for k in 0..4 {
        let w = &mut code[at + 4 * k..][..4];
        let old = u32::from_le_bytes([w[0], w[1], w[2], w[3]]) & !(0xffff << 5);
        let half = (to >> (16 * k)) as u16 as u32;
        w.copy_from_slice(&(old | half << 5).to_le_bytes());
    }
}

#[derive(Default)]
pub struct Machine {
    /// Instructions doing the work of what makes their operands as well.
    joins: IdMap<Inst, Join>,
    /// By how many bits an access shifts its index.
    scale: IdMap<Inst, u32>,
    /// The value an access out of its base's reach goes by instead, and how
    /// far past the base that is.
    anchor: IdMap<Inst, (Value, i32)>,
    /// Where the frame keeps registers over a call.
    saves_at: i32,
}

impl Choices for Machine {
    fn join(c: &mut Compiler<Self>) {
        c.join();
        c.dce();
    }

    fn share_addresses(c: &mut Compiler<Self>) -> Option<Func> {
        c.make_anchors()
    }

    fn operands(c: &Compiler<Self>, i: Inst) -> Option<Operands> {
        if let Some(a) = c.own.anchor.get(&i) {
            let mut v = c.access_uses(i)?;
            v.push(a.0);
            return Some(v);
        }
        c.own.joins.get(&i).map(|j| j.operands())
    }

    fn emit(mut c: Compiler<Self>, kept: Kept) -> Result<Assembled, String> {
        let most = kept.values().map(Vec::len).max();
        c.layout_frame(most.unwrap_or(0) as i32)?;
        emit::emit(&c, kept)
    }
}

impl Compiler<'_, Machine> {
    /// Whether a return is no more than that.
    fn returns_at_once(&self) -> bool {
        self.frame_bytes == 0 && self.restore.is_empty()
    }

    /// The frame, all of it addressed from the stack pointer, which stays
    /// where the prologue puts it: from the bottom the way back, the
    /// cells for what lives across a call (`saves` at most), the spill slots
    /// and the stack slots. Past it is the caller's block.
    fn layout_frame(&mut self, saves: i32) -> Result<(), String> {
        let kept = !self.leaf as i32;
        self.own.saves_at = 8 * kept;
        let spills = self.own.saves_at + 8 * saves;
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
        // The caller's block past it is reached by additions of 24 bits too.
        if top >= (1 << 24) - 4096 {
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
