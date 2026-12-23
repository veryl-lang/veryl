//! The private calling convention between the settle loop and its cells.
//!
//! The caller keeps the four arguments and the bits still to run in a block
//! at the top of its stack. A cell finds the FF and comb bases in registers
//! as well and leaves them there; it may overwrite every other register, and
//! reads the log and the dirty words from the block where it needs them. It
//! returns the marks of its own dirty word.

use super::target::{Isa, Target};
use super::{a64, x64};
use crate::FuncPtr;

/// The settle loop over `table`, which must outlive it.
pub fn dispatcher(table: &[FuncPtr], t: &Target) -> Option<Vec<u8>> {
    match t.isa {
        Isa::X64 => x64::calls::dispatcher(table, t),
        Isa::A64 => a64::calls::dispatcher(table, t),
    }
}

/// Calls the cell in its fifth argument with the first four.
pub fn caller(t: &Target) -> Vec<u8> {
    match t.isa {
        Isa::X64 => x64::calls::caller(t),
        Isa::A64 => a64::calls::caller(t),
    }
}

/// A cell running `f`, which follows the outer ABI.
pub fn adapter(f: *const u8, t: &Target) -> Vec<u8> {
    match t.isa {
        Isa::X64 => x64::calls::adapter(f, t),
        Isa::A64 => a64::calls::adapter(f, t),
    }
}

/// Byte offsets into the caller's block.
pub const REST: i32 = 0;
pub const DIRTY_AT: i32 = 8;
pub const LOG_AT: i32 = 16;
pub const FF_AT: i32 = 24;
pub const COMB_AT: i32 = 32;
pub const BLOCK: i32 = 40;

/// Where the block holds the function's `n`th parameter.
pub fn param_at(n: usize) -> i32 {
    [FF_AT, COMB_AT, LOG_AT, DIRTY_AT][n]
}
