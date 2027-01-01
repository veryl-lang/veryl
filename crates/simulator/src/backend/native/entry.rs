//! The calling convention of generated code, and the ways into it.
//!
//! A function is given four words: the FF and comb bases, the write log and
//! one that depends on its kind. The caller keeps them, and for a cell the
//! bits still to run, in a block at the top of its stack. The function finds
//! the bases in registers as well and leaves them there; it may overwrite
//! every other register, and reads the rest from the block where it needs
//! it.
//!
//! Only the ways in and the calls out, to a `helper_fn`, follow the
//! program's convention.

use crate::backend::FuncPtr;

/// Names the type of generated code the program calls directly: like a
/// `helper_fn`, by the System V convention on x86-64.
macro_rules! entry_type {
    ($(#[$m:meta])* $name:ident: fn $($signature:tt)*) => {
        $(#[$m])*
        #[cfg(target_arch = "x86_64")]
        pub type $name = unsafe extern "sysv64" fn $($signature)*;
        $(#[$m])*
        #[cfg(not(target_arch = "x86_64"))]
        pub type $name = unsafe extern "C" fn $($signature)*;
    };
}

entry_type! {
    /// Calls the function in its last argument with the others.
    Caller: fn(*const u8, *const u8, *mut u8, isize, FuncPtr) -> u64
}
entry_type! {
    /// Runs the cells whose bits are set in the words at its last argument.
    Settle: fn(*const u8, *const u8, *mut u8, isize)
}

/// `dispatcher(table, words, target)` is a `Settle` over the cells of `table`
/// with bits in `words` of the dirty words; the table must outlive
/// it, and `caller(target)` a `Caller`; no bits are left to run after a cell
/// that calls.
pub use super::here::calls::{caller, dispatcher};

/// Byte offsets into the caller's block.
pub const REST: i32 = 0;
pub const LAST_AT: i32 = 8;
pub const LOG_AT: i32 = 16;
pub const FF_AT: i32 = 24;
pub const COMB_AT: i32 = 32;
pub const BLOCK: i32 = 40;

/// Where the block holds the function's `n`th parameter, the bits still to
/// run being the fifth.
pub fn param_at(n: usize) -> i32 {
    [FF_AT, COMB_AT, LOG_AT, LAST_AT, REST][n]
}
