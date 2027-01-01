//! What the interpreter runs: the statements and expressions of `sir` with
//! their operands bound to storage.

use crate::ir::VarOffset;

mod bind;
mod expression;
mod external;
mod statement;

pub use expression::*;
pub use external::*;
pub use statement::*;

/// The storage of an instance of a module.
#[derive(Clone, Copy)]
pub struct Storage {
    pub ff: *mut u8,
    pub ff_len: usize,
    pub comb: *mut u8,
    pub comb_len: usize,
    pub use_4state: bool,
}

impl Storage {
    /// # Safety
    /// `offset` must be in the storage.
    pub unsafe fn at(&self, offset: VarOffset) -> *mut u8 {
        let base = if offset.is_ff() { self.ff } else { self.comb };
        unsafe { base.offset(offset.raw()) }
    }
}
