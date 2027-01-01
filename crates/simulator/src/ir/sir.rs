//! The simulation IR: statements and expressions whose operands are offsets
//! into the storage of a module.  All passes work on it, and compiled code is
//! made from it.

mod expression;
mod external;
mod reads;
mod statement;

pub use expression::*;
pub use external::*;
pub use reads::*;
pub use statement::*;
