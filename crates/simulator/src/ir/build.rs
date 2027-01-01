//! From the analyzer's IR to a module ready to run: the stages called in
//! turn, their result compiled, and what they leave for the next build.

pub mod built;
pub(crate) mod finish;
pub(crate) mod kept;
pub(crate) mod module;
pub(crate) mod session;
#[cfg(not(target_family = "wasm"))]
pub(crate) mod tb_code;
