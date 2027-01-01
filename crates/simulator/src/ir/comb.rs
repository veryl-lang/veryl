//! The comb logic of a module: put in order, cleaned up and laid out.

pub(crate) mod build;
pub(crate) mod cache;
pub(crate) mod layout;
pub(crate) mod order;
pub(crate) mod ordered;
#[cfg(not(target_family = "wasm"))]
pub(crate) mod patch;
