//! Backend abstraction for the simulator.
//!
//! The native backend turns statements into functions: a cell of the
//! comb ([`cells`]), an event or a run of its statements ([`events`]), a
//! testbench body's run of plain statements.  What it declines is left to the
//! interpreter.

#[cfg(not(target_family = "wasm"))]
mod cache_dir;
#[cfg(not(target_family = "wasm"))]
pub mod cell_locals;
#[cfg(not(target_family = "wasm"))]
pub(crate) mod cell_swap;
pub(crate) mod cells;
#[cfg(not(target_family = "wasm"))]
pub mod code_cache;
#[cfg(not(target_family = "wasm"))]
mod code_memory;
pub mod compiler;
#[cfg(not(target_family = "wasm"))]
pub mod events;
#[cfg(not(target_family = "wasm"))]
pub mod lir;
#[cfg(not(target_family = "wasm"))]
pub mod native;
#[cfg(not(target_family = "wasm"))]
pub(crate) mod runtime;
#[cfg(not(target_family = "wasm"))]
pub mod shared_events;

pub use compiler::Compiler;

/// The function of an event, or of a run of its statements.
pub trait CompiledEvent: Send + Sync {
    /// Runs it on the buffers its statements address.  It marks the readers of
    /// what it changes in the dirty words `log` names, and nothing where that
    /// is null.
    fn run(&self, ff: *const u8, comb: *mut u8, log: *mut u8);

    /// Whether it was built to mark.
    fn marks(&self) -> bool;

    /// The same event setting `marks` instead of its own: one that counts the
    /// runs of its blocks when `counts`, else one laid out by what this one
    /// counted, if it did.
    #[cfg(not(target_family = "wasm"))]
    fn remarked(
        &self,
        marks: &(crate::marks::StoreMarks, u128),
        counts: bool,
    ) -> Option<std::sync::Arc<dyn CompiledEvent>>;
}

/// Where a compiled function is. Its calling convention is the generated
/// code's own (see `native::entry`).
#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(transparent)]
pub struct FuncPtr(*const u8);

// SAFETY: code never changes once a pointer to it is made.
unsafe impl Send for FuncPtr {}
unsafe impl Sync for FuncPtr {}

impl FuncPtr {
    /// Stands where there is no function to call.
    pub(crate) const NONE: FuncPtr = FuncPtr(std::ptr::null());

    #[cfg(not(target_family = "wasm"))]
    pub(crate) fn new(at: *const u8) -> FuncPtr {
        FuncPtr(at)
    }

    pub(crate) fn addr(self) -> usize {
        self.0 as usize
    }

    /// Runs the function on its buffers and log. `last` is, for a cell, the
    /// address of the dirty words, and the marks of its own come back; for
    /// statements of a testbench, how many bytes `ff` is from the storage it was compiled for;
    /// for a body instances share, the number of one.
    ///
    /// # Safety
    /// The function must still be there, and these be what it was compiled
    /// for.
    // On its own it would save every register around each call.
    #[inline(always)]
    pub unsafe fn call(self, ff: *const u8, comb: *const u8, log: *mut u8, last: isize) -> u64 {
        debug_assert!(self != FuncPtr::NONE, "called where there is no function");
        #[cfg(target_family = "wasm")]
        unreachable!("no code is generated here: {ff:?} {comb:?} {log:?} {last}");
        // SAFETY: the caller's contract.
        #[cfg(not(target_family = "wasm"))]
        unsafe {
            runtime::caller()(ff, comb, log, last, self)
        }
    }
}
