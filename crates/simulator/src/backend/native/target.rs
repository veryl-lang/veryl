//! What the shared passes ask about the machine they compile for.

/// An integer register, by its number in the instruction set.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash, PartialOrd, Ord)]
pub struct R(pub u8);

/// A vector register.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct X(pub u8);

/// An operand size.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum W {
    B1,
    B2,
    B4,
    B8,
}

/// The operand size for `n` bytes.
pub fn size(n: u8) -> W {
    match n {
        1 => W::B1,
        2 => W::B2,
        4 => W::B4,
        _ => W::B8,
    }
}

/// The instruction sets there is an emitter for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Isa {
    X64,
    A64,
}

/// The registers of a machine under one of its calling conventions.
#[derive(Debug)]
pub struct Target {
    pub isa: Isa,
    /// Registers to hand out in a function called through the platform's
    /// ABI, in order of preference.
    pub alloc: &'static [R],
    /// The same in a cell, which pays only for its `bases`.
    pub alloc_cell: &'static [R],
    /// One more in a function that calls nothing, handed out after the
    /// first of `callee_saved`.
    pub frame: Option<R>,
    /// Of the registers handed out, those a call may overwrite and those it
    /// leaves alone.
    pub caller_saved: &'static [R],
    pub callee_saved: &'static [R],
    /// The first vector register a call leaves alone, with all above it.
    pub kept_vectors: u8,
    /// Where the first integer arguments arrive.
    pub args: &'static [R],
    /// Bytes a caller leaves free below the arguments on the stack.
    pub shadow: i32,
    /// Bytes below the stack pointer that nothing else writes.
    pub red_zone: i32,
    /// The stack grows only by the page next to it, so a large frame has to
    /// touch its pages in order.
    pub probe: bool,
    /// Where a cell finds its FF and comb bases, and leaves them.
    pub bases: [R; 2],
}
