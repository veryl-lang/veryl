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

impl W {
    pub fn bytes(self) -> i32 {
        1 << self as i32
    }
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

/// The registers of a machine, and what its platform does with them.
#[derive(Debug)]
pub struct Target {
    /// Registers to hand out, in order of preference: the `bases` cost a
    /// function that overwrites them, the others nothing.
    pub alloc: &'static [R],
    /// One more in a function that calls nothing, handed out after the
    /// first of `callee_saved`.
    pub frame: Option<R>,
    /// Of the registers handed out, those a call out may overwrite and those
    /// it leaves alone.
    pub caller_saved: &'static [R],
    pub callee_saved: &'static [R],
    /// Where a call out puts its arguments, and an entry finds them.
    pub args: &'static [R],
    /// Bytes below the stack pointer that nothing else writes.
    pub red_zone: i32,
    /// The stack grows only by the page next to it, so a large frame has to
    /// touch its pages in order.
    pub probe: bool,
    /// Where a function finds its FF and comb bases, and leaves them.
    pub bases: [R; 2],
    /// Where they do best across a call.
    pub keep_bases: Option<[R; 2]>,
}
