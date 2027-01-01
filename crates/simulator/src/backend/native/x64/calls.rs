//! The ways into generated code (see `entry`).

use super::super::entry::{BLOCK, COMB_AT, FF_AT, LAST_AT, LOG_AT, REST};
use super::*;
use crate::backend::FuncPtr;
use std::ops::Range;

/// Saves what the program's convention has a function keep, no vector
/// register being among it, and fills the block from the first four
/// arguments.
fn enter(a: &mut Asm, t: &Target) {
    a.push(RBP);
    for &r in t.callee_saved {
        a.push(r);
    }
    a.alu_ri(Alu::Sub, true, RSP, BLOCK);
    for (at, &r) in [FF_AT, COMB_AT, LOG_AT, LAST_AT].into_iter().zip(t.args) {
        a.store(W::B8, Mem::new(RSP, at), r);
    }
    debug_assert_eq!(t.bases[..], t.args[..2]);
}

fn leave(a: &mut Asm, t: &Target) {
    if super::vectors() {
        a.vzeroupper();
    }
    a.alu_ri(Alu::Add, true, RSP, BLOCK);
    for &r in t.callee_saved.iter().rev() {
        a.pop(r);
    }
    a.pop(RBP);
    a.ret();
}

/// The settle loop over `table`, one entry per cell, which must outlive it.
/// Each dirty word is taken and cleared as a whole, since a cell marks only
/// later cells: those of its own word it returns, the others are in words
/// still to come.
pub fn dispatcher(table: &[FuncPtr], words: Range<usize>, t: &Target) -> Option<Vec<u8>> {
    let mut a = Asm::default();
    let (word, ptrs, index) = (RDX, R10, RCX);
    enter(&mut a, t);
    a.load(W::B8, R11, Mem::new(RSP, LAST_AT));
    for w in words {
        let at = Mem::new(R11, i32::try_from(w * 8).ok()?);
        let (run, next) = (a.new_label(), a.new_label());
        a.alu_mi(Alu::Cmp, W::B8, at, 0);
        a.jcc(Cc::E, next);
        a.load(W::B8, RESULT, at);
        a.store_imm(W::B8, at, 0);
        a.bind(run);
        // Of a word that is not zero, a processor without `tzcnt` finds the
        // same: it reads the instruction as `bsf`.
        a.tzcnt(index, RESULT);
        if counts() {
            a.blsr(word, RESULT);
        } else {
            a.mov_rr(W::B8, word, RESULT);
            a.alu_ri(Alu::Sub, true, word, 1);
            a.alu_rr(Alu::And, true, word, RESULT);
        }
        a.store(W::B8, Mem::new(RSP, REST), word);
        a.mov_ri(ptrs, table[w * 64..].as_ptr() as u64);
        a.call_m(Mem {
            base: ptrs,
            index: Some((index, 8)),
            disp: 0,
        });
        a.alu_rm(Alu::Or, true, RESULT, Mem::new(RSP, REST));
        a.jcc(Cc::Ne, run);
        a.load(W::B8, R11, Mem::new(RSP, LAST_AT));
        a.bind(next);
    }
    leave(&mut a, t);
    a.finish().ok()
}

/// Calls the function in its fifth argument with the first four.
pub fn caller(t: &Target) -> Vec<u8> {
    let mut a = Asm::default();
    enter(&mut a, t);
    a.store_imm(W::B8, Mem::new(RSP, REST), 0);
    a.call_r(t.args[4]);
    leave(&mut a, t);
    a.finish().expect("no labels")
}

/// Words `checker` reports.
#[cfg(all(test, target_arch = "x86_64"))]
pub const KEPT: usize = MUST_KEEP.len();

/// What a kept register is given before the call.
#[cfg(all(test, target_arch = "x86_64"))]
fn sentinel(k: usize) -> u64 {
    0x9e37_79b9_7f4a_7c15u64.wrapping_mul(k as u64 + 1)
}

/// The registers the System V convention has a function keep, without asking
/// the table under test.
#[cfg(all(test, target_arch = "x86_64"))]
const MUST_KEEP: [R; 6] = [RBX, RBP, R12, R13, R14, R15];

/// What `checker` reports of a function that keeps its side.
#[cfg(all(test, target_arch = "x86_64"))]
pub fn sentinels(_: &Target) -> [u64; KEPT] {
    std::array::from_fn(sentinel)
}

/// `fn(f, args, kept)`: `f` of the five words at `args`, with every register
/// it must keep holding a sentinel, and what those hold afterwards.
#[cfg(all(test, target_arch = "x86_64"))]
pub fn checker(t: &Target) -> Vec<u8> {
    let kept = || MUST_KEEP.into_iter().enumerate();
    let word = |k: usize| 8 * k as i32;
    let mut a = Asm::default();
    kept().for_each(|(_, r)| a.push(r));
    a.alu_ri(Alu::Sub, true, RSP, 8);
    a.store(W::B8, Mem::new(RSP, 0), RDX);
    a.mov_rr(W::B8, R11, RDI);
    a.mov_rr(W::B8, R10, RSI);
    for (k, &r) in t.args[..5].iter().enumerate() {
        a.load(W::B8, r, Mem::new(R10, word(k)));
    }
    for (k, r) in kept() {
        a.mov_ri(r, sentinel(k));
    }
    a.call_r(R11);
    a.load(W::B8, R10, Mem::new(RSP, 0));
    for (k, r) in kept() {
        a.store(W::B8, Mem::new(R10, word(k)), r);
    }
    a.alu_ri(Alu::Add, true, RSP, 8);
    MUST_KEEP.into_iter().rev().for_each(|r| a.pop(r));
    a.ret();
    a.finish().expect("no labels")
}

/// What `hostile` computes.
#[cfg(all(test, target_arch = "x86_64"))]
pub extern "sysv64" fn mix(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64) -> u64 {
    let step = |x: u64, y| x.wrapping_mul(31) ^ y;
    [b, c, d, e, f].into_iter().fold(a, step)
}

/// `mix` as a callee that overwrites whatever it may.
#[cfg(all(test, target_arch = "x86_64"))]
pub fn hostile(t: &Target) -> Vec<u8> {
    let mut a = Asm::default();
    a.mov_rr(W::B8, RAX, t.args[0]);
    for &r in &t.args[1..6] {
        a.imul_rri(true, RAX, RAX, 31);
        a.alu_rr(Alu::Xor, true, RAX, r);
    }
    a.mov_ri(R11, 0xdead_beef_dead_beef);
    for &r in t.caller_saved.iter().chain(t.args).chain(&[R10]) {
        if r != RAX {
            a.mov_rr(W::B8, r, R11);
        }
    }
    (0..16).for_each(|x| a.vmovq(X(x), R11));
    // Everything below its frame.
    for k in -16..0 {
        a.store(W::B8, Mem::new(RSP, 8 * k), R11);
    }
    a.ret();
    a.finish().expect("no labels")
}
