//! The code of `cell`'s convention.

use super::super::cell::{BLOCK, COMB_AT, DIRTY_AT, FF_AT, LOG_AT, REST};
use super::*;
use crate::FuncPtr;

/// The block and the registers saved above it.
const ROOM: i32 = (BLOCK + 15) / 16 * 16;

fn saved(t: &Target) -> impl Iterator<Item = (R, R, i32)> {
    let all: Vec<R> = [FP, LR]
        .into_iter()
        .chain(t.callee_saved.iter().copied())
        .collect();
    (0..all.len() / 2).map(move |k| (all[2 * k], all[2 * k + 1], ROOM + 16 * k as i32))
}

fn frame(t: &Target) -> i32 {
    ROOM + 16 * saved(t).count() as i32
}

/// Saves what the outer ABI preserves and fills the block from its first
/// four argument registers.
fn enter(a: &mut Asm, t: &Target) {
    a.add_ri(true, SP, SP, -frame(t));
    for (x, y, at) in saved(t) {
        a.store_pair(x, y, at);
    }
    for (at, &r) in [FF_AT, COMB_AT, LOG_AT, DIRTY_AT].into_iter().zip(t.args) {
        a.store(W::B8, Mem::new(SP, at), r);
    }
    for (base, &r) in t.bases.into_iter().zip(t.args) {
        a.mov(base, r);
    }
}

fn leave(a: &mut Asm, t: &Target) {
    for (x, y, at) in saved(t) {
        a.load_pair(x, y, at);
    }
    a.add_ri(true, SP, SP, frame(t));
    a.ret();
}

/// The settle loop over `table`, one entry per cell, which must outlive it.
/// Each dirty word is taken and cleared as a whole, since a cell marks only
/// later cells: those of its own word it returns, the others are in words
/// still to come.
pub fn dispatcher(table: &[FuncPtr], t: &Target) -> Option<Vec<u8>> {
    let mut a = Asm::default();
    let (words, index, rest) = (R(9), R(10), R(11));
    enter(&mut a, t);
    a.load(W::B8, words, Mem::new(SP, DIRTY_AT));
    for w in 0..table.len().div_ceil(64) {
        let at = i32::try_from(w * 8).ok()?;
        let mut from = Mem::new(words, at);
        if !in_reach(W::B8, at) {
            if at >= 1 << 24 {
                return None;
            }
            a.add_ri(true, AT, words, at);
            from = Mem::new(AT, 0);
        }
        let (run, next) = (a.new_label(), a.new_label());
        let some = |nonzero| If::Word {
            r: RESULT,
            wide: true,
            nonzero,
        };
        a.load(W::B8, RESULT, from);
        a.b_if(some(false), next);
        a.store(W::B8, from, ZR);
        a.bind(run);
        a.un(Un1::Rbit, true, index, RESULT);
        a.un(Un1::Clz, true, index, index);
        a.add_ri(true, rest, RESULT, -1);
        a.alu(Alu::And, true, rest, rest, RESULT);
        a.store(W::B8, Mem::new(SP, REST), rest);
        a.mov_ri(S1, table[w * 64..].as_ptr() as u64);
        a.load_at(S1, S1, index);
        a.blr(S1);
        a.load(W::B8, rest, Mem::new(SP, REST));
        a.alu(Alu::Orr, true, RESULT, RESULT, rest);
        a.b_if(some(true), run);
        a.load(W::B8, words, Mem::new(SP, DIRTY_AT));
        a.bind(next);
    }
    leave(&mut a, t);
    a.finish().ok()
}

/// Calls the cell in its fifth argument with the first four.
pub fn caller(t: &Target) -> Vec<u8> {
    let mut a = Asm::default();
    enter(&mut a, t);
    a.blr(t.args[4]);
    leave(&mut a, t);
    a.finish().expect("no labels")
}

/// A cell running `f`, which follows the outer ABI and so leaves the bases
/// alone.
pub fn adapter(f: *const u8, t: &Target) -> Vec<u8> {
    let mut a = Asm::default();
    a.add_ri(true, SP, SP, -16);
    a.store(W::B8, Mem::new(SP, 0), LR);
    for (o, &r) in [FF_AT, COMB_AT, LOG_AT, DIRTY_AT].into_iter().zip(t.args) {
        a.load(W::B8, r, Mem::new(SP, 16 + o));
    }
    a.mov_ri(S1, f as u64);
    a.blr(S1);
    a.load(W::B8, LR, Mem::new(SP, 0));
    a.add_ri(true, SP, SP, 16);
    a.ret();
    a.finish().expect("no labels")
}

/// Words `checker` reports.
#[cfg(all(test, target_arch = "aarch64"))]
pub const KEPT: usize = 40;

/// What a kept register is given before the call.
#[cfg(all(test, target_arch = "aarch64"))]
fn sentinel(k: usize) -> u64 {
    0x9e37_79b9_7f4a_7c15u64.wrapping_mul(k as u64 + 1)
}

/// The registers the platform has a function leave as they were, without
/// asking the table under test.
#[cfg(all(test, target_arch = "aarch64"))]
fn must_keep(_: &Target) -> impl Iterator<Item = R> {
    (19..30).map(R)
}

/// What `checker` reports of a function that keeps its side.
#[cfg(all(test, target_arch = "aarch64"))]
pub fn sentinels(t: &Target) -> [u64; KEPT] {
    let n = must_keep(t).count();
    std::array::from_fn(|k| if k < n { sentinel(k) } else { 0 })
}

/// `fn(f, args, kept)`: `f` of the five words at `args`, with every register
/// it must keep holding a sentinel, and what those hold afterwards.
#[cfg(all(test, target_arch = "aarch64"))]
pub fn checker(t: &Target) -> Vec<u8> {
    let kept = || must_keep(t).enumerate();
    let own = ROOM + 16 * saved(t).count() as i32;
    let mut a = Asm::default();
    a.add_ri(true, SP, SP, -own);
    for (x, y, at) in saved(t) {
        a.store_pair(x, y, at);
    }
    a.store(W::B8, Mem::new(SP, 0), R(2));
    a.mov(S1, R(0));
    a.mov(S2, R(1));
    for k in 0..5 {
        a.load(W::B8, t.args[k], Mem::new(S2, 8 * k as i32));
    }
    for (k, r) in kept() {
        a.mov_ri(r, sentinel(k));
    }
    a.blr(S1);
    a.load(W::B8, S2, Mem::new(SP, 0));
    for (k, r) in kept() {
        a.store(W::B8, Mem::new(S2, 8 * k as i32), r);
    }
    for (x, y, at) in saved(t) {
        a.load_pair(x, y, at);
    }
    a.add_ri(true, SP, SP, own);
    a.ret();
    a.finish().expect("no labels")
}

/// What `hostile` computes.
#[cfg(all(test, target_arch = "aarch64"))]
pub extern "C" fn mix(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64) -> u64 {
    let step = |x: u64, y| x.wrapping_mul(31) ^ y;
    [b, c, d, e, f].into_iter().fold(a, step)
}

/// `mix` as a callee that overwrites whatever it may.
#[cfg(all(test, target_arch = "aarch64"))]
pub fn hostile(t: &Target) -> Vec<u8> {
    let mut a = Asm::default();
    a.mov_ri(S1, 31);
    for k in 1..6 {
        a.alu(Alu::Mul, true, RESULT, RESULT, S1);
        a.alu(Alu::Eor, true, RESULT, RESULT, t.args[k]);
    }
    for k in (1..18).chain([30]) {
        if k == 30 {
            // The way back, by a register it may overwrite as well.
            a.mov(AT, LR);
        }
        a.mov_ri(R(k), 0xdead_beef_dead_beef);
    }
    a.mov_ri(S1, 0xdead_beef_dead_beef);
    // Everything below its frame.
    for k in 1..32 {
        a.store(W::B8, Mem::new(SP, -8 * k), S1);
    }
    a.br(AT);
    a.finish().expect("no labels")
}
