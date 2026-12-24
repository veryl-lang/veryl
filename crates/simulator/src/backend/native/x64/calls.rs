//! The code of `cell`'s convention.

use super::super::cell::{BLOCK, COMB_AT, DIRTY_AT, FF_AT, LOG_AT, REST};
use super::*;
use crate::FuncPtr;

/// The vector registers of the outer caller's that a cell may overwrite.
fn vectors(t: &Target) -> impl Iterator<Item = (X, Mem)> + use<> {
    let first = if pack::enabled() { t.kept_vectors } else { 16 };
    (first..16).map(move |x| (X(x), Mem::new(RSP, BLOCK + 16 * (x - first) as i32)))
}

/// The bytes of the stack below the saved registers.
fn room(t: &Target) -> i32 {
    BLOCK + 16 * vectors(t).count() as i32
}

/// Saves what the outer ABI preserves and fills the block from its first
/// four argument registers.
fn enter(a: &mut Asm, t: &Target) {
    a.push(RBP);
    for &r in t.callee_saved {
        a.push(r);
    }
    a.alu_ri(Alu::Sub, true, RSP, room(t));
    for (x, m) in vectors(t) {
        a.vmovdqu_store(false, m, x);
    }
    for (at, &r) in [FF_AT, COMB_AT, LOG_AT, DIRTY_AT].into_iter().zip(t.args) {
        a.store(W::B8, Mem::new(RSP, at), r);
    }
    for (base, &r) in t.bases.into_iter().zip(t.args) {
        a.mov_rr(W::B8, base, r);
    }
}

fn leave(a: &mut Asm, t: &Target) {
    if pack::enabled() {
        a.vzeroupper();
    }
    for (x, m) in vectors(t) {
        a.vmovdqu_load(false, x, m);
    }
    a.alu_ri(Alu::Add, true, RSP, room(t));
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
pub fn dispatcher(table: &[FuncPtr], t: &Target) -> Option<Vec<u8>> {
    let mut a = Asm::default();
    let (word, ptrs, index) = (RDX, R10, RCX);
    enter(&mut a, t);
    a.load(W::B8, R11, Mem::new(RSP, DIRTY_AT));
    for w in 0..table.len().div_ceil(64) {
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
        a.load(W::B8, R11, Mem::new(RSP, DIRTY_AT));
        a.bind(next);
    }
    leave(&mut a, t);
    a.finish().ok()
}

/// Calls the cell in its fifth argument with the first four.
pub fn caller(t: &Target) -> Vec<u8> {
    let mut a = Asm::default();
    enter(&mut a, t);
    match t.args.get(4) {
        Some(&r) => a.call_r(r),
        None => {
            // Past the saved registers, RBP and the return address.
            let above = room(t) + 8 * t.callee_saved.len() as i32 + 16;
            a.call_m(Mem::new(RSP, above + t.shadow));
        }
    }
    leave(&mut a, t);
    a.finish().expect("no labels")
}

/// A cell running `f`, which follows the outer ABI.
pub fn adapter(f: *const u8, t: &Target) -> Vec<u8> {
    let mut a = Asm::default();
    // The return address and this keep the stack aligned.
    let room = t.shadow + 8;
    let at = |o: i32| Mem::new(RSP, room + 8 + o);
    a.alu_ri(Alu::Sub, true, RSP, room);
    for (o, &r) in [FF_AT, COMB_AT, LOG_AT, DIRTY_AT].into_iter().zip(t.args) {
        if !t.bases.contains(&r) {
            a.load(W::B8, r, at(o));
        }
    }
    a.mov_ri(RAX, f as u64);
    a.call_r(RAX);
    for (o, r) in [FF_AT, COMB_AT].into_iter().zip(t.bases) {
        if !t.callee_saved.contains(&r) {
            a.load(W::B8, r, at(o));
        }
    }
    a.alu_ri(Alu::Add, true, RSP, room);
    a.ret();
    a.finish().expect("no labels")
}

/// Words `checker` reports.
#[cfg(all(test, target_arch = "x86_64"))]
pub const KEPT: usize = 40;

/// What a kept register is given before the call.
#[cfg(all(test, target_arch = "x86_64"))]
fn sentinel(k: usize) -> u64 {
    0x9e37_79b9_7f4a_7c15u64.wrapping_mul(k as u64 + 1)
}

/// The registers the platform has a function leave as they were, without
/// asking the table under test.
#[cfg(all(test, target_arch = "x86_64"))]
fn must_keep(t: &Target) -> impl Iterator<Item = R> {
    let win64: &[R] = if t.shadow > 0 { &[RDI, RSI] } else { &[] };
    [RBX, RBP, R12, R13, R14, R15]
        .into_iter()
        .chain(win64.iter().copied())
}

/// What `checker` reports of a function that keeps its side.
#[cfg(all(test, target_arch = "x86_64"))]
pub fn sentinels(t: &Target) -> [u64; KEPT] {
    let ints = must_keep(t).count();
    let vectors = 8..8 + 2 * (16 - t.kept_vectors as usize);
    std::array::from_fn(|k| match k < ints || vectors.contains(&k) {
        true => sentinel(k),
        false => 0,
    })
}

/// `fn(f, args, kept)`: `f` of the five words at `args`, called as `t` says
/// with every register it must keep holding a sentinel, and what those
/// hold afterwards.
#[cfg(all(test, target_arch = "x86_64"))]
pub fn checker(t: &Target) -> Vec<u8> {
    let own = [RBP, RBX, R12, R13, R14, R15];
    let ints = || must_keep(t).enumerate();
    let vectors = || (t.kept_vectors..16).map(|x| (x, 8 + 2 * (x - t.kept_vectors) as usize));
    let word = |k: usize| 8 * k as i32;
    let mut a = Asm::default();
    own.iter().for_each(|&r| a.push(r));
    a.alu_ri(Alu::Sub, true, RSP, 72);
    a.store(W::B8, Mem::new(RSP, 64), RDX);
    a.mov_rr(W::B8, R11, RDI);
    a.mov_rr(W::B8, R10, RSI);
    for (x, k) in vectors() {
        a.mov_ri(RAX, sentinel(k));
        a.vmovq(X(x), RAX);
        a.mov_ri(RAX, sentinel(k + 1));
        a.vpinsrq_high(X(x), X(x), RAX);
    }
    for k in 0..5 {
        match t.args.get(k) {
            Some(&r) => a.load(W::B8, r, Mem::new(R10, word(k))),
            None => {
                a.load(W::B8, RAX, Mem::new(R10, word(k)));
                a.store(W::B8, Mem::new(RSP, t.shadow + word(k - t.args.len())), RAX);
            }
        }
    }
    for (k, r) in ints() {
        a.mov_ri(r, sentinel(k));
    }
    a.call_r(R11);
    a.load(W::B8, R10, Mem::new(RSP, 64));
    for (k, r) in ints() {
        a.store(W::B8, Mem::new(R10, word(k)), r);
    }
    for (x, k) in vectors() {
        a.vmovdqu_store(false, Mem::new(R10, word(k)), X(x));
    }
    a.alu_ri(Alu::Add, true, RSP, 72);
    own.iter().rev().for_each(|&r| a.pop(r));
    a.ret();
    a.finish().expect("no labels")
}

/// What `hostile` computes.
#[cfg(all(test, target_arch = "x86_64"))]
pub extern "C" fn mix(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64) -> u64 {
    let step = |x: u64, y| x.wrapping_mul(31) ^ y;
    [b, c, d, e, f].into_iter().fold(a, step)
}

/// `mix` as a callee of `t` that overwrites whatever it may.
#[cfg(all(test, target_arch = "x86_64"))]
pub fn hostile(t: &Target) -> Vec<u8> {
    let mut a = Asm::default();
    a.mov_rr(W::B8, RAX, t.args[0]);
    for k in 1..6 {
        a.imul_rri(true, RAX, RAX, 31);
        match t.args.get(k) {
            Some(&r) => a.alu_rr(Alu::Xor, true, RAX, r),
            None => {
                let at = 8 + t.shadow + 8 * (k - t.args.len()) as i32;
                a.alu_rm(Alu::Xor, true, RAX, Mem::new(RSP, at));
            }
        }
    }
    a.mov_ri(R11, 0xdead_beef_dead_beef);
    for &r in t.caller_saved.iter().chain(t.args).chain(&[R10]) {
        if r != RAX {
            a.mov_rr(W::B8, r, R11);
        }
    }
    (0..t.kept_vectors).for_each(|x| a.vmovq(X(x), R11));
    // All but the return address.
    for k in (-16..=t.shadow / 8).filter(|&k| k != 0) {
        a.store(W::B8, Mem::new(RSP, 8 * k), R11);
    }
    a.ret();
    a.finish().expect("no labels")
}
