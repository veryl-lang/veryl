//! A dataflow cell in the word IR: its body, then the marks of the cells
//! reading what it changed.

use super::Func;
use crate::backend::native::build::Words;
use crate::backend::native::wir::{self, Bin, Cond, Edge, Symbol, Value};
use crate::backend::runtime::{CellWatch, MARK_COMPARE_MAX_BYTES, load_pieces, watch_pieces};

/// What a cell calling one class of a template instance runs.
#[derive(Hash)]
pub struct ClassCall {
    pub run: u32,
    /// Later cells calling the same class, which run with this one when they
    /// are dirty by then: `(cell, run)`.
    pub batch: Vec<(u32, u32)>,
}

/// Runs the class. Bits of the cell's own dirty word `own` still to come are
/// in `rest`, its caller having taken them.
fn call_class(b: &mut Words, c: &ClassCall, dirty: Value, rest: Value, own: u32) {
    if !c.batch.is_empty() {
        let runs = b.slot(4 * (c.batch.len() as u32 + 1));
        let runs = b.addr(runs);
        let first = b.word(c.run as u64);
        b.store(4, first, runs, 0);
        let mut n = b.word(1);
        let (one, two) = (b.word(1), b.word(2));
        for &(cell, run) in &c.batch {
            let run = b.word(run as u64);
            let past = b.bin(Bin::Shl, n, two);
            let at = b.bin(Bin::Add, runs, past);
            b.store(4, run, at, 0);
            let mut word = b.load(8, dirty, (cell / 64 * 8) as i32);
            if cell / 64 == own {
                word = b.bin(Bin::Or, word, rest);
            }
            let bit = b.word(cell as u64 % 64);
            let bit = b.bin(Bin::Shr, word, bit);
            let bit = b.bin(Bin::And, bit, one);
            n = b.bin(Bin::Add, n, bit);
        }
        let several = b.cmp(Cond::Ne, n, one);
        let (yes, next) = (b.block(), b.block());
        b.br(several, yes, next);
        b.enter(yes);
        let f = b.symbol(Symbol::HierRunBatch);
        b.call_at(f, &[n, runs], false);
        b.jump(next, &[]);
        b.enter(next);
    }
    b.call(Symbol::HierRun, &[], c.run, false);
}

/// Nonzero when some pair of words differs in the bits of its mask.
pub(super) fn words_differ(b: &mut Words, words: &[(Value, Value, u64)]) -> Value {
    if let [(x, y, u64::MAX)] = *words {
        return b.cmp(Cond::Ne, x, y);
    }
    let mut acc = None;
    for &(x, y, m) in words {
        let mut d = b.bin(Bin::Xor, x, y);
        if m != u64::MAX {
            let m = b.word(m);
            d = b.bin(Bin::And, d, m);
        }
        acc = Some(match acc {
            Some(a) => b.bin(Bin::Or, a, d),
            None => d,
        });
    }
    acc.unwrap_or_else(|| b.word(0))
}

/// Sets the bits of `marks` in the dirty words, those of word `own` in the
/// value it returns.
fn mark(b: &mut Words, dirty: Value, own: u32, mut mine: Value, marks: &[(u32, u64)]) -> Value {
    for &(word, m) in marks {
        if word == own {
            let m = b.word(m);
            mine = b.bin(Bin::Or, mine, m);
            continue;
        }
        set_bits(b, dirty, word, m);
    }
    mine
}

pub(super) fn set_bits(b: &mut Words, dirty: Value, word: u32, m: u64) {
    let off = (word * 8) as i32;
    let v = b.load(8, dirty, off);
    let m = b.word(m);
    let v = b.bin(Bin::Or, v, m);
    b.store(8, v, dirty, off);
}

/// What a cell runs.
pub enum Body {
    /// Every branch merged into values.
    Merged(Box<Func>),
    /// Code like an event's.
    Code(Vec<Func>),
    Class(ClassCall),
}

/// The cell running `body`, which returns the marks of its dirty word `w.own`.
pub fn cell(body: &Body, w: &CellWatch) -> wir::Func {
    let own = w.own;
    let (mut words, args) = Words::new();
    let [ff, comb, _, dirty] = args;
    let rest = match body {
        Body::Class(c) if !c.batch.is_empty() => Some(words.fifth()),
        _ => None,
    };
    let b = &mut words;
    let shadow = w.shadow.filter(|_| !w.always);
    let watched: u32 = w.boundary.iter().map(|&(a, e)| e - a).sum();
    let compare = shadow.is_none() && !w.always && watched <= MARK_COMPARE_MAX_BYTES;
    // The watched values before the body.
    let mut before: Vec<(u32, u32, Value, u64)> = Vec::new();
    if compare {
        for (o, n, m) in watch_pieces(w.boundary) {
            let v = b.load(n, comb, o as i32);
            before.push((o, n, v, m));
        }
    }
    match body {
        Body::Merged(f) => super::emit::emit(f, ff, comb, b),
        Body::Code(parts) => super::event::body(parts, args, b),
        Body::Class(c) => call_class(b, c, dirty, rest.unwrap_or(dirty), own),
    }
    let mut mine = b.word(0);
    if let Some((readers, base)) = shadow {
        let mut at = base;
        for (r, &(from, to)) in w.boundary.iter().enumerate() {
            let here = at;
            at += to - from;
            let marks = readers.get(r).map_or(w.consumers, |v| v.as_slice());
            if marks.is_empty() {
                continue;
            }
            let pieces: Vec<(i32, u32, Value, Value)> = load_pieces(from, to)
                .into_iter()
                .map(|(o, n)| {
                    let s = (here + o - from) as i32;
                    let new = b.load(n, comb, o as i32);
                    let old = b.load(n, dirty, s);
                    (s, n, new, old)
                })
                .collect();
            let words: Vec<(Value, Value, u64)> =
                pieces.iter().map(|p| (p.2, p.3, u64::MAX)).collect();
            let changed = words_differ(b, &words);
            mine = changed_only(b, changed, mine, |b, mine| {
                for &(s, n, new, _) in &pieces {
                    b.store(n, new, dirty, s);
                }
                mark(b, dirty, own, mine, marks)
            });
        }
    } else if !w.consumers.is_empty() {
        if compare {
            let words: Vec<(Value, Value, u64)> = before
                .iter()
                .map(|&(o, n, old, m)| (old, b.load(n, comb, o as i32), m))
                .collect();
            let changed = words_differ(b, &words);
            mine = changed_only(b, changed, mine, |b, mine| {
                mark(b, dirty, own, mine, w.consumers)
            });
        } else {
            mine = mark(b, dirty, own, mine, w.consumers);
        }
    }
    mine = mark(b, dirty, own, mine, w.on_run);
    words.finish(Some(mine))
}

/// Runs `then` where `c` is nonzero, and carries on with the marks it makes
/// of `mine`.
fn changed_only(
    b: &mut Words,
    c: Value,
    mine: Value,
    then: impl FnOnce(&mut Words, Value) -> Value,
) -> Value {
    let (yes, next) = (b.block(), b.block());
    let after = b.param(next);
    let edge = |to, args| Edge { to, args };
    b.br_to(c, edge(yes, vec![]), edge(next, vec![mine]));
    b.enter(yes);
    let made = then(b, mine);
    b.jump(next, &[made]);
    b.enter(next);
    after
}

#[cfg(all(
    test,
    all(
        any(target_os = "linux", target_os = "macos", windows),
        any(target_arch = "x86_64", target_arch = "aarch64")
    )
))]
mod tests {
    use super::super::{Loc, Op};
    use super::*;
    use crate::backend::native::{generate, runs::Runs, wir_tests};

    /// Runs a cell on what `buf` holds and returns its marks.
    fn run(code: Option<&[u8]>, f: &wir::Func, comb: &mut [u8], dirty: &mut [u64]) -> u64 {
        let args = [0, comb.as_mut_ptr() as u64, 0, dirty.as_mut_ptr() as u64];
        let Some(code) = code else {
            // SAFETY: the cell stays within the two buffers.
            return unsafe { wir_tests::eval(f, args) }.unwrap();
        };
        let m = crate::backend::code_memory::alone(code, |_, _| ()).unwrap();
        // SAFETY: a complete function of four words within the two buffers.
        unsafe {
            let [ff, comb, log, dirty] = args;
            let f = crate::backend::FuncPtr::new(m.as_ptr());
            f.call(
                ff as *const u8,
                comb as *const u8,
                log as *mut u8,
                dirty as isize,
            )
        }
    }

    #[test]
    fn a_cell_marks_the_readers_of_what_it_changed() {
        const WORDS: usize = 4;
        let mut x = 0x2545_f491_4f6c_dd1du64;
        let mut below = |n: u32| {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            (x >> 32) as u32 % n
        };
        for _ in 0..3000 {
            // Copies between places holding few distinct values, so that
            // some change nothing.
            let mut f = Func::default();
            for _ in 0..1 + below(4) {
                let nb = 1 << below(4);
                let mut at = || Loc {
                    ff: false,
                    off: nb * below(64 / nb),
                    nb,
                };
                let (from, to) = (at(), at());
                let v = f.read(from, 8 * nb);
                let v = f.mk(Op::And(v, v), 8 * nb);
                f.write(to, v);
            }
            f.finish(&[]);
            let mut boundary = Vec::new();
            let mut o = below(8);
            while o < 60 && boundary.len() < 4 {
                let end = o + 1 + below(12);
                boundary.push((o, end));
                o = end + 1 + below(14);
            }
            let mut marks = |least: u32| -> Vec<(u32, u64)> {
                let n = least + below(3);
                (0..n)
                    .map(|_| (below(WORDS as u32), 1u64 << below(64)))
                    .collect()
            };
            let consumers = marks(0);
            let readers: Vec<_> = boundary.iter().map(|_| marks(0)).collect();
            let on_run = marks(0);
            let shadowed = below(2) == 0;
            let own = below(WORDS as u32);
            let w = CellWatch {
                boundary: &boundary,
                consumers: &consumers,
                always: below(8) == 0,
                shadow: shadowed.then_some((&readers[..], 8 * WORDS as u32)),
                on_run: &on_run,
                own,
            };
            let func = cell(&Body::Merged(Box::new(f)), &w);
            let code = generate(func.clone(), Runs::Unknown).expect("compiles");

            let comb: Vec<u8> = (0..80).map(|_| below(2) as u8).collect();
            let mut dirty: Vec<u64> = (0..WORDS).map(|_| 1 << below(64)).collect();
            let shadow: Vec<u8> = (0..64).map(|_| below(2) as u8).collect();
            dirty.extend(
                shadow
                    .chunks(8)
                    .map(|c| u64::from_le_bytes(c.try_into().unwrap())),
            );

            let results = [None, Some(&code.bytes[..])].map(|code| {
                let (mut comb, mut dirty) = (comb.clone(), dirty.clone());
                let mine = run(code, &func, &mut comb, &mut dirty);
                (comb, dirty, mine)
            });
            let after = &results[0].0;
            let (mut want, mut mine) = (dirty.clone(), 0);
            let mut note = |want: &mut [u64], marks: &[(u32, u64)]| {
                for &(k, m) in marks {
                    if k == own {
                        mine |= m;
                    } else {
                        want[k as usize] |= m;
                    }
                }
            };
            if shadowed && !w.always {
                let mut held = shadow;
                let mut s = 0;
                for (&(a, b), marks) in boundary.iter().zip(&readers) {
                    let (n, new) = ((b - a) as usize, &after[a as usize..b as usize]);
                    let old = &mut held[s..s + n];
                    s += n;
                    if !marks.is_empty() && old != new {
                        old.copy_from_slice(new);
                        note(&mut want, marks);
                    }
                }
                for (k, c) in held.chunks(8).enumerate() {
                    want[WORDS + k] = u64::from_le_bytes(c.try_into().unwrap());
                }
            } else {
                let moved = |&(a, b): &(u32, u32)| {
                    comb[a as usize..b as usize] != after[a as usize..b as usize]
                };
                if w.always || boundary.iter().any(moved) {
                    note(&mut want, &consumers);
                }
            }
            note(&mut want, &on_run);
            for (got, how) in results.iter().zip(["words", "code"]) {
                assert_eq!(&got.0, after, "{how}: comb\n{func}");
                assert_eq!(got.1, want, "{how}: dirty words {boundary:?}\n{func}");
                assert_eq!(got.2, mine, "{how}: own marks {boundary:?}\n{func}");
            }
        }
    }
}
