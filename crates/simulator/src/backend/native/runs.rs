//! How often each block of a function runs: counted by one version of its
//! code, and what another is laid out by.

use super::wir::{Bin, Block, Func, Op, Symbol, Ty};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

/// What is known of the runs of a function's blocks.
#[derive(Clone, Copy)]
pub enum Runs<'a> {
    Unknown,
    /// The code is to count them.
    Count,
    /// So many of each block, by its number in the function as given.
    Known(&'a [u64]),
}

/// Where code counts its blocks; it must not run without this.
#[derive(Clone, Debug)]
pub struct Counters {
    counts: Arc<[AtomicU64]>,
    flow: Arc<Flow>,
}

impl Counters {
    pub fn address(&self) -> u64 {
        self.counts.as_ptr() as u64
    }

    /// The runs of every block so far, while no thread is in the code.
    pub fn read(&self) -> Vec<u64> {
        let counts = self.counts.iter().map(|n| n.load(Ordering::Relaxed));
        self.flow.all(&counts.collect::<Vec<_>>())
    }
}

impl PartialEq for Counters {
    fn eq(&self, o: &Counters) -> bool {
        Arc::ptr_eq(&self.counts, &o.counts)
    }
}

impl Eq for Counters {}

/// Which blocks count their runs, and how the runs of the others follow.
///
/// Blocks run one after another, so between the end of a block and the start
/// of its successors as many runs come in as go out, and so over all points
/// that share a block; what returns counts as entering again. With those
/// points as nodes and the blocks as edges between them, the runs of the
/// blocks of a spanning tree follow from those of the others.
#[derive(Debug)]
struct Flow {
    /// Where each block starts and ends.
    ends: Vec<[u32; 2]>,
    counter: Vec<Option<u32>>,
}

impl Flow {
    fn new(f: &Func) -> Flow {
        let n = blocks(f);
        let (start, end) = (|b: Block| b.0, |b: Block| n as u32 + b.0);
        let mut points = Sets::new(2 * n);
        for &b in f.blocks() {
            let edges = f.edges_of(b);
            edges.iter().for_each(|e| {
                points.join(end(b), start(e.to));
            });
            if edges.is_empty() {
                points.join(end(b), start(f.entry()));
            }
        }
        let ends: Vec<[u32; 2]> = (0..n as u32)
            .map(|b| [points.of(b), points.of(n as u32 + b)])
            .collect();
        // Blocks likely to run most are the ones not to count.
        let share = shares(f);
        let mut order: Vec<Block> = f.blocks().to_vec();
        order.sort_by(|a, b| share[b.0 as usize].total_cmp(&share[a.0 as usize]));
        let mut tree = Sets::new(2 * n);
        let mut counter = vec![None; n];
        let mut counters = 0..;
        for b in order {
            let [from, to] = ends[b.0 as usize];
            if !tree.join(from, to) {
                counter[b.0 as usize] = counters.next();
            }
        }
        Flow { ends, counter }
    }

    fn counters(&self) -> usize {
        self.counter.iter().flatten().count()
    }

    fn all(&self, counts: &[u64]) -> Vec<u64> {
        let mut runs = vec![0i64; self.ends.len()];
        // Per point: what came in less what went out, and the blocks there
        // yet to be known, as how many and the xor of their numbers.
        let mut points = vec![(0i64, 0u32, 0u32); 2 * self.ends.len()];
        for (b, &[from, to]) in self.ends.iter().enumerate() {
            let known = self.counter[b].map(|c| counts[c as usize] as i64);
            for (at, sign) in [(from, -1), (to, 1)] {
                let p = &mut points[at as usize];
                match known {
                    Some(n) => p.0 += sign * n,
                    None => (p.1, p.2) = (p.1 + 1, p.2 ^ b as u32),
                }
            }
            runs[b] = known.unwrap_or(0);
        }
        let mut leaves: Vec<usize> = (0..points.len()).filter(|&p| points[p].1 == 1).collect();
        while let Some(leaf) = leaves.pop() {
            let (left, 1, b) = points[leaf] else { continue };
            let [from, to] = self.ends[b as usize];
            let n = if from as usize == leaf { left } else { -left };
            runs[b as usize] = n;
            for (at, sign) in [(from, -1), (to, 1)] {
                let p = &mut points[at as usize];
                *p = (p.0 + sign * n, p.1 - 1, p.2 ^ b);
                if p.1 == 1 {
                    leaves.push(at as usize);
                }
            }
        }
        // Runs lost where threads counted at once may leave less than none.
        runs.into_iter().map(|n| n.max(0) as u64).collect()
    }
}

/// The part of the runs of `f` each block has if branches go every way
/// alike, loops left out.
fn shares(f: &Func) -> Vec<f64> {
    let mut share = vec![0.0; blocks(f)];
    share[f.entry().0 as usize] = 1.0;
    for &b in f.blocks() {
        let edges = f.edges_of(b);
        let part = share[b.0 as usize] / edges.len() as f64;
        edges.iter().for_each(|e| share[e.to.0 as usize] += part);
    }
    share
}

/// Disjoint sets of numbers.
struct Sets(Vec<u32>);

impl Sets {
    fn new(n: usize) -> Sets {
        Sets((0..n as u32).collect())
    }

    fn of(&mut self, mut x: u32) -> u32 {
        while self.0[x as usize] != x {
            let up = self.0[self.0[x as usize] as usize];
            self.0[x as usize] = up;
            x = up;
        }
        x
    }

    /// Whether they were apart.
    fn join(&mut self, a: u32, b: u32) -> bool {
        let (a, b) = (self.of(a), self.of(b));
        self.0[a as usize] = b;
        a != b
    }
}

/// Makes the blocks of `f` count their runs. Threads running the code at once
/// may lose some.
pub fn count(f: &mut Func) -> Counters {
    let word = Some(Ty::I64);
    let flow = Flow::new(f);
    for b in f.blocks().to_vec() {
        let Some(c) = flow.counter[b.0 as usize] else {
            continue;
        };
        let base = f.make(Op::Symbol(Symbol::Counters), word, b);
        let (at, off) = (f.result(base), 8 * c as i32);
        let load = Op::Load {
            bytes: 8,
            signed: false,
            base: at,
            off,
        };
        let old = f.make(load, word, b);
        let one = f.make(Op::Const(1), word, b);
        let more = Op::Bin(Bin::Add, f.result(old), f.result(one));
        let new = f.make(more, word, b);
        let store = Op::Store {
            bytes: 8,
            val: f.result(new),
            base: at,
            off,
        };
        let store = f.make(store, None, b);
        let mut insts = vec![base, old, one, new, store];
        insts.extend(f.insts(b));
        f.reorder(b, insts);
    }
    Counters {
        counts: (0..flow.counters()).map(|_| AtomicU64::new(0)).collect(),
        flow: Arc::new(flow),
    }
}

/// One past the highest block number.
fn blocks(f: &Func) -> usize {
    f.blocks()
        .iter()
        .map(|b| b.0 as usize + 1)
        .max()
        .unwrap_or(0)
}

/// Runs no real one need have had: what the code computes must not depend on
/// them.
pub fn made_up(f: &Func, seed: u64) -> Vec<u64> {
    let mut x = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ blocks(f) as u64 | 1;
    let mut draw = || {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        x >> 32
    };
    (0..blocks(f))
        .map(|_| match draw() % 3 {
            0 => 0,
            1 => 1000,
            _ => draw() % 1000,
        })
        .collect()
}

/// The runs of `b`, where they are known.
pub fn of(runs: &[u64], b: Block) -> u64 {
    runs.get(b.0 as usize).copied().unwrap_or(0)
}

#[cfg(all(
    test,
    any(target_os = "linux", target_os = "macos", windows),
    any(target_arch = "x86_64", target_arch = "aarch64")
))]
mod tests {
    use super::super::generate;
    use super::*;
    use crate::backend::native::build::Words;

    /// `comb[1] += comb[0] * 3 * 3 ..` where `ff[0]` is nonzero.
    fn sometimes() -> (Func, Block) {
        let (mut b, [ff, comb, ..]) = Words::new();
        let c = b.load(8, ff, 0);
        let (yes, next) = (b.block(), b.block());
        b.br(c, yes, next);
        b.enter(yes);
        let mut x = b.load(8, comb, 0);
        for _ in 0..8 {
            x = b.imm(Bin::Mul, x, 3);
        }
        let old = b.load(8, comb, 8);
        let x = b.bin(Bin::Add, x, old);
        b.store(8, x, comb, 8);
        b.jump(next, &[]);
        b.enter(next);
        let zero = b.word(0);
        (b.finish(Some(zero)), yes)
    }

    #[test]
    fn a_block_whose_runs_follow_does_not_count() {
        let (f, yes) = sometimes();
        let flow = Flow::new(&f);
        assert_eq!(flow.counters(), 2, "of three blocks");
        let mut counts = vec![10; 2];
        counts[flow.counter[yes.0 as usize].unwrap() as usize] = 3;
        let runs = flow.all(&counts);
        for b in f.blocks() {
            assert_eq!(runs[b.0 as usize], if *b == yes { 3 } else { 10 });
        }
    }

    #[test]
    fn a_branch_stays_only_where_it_can_be_guessed() {
        let (f, yes) = sometimes();
        let code = |runs: Runs| generate(f.clone(), runs).unwrap().bytes;
        let ran = |n| {
            let mut runs = vec![1000; blocks(&f)];
            runs[yes.0 as usize] = n;
            code(Runs::Known(&runs))
        };
        let select = code(Runs::Unknown);
        assert_eq!(ran(500), select);
        assert_ne!(ran(0), select);
        // It runs every time: nothing is wasted either way.
        assert_eq!(ran(1000), select);
    }

    #[test]
    fn an_arm_run_often_is_put_in_place() {
        // A call keeps the arm from being converted.
        let (mut b, [ff, ..]) = Words::new();
        let c = b.load(8, ff, 0);
        let (yes, next) = (b.block(), b.block());
        b.br(c, yes, next);
        b.enter(yes);
        b.call(Symbol::Print, &[ff], 0, false);
        b.jump(next, &[]);
        b.enter(next);
        let zero = b.word(0);
        let f = b.finish(Some(zero));
        let code = |n| {
            let mut runs = vec![300; blocks(&f)];
            runs[yes.0 as usize] = n;
            generate(f.clone(), Runs::Known(&runs)).unwrap().bytes
        };
        let aside = generate(f.clone(), Runs::Unknown).unwrap().bytes;
        assert_eq!(code(100), aside);
        assert_ne!(code(101), aside);
        assert_eq!(code(101), code(300));
    }
}
