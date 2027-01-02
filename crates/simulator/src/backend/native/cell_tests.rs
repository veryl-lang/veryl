//! Cells of every shape run back to back by the settle loop, so one that
//! loses a register or a slot of the shared block breaks the next.

use super::here::TARGETS;
use super::runs::{Runs, made_up};
use super::wir::{Bin, Cond, Edge, Func, Op, Ty, Un, Value};
use super::wir_tests::{Checked, eval};
use super::{Target, entry, generate, generate_for};
use crate::backend::FuncPtr;
use crate::backend::native::build::Words;

crate::helper::helper_fn! {
fn scramble(x: u64) -> u64 {
    std::hint::black_box((0..12u64).fold(x, |a, k| a.rotate_left(7) ^ k.wrapping_mul(a | 1)))
}
}

fn exec(code: &[u8]) -> (*const u8, memmap2::Mmap) {
    let m = crate::backend::code_memory::alone(code, |_, _| ()).unwrap();
    (m.as_ptr(), m)
}

/// `comb[k] = sum over n of (comb[k - 1] + ff[n]) * (n + 1)`, the terms all
/// live at once and hashed by a helper when `call`; then `log[k] = comb[k]`,
/// a bit in the second dirty word, and the next cell's bit returned.
fn cell_func(k: usize, terms: i32, call: bool, last: bool) -> Func {
    let (mut b, [ff, comb, log, dirty]) = Words::new();
    let at = 8 * k as i32;
    let prev = b.load(8, comb, at);
    let mut live = Vec::new();
    for n in 0..terms {
        let x = b.load(8, ff, 8 * n);
        let x = b.bin(Bin::Add, x, prev);
        live.push(b.imm(Bin::Mul, x, n as u64 + 1));
    }
    if call {
        let f = b.word(scramble as *const () as u64);
        live.extend(b.call_at(f, &[prev], true));
    }
    let mut sum = live.pop().unwrap();
    while let Some(v) = live.pop() {
        sum = b.bin(Bin::Add, sum, v);
    }
    b.store(8, sum, comb, at + 8);
    b.store(8, sum, log, at);
    let w = b.load(8, dirty, 8);
    let w = b.imm(Bin::Or, w, 1 << (k % 60));
    b.store(8, w, dirty, 8);
    let own = b.word(if last { 0 } else { 2 << k });
    b.finish(Some(own))
}

#[test]
fn cells_leave_the_next_one_its_arguments() {
    TARGETS.iter().copied().for_each(run_cells);
}

fn run_cells(t: &'static Target) {
    let shapes: Vec<(i32, bool)> = (1..=24).flat_map(|n| [(n, false), (n, true)]).collect();
    let mut keep = Vec::new();
    let mut table: Vec<FuncPtr> = Vec::new();
    for (k, &(terms, call)) in shapes.iter().enumerate() {
        let func = cell_func(k, terms, call, k + 1 == shapes.len());
        let code = generate_for(func, Runs::Unknown, t).unwrap();
        let (p, m) = exec(&code.bytes);
        keep.push(m);
        table.push(FuncPtr::new(p));
    }
    let ff: Vec<u64> = (0..24u64)
        .map(|n| n.wrapping_mul(0x9e37_79b9_7f4a_7c15))
        .collect();
    let mut want = vec![3u64];
    for &(terms, call) in &shapes {
        let prev = *want.last().unwrap();
        let mut s = (0..terms as u64).fold(0u64, |a, n| {
            a.wrapping_add(ff[n as usize].wrapping_add(prev).wrapping_mul(n + 1))
        });
        if call {
            s = s.wrapping_add(scramble(prev));
        }
        want.push(s);
    }
    let marks = (0..shapes.len()).fold(0u64, |a, k| a | 1 << (k % 60));

    let check = Checked::new(t);
    let (dispatch, m) = exec(&entry::dispatcher(&table, 0..1, t).unwrap());
    keep.push(m);
    let mut comb = vec![0u64; shapes.len() + 1];
    comb[0] = 3;
    let mut log = vec![0u64; shapes.len()];
    let mut dirty = [1u64, 0];
    let mut run = |f: *const u8, cell: u64, comb: &mut [u64], dirty: &mut [u64]| {
        let bufs = [comb.as_mut_ptr(), log.as_mut_ptr(), dirty.as_mut_ptr()];
        let [comb, log, dirty] = bufs.map(|p| p as u64);
        // SAFETY: the cells stay within these.
        unsafe { check.call(f, [ff.as_ptr() as u64, comb, log, dirty, cell]) }
    };
    run(dispatch, 0, &mut comb, &mut dirty);
    assert_eq!(comb, want);
    assert_eq!(dirty, [0, marks]);

    let (call, m) = exec(&entry::caller(t));
    keep.push(m);
    comb[1..].fill(0);
    dirty = [0, 0];
    for (k, &f) in table.iter().enumerate() {
        let own = run(call, f.addr() as u64, &mut comb, &mut dirty);
        assert_eq!(own, if k + 1 == table.len() { 0 } else { 2 << k });
    }
    assert_eq!(comb, want);
    assert_eq!(dirty, [0, marks]);
}

/// Far more values than registers, loaded from the comb or stored to it, and
/// the comb then written over some of them, exactly, in part, or through an
/// index, before all are read again: each must still be what it was.
#[test]
fn spilled_values_survive_writes_to_where_they_came_from() {
    const N: usize = 27;
    #[derive(Clone, Copy, Debug)]
    enum Over {
        Nothing,
        Word(usize),
        Byte(usize),
        Indexed(usize),
    }
    // A third of the words read are used only after the overwriting store.
    let used = |k: usize| if k.is_multiple_of(3) { k + 1 } else { k };
    let shapes = [Over::Nothing].into_iter().chain(
        (0..2 * N + 2).flat_map(|k| [Over::Word(k), Over::Byte(8 * k + 3), Over::Indexed(k)]),
    );
    for over in shapes {
        let (mut b, [ff, comb, _, dirty]) = Words::new();
        let at = |k: usize| 8 * k as i32;
        // Words 0..N are read, words N..2N written with their products.
        let read: Vec<_> = (0..N).map(|k| b.load(8, comb, at(k))).collect();
        let made: Vec<_> = (0..N)
            .map(|k| {
                let x = b.bin(Bin::Mul, read[used(k)], read[used((k + 1) % N)]);
                b.store(8, x, comb, at(N + k));
                x
            })
            .collect();
        // Only the low byte of this one reaches the comb.
        let low = b.imm(Bin::Mul, read[1], 7);
        b.store(1, low, comb, at(2 * N + 1));
        // Read through an index, used only at the end.
        let far = b.load(8, dirty, 8);
        let far = b.bin(Bin::Add, comb, far);
        let far = b.load(8, far, 0);
        let y = b.load(8, ff, 0);
        match over {
            Over::Nothing => {}
            Over::Word(k) => {
                b.store(8, y, comb, at(k));
            }
            Over::Byte(o) => {
                b.store(1, y, comb, o as i32);
            }
            Over::Indexed(_) => {
                let i = b.load(8, dirty, 0);
                let p = b.bin(Bin::Add, comb, i);
                b.store(8, y, p, 0);
            }
        }
        let mut acc = b.word(1);
        for &v in read.iter().chain(&made).chain(&[far, low]) {
            acc = b.imm(Bin::Mul, acc, 31);
            acc = b.bin(Bin::Xor, acc, v);
        }
        // One condition, tested once if nothing between sets the flags.
        let one = b.word(1);
        let c = b.bin(Bin::And, read[1], one);
        let p = b.select(c, acc, read[4]);
        let q = b.bin(Bin::Xor, p, y);
        let q = b.select(c, q, p);
        let acc = b.bin(Bin::Xor, q, acc);
        b.store(8, acc, comb, at(2 * N));
        let func = b.finish(Some(acc));
        let (p, _keep) = exec(&generate(func, Runs::Unknown).unwrap().bytes);
        let f = FuncPtr::new(p);

        let far = match over {
            Over::Word(k) | Over::Indexed(k) if k < N => k,
            Over::Byte(o) if o / 8 < N => o / 8,
            _ => 0,
        };
        let init: Vec<u64> = (0..2 * N as u64 + 2)
            .map(|k| (k + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15))
            .collect();
        let made: Vec<u64> = (0..N)
            .map(|k| init[used(k)].wrapping_mul(init[used((k + 1) % N)]))
            .collect();
        let low = init[1].wrapping_mul(7);
        let acc = init[..N]
            .iter()
            .chain(&made)
            .chain(&[init[far], low])
            .fold(1u64, |a, &v| a.wrapping_mul(31) ^ v);
        let mut comb = init.clone();
        let ff = [0x5555_aaaa_1234_5678u64];
        let mut dirty = [
            match over {
                Over::Indexed(k) => 8 * k as u64,
                _ => 0,
            },
            8 * far as u64,
        ];
        let c = init[1] & 1 != 0;
        let p = if c { acc } else { init[4] };
        let want = if c { p ^ ff[0] } else { p } ^ acc;
        let got = unsafe {
            f.call(
                ff.as_ptr().cast(),
                comb.as_mut_ptr().cast(),
                std::ptr::null_mut(),
                dirty.as_mut_ptr() as isize,
            )
        };
        assert_eq!(got, want, "{over:?}");
        let mut after: Vec<u64> = init[..N].iter().chain(&made).copied().collect();
        after.extend([0, init[2 * N + 1] & !0xff | low & 0xff]);
        match over {
            Over::Nothing => {}
            Over::Word(k) | Over::Indexed(k) => after[k] = ff[0],
            Over::Byte(o) => {
                let mut w = after[o / 8].to_le_bytes();
                w[o % 8] = ff[0] as u8;
                after[o / 8] = u64::from_le_bytes(w);
            }
        }
        after[2 * N] = want;
        assert_eq!(comb, after, "{over:?}");
    }
}

/// A wide value and what it is at run time.
type Wide = Vec<(Value, u64)>;

/// A program over wide values, built while a model of its memory runs:
/// `mem[0]` is the FF buffer, `mem[1]` the comb.
struct Program {
    b: Words,
    bases: [Value; 2],
    mem: [Vec<u64>; 2],
    seed: u64,
    /// Values defined where every later use can see them.
    pool: Vec<Wide>,
    scalars: Vec<(Value, u64)>,
}

const WORDS: usize = 40;

impl Program {
    fn rand(&mut self, n: usize) -> usize {
        self.seed ^= self.seed << 13;
        self.seed ^= self.seed >> 7;
        self.seed ^= self.seed << 17;
        (self.seed >> 11) as usize % n
    }

    fn load(&mut self, n: usize) -> Wide {
        let (m, at) = (self.rand(2), self.rand(WORDS - n));
        (at..at + n)
            .map(|k| {
                let v = self.b.load(8, self.bases[m], 8 * k as i32);
                (v, self.mem[m][k])
            })
            .collect()
    }

    fn konst(&mut self, n: usize) -> Wide {
        let kind = self.rand(3);
        (0..n)
            .map(|_| {
                let k = match (kind, self.rand(3)) {
                    (0, _) | (1, 0) => 0,
                    (1, 1) => !0,
                    _ => (self.rand(1 << 30) as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15),
                };
                (self.b.word(k), k)
            })
            .collect()
    }

    fn pick(&mut self, n: usize) -> Wide {
        let fits: Vec<usize> = (0..self.pool.len())
            .filter(|&k| self.pool[k].len() >= n)
            .collect();
        match self.rand(6) {
            0 => self.konst(n),
            1 => {
                let k = self.rand(self.scalars.len());
                vec![self.scalars[k]; n]
            }
            2 | 3 if !fits.is_empty() => {
                let k = fits[self.rand(fits.len())];
                self.pool[k][..n].to_vec()
            }
            _ => self.load(n),
        }
    }

    fn step(&mut self) {
        let n = 2 + self.rand(7);
        let x = self.pick(n);
        let made: Wide = match self.rand(6) {
            0 => x,
            1 => {
                let k = self.rand(64) as u32;
                let left = self.rand(2) == 0;
                x.iter()
                    .map(|&(v, m)| {
                        let k = u64::from(k);
                        if left {
                            (self.b.imm(Bin::Shl, v, k), m << k)
                        } else {
                            (self.b.imm(Bin::Shr, v, k), m >> k)
                        }
                    })
                    .collect()
            }
            2 | 3 => {
                let y = self.pick(n);
                let k = self.rand(self.scalars.len());
                let (c, cm) = self.scalars[k];
                // A byte-sized condition as well as a word.
                let (c, cm) = if self.rand(2) == 0 {
                    let one = self.b.word(1);
                    (self.b.bin(Bin::And, c, one), cm & 1)
                } else {
                    (self.b.make(Op::Un(Un::Trunc, c), Ty::I8), cm & 0xff)
                };
                x.iter()
                    .zip(&y)
                    .map(|(&(v, a), &(w, b))| (self.b.select(c, v, w), if cm != 0 { a } else { b }))
                    .collect()
            }
            _ => {
                let y = self.pick(n);
                let op = self.rand(3);
                // Some lanes may go without the operation.
                let skip = if self.rand(3) == 0 { self.rand(n) } else { n };
                x.iter()
                    .zip(&y)
                    .enumerate()
                    .map(|(j, (&(v, a), &(w, b)))| match op {
                        _ if j == skip => (v, a),
                        0 => (self.b.bin(Bin::And, v, w), a & b),
                        1 => (self.b.bin(Bin::Or, v, w), a | b),
                        _ => (self.b.bin(Bin::Xor, v, w), a ^ b),
                    })
                    .collect()
            }
        };
        if self.rand(3) != 0 {
            let at = self.rand(WORDS - n);
            let m = self.rand(4).min(1);
            let gap = if self.rand(4) == 0 { self.rand(n) } else { n };
            let mut late = None;
            for (j, &(v, a)) in made.iter().enumerate() {
                if j == gap {
                    // Something else happens in the middle of the run.
                    if j > 0 && at + j < WORDS - 1 && self.rand(2) == 0 {
                        // Half of the word just written and half of the next.
                        let k = at + j - 1;
                        let v = self.b.load(8, self.bases[m], 8 * k as i32 + 4);
                        let is = self.mem[m][k] >> 32 | self.mem[m][k + 1] << 32;
                        self.scalars.push((v, is));
                        late = Some((v, is));
                        self.store(m, at + j, made[j]);
                        continue;
                    }
                    let y = self.load(1)[0];
                    self.scalars.push(y);
                    if self.rand(2) == 0 {
                        let to = self.rand(WORDS);
                        self.store(1, to, y);
                    }
                }
                self.store(m, at + j, (v, a));
            }
            if let Some(x) = late {
                self.store(1, WORDS - 1, x);
            }
        }
        self.pool.push(made);
    }

    fn store(&mut self, m: usize, k: usize, (v, a): (Value, u64)) {
        if self.rand(12) == 0 {
            self.b.store(1, v, self.bases[m], 8 * k as i32 + 3);
            let w = &mut self.mem[m][k];
            *w = *w & !(0xff << 24) | (a & 0xff) << 24;
        } else {
            self.b.store(8, v, self.bases[m], 8 * k as i32);
            self.mem[m][k] = a;
        }
    }

    /// Combines a word in place with a constant.
    fn set_bits(&mut self) {
        let k = self.rand(WORDS);
        let c = match self.rand(3) {
            0 => 1 << self.rand(64),
            1 => (self.rand(1 << 20) as u64) << 40 | 1,
            _ => self.rand(1 << 20) as u64,
        };
        let (v, a) = self.read(1, k);
        let (v, a) = match self.rand(3) {
            0 => (self.b.imm(Bin::And, v, c), a & c),
            1 => (self.b.imm(Bin::Xor, v, c), a ^ c),
            _ => (self.b.imm(Bin::Or, v, c), a | c),
        };
        self.b.store(8, v, self.bases[1], 8 * k as i32);
        self.mem[1][k] = a;
    }

    /// An arm taken when a scalar is odd; what it defines stays in it.
    fn branch(&mut self) {
        let k = self.rand(self.scalars.len());
        let (c, cm) = self.scalars[k];
        let one = self.b.word(1);
        let c = self.b.bin(Bin::And, c, one);
        let (arm, join) = (self.b.block(), self.b.block());
        self.b.br(c, arm, join);
        self.b.enter(arm);
        let kept = (self.mem.clone(), self.pool.len(), self.scalars.len());
        self.step();
        self.step();
        if cm & 1 == 0 {
            self.mem = kept.0;
        }
        self.pool.truncate(kept.1);
        self.scalars.truncate(kept.2);
        self.b.jump(join, &[]);
        self.b.enter(join);
    }

    /// Refreshes a copy of some words, and counts, if any of them differ.
    fn shadow(&mut self) {
        let n = 1 + self.rand(9);
        let (at, sh) = (self.rand(WORDS - n), self.rand(WORDS - n));
        let new: Wide = (0..n).map(|j| self.read(1, at + j)).collect();
        let old: Wide = (0..n).map(|j| self.read(0, sh + j)).collect();
        // Every other time only one word can differ.
        if self.rand(2) == 0 {
            let odd = self.rand(n);
            for (j, &x) in new.iter().enumerate() {
                if j != odd {
                    self.store(0, sh + j, x);
                }
            }
        }
        let old: Wide = (0..n)
            .map(|j| self.read(0, sh + j))
            .chain(old)
            .take(n)
            .collect();
        let (mut acc, mut differ) = (None, false);
        for (&(v, a), &(w, b)) in new.iter().zip(&old) {
            let x = self.b.bin(Bin::Xor, v, w);
            acc = Some(acc.map_or(x, |y| self.b.bin(Bin::Or, y, x)));
            differ |= a != b;
        }
        let (arm, join) = (self.b.block(), self.b.block());
        let from = self.scalars[0];
        let after = self.b.param(join);
        let to = |to, args| Edge { to, args };
        let (yes, no) = (to(arm, vec![]), to(join, vec![from.0]));
        self.b.br_to(acc.unwrap(), yes, no);
        self.b.enter(arm);
        let kept = self.mem.clone();
        for (j, &x) in new.iter().enumerate() {
            self.store(0, sh + j, x);
        }
        let more = self.b.imm(Bin::Add, from.0, 1);
        if !differ {
            self.mem = kept;
        }
        self.b.jump(join, &[more]);
        self.b.enter(join);
        self.scalars[0] = (after, from.1.wrapping_add(differ as u64));
    }

    fn read(&mut self, m: usize, k: usize) -> (Value, u64) {
        let v = self.b.load(8, self.bases[m], 8 * k as i32);
        (v, self.mem[m][k])
    }

    fn call(&mut self) {
        let f = self.b.word(scramble as *const () as u64);
        let k = self.rand(self.scalars.len());
        let (v, m) = self.scalars[k];
        let c = self.b.call_at(f, &[v], true).unwrap();
        self.scalars.push((c, scramble(m)));
    }
}

/// Runs one program under both conventions; how many vector stores it had.
fn run_program(seed: u64, target: &'static Target) -> [usize; 2] {
    let (b, [ff, comb, _, _]) = Words::new();
    let init = |s: u64| -> Vec<u64> {
        (0..WORDS as u64)
            .map(|k| scramble(seed.wrapping_mul(97).wrapping_add(2 * k + s)))
            .collect()
    };
    let start = [init(0), init(1)];
    let mut p = Program {
        b,
        bases: [ff, comb],
        mem: start.clone(),
        seed: scramble(seed) | 1,
        pool: Vec::new(),
        scalars: Vec::new(),
    };
    let s = p.load(4);
    p.scalars.extend(s);
    for _ in 0..4 + p.rand(12) {
        match p.rand(8) {
            0 => p.branch(),
            4 => p.set_bits(),
            1 => p.call(),
            2 | 3 => p.shadow(),
            _ => p.step(),
        }
    }
    let last = p.scalars[0];
    p.store(1, 0, last);
    let zero = p.b.word(0);
    let want = p.mem.clone();
    let func = p.b.finish(Some(zero));
    let check = Checked::new(target);
    let before = super::x64::pack::made();
    let made_up = made_up(&func, seed);
    let runs = [Runs::Unknown, Runs::Known(&made_up)][seed as usize / 2 % 2];
    let code = generate_for(func, runs, target).expect("compiles");
    let (f, _keep) = exec(&code.bytes);
    let mut got = start.clone();
    let (mut log, mut dirty) = ([0u64; 2], [0u64; 2]);
    let [ff, comb] = &mut got;
    let bufs = [ff.as_mut_ptr(), comb.as_mut_ptr()];
    let bufs = [bufs[0], bufs[1], log.as_mut_ptr(), dirty.as_mut_ptr()];
    // SAFETY: the program stays within the buffers.
    unsafe { check.run(f, bufs.map(|p| p as u64)) };
    assert_eq!(got, want, "seed {seed}, {target:?}");
    let after = super::x64::pack::made();
    [after[0] - before[0], after[1] - before[1]]
}

#[test]
fn wide_values_made_in_vector_registers_match_the_scalar_ones() {
    let [stores, tests] = (1..3000)
        .map(|seed| run_program(seed, TARGETS[seed as usize % TARGETS.len()]))
        .fold([0; 2], |[a, b], [c, d]| [a + c, b + d]);
    let enough = stores > 3000 && tests > 300;
    assert!(!super::x64::vectors() || enough, "{stores} {tests}");
}

/// A number read from memory is not an address: added to a pointer that may
/// be either buffer, it leaves it that.
#[test]
fn a_loaded_offset_does_not_hide_which_buffer_a_store_hits() {
    let (mut b, [ff, comb, _, _]) = Words::new();
    let which = b.load(8, ff, 0);
    let p = b.select(which, comb, ff);
    let idx = b.load(8, ff, 8);
    let new = b.load(8, ff, 16);
    let old = b.load(8, comb, 0);
    let to = b.bin(Bin::Add, p, idx);
    b.store(8, new, to, 0);
    b.store(8, old, comb, 8);
    let zero = b.word(0);
    let func = b.finish(Some(zero));
    let (f, _keep) = exec(&generate(func, Runs::Unknown).expect("compiles").bytes);

    let mut comb = [5u64, 6];
    let ff = [1u64, 0, 9].as_ptr().cast();
    unsafe { FuncPtr::new(f).call(ff, comb.as_mut_ptr().cast(), std::ptr::null_mut(), 0) };
    assert_eq!(comb, [9, 5]);
}

/// Far more values than registers, of every width and read back from the
/// comb or from the frame, compared, combined and tested in pairs: one used
/// in place must give what it does in a register.
#[test]
fn values_without_a_register_are_used_at_their_width() {
    const N: usize = 40;
    const WIDTHS: [u32; 4] = [1, 2, 4, 8];
    const BINS: [Bin; 5] = [Bin::And, Bin::Or, Bin::Xor, Bin::Add, Bin::Sub];
    const CONDS: [Cond; 6] = [
        Cond::Eq,
        Cond::Ne,
        Cond::Ult,
        Cond::Uge,
        Cond::Slt,
        Cond::Sgt,
    ];
    let bin = |op, x: u64, y: u64| match op {
        Bin::And => x & y,
        Bin::Or => x | y,
        Bin::Xor => x ^ y,
        Bin::Add => x.wrapping_add(y),
        _ => x.wrapping_sub(y),
    };
    for (made, step) in (0..2 * N).map(|k| (k >= N, k % N)) {
        let width = |k: usize| WIDTHS[k * 7 / 5 % 4];
        let pairs = || (0..N).map(|k| (k, (k * 3 + step) % N));
        let (mut b, [_, comb, _, _]) = Words::new();
        let values: Vec<_> = (0..N)
            .map(|k| {
                let x = b.load(width(k), comb, 8 * k as i32);
                if made { b.imm(Bin::Shr, x, 1) } else { x }
            })
            .collect();
        let mut acc = b.word(1);
        for (k, (x, y)) in pairs().enumerate() {
            let r = b.bin(BINS[(k + step) % 5], values[x], values[y]);
            let c = b.cmp(CONDS[(k + step) % 6], values[x], values[y]);
            for v in [r, c] {
                acc = b.imm(Bin::Mul, acc, 31);
                acc = b.bin(Bin::Xor, acc, v);
            }
            let sum = b.imm(Bin::Add, acc, 5);
            acc = b.select(r, sum, acc);
        }
        b.store(8, acc, comb, 8 * N as i32);
        let func = b.finish(Some(acc));
        let (p, _keep) = exec(&generate(func, Runs::Unknown).unwrap().bytes);
        let f = FuncPtr::new(p);

        for seed in 0..16u64 {
            // Few distinct bits half of the time, so that low parts and whole
            // values are often equal, and zero, on their own.
            let few = [0x8001_0080_0100_0180, u64::MAX][seed as usize % 2];
            let mut comb: Vec<u64> = (0..N as u64 + 1)
                .map(|k| scramble(k + (seed << 8)) & few)
                .collect();
            let value = |k: usize| {
                let x = comb[k] & (u64::MAX >> (64 - 8 * width(k)));
                if made { x >> 1 } else { x }
            };
            let mut want = 1u64;
            for (k, (x, y)) in pairs().enumerate() {
                let (x, y) = (value(x), value(y));
                let r = bin(BINS[(k + step) % 5], x, y);
                want = want.wrapping_mul(31) ^ r;
                want = want.wrapping_mul(31) ^ CONDS[(k + step) % 6].holds(x, y, 64) as u64;
                want = want.wrapping_add(if r != 0 { 5 } else { 0 });
            }
            let (ff, mut dirty) = ([0u64; 2], [0u64; 2]);
            let got = unsafe {
                f.call(
                    ff.as_ptr().cast(),
                    comb.as_mut_ptr().cast(),
                    std::ptr::null_mut(),
                    dirty.as_mut_ptr() as isize,
                )
            };
            assert_eq!(got, want, "made {made} step {step} seed {seed}");
            assert_eq!(comb[N], want);
        }
    }
}

/// Runs `f`, given `input` and a buffer to write, as the program and as the
/// code of each target.
fn runs_as_written(f: &Func, input: &[u64]) {
    let from = input.as_ptr() as u64;
    let run = |call: &dyn Fn([u64; 4]) -> u64| {
        let mut out = [0u64; 8];
        let result = call([from, out.as_mut_ptr() as u64, 0, 0]);
        (result, out)
    };
    // SAFETY: the callers' programs stay within the two buffers.
    let want = run(&|a| unsafe { eval(f, a) }.unwrap());
    for t in TARGETS {
        let check = Checked::new(t);
        let code = generate_for(f.clone(), Runs::Unknown, t).unwrap();
        let (at, _keep) = exec(&code.bytes);
        // SAFETY: as above.
        let got = run(&|a| unsafe { check.run(at, a) });
        assert_eq!(got, want, "{t:?}\n{f}");
    }
}

/// A sum of which only 32 bits matter, whatever it is made of.
#[test]
fn a_sum_cut_to_32_bits_has_nothing_above() {
    const VALUES: [u64; 5] = [0xffff_ffff, 1, 1 << 40, u64::MAX, 7];
    for op in [Bin::Add, Bin::Sub, Bin::Mul] {
        for k in [None, Some(0), Some(1 << 32), Some(1 << 63), Some(1)] {
            let (mut b, [from, to, ..]) = Words::new();
            for n in 0..4 {
                let x = b.load(8, from, 8 * n);
                let sum = match k {
                    Some(k) => b.imm(op, x, k),
                    None => {
                        let y = b.load(8, from, 8 * n + 8);
                        b.bin(op, x, y)
                    }
                };
                let low = b.imm(Bin::And, sum, 0xffff_ffff);
                b.store(8, low, to, 8 * n);
            }
            let zero = b.word(0);
            runs_as_written(&b.finish(Some(zero)), &VALUES);
        }
    }
}

/// An offset that wraps at 32 bits does so before it is added to a base.
#[test]
fn an_offset_wraps_before_it_is_an_address() {
    let (mut b, [from, ..]) = Words::new();
    let x = b.load(8, from, 0);
    let sum = b.imm(Bin::Add, x, 16);
    let low = b.imm(Bin::And, sum, 0xffff_ffff);
    let at = b.bin(Bin::Add, from, low);
    let y = b.load(8, at, 0);
    runs_as_written(&b.finish(Some(y)), &[0xffff_fff8, 5, 6]);
}

/// A load no bit of which counts must not run without the mask of its index.
#[test]
fn a_load_nobody_reads_does_not_run() {
    let (mut b, [from, to, ..]) = Words::new();
    let x = b.load(8, from, 0);
    let index = b.imm(Bin::And, x, 0xff);
    let at = b.bin(Bin::Add, from, index);
    let y = b.load(8, at, 0);
    let y = b.imm(Bin::Shl, y, 8);
    let y = b.bin(Bin::Or, y, index);
    b.store(1, y, to, 0);
    let zero = b.word(0);
    runs_as_written(&b.finish(Some(zero)), &[0x1234_5678_9abc_de08, 5]);
}

/// Shifts of 32 bits in a row are no shifts of vectors of 64.
#[test]
fn narrow_shifts_side_by_side_stay_narrow() {
    for (op, k) in [(Bin::Shl, 4), (Bin::Shl, 36), (Bin::Shr, 36)] {
        let (mut b, [from, to, ..]) = Words::new();
        for n in 0..4 {
            let x = b.load(8, from, 8 * n);
            let x = b.imm(Bin::Shr, x, 32);
            let x = b.make(Op::Un(Un::Trunc, x), Ty::I32);
            let k = b.word32(k);
            let x = b.make(Op::Bin(op, x, k), Ty::I32);
            let x = b.make(Op::Un(Un::Zext, x), Ty::I64);
            b.store(8, x, to, 8 * n);
        }
        let zero = b.word(0);
        runs_as_written(
            &b.finish(Some(zero)),
            &[u64::MAX, 1 << 63, 3 << 60, 5 << 32],
        );
    }
}

/// A choice among more words than there are vector registers.
#[test]
fn a_long_chain_of_choices_compiles() {
    const LONG: i32 = 20;
    let (mut b, [from, to, ..]) = Words::new();
    let picks: Vec<_> = (0..LONG).map(|n| b.load(8, from, 8 * n)).collect();
    for lane in 0..4 {
        let mut x = b.load(8, from, 8 * (LONG + lane));
        for (n, &c) in picks.iter().enumerate().rev() {
            let y = b.load(8, from, 8 * (LONG + 4 + 4 * n as i32 + lane));
            x = b.select(c, y, x);
        }
        b.store(8, x, to, 8 * lane);
    }
    let zero = b.word(0);
    let f = b.finish(Some(zero));
    for pick in [0, 13, LONG as usize - 1, LONG as usize] {
        let mut input: Vec<u64> = (0..LONG as u64 * 5 + 4).map(scramble).collect();
        input[..LONG as usize].fill(0);
        input[pick] = 1;
        runs_as_written(&f, &input);
    }
}

/// An index each step of which reads the last twice: looking for what it
/// points into must not follow every path.
#[test]
fn a_counted_index_is_traced_in_no_time() {
    let (mut b, [from, ..]) = Words::new();
    let bits = b.load(8, from, 0);
    let mut n = b.word(8);
    for k in 0..64 {
        let bit = b.imm(Bin::Shr, bits, k);
        let bit = b.imm(Bin::And, bit, 1);
        let more = b.imm(Bin::Add, n, 8);
        n = b.select(bit, more, n);
    }
    let at = b.bin(Bin::Add, from, n);
    let x = b.load(8, at, 0);
    runs_as_written(&b.finish(Some(x)), &[0b1011, 1, 2, 3, 4, 5]);
}

/// Edges of a table to one block bring it their own values; a function that
/// has such is refused at the least.
#[test]
fn a_table_keeps_what_each_edge_brings() {
    let mut f = Func::default();
    let [entry, other, join] = [(); 3].map(|_| f.new_block());
    f.place(entry);
    let x = f.param(entry, Ty::I64);
    let mut word = |k| {
        let i = f.push(entry, Op::Const(k), Some(Ty::I64));
        f.result(i)
    };
    let brings = [11, 22, 33].map(|k| Edge {
        to: join,
        args: vec![word(k)],
    });
    let [a, b, c] = brings;
    let to = Edge {
        to: other,
        args: vec![],
    };
    f.push(entry, Op::Table(x, vec![to, a, b]), None);
    f.place(other);
    f.push(other, Op::Jump(c), None);
    f.place(join);
    let brought = f.param(join, Ty::I64);
    f.push(join, Op::Return(Some(brought)), None);
    for t in TARGETS {
        if generate_for(f.clone(), Runs::Unknown, t).is_some() {
            let check = Checked::new(t);
            let code = generate_for(f.clone(), Runs::Unknown, t).unwrap();
            let (at, _keep) = exec(&code.bytes);
            for (x, want) in [(0, 11), (1, 22), (2, 33)] {
                // SAFETY: it reads no memory.
                assert_eq!(unsafe { check.run(at, [x, 0, 0, 0]) }, want);
            }
        }
    }
}

/// The sum of `n` words of `comb` from `at` on, half of them past a branch.
fn sum_of(n: i32, at: i32, call: bool) -> Func {
    let (mut b, [ff, comb, ..]) = Words::new();
    let mut sum = b.load(8, ff, 0);
    for k in 0..n {
        if k == n / 2 {
            if call {
                let f = b.word(scramble as *const () as u64);
                sum = b.call_at(f, &[sum], true).unwrap();
            }
            let c = b.cmp_imm(Cond::Ult, sum, 1 << 40);
            let (side, join) = (b.block(), b.block());
            b.br(c, side, join);
            b.enter(side);
            let x = b.load(8, comb, at + 8);
            b.store(8, x, ff, 8);
            b.jump(join, &[]);
            b.enter(join);
        }
        let x = b.load(8, comb, at + 8 * k);
        sum = b.bin(Bin::Mulh, sum, x);
        sum = b.bin(Bin::Add, sum, x);
    }
    b.finish(Some(sum))
}

#[test]
#[cfg(target_arch = "x86_64")]
fn far_variables_side_by_side_take_short_offsets() {
    const N: i32 = 30;
    for &t in TARGETS {
        for call in [false, true] {
            let size = |at| {
                let code = generate_for(sum_of(N, at, call), Runs::Unknown, t).unwrap();
                code.bytes.len()
            };
            let (near, far) = (size(-120), size(100_000));
            assert!(far < near + 2 * N as usize, "{far} bytes, {near} near by");

            let comb: Vec<u64> = (0..N as u64)
                .map(|k| (k + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15))
                .collect();
            let func = sum_of(N, 100_000, call);
            let base = (comb.as_ptr() as u64).wrapping_sub(100_000);
            let code = generate_for(func.clone(), Runs::Unknown, t).unwrap();
            let (p, _keep) = exec(&code.bytes);
            for first in [0, u64::MAX] {
                let (mut want, mut got) = ([first, 0], [first, 0]);
                // SAFETY: the function stays within the two.
                let (w, g) = unsafe {
                    (
                        eval(&func, [want.as_mut_ptr() as u64, base, 0, 0]),
                        Checked::new(t).run(p, [got.as_mut_ptr() as u64, base, 0, 0]),
                    )
                };
                assert_eq!((w, want), (Some(g), got));
            }
        }
    }
}
