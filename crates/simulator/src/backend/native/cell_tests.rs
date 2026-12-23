//! Cells of every shape run back to back by the settle loop, so one that
//! loses a register or a slot of the shared block breaks the next.

use super::here::{TARGETS, calls::hostile};
use super::wir_tests::Checked;
use super::{Abi, Target, cell, compile_as};
use crate::FuncPtr;
use cranelift::codegen::ir::{AbiParam, Function, Signature, UserFuncName, Value};
use cranelift::codegen::isa::CallConv;
use cranelift::prelude::types::{I8, I64};
use cranelift::prelude::{FunctionBuilder, FunctionBuilderContext, InstBuilder, MemFlagsData};

extern "C" fn scramble(x: u64) -> u64 {
    std::hint::black_box((0..12u64).fold(x, |a, k| a.rotate_left(7) ^ k.wrapping_mul(a | 1)))
}

/// `scramble` for code made for `t`.
fn helper(t: &Target) -> i64 {
    #[cfg(target_arch = "x86_64")]
    if t.shadow > 0 {
        extern "win64" fn win64(x: u64) -> u64 {
            scramble(x)
        }
        return win64 as *const () as i64;
    }
    let _ = t;
    scramble as *const () as i64
}

fn exec(code: &[u8]) -> (*const u8, memmap2::Mmap) {
    let mut m = memmap2::MmapOptions::new()
        .len(code.len())
        .map_anon()
        .unwrap();
    m.copy_from_slice(code);
    let m = m.make_exec().unwrap();
    (m.as_ptr(), m)
}

/// `comb[k] = sum over n of (comb[k - 1] + ff[n]) * (n + 1)`, the terms all
/// live at once and hashed by a helper when `call`; then `log[k] = comb[k]`,
/// a bit in the second dirty word, and the next cell's bit returned.
fn cell_func(t: &Target, k: usize, terms: i32, call: bool, last: bool) -> Function {
    let mut sig = Signature::new(CallConv::SystemV);
    for _ in 0..4 {
        sig.params.push(AbiParam::new(I64));
    }
    sig.returns.push(AbiParam::new(I64));
    let mut func = Function::with_name_signature(UserFuncName::default(), sig);
    let mut ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut func, &mut ctx);
    let e = b.create_block();
    b.append_block_params_for_function_params(e);
    b.switch_to_block(e);
    let [ff, comb, log, dirty] = b.block_params(e).try_into().unwrap();
    let m = MemFlagsData::trusted();
    let at = 8 * k as i32;
    let prev = b.ins().load(I64, m, comb, at);
    let mut live = Vec::new();
    for n in 0..terms {
        let x = b.ins().load(I64, m, ff, 8 * n);
        let x = b.ins().iadd(x, prev);
        live.push(b.ins().imul_imm_s(x, i64::from(n) + 1));
    }
    if call {
        let mut s = Signature::new(CallConv::SystemV);
        s.params.push(AbiParam::new(I64));
        s.returns.push(AbiParam::new(I64));
        let s = b.import_signature(s);
        let f = b.ins().iconst(I64, helper(t));
        let c = b.ins().call_indirect(s, f, &[prev]);
        live.push(b.inst_results(c)[0]);
    }
    let mut sum = live.pop().unwrap();
    while let Some(v) = live.pop() {
        sum = b.ins().iadd(sum, v);
    }
    b.ins().store(m, sum, comb, at + 8);
    b.ins().store(m, sum, log, at);
    let w = b.ins().load(I64, m, dirty, 8);
    let w = b.ins().bor_imm_u(w, 1i64 << (k % 60));
    b.ins().store(m, w, dirty, 8);
    let own = b.ins().iconst(I64, if last { 0 } else { 2i64 << k });
    b.ins().return_(&[own]);
    b.seal_all_blocks();
    let isa = cranelift_native::builder().unwrap();
    let flags = cranelift::codegen::settings::Flags::new(cranelift::codegen::settings::builder());
    b.finalize(isa.finish(flags).unwrap().frontend_config());
    func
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
        let func = cell_func(t, k, terms, call, k + 1 == shapes.len());
        let code = if k % 5 == 4 {
            // As a cell the native backend refused.
            let (p, m) = exec(&compile_as(&func, Abi::Outer, t).unwrap());
            keep.push(m);
            cell::adapter(p, t)
        } else {
            compile_as(&func, Abi::Cell, t).unwrap()
        };
        let (p, m) = exec(&code);
        keep.push(m);
        table.push(unsafe { std::mem::transmute::<*const u8, FuncPtr>(p) });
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
    let (dispatch, m) = exec(&cell::dispatcher(&table, t).unwrap());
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

    let (call, m) = exec(&cell::caller(t));
    keep.push(m);
    comb[1..].fill(0);
    dirty = [0, 0];
    for (k, &f) in table.iter().enumerate() {
        let own = run(call, f as usize as u64, &mut comb, &mut dirty);
        assert_eq!(own, if k + 1 == table.len() { 0 } else { 2 << k });
    }
    assert_eq!(comb, want);
    assert_eq!(dirty, [0, marks]);

    // One that writes everywhere it may must not reach the caller's block.
    let (f, _f) = exec(&hostile(t));
    let (f, _g) = exec(&cell::adapter(f, t));
    run(call, f as u64, &mut comb, &mut dirty);
    assert_eq!(log, want[1..]);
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
    let (dispatch, _d) = exec(&cell::caller(super::host()));
    type Caller = unsafe extern "system" fn(*const u8, *const u8, *mut u8, isize, FuncPtr) -> u64;
    let call = unsafe { std::mem::transmute::<*const u8, Caller>(dispatch) };
    for over in shapes {
        let mut sig = Signature::new(CallConv::SystemV);
        for _ in 0..4 {
            sig.params.push(AbiParam::new(I64));
        }
        sig.returns.push(AbiParam::new(I64));
        let mut func = Function::with_name_signature(UserFuncName::default(), sig);
        let mut ctx = FunctionBuilderContext::new();
        let mut b = FunctionBuilder::new(&mut func, &mut ctx);
        let e = b.create_block();
        b.append_block_params_for_function_params(e);
        b.switch_to_block(e);
        let [ff, comb, _, dirty] = b.block_params(e).try_into().unwrap();
        let m = MemFlagsData::trusted();
        let at = |k: usize| 8 * k as i32;
        // Words 0..N are read, words N..2N written with their products.
        let read: Vec<_> = (0..N).map(|k| b.ins().load(I64, m, comb, at(k))).collect();
        let made: Vec<_> = (0..N)
            .map(|k| {
                let x = b.ins().imul(read[used(k)], read[used((k + 1) % N)]);
                b.ins().store(m, x, comb, at(N + k));
                x
            })
            .collect();
        // Only the low byte of this one reaches the comb.
        let low = b.ins().imul_imm_s(read[1], 7);
        b.ins().istore8(m, low, comb, at(2 * N + 1));
        // Read through an index, used only at the end.
        let far = b.ins().load(I64, m, dirty, 8);
        let far = b.ins().iadd(comb, far);
        let far = b.ins().load(I64, m, far, 0);
        let y = b.ins().load(I64, m, ff, 0);
        match over {
            Over::Nothing => {}
            Over::Word(k) => {
                b.ins().store(m, y, comb, at(k));
            }
            Over::Byte(o) => {
                b.ins().istore8(m, y, comb, o as i32);
            }
            Over::Indexed(_) => {
                let i = b.ins().load(I64, m, dirty, 0);
                let p = b.ins().iadd(comb, i);
                b.ins().store(m, y, p, 0);
            }
        }
        let mut acc = b.ins().iconst(I64, 1);
        for &v in read.iter().chain(&made).chain(&[far, low]) {
            acc = b.ins().imul_imm_s(acc, 31);
            acc = b.ins().bxor(acc, v);
        }
        // One condition, tested once if nothing between sets the flags.
        let one = b.ins().iconst(I64, 1);
        let c = b.ins().band(read[1], one);
        let p = b.ins().select(c, acc, read[4]);
        let q = b.ins().bxor(p, y);
        let q = b.ins().select(c, q, p);
        let acc = b.ins().bxor(q, acc);
        b.ins().store(m, acc, comb, at(2 * N));
        b.ins().return_(&[acc]);
        b.seal_all_blocks();
        let isa = cranelift_native::builder().unwrap();
        let flags =
            cranelift::codegen::settings::Flags::new(cranelift::codegen::settings::builder());
        b.finalize(isa.finish(flags).unwrap().frontend_config());
        let (p, _keep) = exec(&super::compile_cell(&func).unwrap());
        let f = unsafe { std::mem::transmute::<*const u8, FuncPtr>(p) };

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
            call(
                ff.as_ptr().cast(),
                comb.as_mut_ptr().cast(),
                std::ptr::null_mut(),
                dirty.as_mut_ptr() as isize,
                f,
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
struct Program<'a> {
    target: &'static Target,
    b: FunctionBuilder<'a>,
    bases: [Value; 2],
    mem: [Vec<u64>; 2],
    seed: u64,
    /// Values defined where every later use can see them.
    pool: Vec<Wide>,
    scalars: Vec<(Value, u64)>,
}

const WORDS: usize = 40;

impl Program<'_> {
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
                let v =
                    self.b
                        .ins()
                        .load(I64, MemFlagsData::trusted(), self.bases[m], 8 * k as i32);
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
                (self.b.ins().iconst(I64, k as i64), k)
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
                        let i = self.b.ins();
                        if left {
                            (i.ishl_imm_u(v, i64::from(k)), m << k)
                        } else {
                            (i.ushr_imm_u(v, i64::from(k)), m >> k)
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
                    let one = self.b.ins().iconst(I64, 1);
                    (self.b.ins().band(c, one), cm & 1)
                } else {
                    (self.b.ins().ireduce(I8, c), cm & 0xff)
                };
                x.iter()
                    .zip(&y)
                    .map(|(&(v, a), &(w, b))| {
                        (self.b.ins().select(c, v, w), if cm != 0 { a } else { b })
                    })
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
                        0 => (self.b.ins().band(v, w), a & b),
                        1 => (self.b.ins().bor(v, w), a | b),
                        _ => (self.b.ins().bxor(v, w), a ^ b),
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
                        let f = MemFlagsData::trusted();
                        let v = self.b.ins().load(I64, f, self.bases[m], 8 * k as i32 + 4);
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
        let f = MemFlagsData::trusted();
        if self.rand(12) == 0 {
            self.b.ins().istore8(f, v, self.bases[m], 8 * k as i32 + 3);
            let w = &mut self.mem[m][k];
            *w = *w & !(0xff << 24) | (a & 0xff) << 24;
        } else {
            self.b.ins().store(f, v, self.bases[m], 8 * k as i32);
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
            0 => (self.b.ins().band_imm_u(v, c as i64), a & c),
            1 => (self.b.ins().bxor_imm_u(v, c as i64), a ^ c),
            _ => (self.b.ins().bor_imm_u(v, c as i64), a | c),
        };
        let f = MemFlagsData::trusted();
        self.b.ins().store(f, v, self.bases[1], 8 * k as i32);
        self.mem[1][k] = a;
    }

    /// An arm taken when a scalar is odd; what it defines stays in it.
    fn branch(&mut self) {
        let k = self.rand(self.scalars.len());
        let (c, cm) = self.scalars[k];
        let one = self.b.ins().iconst(I64, 1);
        let c = self.b.ins().band(c, one);
        let (arm, join) = (self.b.create_block(), self.b.create_block());
        self.b.ins().brif(c, arm, &[], join, &[]);
        self.b.switch_to_block(arm);
        let kept = (self.mem.clone(), self.pool.len(), self.scalars.len());
        self.step();
        self.step();
        if cm & 1 == 0 {
            self.mem = kept.0;
        }
        self.pool.truncate(kept.1);
        self.scalars.truncate(kept.2);
        self.b.ins().jump(join, &[]);
        self.b.switch_to_block(join);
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
            let x = self.b.ins().bxor(v, w);
            acc = Some(acc.map_or(x, |y| self.b.ins().bor(y, x)));
            differ |= a != b;
        }
        let (arm, join) = (self.b.create_block(), self.b.create_block());
        let from = self.scalars[0];
        let after = self.b.append_block_param(join, I64);
        self.b
            .ins()
            .brif(acc.unwrap(), arm, &[], join, &[from.0.into()]);
        self.b.switch_to_block(arm);
        let kept = self.mem.clone();
        for (j, &x) in new.iter().enumerate() {
            self.store(0, sh + j, x);
        }
        let more = self.b.ins().iadd_imm_u(from.0, 1);
        if !differ {
            self.mem = kept;
        }
        self.b.ins().jump(join, &[more.into()]);
        self.b.switch_to_block(join);
        self.scalars[0] = (after, from.1.wrapping_add(differ as u64));
    }

    fn read(&mut self, m: usize, k: usize) -> (Value, u64) {
        let f = MemFlagsData::trusted();
        let v = self.b.ins().load(I64, f, self.bases[m], 8 * k as i32);
        (v, self.mem[m][k])
    }

    fn call(&mut self) {
        let mut s = Signature::new(CallConv::SystemV);
        s.params.push(AbiParam::new(I64));
        s.returns.push(AbiParam::new(I64));
        let s = self.b.import_signature(s);
        let f = self.b.ins().iconst(I64, helper(self.target));
        let k = self.rand(self.scalars.len());
        let (v, m) = self.scalars[k];
        let c = self.b.ins().call_indirect(s, f, &[v]);
        self.scalars.push((self.b.inst_results(c)[0], scramble(m)));
    }
}

/// Runs one program under both conventions; how many vector stores it had.
fn run_program(seed: u64, target: &'static Target) -> [usize; 2] {
    let mut sig = Signature::new(CallConv::SystemV);
    for _ in 0..4 {
        sig.params.push(AbiParam::new(I64));
    }
    sig.returns.push(AbiParam::new(I64));
    let mut func = Function::with_name_signature(UserFuncName::default(), sig);
    let mut ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut func, &mut ctx);
    let e = b.create_block();
    b.append_block_params_for_function_params(e);
    b.switch_to_block(e);
    let [ff, comb, _, _] = b.block_params(e).try_into().unwrap();
    let init = |s: u64| -> Vec<u64> {
        (0..WORDS as u64)
            .map(|k| scramble(seed.wrapping_mul(97).wrapping_add(2 * k + s)))
            .collect()
    };
    let start = [init(0), init(1)];
    let mut p = Program {
        target,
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
    let zero = p.b.ins().iconst(I64, 0);
    p.b.ins().return_(&[zero]);
    let want = p.mem.clone();
    p.b.seal_all_blocks();
    let isa = cranelift_native::builder().unwrap();
    let flags = cranelift::codegen::settings::Flags::new(cranelift::codegen::settings::builder());
    p.b.finalize(isa.finish(flags).unwrap().frontend_config());
    let check = Checked::new(target);
    let (stub, _stub) = exec(&cell::caller(target));
    let before = super::pack::made();
    for abi in [Abi::Outer, Abi::Cell] {
        let (f, _keep) = exec(&compile_as(&func, abi, target).expect("compiles"));
        let mut got = start.clone();
        let (mut log, mut dirty) = ([0u64; 2], [0u64; 2]);
        let [ff, comb] = &mut got;
        let bufs = [ff.as_mut_ptr(), comb.as_mut_ptr()];
        let [ff, comb, log, dirty] =
            [bufs[0], bufs[1], log.as_mut_ptr(), dirty.as_mut_ptr()].map(|p| p as u64);
        let run = if abi == Abi::Cell { stub } else { f };
        // SAFETY: the program stays within the buffers.
        unsafe { check.call(run, [ff, comb, log, dirty, f as u64]) };
        let own = abi == Abi::Cell;
        assert_eq!(got, want, "seed {seed}, own convention {own}, {target:?}");
    }
    let after = super::pack::made();
    [after[0] - before[0], after[1] - before[1]]
}

#[test]
fn wide_values_made_in_vector_registers_match_the_scalar_ones() {
    let [stores, tests] = (1..3000)
        .map(|seed| run_program(seed, TARGETS[seed as usize % TARGETS.len()]))
        .fold([0; 2], |[a, b], [c, d]| [a + c, b + d]);
    let enough = stores > 3000 && tests > 300;
    assert!(!super::pack::enabled() || enough, "{stores} {tests}");
}

/// A number read from memory is not an address: added to a pointer that may
/// be either buffer, it leaves it that.
#[test]
fn a_loaded_offset_does_not_hide_which_buffer_a_store_hits() {
    let mut sig = Signature::new(CallConv::SystemV);
    for _ in 0..4 {
        sig.params.push(AbiParam::new(I64));
    }
    sig.returns.push(AbiParam::new(I64));
    let mut func = Function::with_name_signature(UserFuncName::default(), sig);
    let mut ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut func, &mut ctx);
    let e = b.create_block();
    b.append_block_params_for_function_params(e);
    b.switch_to_block(e);
    let [ff, comb, _, _] = b.block_params(e).try_into().unwrap();
    let m = MemFlagsData::trusted();
    let which = b.ins().load(I64, m, ff, 0);
    let p = b.ins().select(which, comb, ff);
    let idx = b.ins().load(I64, m, ff, 8);
    let new = b.ins().load(I64, m, ff, 16);
    let old = b.ins().load(I64, m, comb, 0);
    let to = b.ins().iadd(p, idx);
    b.ins().store(m, new, to, 0);
    b.ins().store(m, old, comb, 8);
    let zero = b.ins().iconst(I64, 0);
    b.ins().return_(&[zero]);
    b.seal_all_blocks();
    let isa = cranelift_native::builder().unwrap();
    let flags = cranelift::codegen::settings::Flags::new(cranelift::codegen::settings::builder());
    b.finalize(isa.finish(flags).unwrap().frontend_config());
    let (f, _keep) = exec(&super::compile(&func).expect("compiles"));
    let f: unsafe extern "C" fn(*const u64, *mut u64, *mut u64, *mut u64) -> u64 =
        unsafe { std::mem::transmute(f) };
    let mut comb = [5u64, 6];
    let none = std::ptr::null_mut();
    unsafe { f([1u64, 0, 9].as_ptr(), comb.as_mut_ptr(), none, none) };
    assert_eq!(comb, [9, 5]);
}
