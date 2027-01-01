//! An assembler for the instructions the emitter uses.

use super::super::target::{R, W};
use super::super::{Assembled, wir::Symbol};

/// The zero register, where an instruction does not mean the stack pointer
/// by the same number.
pub const ZR: R = R(31);
pub const SP: R = R(31);
pub const LR: R = R(30);
pub const FP: R = R(29);

pub type Label = usize;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Cc {
    Eq = 0,
    Ne = 1,
    Hs = 2,
    Lo = 3,
    Hi = 8,
    Ls = 9,
    Ge = 10,
    Lt = 11,
    Gt = 12,
    Le = 13,
}

impl Cc {
    pub fn invert(self) -> Cc {
        match self {
            Cc::Eq => Cc::Ne,
            Cc::Ne => Cc::Eq,
            Cc::Hs => Cc::Lo,
            Cc::Lo => Cc::Hs,
            Cc::Hi => Cc::Ls,
            Cc::Ls => Cc::Hi,
            Cc::Ge => Cc::Lt,
            Cc::Lt => Cc::Ge,
            Cc::Gt => Cc::Le,
            Cc::Le => Cc::Gt,
        }
    }
}

/// What a conditional branch goes by.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum If {
    Flags(Cc),
    /// The register is nonzero, or is zero.
    Word {
        r: R,
        wide: bool,
        nonzero: bool,
    },
    /// The bit is set, or is clear.
    Bit {
        r: R,
        bit: u8,
        set: bool,
    },
}

impl If {
    pub fn invert(self) -> If {
        match self {
            If::Flags(cc) => If::Flags(cc.invert()),
            If::Word { r, wide, nonzero } => If::Word {
                r,
                wide,
                nonzero: !nonzero,
            },
            If::Bit { r, bit, set } => If::Bit { r, bit, set: !set },
        }
    }

    /// The instruction without its distance, and the bits that has.
    fn encoding(self) -> (u32, u32) {
        match self {
            If::Flags(cc) => (0x5400_0000 | cc as u32, 19),
            If::Word { r, wide, nonzero } => {
                let op = 0x3400_0000 | (wide as u32) << 31 | (nonzero as u32) << 24;
                (op | r.0 as u32, 19)
            }
            If::Bit { r, bit, set } => {
                let at = (bit as u32 >> 5) << 31 | (bit as u32 & 31) << 19;
                (0x3600_0000 | at | (set as u32) << 24 | r.0 as u32, 14)
            }
        }
    }
}

/// Three-operand instructions, by their code for 32 bits.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Alu {
    Add = 0x0b00_0000,
    Sub = 0x4b00_0000,
    Subs = 0x6b00_0000,
    And = 0x0a00_0000,
    Orr = 0x2a00_0000,
    Eor = 0x4a00_0000,
    Ands = 0x6a00_0000,
    Lsl = 0x1ac0_2000,
    Lsr = 0x1ac0_2400,
    Asr = 0x1ac0_2800,
    Ror = 0x1ac0_2c00,
    Mul = 0x1b00_7c00,
    /// Of 64 bits only.
    Umulh = 0x1bc0_7c00,
    /// Zero where the divisor is.
    Udiv = 0x1ac0_0800,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Un1 {
    Rbit = 0x5ac0_0000,
    Clz = 0x5ac0_1000,
}

/// `base + disp`, in reach of one instruction.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Mem {
    pub base: R,
    pub disp: i32,
}

impl Mem {
    pub fn new(base: R, disp: i32) -> Mem {
        Mem { base, disp }
    }
}

fn shift(w: W) -> u32 {
    match w {
        W::B1 => 0,
        W::B2 => 1,
        W::B4 => 2,
        W::B8 => 3,
    }
}

/// Whether a load or store of `w` reaches `disp` bytes past its base.
pub fn in_reach(w: W, disp: i32) -> bool {
    let s = shift(w);
    (-256..256).contains(&disp) || disp >= 0 && disp % (1 << s) == 0 && disp >> s < 4096
}

/// The immediate of `v` in a logical instruction: a run of ones, rotated,
/// repeated over the register.
pub fn bitmask(v: u64, wide: bool) -> Option<u32> {
    let v = match wide {
        true => v,
        false => (v & 0xffff_ffff) | v << 32,
    };
    if v == 0 || v == u64::MAX {
        return None;
    }
    let mut e = 64;
    while e > 2 && {
        let h = e / 2;
        let low = u64::MAX >> (64 - h);
        v & low == v >> h & low
    } {
        e /= 2;
    }
    let all = u64::MAX >> (64 - e);
    let x = v & all;
    let n = x.count_ones();
    // How far a run at the bottom has to go round to the right.
    let r = match x & 1 {
        0 => e - x.trailing_zeros(),
        _ => (x << (64 - e)).leading_ones(),
    };
    let r = if r == n && x == all >> (e - n) { 0 } else { r };
    let ones = all >> (e - n);
    let turned = match r {
        0 => ones,
        _ => (ones >> r | ones << (e - r)) & all,
    };
    if turned != x {
        return None;
    }
    let (big, size) = match e {
        64 => (1, 0),
        _ => (0, !(2 * e - 1) & 0x3f),
    };
    Some(big << 12 | r << 6 | size | (n - 1))
}

#[derive(Clone, Copy)]
enum Fix {
    Jump,
    If(If),
    /// The place of a label, into a register.
    Adr(R),
    /// A word of a table: its label from the table's.
    Entry(Label),
}

#[derive(Default)]
pub struct Asm {
    code: Vec<u32>,
    /// Where each label is, in words as first laid out.
    labels: Vec<usize>,
    fixes: Vec<(usize, Label, Fix)>,
    /// The first of the four instructions making an address, in words.
    symbols: Vec<(usize, Symbol)>,
}

const UNBOUND: usize = usize::MAX;

impl Asm {
    pub fn i(&mut self, w: u32) {
        self.code.push(w);
    }

    pub fn new_label(&mut self) -> Label {
        self.labels.push(UNBOUND);
        self.labels.len() - 1
    }

    pub fn bind(&mut self, l: Label) {
        self.labels[l] = self.code.len();
    }

    fn fix(&mut self, l: Label, f: Fix) {
        self.fixes.push((self.code.len(), l, f));
        self.code.push(0);
    }

    pub fn b(&mut self, l: Label) {
        self.fix(l, Fix::Jump);
    }

    pub fn b_if(&mut self, i: If, l: Label) {
        self.fix(l, Fix::If(i));
    }

    pub fn adr(&mut self, d: R, l: Label) {
        self.fix(l, Fix::Adr(d));
    }

    pub fn table_entry(&mut self, table: Label, l: Label) {
        self.fix(l, Fix::Entry(table));
    }

    /// Lays the code out with the shortest branches that reach.
    pub fn finish(self) -> Result<Vec<u8>, String> {
        Ok(self.finish_symbols()?.0)
    }

    /// The code, and where it wants which address.
    pub fn finish_symbols(self) -> Result<Assembled, String> {
        // Branches start short; those out of reach skip over a long one, and
        // that may put more out of reach.
        let mut long = vec![false; self.fixes.len()];
        let place = |long: &[bool]| {
            // The words added before each fix, and before each label.
            let mut before = Vec::with_capacity(long.len() + 1);
            let mut n = 0;
            for &l in long {
                before.push(n);
                n += l as usize;
            }
            before.push(n);
            let labels: Vec<usize> = self
                .labels
                .iter()
                .map(|&at| match at {
                    UNBOUND => UNBOUND,
                    _ => at + before[self.fixes.partition_point(|f| f.0 < at)],
                })
                .collect();
            (before, labels)
        };
        let (before, labels) = loop {
            let (before, labels) = place(&long);
            let mut grew = false;
            for (k, &(at, l, f)) in self.fixes.iter().enumerate() {
                let Fix::If(i) = f else { continue };
                let far = labels[l] as i64 - (at + before[k]) as i64;
                let reach = 1i64 << (i.encoding().1 - 1);
                if !long[k] && !(-reach..reach).contains(&far) {
                    long[k] = true;
                    grew = true;
                }
            }
            if !grew {
                break (before, labels);
            }
        };
        let mut out = Vec::with_capacity(4 * (self.code.len() + before[self.fixes.len()]));
        let mut fixes = self.fixes.iter().enumerate().peekable();
        let field = |far: i64, bits: u32| {
            let reach = 1i64 << (bits - 1);
            (-reach..reach)
                .contains(&far)
                .then_some(far as u32 & ((1 << bits) - 1))
                .ok_or("a branch out of reach")
        };
        for (at, &w) in self.code.iter().enumerate() {
            let Some((k, &(_, l, f))) = fixes.next_if(|f| f.1.0 == at) else {
                out.extend(w.to_le_bytes());
                continue;
            };
            debug_assert!(labels[l] != UNBOUND, "a label is bound");
            let far = labels[l] as i64 - (at + before[k]) as i64;
            let w = match f {
                Fix::Jump => 0x1400_0000 | field(far, 26)?,
                Fix::If(i) if long[k] => {
                    out.extend((i.invert().encoding().0 | 2 << 5).to_le_bytes());
                    0x1400_0000 | field(far - 1, 26)?
                }
                Fix::If(i) => {
                    let (w, bits) = i.encoding();
                    w | field(far, bits)? << 5
                }
                Fix::Adr(d) => 0x1000_0000 | field(far, 19)? << 5 | d.0 as u32,
                Fix::Entry(t) => (4 * (labels[l] as i64 - labels[t] as i64)) as u32,
            };
            out.extend(w.to_le_bytes());
        }
        let moved = |at: usize| at + before[self.fixes.partition_point(|f| f.0 < at)];
        let symbols = self.symbols.iter().map(|&(at, s)| (4 * moved(at), s));
        Ok((out, symbols.collect()))
    }

    fn rrr(&mut self, op: u32, wide: bool, d: R, n: R, m: R) {
        let regs = (m.0 as u32) << 16 | (n.0 as u32) << 5 | d.0 as u32;
        self.i(op | (wide as u32) << 31 | regs);
    }

    pub fn alu(&mut self, op: Alu, wide: bool, d: R, n: R, m: R) {
        self.rrr(op as u32, wide, d, n, m);
    }

    /// The last operand shifted by a constant first, which only logic,
    /// additions and subtractions have.
    pub fn alu_shifted(&mut self, op: Alu, wide: bool, d: R, n: R, m: R, by: (Alu, u32)) {
        let (by, k) = by;
        let by = match by {
            Alu::Lsl => 0,
            Alu::Lsr => 1,
            Alu::Asr => 2,
            _ => 3,
        };
        self.rrr(op as u32 | by << 22 | k << 10, wide, d, n, m);
    }

    /// Logic with the last operand inverted.
    pub fn alu_not(&mut self, op: Alu, wide: bool, d: R, n: R, m: R) {
        self.rrr(op as u32 | 1 << 21, wide, d, n, m);
    }

    /// `d = a + n * m`, or `a - n * m`.
    pub fn product(&mut self, sub: bool, wide: bool, d: R, a: R, n: R, m: R) {
        let op = 0x1b00_0000 | (sub as u32) << 15 | (a.0 as u32) << 10;
        self.rrr(op, wide, d, n, m);
    }

    /// The bits from `k` on of `low` with `high` above it.
    pub fn extract(&mut self, wide: bool, d: R, high: R, low: R, k: u32) {
        let w = if wide { 0x0040_0000 } else { 0 };
        self.rrr(0x1380_0000 | w | k << 10, wide, d, high, low);
    }

    /// `n` bits of `s` from `lo` on.
    pub fn bits(&mut self, wide: bool, d: R, s: R, lo: u32, n: u32) {
        self.field(0x5300_0000, wide, d, s, lo, lo + n - 1);
    }

    /// The low `n` bits of `s`, moved up by `to`.
    pub fn bits_to(&mut self, wide: bool, d: R, s: R, to: u32, n: u32) {
        let all = if wide { 64 } else { 32 };
        self.field(0x5300_0000, wide, d, s, all - to, n - 1);
    }

    pub fn un(&mut self, op: Un1, wide: bool, d: R, n: R) {
        self.rrr(op as u32, wide, d, n, R(0));
    }

    /// The bytes of 64 bits in reverse.
    pub fn rev(&mut self, d: R, n: R) {
        self.rrr(0x5ac0_0c00, true, d, n, R(0));
    }

    pub fn mov(&mut self, d: R, s: R) {
        if d != s {
            self.alu(Alu::Orr, true, d, ZR, s);
        }
    }

    pub fn logic_not(&mut self, wide: bool, d: R, s: R) {
        self.rrr(0x2a20_0000, wide, d, ZR, s);
    }

    pub fn mov_ri(&mut self, d: R, c: u64) {
        let halves = [0, 1, 2, 3].map(|k| (c >> (16 * k)) as u16);
        let (zeros, ones) = (
            halves.iter().filter(|&&h| h == 0).count(),
            halves.iter().filter(|&&h| h == u16::MAX).count(),
        );
        if zeros.max(ones) < 3
            && let Some(m) = bitmask(c, true)
        {
            self.i(0xb200_0000 | m << 10 | (ZR.0 as u32) << 5 | d.0 as u32);
            return;
        }
        // Start from all ones where that leaves less to fill in.
        let skip = if ones > zeros { u16::MAX } else { 0 };
        let mut first = true;
        for (k, h) in halves.into_iter().enumerate() {
            if h == skip && !(first && k == 3) {
                continue;
            }
            let (op, h) = match (first, skip) {
                (true, 0) => (0xd280_0000, h),
                (true, _) => (0x9280_0000, !h),
                _ => (0xf280_0000, h),
            };
            self.i(op | (k as u32) << 21 | (h as u32) << 5 | d.0 as u32);
            first = false;
        }
    }

    pub fn mov_symbol(&mut self, d: R, s: Symbol) {
        self.symbols.push((self.code.len(), s));
        for k in 0..4 {
            let op = if k == 0 { 0xd280_0000 } else { 0xf280_0000 };
            self.i(op | k << 21 | d.0 as u32);
        }
    }

    /// `d = n + k` for a `k` of 24 bits either way, without the flags; both
    /// may be the stack pointer. Not `wide`, it clears the upper half of `d`
    /// even where it adds nothing.
    pub fn add_ri(&mut self, wide: bool, d: R, n: R, k: i32) {
        let op = 0x1100_0000 | ((k < 0) as u32) << 30 | (wide as u32) << 31;
        let k = k.unsigned_abs();
        assert!(k < 1 << 24, "an addend of 24 bits");
        let mut n = n;
        for (s, part) in [(1, k >> 12), (0, k & 0xfff)] {
            if part != 0 || s == 0 && k == 0 && (n != d || !wide) {
                let imm = s << 22 | part << 10;
                self.i(op | imm | (n.0 as u32) << 5 | d.0 as u32);
                n = d;
            }
        }
    }

    /// Compares with `k`, if an instruction can hold it.
    pub fn cmp_ri(&mut self, wide: bool, n: R, k: u64) -> bool {
        let neg = match wide {
            true => k.wrapping_neg(),
            false => (k as u32).wrapping_neg() as u64,
        };
        for (op, k) in [(0x7100_0000, k), (0x3100_0000, neg)] {
            let imm = match k {
                0..=0xfff => (k as u32) << 10,
                _ if k & 0xfff == 0 && k < 1 << 24 => 1 << 22 | (k as u32 >> 12) << 10,
                _ => continue,
            };
            self.i(op | (wide as u32) << 31 | imm | (n.0 as u32) << 5 | ZR.0 as u32);
            return true;
        }
        false
    }

    /// `op` with the constant `k`, if an instruction can hold it.
    pub fn logic_ri(&mut self, op: Alu, wide: bool, d: R, n: R, k: u64) -> bool {
        let base = match op {
            Alu::And => 0x1200_0000,
            Alu::Orr => 0x3200_0000,
            Alu::Eor => 0x5200_0000,
            Alu::Ands => 0x7200_0000,
            _ => return false,
        };
        let Some(m) = bitmask(k, wide) else {
            return false;
        };
        self.i(base | (wide as u32) << 31 | m << 10 | (n.0 as u32) << 5 | d.0 as u32);
        true
    }

    fn field(&mut self, op: u32, wide: bool, d: R, n: R, immr: u32, imms: u32) {
        let w = if wide { 0x8040_0000 } else { 0 };
        self.i(op | w | immr << 16 | imms << 10 | (n.0 as u32) << 5 | d.0 as u32);
    }

    /// Shifts by a constant below the width.
    pub fn shift_ri(&mut self, op: Alu, wide: bool, d: R, n: R, k: u32) {
        let bits = if wide { 64 } else { 32 };
        match op {
            Alu::Lsl => self.field(0x5300_0000, wide, d, n, (bits - k) % bits, bits - 1 - k),
            Alu::Lsr => self.field(0x5300_0000, wide, d, n, k, bits - 1),
            Alu::Asr => self.field(0x1300_0000, wide, d, n, k, bits - 1),
            _ => {
                let w = if wide { 0x8040_0000 } else { 0 };
                self.rrr(0x1380_0000 | w | k << 10, wide, d, n, n);
            }
        }
    }

    pub fn zext(&mut self, w: W, d: R, n: R) {
        match w {
            W::B1 => self.field(0x5300_0000, false, d, n, 0, 7),
            W::B2 => self.field(0x5300_0000, false, d, n, 0, 15),
            W::B4 => self.alu(Alu::Orr, false, d, ZR, n),
            W::B8 => self.mov(d, n),
        }
    }

    /// Sign-extends to 64 bits.
    pub fn sext(&mut self, w: W, d: R, n: R) {
        match w {
            W::B8 => self.mov(d, n),
            _ => self.field(0x1300_0000, true, d, n, 0, (8 << shift(w)) - 1),
        }
    }

    /// `d = cc ? n : m`.
    pub fn csel(&mut self, d: R, n: R, m: R, cc: Cc) {
        self.rrr(0x1a80_0000 | (cc as u32) << 12, true, d, n, m);
    }

    /// `d = cc ? n : m + 1`.
    pub fn csinc(&mut self, d: R, n: R, m: R, cc: Cc) {
        self.rrr(0x1a80_0400 | (cc as u32) << 12, true, d, n, m);
    }

    pub fn cset(&mut self, d: R, cc: Cc) {
        self.csinc(d, ZR, ZR, cc.invert());
    }

    fn mem(&mut self, op: u32, w: W, m: Mem, t: R) {
        debug_assert!(in_reach(w, m.disp), "{m:?} in reach");
        let s = shift(w);
        let regs = s << 30 | (m.base.0 as u32) << 5 | t.0 as u32;
        if m.disp >= 0 && m.disp % (1 << s) == 0 {
            let k = (m.disp >> s) as u32;
            self.i(op | 0x0100_0000 | k << 10 | regs);
        } else {
            self.i(op | (m.disp as u32 & 0x1ff) << 12 | regs);
        }
    }

    pub fn load(&mut self, w: W, d: R, m: Mem) {
        self.mem(0x3840_0000, w, m, d);
    }

    pub fn load_sx(&mut self, w: W, d: R, m: Mem) {
        match w {
            W::B8 => self.load(w, d, m),
            _ => self.mem(0x3880_0000, w, m, d),
        }
    }

    pub fn store(&mut self, w: W, m: Mem, s: R) {
        self.mem(0x3800_0000, w, m, s);
    }

    /// Loads eight bytes at `base + 8 * index`.
    pub fn load_at(&mut self, d: R, base: R, index: R) {
        self.rrr(0xf860_7800, true, d, base, index);
    }

    /// Loads four bytes at `base + 4 * index`, sign-extended.
    pub fn load_sw_at(&mut self, d: R, base: R, index: R) {
        self.rrr(0xb8a0_7800, true, d, base, index);
    }

    /// Two words at `sp + disp`.
    pub fn store_pair(&mut self, a: R, b: R, disp: i32) {
        self.pair(0xa900_0000, a, b, disp);
    }

    pub fn load_pair(&mut self, a: R, b: R, disp: i32) {
        self.pair(0xa940_0000, a, b, disp);
    }

    fn pair(&mut self, op: u32, a: R, b: R, disp: i32) {
        debug_assert!((-512..512).contains(&disp) && disp % 8 == 0);
        let k = (disp / 8) as u32 & 0x7f;
        self.i(op | k << 15 | (b.0 as u32) << 10 | (SP.0 as u32) << 5 | a.0 as u32);
    }

    /// Counts the ones of `n` by way of a vector register.
    pub fn popcnt(&mut self, d: R, n: R) {
        self.i(0x9e67_0000 | (n.0 as u32) << 5 | 31);
        self.i(0x0e20_5800 | 31 << 5 | 31);
        self.i(0x0e31_b800 | 31 << 5 | 31);
        self.i(0x1e26_0000 | 31 << 5 | d.0 as u32);
    }

    pub fn br(&mut self, r: R) {
        self.i(0xd61f_0000 | (r.0 as u32) << 5);
    }

    pub fn blr(&mut self, r: R) {
        self.i(0xd63f_0000 | (r.0 as u32) << 5);
    }

    pub fn ret(&mut self) {
        self.i(0xd65f_03c0);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Written out by another assembler.
    const WANT: &str = include_str!("asm.txt");

    fn sample() -> Vec<u32> {
        let mut a = Asm::default();
        let (x, y, z) = (R(3), R(21), R(14));
        for wide in [true, false] {
            for op in [
                Alu::Add,
                Alu::Sub,
                Alu::Subs,
                Alu::And,
                Alu::Orr,
                Alu::Eor,
                Alu::Ands,
                Alu::Lsl,
                Alu::Lsr,
                Alu::Asr,
                Alu::Ror,
                Alu::Mul,
            ] {
                a.alu(op, wide, x, y, z);
            }
            for by in [Alu::Lsl, Alu::Lsr, Alu::Asr] {
                a.alu_shifted(Alu::Sub, wide, x, y, z, (by, 9));
            }
            a.alu_shifted(Alu::Eor, wide, x, y, z, (Alu::Ror, 31));
            for op in [Alu::And, Alu::Orr, Alu::Eor] {
                a.alu_not(op, wide, x, y, z);
            }
            a.product(false, wide, x, R(7), y, z);
            a.product(true, wide, x, R(7), y, z);
            a.extract(wide, x, y, z, 13);
            a.bits(wide, x, y, 5, 11);
            a.bits_to(wide, x, y, 5, 11);
            for op in [Alu::Lsl, Alu::Lsr, Alu::Asr, Alu::Ror] {
                a.shift_ri(op, wide, x, y, 5);
            }
            a.un(Un1::Rbit, wide, x, y);
            a.un(Un1::Clz, wide, x, y);
            a.add_ri(wide, x, y, 0x12_3456);
            a.add_ri(wide, x, y, -7);
            a.add_ri(wide, x, y, 0);
            assert!(a.cmp_ri(wide, x, 0xfff));
            assert!(a.cmp_ri(wide, x, 0xf000));
            assert!(a.cmp_ri(wide, x, if wide { u64::MAX } else { 0xffff_ffff }));
            assert!(!a.cmp_ri(wide, x, 0x1001));
            for op in [Alu::And, Alu::Orr, Alu::Eor, Alu::Ands] {
                assert!(a.logic_ri(op, wide, x, y, 0x3fc));
            }
        }
        a.alu(Alu::Umulh, true, x, y, z);
        a.alu(Alu::Udiv, true, x, y, z);
        a.logic_not(true, x, y);
        a.logic_not(false, x, y);
        a.rev(x, y);
        a.mov(x, y);
        for w in [W::B1, W::B2, W::B4] {
            a.zext(w, x, y);
            a.sext(w, x, y);
        }
        a.csel(x, y, z, Cc::Hi);
        a.csinc(x, y, z, Cc::Lt);
        a.cset(x, Cc::Eq);
        for w in [W::B1, W::B2, W::B4, W::B8] {
            for disp in [0, 8, 4088, -3, 255] {
                a.load(w, x, Mem::new(y, disp));
                a.store(w, Mem::new(y, disp), z);
                if w != W::B8 {
                    a.load_sx(w, x, Mem::new(y, disp));
                }
            }
        }
        a.load_at(x, y, z);
        a.load_sw_at(x, y, z);
        a.store_pair(x, y, 16);
        a.load_pair(FP, LR, 504);
        a.popcnt(x, y);
        a.br(y);
        a.blr(y);
        a.ret();
        let l = a.new_label();
        a.bind(l);
        for i in [
            If::Flags(Cc::Ls),
            If::Word {
                r: x,
                wide: true,
                nonzero: true,
            },
            If::Word {
                r: x,
                wide: false,
                nonzero: false,
            },
            If::Bit {
                r: x,
                bit: 40,
                set: true,
            },
            If::Bit {
                r: x,
                bit: 7,
                set: false,
            },
        ] {
            a.b_if(i, l);
        }
        a.b(l);
        a.adr(x, l);
        words(&a.finish().unwrap())
    }

    fn words(code: &[u8]) -> Vec<u32> {
        let word = |w: &[u8]| u32::from_le_bytes(w.try_into().unwrap());
        code.chunks(4).map(word).collect()
    }

    #[test]
    fn instructions_read_as_another_assembler_writes_them() {
        let got = sample();
        let want: Vec<(u32, &str)> = WANT
            .lines()
            .map(|l| l.split_once(' ').expect("a word and its text"))
            .map(|(w, text)| (u32::from_str_radix(w, 16).unwrap(), text))
            .collect();
        for (k, (g, (w, text))) in got.iter().zip(&want).enumerate() {
            assert_eq!(g, w, "line {k}: {g:08x}, not {w:08x} {text}");
        }
        assert_eq!(got.len(), want.len());
    }

    /// The value a logical immediate stands for, as the manual decodes it.
    fn decode(m: u32) -> u64 {
        let (n, r, s) = (m >> 12, m >> 6 & 63, m & 63);
        let len = 31 - (n << 6 | (!s & 63)).leading_zeros();
        let e = 1u32 << len;
        let ones = (1u128 << ((s & (e - 1)) + 1)) - 1;
        let r = r & (e - 1);
        let turned = (ones >> r | ones << (e - r)) & ((1u128 << e) - 1);
        (0..64 / e).fold(0, |v, k| v | (turned as u64) << (e * k))
    }

    #[test]
    fn logical_immediates_stand_for_their_values() {
        let mut seen = 0;
        for e in [2u32, 4, 8, 16, 32, 64] {
            for n in 1..e {
                for r in 0..e {
                    let ones = (1u128 << n) - 1;
                    let x = (ones >> r | ones << (e - r)) & ((1u128 << e) - 1);
                    let v = (0..64 / e).fold(0u64, |v, k| v | (x as u64) << (e * k));
                    let m = bitmask(v, true).unwrap_or_else(|| panic!("{v:x} has a form"));
                    assert_eq!(decode(m), v);
                    seen += 1;
                    if e < 64 {
                        assert_eq!(bitmask(v as u32 as u64, false), Some(m));
                    }
                }
            }
        }
        assert_eq!(seen, 2 + 12 + 56 + 240 + 992 + 4032);
        let mut x = 1u64;
        for _ in 0..100_000 {
            x = x.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(1);
            for v in [x, x >> (x & 63), x | x >> 7, (x >> 32) * 0x1_0000_0001] {
                if let Some(m) = bitmask(v, true) {
                    assert_eq!(decode(m), v);
                }
            }
        }
    }

    /// Runs the moves of `mov_ri`.
    #[test]
    fn constants_come_out_whole() {
        let mut x = 7u64;
        let mut all = vec![0, 1, u64::MAX, 0xffff_ffff, !0xffff, 1 << 63, 0xffff << 48];
        for _ in 0..20_000 {
            x = x.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(1);
            let hole = 0xffffu64 << (16 * (x >> 62));
            all.extend([x, x & !hole, x | hole, x >> (x >> 58), !(x >> (x >> 58))]);
        }
        for c in all {
            let mut a = Asm::default();
            a.mov_ri(R(5), c);
            let mut v = 0u64;
            for w in words(&a.finish().unwrap()) {
                let (at, h) = (16 * (w >> 21 & 3), (w >> 5 & 0xffff) as u64);
                v = match w >> 23 {
                    0x1a5 => h << at,
                    0x125 => !(h << at),
                    0x1e5 => v & !(0xffff << at) | h << at,
                    _ => decode(w >> 10 & 0x1fff),
                };
            }
            assert_eq!(v, c);
        }
    }

    /// Follows every branch of code whose blocks lie just in and just out of
    /// reach of each other.
    #[test]
    fn branches_out_of_reach_go_the_long_way() {
        let bit = If::Bit {
            r: R(1),
            bit: 3,
            set: true,
        };
        for (i, reach) in [(bit, 1 << 13), (If::Flags(Cc::Lo), 1 << 18)] {
            for gap in [reach - 4, reach - 3, reach - 2, reach - 1, reach, reach + 1] {
                let mut a = Asm::default();
                let (top, end) = (a.new_label(), a.new_label());
                a.bind(top);
                a.i(0);
                a.b_if(i, end);
                a.b_if(i, end);
                (0..gap - 1).for_each(|_| a.i(0));
                a.b_if(i, top);
                a.bind(end);
                a.i(1);
                let code = words(&a.finish().unwrap());
                let last = code.len() as i64 - 1;
                let mut found = Vec::new();
                let mut at = 0;
                while at < code.len() {
                    let w = code[at];
                    let near = |w: u32| {
                        let bits = i.encoding().1;
                        ((w >> 5 << (32 - bits)) as i32 >> (32 - bits)) as i64
                    };
                    let short = i.encoding().0;
                    let mask = if i == bit { 0xfff8_001f } else { 0xff00_001f };
                    if w & mask == short {
                        found.push(at as i64 + near(w));
                    } else if w & mask == i.invert().encoding().0 {
                        assert_eq!(near(w), 2);
                        let far = (code[at + 1] << 6) as i32 >> 6;
                        assert_eq!(code[at + 1] >> 26, 5);
                        found.push(at as i64 + 1 + far as i64);
                        at += 1;
                    }
                    at += 1;
                }
                assert_eq!(found, [last, last, 0], "{i:?} over {gap}");
            }
        }
    }
}
