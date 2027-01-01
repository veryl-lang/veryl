//! An encoder of the x86-64 instructions that the emitter uses.

use super::super::target::{R, W, X};
use super::super::{Assembled, wir::Symbol};

pub const RAX: R = R(0);
pub const RCX: R = R(1);
pub const RDX: R = R(2);
pub const RBX: R = R(3);
pub const RSP: R = R(4);
pub const RBP: R = R(5);
pub const RSI: R = R(6);
pub const RDI: R = R(7);
pub const R8: R = R(8);
pub const R9: R = R(9);
pub const R10: R = R(10);
pub const R11: R = R(11);
pub const R12: R = R(12);
pub const R13: R = R(13);
pub const R14: R = R(14);
pub const R15: R = R(15);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Mem {
    pub base: R,
    pub index: Option<(R, u8)>,
    pub disp: i32,
}

impl Mem {
    pub fn new(base: R, disp: i32) -> Self {
        Self {
            base,
            index: None,
            disp,
        }
    }
}

/// The last operand of a vector instruction.
#[derive(Clone, Copy)]
pub enum Rm {
    X(X),
    G(R),
    M(Mem),
    /// Data placed after the code.
    L(Label),
}

/// x86 condition codes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Cc {
    B = 2,
    Ae = 3,
    E = 4,
    Ne = 5,
    Be = 6,
    A = 7,
    L = 0xc,
    Ge = 0xd,
    Le = 0xe,
    G = 0xf,
}

impl Cc {
    pub fn invert(self) -> Cc {
        match self {
            Cc::B => Cc::Ae,
            Cc::Ae => Cc::B,
            Cc::E => Cc::Ne,
            Cc::Ne => Cc::E,
            Cc::Be => Cc::A,
            Cc::A => Cc::Be,
            Cc::L => Cc::Ge,
            Cc::Ge => Cc::L,
            Cc::Le => Cc::G,
            Cc::G => Cc::Le,
        }
    }
}

/// ALU operations sharing the 0x01..0x3b / 0x81 /digit encodings.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Alu {
    Add = 0,
    Or = 1,
    And = 4,
    Sub = 5,
    Xor = 6,
    Cmp = 7,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shift {
    Ror = 1,
    Shl = 4,
    Shr = 5,
    Sar = 7,
}

pub type Label = usize;

#[derive(Default)]
pub struct Asm {
    pub code: Vec<u8>,
    labels: Vec<Option<usize>>,
    fixups: Vec<(usize, Label)>,
    /// The jumps among the fixups, by index, made short where they can be.
    jumps: Vec<usize>,
    table_fixups: Vec<(usize, Label, Label)>,
    /// Where the code holds the eight bytes of an address.
    pub symbols: Vec<(usize, Symbol)>,
}

impl Asm {
    pub fn new_label(&mut self) -> Label {
        self.labels.push(None);
        self.labels.len() - 1
    }

    pub fn bind(&mut self, l: Label) {
        self.labels[l] = Some(self.code.len());
    }

    /// Gives the jumps that reach their label with one byte that form.
    fn shorten(&mut self) -> Result<(), String> {
        // Where a jump starts, and the bytes its short form saves.
        let long = |code: &[u8], pos: usize| match code[pos - 1] {
            0xe9 => (pos - 1, 3),
            _ => (pos - 2, 4),
        };
        let at: Vec<(usize, usize, usize)> = self
            .jumps
            .iter()
            .map(|&k| {
                let (start, saved) = long(&self.code, self.fixups[k].0);
                let to = self.labels[self.fixups[k].1].ok_or("unbound label")?;
                Ok((start, saved, to))
            })
            .collect::<Result<_, String>>()?;
        let mut short = vec![true; at.len()];
        // The bytes saved ahead of each jump, then of the end.
        let mut saved = vec![0; at.len() + 1];
        loop {
            for (k, &(_, n, _)) in at.iter().enumerate() {
                saved[k + 1] = saved[k] + if short[k] { n } else { 0 };
            }
            let new = |x: usize| x - saved[at.partition_point(|j| j.0 < x)];
            let mut same = true;
            for (k, &(start, _, to)) in at.iter().enumerate() {
                let rel = new(to) as i64 - (start - saved[k] + 2) as i64;
                if short[k] && i8::try_from(rel).is_err() {
                    short[k] = false;
                    same = false;
                }
            }
            if same {
                break;
            }
        }
        let new = |x: usize| x - saved[at.partition_point(|j| j.0 < x)];
        let mut code = Vec::with_capacity(self.code.len());
        let mut from = 0;
        for (k, &(start, n, to)) in at.iter().enumerate() {
            if !short[k] {
                continue;
            }
            code.extend_from_slice(&self.code[from..start]);
            let rel = new(to) as i64 - (code.len() + 2) as i64;
            code.push(match self.code[start] {
                0xe9 => 0xeb,
                _ => self.code[start + 1] - 0x10,
            });
            code.push(rel as i8 as u8);
            from = start + n + 2;
        }
        code.extend_from_slice(&self.code[from..]);
        let mut gone = vec![false; self.fixups.len()];
        for (&k, &s) in self.jumps.iter().zip(&short) {
            gone[k] = s;
        }
        let mut k = 0;
        self.fixups.retain(|_| {
            k += 1;
            !gone[k - 1]
        });
        for f in &mut self.fixups {
            f.0 = new(f.0);
        }
        for f in &mut self.table_fixups {
            f.0 = new(f.0);
        }
        for s in &mut self.symbols {
            s.0 = new(s.0);
        }
        for l in self.labels.iter_mut().flatten() {
            *l = new(*l);
        }
        self.code = code;
        Ok(())
    }

    pub fn finish(self) -> Result<Vec<u8>, String> {
        Ok(self.finish_symbols()?.0)
    }

    /// The code, and where it wants which address.
    pub fn finish_symbols(mut self) -> Result<Assembled, String> {
        self.shorten()?;
        for &(pos, l) in &self.fixups {
            let target = self.labels[l].ok_or("unbound label")?;
            let rel = target as i64 - (pos as i64 + 4);
            self.code[pos..pos + 4].copy_from_slice(&(rel as i32).to_le_bytes());
        }
        for &(pos, table, target) in &self.table_fixups {
            let t = self.labels[table].ok_or("unbound label")? as i64;
            let g = self.labels[target].ok_or("unbound label")? as i64;
            self.code[pos..pos + 4].copy_from_slice(&((g - t) as i32).to_le_bytes());
        }
        Ok((self.code, self.symbols))
    }

    fn b(&mut self, x: u8) {
        self.code.push(x);
    }

    fn rel32(&mut self, l: Label) {
        self.fixups.push((self.code.len(), l));
        self.code.extend_from_slice(&[0; 4]);
    }

    /// REX prefix. `byte_regs` forces one so spl/bpl/sil/dil are addressable.
    fn rex(&mut self, w: bool, reg: u8, index: u8, base: u8, byte_regs: bool) {
        let v = 0x40 | ((w as u8) << 3) | ((reg >> 3) << 2) | ((index >> 3) << 1) | (base >> 3);
        if v != 0x40 || byte_regs {
            self.b(v);
        }
    }

    fn modrm_rr(&mut self, reg: u8, rm: u8) {
        self.b(0xc0 | ((reg & 7) << 3) | (rm & 7));
    }

    fn modrm_mem(&mut self, reg: u8, m: Mem) {
        let base = m.base.0;
        let disp = m.disp;
        let (md, dsize) = if disp == 0 && (base & 7) != 5 {
            (0u8, 0)
        } else if (-128..=127).contains(&disp) {
            (1u8, 1)
        } else {
            (2u8, 4)
        };
        if let Some((idx, scale)) = m.index {
            let ss = match scale {
                1 => 0,
                2 => 1,
                4 => 2,
                _ => 3,
            };
            self.b((md << 6) | ((reg & 7) << 3) | 4);
            self.b((ss << 6) | ((idx.0 & 7) << 3) | (base & 7));
        } else if (base & 7) == 4 {
            self.b((md << 6) | ((reg & 7) << 3) | 4);
            self.b(0x24);
        } else {
            self.b((md << 6) | ((reg & 7) << 3) | (base & 7));
        }
        match dsize {
            1 => self.b(disp as i8 as u8),
            4 => self.code.extend_from_slice(&disp.to_le_bytes()),
            _ => {}
        }
    }

    fn mem_rex(&mut self, w: bool, reg: u8, m: Mem, byte_regs: bool) {
        let idx = m.index.map(|(r, _)| r.0).unwrap_or(0);
        self.rex(w, reg, idx, m.base.0, byte_regs);
    }

    // ---- moves ---------------------------------------------------------

    pub fn mov_rr(&mut self, w: W, dst: R, src: R) {
        if dst == src && w == W::B8 {
            return;
        }
        self.rex(w == W::B8, src.0, 0, dst.0, false);
        self.b(0x89);
        self.modrm_rr(src.0, dst.0);
    }

    pub fn mov_ri(&mut self, dst: R, imm: u64) {
        if imm <= u32::MAX as u64 {
            self.rex(false, 0, 0, dst.0, false);
            self.b(0xb8 + (dst.0 & 7));
            self.code.extend_from_slice(&(imm as u32).to_le_bytes());
        } else if (imm as i64) >= i32::MIN as i64 && (imm as i64) <= i32::MAX as i64 {
            self.rex(true, 0, 0, dst.0, false);
            self.b(0xc7);
            self.modrm_rr(0, dst.0);
            self.code.extend_from_slice(&(imm as i32).to_le_bytes());
        } else {
            self.rex(true, 0, 0, dst.0, false);
            self.b(0xb8 + (dst.0 & 7));
            self.code.extend_from_slice(&imm.to_le_bytes());
        }
    }

    pub fn mov_symbol(&mut self, dst: R, s: Symbol) {
        self.rex(true, 0, 0, dst.0, false);
        self.b(0xb8 + (dst.0 & 7));
        self.symbols.push((self.code.len(), s));
        self.code.extend_from_slice(&[0; 8]);
    }

    /// Zero-extending load of `w` bytes.
    pub fn load(&mut self, w: W, dst: R, m: Mem) {
        match w {
            W::B1 => {
                self.mem_rex(false, dst.0, m, false);
                self.b(0x0f);
                self.b(0xb6);
            }
            W::B2 => {
                self.mem_rex(false, dst.0, m, false);
                self.b(0x0f);
                self.b(0xb7);
            }
            W::B4 => {
                self.mem_rex(false, dst.0, m, false);
                self.b(0x8b);
            }
            W::B8 => {
                self.mem_rex(true, dst.0, m, false);
                self.b(0x8b);
            }
        }
        self.modrm_mem(dst.0, m);
    }

    /// Sign-extending load of `w` bytes into 64 bits.
    pub fn load_sx(&mut self, w: W, dst: R, m: Mem) {
        self.mem_rex(true, dst.0, m, false);
        match w {
            W::B1 => {
                self.b(0x0f);
                self.b(0xbe);
            }
            W::B2 => {
                self.b(0x0f);
                self.b(0xbf);
            }
            W::B4 => self.b(0x63),
            W::B8 => self.b(0x8b),
        }
        self.modrm_mem(dst.0, m);
    }

    pub fn store(&mut self, w: W, m: Mem, src: R) {
        match w {
            W::B1 => {
                self.mem_rex(false, src.0, m, src.0 >= 4);
                self.b(0x88);
            }
            W::B2 => {
                self.b(0x66);
                self.mem_rex(false, src.0, m, false);
                self.b(0x89);
            }
            W::B4 => {
                self.mem_rex(false, src.0, m, false);
                self.b(0x89);
            }
            W::B8 => {
                self.mem_rex(true, src.0, m, false);
                self.b(0x89);
            }
        }
        self.modrm_mem(src.0, m);
    }

    /// Store of an immediate; `imm` must fit the width (sign-extended imm32 for B8).
    pub fn store_imm(&mut self, w: W, m: Mem, imm: i64) {
        match w {
            W::B1 => {
                self.mem_rex(false, 0, m, false);
                self.b(0xc6);
                self.modrm_mem(0, m);
                self.b(imm as u8);
            }
            W::B2 => {
                self.b(0x66);
                self.mem_rex(false, 0, m, false);
                self.b(0xc7);
                self.modrm_mem(0, m);
                self.code.extend_from_slice(&(imm as u16).to_le_bytes());
            }
            W::B4 | W::B8 => {
                self.mem_rex(w == W::B8, 0, m, false);
                self.b(0xc7);
                self.modrm_mem(0, m);
                self.code.extend_from_slice(&(imm as i32).to_le_bytes());
            }
        }
    }

    pub fn lea(&mut self, dst: R, m: Mem) {
        self.lea_as(true, dst, m);
    }

    pub fn lea_as(&mut self, wide: bool, dst: R, m: Mem) {
        self.mem_rex(wide, dst.0, m, false);
        self.b(0x8d);
        self.modrm_mem(dst.0, m);
    }

    pub fn lea_rip(&mut self, dst: R, l: Label) {
        self.rex(true, dst.0, 0, 0, false);
        self.b(0x8d);
        self.b(((dst.0 & 7) << 3) | 5);
        self.rel32(l);
    }

    /// movzx to 32 bits from the low `w` bytes of a register (B4: mov r32,r32).
    pub fn zext_rr(&mut self, w: W, dst: R, src: R) {
        match w {
            W::B1 => {
                self.rex(false, dst.0, 0, src.0, src.0 >= 4);
                self.b(0x0f);
                self.b(0xb6);
            }
            W::B2 => {
                self.rex(false, dst.0, 0, src.0, false);
                self.b(0x0f);
                self.b(0xb7);
            }
            W::B4 => {
                self.rex(false, dst.0, 0, src.0, false);
                self.b(0x8b);
            }
            W::B8 => {
                self.mov_rr(W::B8, dst, src);
                return;
            }
        }
        self.modrm_rr(dst.0, src.0);
    }

    /// movsx to 64 bits from the low `w` bytes of a register.
    pub fn sext_rr(&mut self, w: W, dst: R, src: R) {
        if w == W::B8 {
            self.mov_rr(W::B8, dst, src);
            return;
        }
        self.rex(true, dst.0, 0, src.0, w == W::B1 && src.0 >= 4);
        match w {
            W::B1 => {
                self.b(0x0f);
                self.b(0xbe);
            }
            W::B2 => {
                self.b(0x0f);
                self.b(0xbf);
            }
            W::B4 | W::B8 => self.b(0x63),
        }
        self.modrm_rr(dst.0, src.0);
    }

    // ---- arithmetic ----------------------------------------------------

    /// `dst op= src`; `wide` selects the 64-bit form, else 32-bit.
    pub fn alu_rr(&mut self, op: Alu, wide: bool, dst: R, src: R) {
        self.rex(wide, src.0, 0, dst.0, false);
        self.b(((op as u8) << 3) | 1);
        self.modrm_rr(src.0, dst.0);
    }

    pub fn alu_rm(&mut self, op: Alu, wide: bool, dst: R, m: Mem) {
        self.mem_rex(wide, dst.0, m, false);
        self.b(((op as u8) << 3) | 3);
        self.modrm_mem(dst.0, m);
    }

    /// `op dst, [m]` at width `w`, which below 32 bits leaves the rest of
    /// `dst` as it is.
    pub fn alu_rm_low(&mut self, op: Alu, w: W, dst: R, m: Mem) {
        if w == W::B2 {
            self.b(0x66);
        }
        self.mem_rex(w == W::B8, dst.0, m, w == W::B1 && dst.0 >= 4);
        self.b(((op as u8) << 3) | if w == W::B1 { 2 } else { 3 });
        self.modrm_mem(dst.0, m);
    }

    /// `op [m], src` at width `w`.
    pub fn alu_mr(&mut self, op: Alu, w: W, m: Mem, src: R) {
        if w == W::B2 {
            self.b(0x66);
        }
        self.mem_rex(w == W::B8, src.0, m, w == W::B1);
        self.b(((op as u8) << 3) | if w == W::B1 { 0 } else { 1 });
        self.modrm_mem(src.0, m);
    }

    /// `op [m], imm` at width `w`; `imm` must fit the width's immediate.
    pub fn alu_mi(&mut self, op: Alu, w: W, m: Mem, imm: i32) {
        if w == W::B2 {
            self.b(0x66);
        }
        self.mem_rex(w == W::B8, 0, m, false);
        if w == W::B1 {
            self.b(0x80);
            self.modrm_mem(op as u8, m);
            self.b(imm as u8);
        } else if (-128..=127).contains(&imm) {
            self.b(0x83);
            self.modrm_mem(op as u8, m);
            self.b(imm as i8 as u8);
        } else {
            self.b(0x81);
            self.modrm_mem(op as u8, m);
            if w == W::B2 {
                self.code.extend_from_slice(&(imm as i16).to_le_bytes());
            } else {
                self.code.extend_from_slice(&imm.to_le_bytes());
            }
        }
    }

    pub fn alu_ri(&mut self, op: Alu, wide: bool, dst: R, imm: i32) {
        self.rex(wide, 0, 0, dst.0, false);
        if (-128..=127).contains(&imm) {
            self.b(0x83);
            self.modrm_rr(op as u8, dst.0);
            self.b(imm as i8 as u8);
        } else {
            self.b(0x81);
            self.modrm_rr(op as u8, dst.0);
            self.code.extend_from_slice(&imm.to_le_bytes());
        }
    }

    pub fn test_rr(&mut self, wide: bool, a: R, b: R) {
        self.rex(wide, b.0, 0, a.0, false);
        self.b(0x85);
        self.modrm_rr(b.0, a.0);
    }

    pub fn test_ri(&mut self, wide: bool, a: R, imm: i32) {
        self.rex(wide, 0, 0, a.0, false);
        self.b(0xf7);
        self.modrm_rr(0, a.0);
        self.code.extend_from_slice(&imm.to_le_bytes());
    }

    /// `test byte [m], imm`.
    pub fn test_mi8(&mut self, m: Mem, imm: u8) {
        self.mem_rex(false, 0, m, false);
        self.b(0xf6);
        self.modrm_mem(0, m);
        self.b(imm);
    }

    /// Sets the carry flag to bit `n` of `a`.
    pub fn bt_ri(&mut self, a: R, n: u8) {
        self.rex(true, 0, 0, a.0, false);
        self.b(0x0f);
        self.b(0xba);
        self.modrm_rr(4, a.0);
        self.b(n);
    }

    /// Sets bit `n` of the eight bytes at `m`.
    pub fn bts_mi(&mut self, m: Mem, n: u8) {
        self.mem_rex(true, 0, m, false);
        self.b(0x0f);
        self.b(0xba);
        self.modrm_mem(5, m);
        self.b(n);
    }

    pub fn imul_rr(&mut self, wide: bool, dst: R, src: R) {
        self.rex(wide, dst.0, 0, src.0, false);
        self.b(0x0f);
        self.b(0xaf);
        self.modrm_rr(dst.0, src.0);
    }

    pub fn imul_rm(&mut self, wide: bool, dst: R, m: Mem) {
        self.mem_rex(wide, dst.0, m, false);
        self.b(0x0f);
        self.b(0xaf);
        self.modrm_mem(dst.0, m);
    }

    pub fn imul_rri(&mut self, wide: bool, dst: R, src: R, imm: i32) {
        self.rex(wide, dst.0, 0, src.0, false);
        self.b(0x69);
        self.modrm_rr(dst.0, src.0);
        self.code.extend_from_slice(&imm.to_le_bytes());
    }

    /// RDX:RAX = RAX * `r`, unsigned.
    pub fn mul(&mut self, r: R) {
        self.rex(true, 0, 0, r.0, false);
        self.b(0xf7);
        self.modrm_rr(4, r.0);
    }

    /// `RDX:RAX` by `r`, the quotient to `RAX`.
    pub fn div(&mut self, r: R) {
        self.rex(true, 0, 0, r.0, false);
        self.b(0xf7);
        self.modrm_rr(6, r.0);
    }

    pub fn neg(&mut self, wide: bool, r: R) {
        self.rex(wide, 0, 0, r.0, false);
        self.b(0xf7);
        self.modrm_rr(3, r.0);
    }

    pub fn popcnt(&mut self, dst: R, src: R) {
        self.b(0xf3);
        self.rex(true, dst.0, 0, src.0, false);
        self.b(0x0f);
        self.b(0xb8);
        self.modrm_rr(dst.0, src.0);
    }

    pub fn tzcnt(&mut self, dst: R, src: R) {
        self.b(0xf3);
        self.rex(true, dst.0, 0, src.0, false);
        self.b(0x0f);
        self.b(0xbc);
        self.modrm_rr(dst.0, src.0);
    }

    /// `src` without its lowest set bit (BMI1).
    pub fn blsr(&mut self, dst: R, src: R) {
        let b = if src.0 < 8 { 0x20 } else { 0 };
        self.b(0xc4);
        self.b(0xc0 | b | 0x02);
        self.b(0x80 | ((!dst.0 & 15) << 3));
        self.b(0xf3);
        self.modrm_rr(1, src.0);
    }

    pub fn bswap(&mut self, r: R) {
        self.rex(true, 0, 0, r.0, false);
        self.b(0x0f);
        self.b(0xc8 + (r.0 & 7));
    }

    pub fn not(&mut self, wide: bool, r: R) {
        self.rex(wide, 0, 0, r.0, false);
        self.b(0xf7);
        self.modrm_rr(2, r.0);
    }

    pub fn shift_ri(&mut self, op: Shift, wide: bool, r: R, n: u8) {
        self.rex(wide, 0, 0, r.0, false);
        self.b(0xc1);
        self.modrm_rr(op as u8, r.0);
        self.b(n);
    }

    pub fn shift_cl(&mut self, op: Shift, wide: bool, r: R) {
        self.rex(wide, 0, 0, r.0, false);
        self.b(0xd3);
        self.modrm_rr(op as u8, r.0);
    }

    pub fn setcc(&mut self, cc: Cc, r: R) {
        self.rex(false, 0, 0, r.0, r.0 >= 4);
        self.b(0x0f);
        self.b(0x90 + cc as u8);
        self.modrm_rr(0, r.0);
    }

    pub fn cmov(&mut self, cc: Cc, wide: bool, dst: R, src: R) {
        self.rex(wide, dst.0, 0, src.0, false);
        self.b(0x0f);
        self.b(0x40 + cc as u8);
        self.modrm_rr(dst.0, src.0);
    }

    pub fn cmov_rm(&mut self, cc: Cc, wide: bool, dst: R, m: Mem) {
        self.mem_rex(wide, dst.0, m, false);
        self.b(0x0f);
        self.b(0x40 + cc as u8);
        self.modrm_mem(dst.0, m);
    }

    // ---- control -------------------------------------------------------

    pub fn jcc(&mut self, cc: Cc, l: Label) {
        self.b(0x0f);
        self.b(0x80 + cc as u8);
        self.jumps.push(self.fixups.len());
        self.rel32(l);
    }

    pub fn jmp(&mut self, l: Label) {
        self.b(0xe9);
        self.jumps.push(self.fixups.len());
        self.rel32(l);
    }

    pub fn jmp_r(&mut self, r: R) {
        self.rex(false, 0, 0, r.0, false);
        self.b(0xff);
        self.modrm_rr(4, r.0);
    }

    pub fn call_r(&mut self, r: R) {
        self.rex(false, 0, 0, r.0, false);
        self.b(0xff);
        self.modrm_rr(2, r.0);
    }

    /// `call [m]`.
    pub fn call_m(&mut self, m: Mem) {
        self.mem_rex(false, 0, m, false);
        self.b(0xff);
        self.modrm_mem(2, m);
    }

    pub fn ret(&mut self) {
        self.b(0xc3);
    }

    pub fn push(&mut self, r: R) {
        self.rex(false, 0, 0, r.0, false);
        self.b(0x50 + (r.0 & 7));
    }

    pub fn pop(&mut self, r: R) {
        self.rex(false, 0, 0, r.0, false);
        self.b(0x58 + (r.0 & 7));
    }

    // ---- vectors, all VEX-encoded ---------------------------------------

    /// `[66|F3 0F(38|3A)] op reg, v, rm`; an immediate may follow only a
    /// register `rm`.
    #[allow(clippy::too_many_arguments)]
    fn vex(&mut self, map: u8, pp: u8, w: bool, wide: bool, op: u8, reg: u8, v: u8, rm: Rm) {
        let (x, b) = match rm {
            Rm::X(r) => (0, r.0 >> 3),
            Rm::G(r) => (0, r.0 >> 3),
            Rm::M(m) => (m.index.map_or(0, |(i, _)| i.0 >> 3), m.base.0 >> 3),
            Rm::L(_) => (0, 0),
        };
        let r = reg >> 3;
        let tail = ((!v & 15) << 3) | ((wide as u8) << 2) | pp;
        if x == 0 && b == 0 && !w && map == 1 {
            self.b(0xc5);
            self.b(((r ^ 1) << 7) | tail);
        } else {
            self.b(0xc4);
            self.b(((r ^ 1) << 7) | ((x ^ 1) << 6) | ((b ^ 1) << 5) | map);
            self.b(((w as u8) << 7) | tail);
        }
        self.b(op);
        match rm {
            Rm::X(r) => self.modrm_rr(reg, r.0),
            Rm::G(r) => self.modrm_rr(reg, r.0),
            Rm::M(m) => self.modrm_mem(reg, m),
            Rm::L(l) => {
                self.b(((reg & 7) << 3) | 5);
                self.rel32(l);
            }
        }
    }

    pub fn vmovdqu_load(&mut self, wide: bool, dst: X, m: Mem) {
        self.vex(1, 2, false, wide, 0x6f, dst.0, 0, Rm::M(m));
    }

    pub fn vmovdqu_literal(&mut self, wide: bool, dst: X, l: Label) {
        self.vex(1, 2, false, wide, 0x6f, dst.0, 0, Rm::L(l));
    }

    pub fn vmovdqu_store(&mut self, wide: bool, m: Mem, src: X) {
        self.vex(1, 2, false, wide, 0x7f, src.0, 0, Rm::M(m));
    }

    /// `and`, `or` or `xor`.
    pub fn vbit(&mut self, op: Alu, wide: bool, dst: X, a: X, b: Rm) {
        let op = match op {
            Alu::And => 0xdb,
            Alu::Or => 0xeb,
            Alu::Xor => 0xef,
            _ => unreachable!("not a bitwise operation"),
        };
        self.vex(1, 1, false, wide, op, dst.0, a.0, b);
    }

    /// `b` without the bits of `a`.
    pub fn vandn(&mut self, wide: bool, dst: X, a: X, b: Rm) {
        self.vex(1, 1, false, wide, 0xdf, dst.0, a.0, b);
    }

    /// Shifts each 64-bit lane left, or right filling with zeros.
    pub fn vshift(&mut self, op: Shift, wide: bool, dst: X, a: X, n: u8) {
        let digit = match op {
            Shift::Shl => 6,
            Shift::Shr => 2,
            Shift::Sar | Shift::Ror => unreachable!("not one of a 64-bit lane"),
        };
        self.vex(1, 1, false, wide, 0x73, digit, dst.0, Rm::X(a));
        self.b(n);
    }

    /// `src` in the lowest lane, zeros above.
    pub fn vmovq(&mut self, dst: X, src: R) {
        self.vex(1, 1, true, false, 0x6e, dst.0, 0, Rm::G(src));
    }

    /// The low lane of `a` and `src` above it, zeros above both.
    pub fn vpinsrq_high(&mut self, dst: X, a: X, src: R) {
        self.vex(3, 1, true, false, 0x22, dst.0, a.0, Rm::G(src));
        self.b(1);
    }

    /// The low half of `a`, and that of `b` as the high half.
    pub fn vinsert_high(&mut self, dst: X, a: X, b: X) {
        self.vex(3, 1, false, true, 0x38, dst.0, a.0, Rm::X(b));
        self.b(1);
    }

    /// Sets the zero flag when `x` is zero.
    pub fn vptest(&mut self, wide: bool, x: X) {
        self.vex(2, 1, false, wide, 0x17, x.0, 0, Rm::X(x));
    }

    /// `src` in every 64-bit lane.
    pub fn vsplat(&mut self, wide: bool, dst: X, src: R) {
        self.vmovq(dst, src);
        self.vex(2, 1, false, wide, 0x59, dst.0, 0, Rm::X(dst));
    }

    pub fn vcmpeq(&mut self, dst: X, a: X, b: X) {
        self.vex(2, 1, false, true, 0x29, dst.0, a.0, Rm::X(b));
    }

    /// `b` in the bytes whose mask is set, `a` in the others.
    pub fn vblend(&mut self, wide: bool, dst: X, a: X, b: X, mask: X) {
        self.vex(3, 1, false, wide, 0x4c, dst.0, a.0, Rm::X(b));
        self.b(mask.0 << 4);
    }

    pub fn vzeroupper(&mut self) {
        self.code.extend_from_slice(&[0xc5, 0xf8, 0x77]);
    }

    /// A 32-bit table entry holding `target - table`, resolved at finish.
    pub fn table_entry(&mut self, table: Label, target: Label) {
        self.table_fixups.push((self.code.len(), table, target));
        self.code.extend_from_slice(&[0; 4]);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every jump lands on its label, by one byte where it reaches.
    #[test]
    fn short_jumps_land_where_the_long_ones_did() {
        for gap in 100..150 {
            let mut a = Asm::default();
            let (back, over, end) = (a.new_label(), a.new_label(), a.new_label());
            a.bind(back);
            a.jcc(Cc::E, over);
            a.jmp(end);
            for _ in 0..gap {
                a.b(0x90);
            }
            a.bind(over);
            a.jmp(back);
            a.bind(end);
            a.ret();
            let code = a.finish().unwrap();
            let mut at = 0;
            let mut jumps = Vec::new();
            while code[at] != 0xc3 {
                let long = |n: usize| i32::from_le_bytes(code[n..n + 4].try_into().unwrap());
                let (len, rel) = match code[at] {
                    0x90 => {
                        at += 1;
                        continue;
                    }
                    0x74 | 0xeb => (2, code[at + 1] as i8 as i32),
                    0x0f => (6, long(at + 2)),
                    0xe9 => (5, long(at + 1)),
                    x => panic!("{x:#x} at {at}"),
                };
                jumps.push((at, len, (at + len) as i32 + rel));
                at += len;
            }
            let [(_, _, over), (_, _, end), (last, _, back)] = jumps[..] else {
                panic!("{jumps:?}");
            };
            assert_eq!([over, end, back], [last as i32, at as i32, 0], "gap {gap}");
            for (from, len, to) in jumps {
                // A longer form only for want of reach.
                let near = (to - from as i32 - 2).abs() < 120;
                assert!(!near || len == 2, "gap {gap}");
            }
        }
    }

    /// Read back by a disassembler.
    const WANT: &str = include_str!("asm.txt");

    fn sample() -> Vec<u8> {
        let mut a = Asm::default();
        for x in [0, 6, 13].map(R) {
            for y in [0, 12, 13].map(R) {
                a.mov_rr(W::B8, x, y);
                a.alu_rr(Alu::And, true, x, y);
                a.alu_rr(Alu::Xor, false, x, y);
                for disp in [0, 16, -8, 4096] {
                    let m = Mem::new(y, disp);
                    a.load(W::B1, x, m);
                    a.load(W::B8, x, m);
                    a.store(W::B1, m, x);
                    a.store(W::B2, m, x);
                    a.store(W::B4, m, x);
                    a.alu_rm(Alu::Or, true, x, m);
                }
                a.cmov(Cc::Ne, true, x, y);
                a.setcc(Cc::L, x);
                a.zext_rr(W::B1, x, y);
                a.sext_rr(W::B2, x, y);
                a.imul_rr(true, x, y);
            }
            let m = Mem {
                base: x,
                index: Some((R(9), 1)),
                disp: 0x10,
            };
            a.alu_mr(Alu::Or, W::B8, m, x);
            a.alu_mr(Alu::And, W::B1, m, x);
            a.alu_rm_low(Alu::And, W::B1, x, m);
            a.alu_rm_low(Alu::Or, W::B2, x, m);
            a.alu_rm_low(Alu::Cmp, W::B4, x, m);
            a.alu_rm_low(Alu::Xor, W::B8, x, m);
            a.alu_mi(Alu::Xor, W::B4, m, 1000);
            a.alu_mi(Alu::Add, W::B2, m, 3);
            a.alu_mi(Alu::Or, W::B1, m, 0x80);
            a.alu_ri(Alu::Cmp, true, x, 5);
            a.alu_ri(Alu::Add, false, x, 100000);
            a.shift_ri(Shift::Shr, true, x, 3);
            a.shift_cl(Shift::Sar, true, x);
            a.mov_ri(x, 0x12345678_9abcdef0);
            a.mov_ri(x, 7);
            a.mov_ri(x, (-5i64) as u64);
            a.push(x);
            a.pop(x);
            a.neg(true, x);
            a.mul(x);
            a.div(x);
        }
        a.code
    }

    #[test]
    fn encodings_are_what_another_tool_reads() {
        let code = sample();
        let mut at = 0;
        for line in WANT.lines() {
            let (bytes, text) = line.split_once(' ').unwrap();
            let end = at + bytes.len() / 2;
            let got: String = code[at..end].iter().map(|b| format!("{b:02x}")).collect();
            assert_eq!(got, bytes, "{text}");
            at = end;
        }
        assert_eq!(at, code.len());
    }
}
