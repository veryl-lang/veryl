//! Instructions for allocated code.

use super::*;

pub(super) struct Emitter<'c, 'a> {
    pub(super) c: &'c Compiler<'a, Machine>,
    pub(super) a: Asm,
    pub(super) labels: HashMap<Block, Label>,
    pub(super) epilogue: Label,
    /// Per call position, the values live across it in registers the callee
    /// may overwrite.
    pub(super) kept: Kept,
    /// The block and position being emitted, which pick a split value's
    /// register.
    pub(super) cur: (Block, u32),
    /// The test the flags still hold the outcome of, and the condition that
    /// is then true.
    pub(super) held: Option<(Test, Cc)>,
    pub(super) vectors: pack::Cache,
    /// The vector registers as each emitted block left them.
    pub(super) vectors_out: HashMap<Block, pack::Cache>,
    pub(super) literals: Vec<(Vec<u64>, Label)>,
    pub(super) near: Vec<near::Near>,
    /// `near` as each emitted block left it.
    pub(super) near_out: HashMap<Block, Vec<near::Near>>,
    pub(super) places: near::Places,
    /// The last spill: its slot and register, and where the code went on.
    pub(super) spilled: Option<(i32, R, usize)>,
    /// Per position, the split values to load into their registers first.
    pub(super) reloads: HashMap<u32, Vec<(R, i32)>>,
}

/// The machine code of what `c` has allocated; `kept` as in `Emitter`.
pub fn emit(c: &Compiler<Machine>, kept: Kept) -> Result<Assembled, String> {
    let mut e = Emitter {
        c,
        a: Asm::default(),
        labels: HashMap::default(),
        epilogue: 0,
        kept,
        cur: (c.blocks[0], 0),
        held: None,
        vectors: Default::default(),
        vectors_out: HashMap::default(),
        literals: Vec::new(),
        near: Vec::new(),
        near_out: HashMap::default(),
        places: near::Places::new(c),
        spilled: None,
        reloads: HashMap::default(),
    };
    e.emit()?;
    e.a.finish_symbols()
}

fn cc_of(cc: Cond) -> Cc {
    match cc {
        Cond::Eq => Cc::E,
        Cond::Ne => Cc::Ne,
        Cond::Slt => Cc::L,
        Cond::Sge => Cc::Ge,
        Cond::Sgt => Cc::G,
        Cond::Sle => Cc::Le,
        Cond::Ult => Cc::B,
        Cond::Uge => Cc::Ae,
        Cond::Ugt => Cc::A,
        Cond::Ule => Cc::Be,
    }
}

impl Emitter<'_, '_> {
    fn ty(&self, v: Value) -> Ty {
        self.c.f.ty(v)
    }

    fn loc(&self, v: Value) -> Loc {
        let v = self.c.rv(v);
        if let Some(&(s, e, r)) = self.c.split.get(&(v, self.cur.0))
            && s <= self.cur.1
            && self.cur.1 < e
        {
            return Loc::Reg(r);
        }
        self.c.loc[&v]
    }

    /// Enter position `p` of block `b`, loading the split values whose
    /// register starts here.  Only moves are emitted, so pending flags
    /// survive.
    fn enter(&mut self, b: Block, p: u32) {
        self.cur = (b, p);
        self.drop_near(p);
        if let Some(rs) = self.reloads.get(&p).cloned() {
            for (r, o) in rs {
                self.reload(r, o);
            }
        }
    }

    fn reload(&mut self, r: R, o: i32) {
        let (w, m) = self.c.slot(o);
        self.a.load(w, r, m);
    }

    fn spill(&mut self, o: i32, r: R) {
        if o < HOME_SLOTS {
            self.a.store(W::B8, self.c.frame(o), r);
            self.spilled = Some((o, r, self.a.code.len()));
        }
    }

    /// The register still holding what the instruction before stored to
    /// slot `o`.
    fn just_spilled(&self, o: i32) -> Option<R> {
        self.spilled
            .filter(|s| s.0 == o && s.2 == self.a.code.len())
            .map(|s| s.1)
    }

    fn label(&mut self, b: Block) -> Label {
        if let Some(&l) = self.labels.get(&b) {
            return l;
        }
        let l = self.a.new_label();
        self.labels.insert(b, l);
        l
    }

    /// Put `v` in a register: its own, or `scratch`.
    pub(super) fn reg_of(&mut self, v: Value, scratch: R) -> R {
        match self.loc(v) {
            Loc::Reg(r) => r,
            Loc::Stack(o) => {
                self.reload(scratch, o);
                scratch
            }
            Loc::Const(c) => {
                self.a.mov_ri(scratch, c);
                scratch
            }
            Loc::Flags => unreachable!("flags value used as a register"),
        }
    }

    /// The memory operand of a load or store; RCX is free outside shifts
    /// and calls, so it carries a spilled index.
    fn mem_for(&mut self, i: Inst, addr: Value, off: i32) -> Mem {
        match self.c.addr.get(&i) {
            Some(&(base, idx, disp)) => {
                let m = self.place(base, disp);
                let index = idx.map(|v| (self.reg_of(v, RCX), 1));
                Mem { index, ..m }
            }
            None => {
                let b = self.reg_of(self.c.rv(addr), S2);
                Mem::new(b, off)
            }
        }
    }

    /// Where a result is computed: its register, or a scratch to be stored.
    fn dst_reg(&self, v: Value) -> R {
        match self.loc(v) {
            Loc::Reg(r) => r,
            _ => S1,
        }
    }

    fn finish_dst(&mut self, v: Value, r: R) {
        if let Loc::Stack(o) = self.loc(v) {
            self.spill(o, r);
        }
    }

    /// Re-establish the zero-extended form of a narrow result.
    fn canon(&mut self, t: Ty, r: R) {
        match t {
            Ty::I8 => self.a.zext_rr(W::B1, r, r),
            Ty::I16 => self.a.zext_rr(W::B2, r, r),
            _ => {}
        }
    }

    fn mov_loc(&mut self, dst: Loc, src: Loc) {
        if dst == src {
            return;
        }
        match (dst, src) {
            (Loc::Reg(d), Loc::Reg(s)) => self.a.mov_rr(W::B8, d, s),
            (Loc::Reg(d), Loc::Stack(o)) => self.reload(d, o),
            (Loc::Reg(d), Loc::Const(c)) => self.a.mov_ri(d, c),
            (Loc::Stack(o), Loc::Reg(s)) => self.a.store(W::B8, self.c.frame(o), s),
            (Loc::Stack(o), Loc::Stack(p)) => {
                self.reload(S2, p);
                self.a.store(W::B8, self.c.frame(o), S2);
            }
            (Loc::Stack(o), Loc::Const(c)) => {
                if fits_i32(c) {
                    self.a.store_imm(W::B8, self.c.frame(o), c as i64);
                } else {
                    self.a.mov_ri(S2, c);
                    self.a.store(W::B8, self.c.frame(o), S2);
                }
            }
            _ => unreachable!("move {dst:?} <- {src:?}"),
        }
    }

    /// Parallel move; cycles go through S1.
    fn parallel_move(&mut self, moves: Vec<(Loc, Loc)>) {
        let mut pending: Vec<(Loc, Loc)> = moves.into_iter().filter(|(d, s)| d != s).collect();
        while !pending.is_empty() {
            let ready = pending
                .iter()
                .position(|(d, _)| !pending.iter().any(|(_, s)| s == d));
            match ready {
                Some(k) => {
                    let (d, s) = pending.remove(k);
                    self.mov_loc(d, s);
                }
                None => {
                    // Break a cycle: park one source in S1.
                    let s = pending[0].1;
                    self.mov_loc(Loc::Reg(S1), s);
                    for m in pending.iter_mut() {
                        if m.1 == s {
                            m.1 = Loc::Reg(S1);
                        }
                    }
                }
            }
        }
    }

    fn edge_moves(&self, e: &Edge) -> Vec<(Loc, Loc)> {
        let params = self.c.f.params(e.to);
        params
            .iter()
            .zip(&e.args)
            .filter(|(p, _)| self.c.loc.contains_key(p))
            .map(|(&p, &a)| (self.c.loc[&p], self.loc(a)))
            .collect()
    }

    /// Clears `d` where nothing reads the flags any more.
    fn zero(&mut self, d: R) {
        self.a.alu_rr(Alu::Xor, false, d, d);
    }

    /// The moves and jump of an edge that ends its block.
    fn follow(&mut self, e: &Edge, next: Option<Block>) {
        let (zeros, moves): (Vec<_>, Vec<_>) = self
            .edge_moves(e)
            .into_iter()
            .partition(|m| matches!(m, (Loc::Reg(_), Loc::Const(0))));
        self.parallel_move(moves);
        for (d, _) in zeros {
            if let Loc::Reg(d) = d {
                self.zero(d);
            }
        }
        if Some(e.to) == next {
            return;
        }
        // One return more is shorter than a jump to it.
        if let [last] = self.c.live[&e.to][..]
            && let Op::Return(v) = *self.c.f.op(last)
            && self.c.returns_plainly()
        {
            let cur = self.cur;
            self.enter(e.to, self.c.pos[&last]);
            self.emit_return(v);
            self.cur = cur;
            self.a.ret();
            return;
        }
        let l = self.label(e.to);
        self.a.jmp(l);
    }

    fn emit_return(&mut self, v: Option<Value>) {
        if let Some(v) = v {
            match self.loc(v) {
                Loc::Const(0) => self.zero(RESULT),
                l => self.mov_loc(Loc::Reg(RESULT), l),
            }
        }
    }

    fn emit(&mut self) -> Result<(), String> {
        let c = self.c;
        let f = c.f;
        for (&(v, b), &(s, _, r)) in &c.split {
            if c.split_def.contains_key(&v)
                && let Def::Inst(d) = f.def(v)
                && f.block_of(d) == Some(b)
            {
                continue;
            }
            if let Loc::Stack(o) = c.loc[&v] {
                self.reloads.entry(s).or_default().push((r, o));
            }
        }
        for (&v, &p) in &c.param_from {
            if let (Some(&Loc::Reg(r)), Some(s)) = (c.loc.get(&v), c.param_slot(v)) {
                let above = if c.leaf { 8 } else { 16 };
                let o = above + s - PARAM_SLOTS;
                self.reloads.entry(p).or_default().push((r, o));
            }
        }
        // Prologue.
        let framed = !c.leaf;
        if framed {
            self.a.push(RBP);
            self.a.mov_rr(W::B8, RBP, RSP);
        }
        let framed_below = c.frame_bytes > 0 && !c.own.red_zone;
        if framed_below {
            self.lower_stack(c.frame_bytes);
        }
        self.epilogue = self.a.new_label();
        let entry = c.blocks[0];
        let params = f.params(entry);
        let moves: Vec<(Loc, Loc)> = params
            .iter()
            .zip(&c.target.bases)
            .filter(|(p, _)| c.loc.contains_key(p))
            .map(|(&p, &r)| (c.loc[&p], Loc::Reg(r)))
            .filter(|(to, _)| matches!(to, Loc::Reg(_)))
            .collect();
        self.parallel_move(moves);

        for (bi, &b) in c.blocks.iter().enumerate() {
            let l = self.label(b);
            self.a.bind(l);
            self.held = None;
            self.spilled = None;
            let from = c.preds.get(&b).map_or(&[][..], Vec::as_slice);
            self.vectors = pack::Cache::meet(from.iter().map(|p| self.vectors_out.get(p)));
            self.enter_near(bi);
            let next = c.blocks.get(bi + 1).copied();
            let insts: Vec<Inst> = c.insts_of(b);
            for (k, &i) in insts.iter().enumerate() {
                let prev_fused = k > 0 && {
                    let p = insts[k - 1];
                    matches!(f.op(p), Op::Cmp(..)) && c.fused.contains(&f.result(p))
                };
                let flags_cc = if prev_fused {
                    // The compare reads its operands where the compare stands.
                    self.cur = (b, c.pos[&insts[k - 1]]);
                    self.drop_near(self.cur.1);
                    Some(self.emit_cmp(insts[k - 1], insts[k - 1]))
                } else if k > 0
                    && matches!(f.op(i), Op::Br(..) | Op::Select(..))
                    && !c.own.folded.contains_key(&i)
                    && c.leaves_flags(insts[k - 1], c.cond_of(i))
                {
                    Some(Cc::Ne)
                } else {
                    None
                };
                self.enter(b, c.pos[&i]);
                self.emit_inst(i, next, flags_cc)?;
                // Moves leave the flags alone.
                let moves = match f.op(i) {
                    Op::Select(..) | Op::Const(_) => true,
                    Op::Store { .. } => !c.own.rmw.contains_key(&i),
                    op => op.is_plain_load(),
                };
                if !moves {
                    self.held = None;
                }
                for &v in f.results(i) {
                    if c.split_def.get(&v) == Some(&true)
                        && let (Loc::Reg(r), Loc::Stack(o)) = (self.loc(v), c.loc[&v])
                    {
                        self.spill(o, r);
                    }
                }
            }
            self.near_out.insert(b, self.near.clone());
            if !c.own.packs.is_empty() {
                self.vectors_out.insert(b, self.vectors.clone());
            }
        }
        // Epilogue.
        self.a.bind(self.epilogue);
        for &r in &c.restore {
            let (at, above) = (
                if r == FF {
                    entry::FF_AT
                } else {
                    entry::COMB_AT
                },
                c.leaf,
            );
            let m = c.frame(at + if above { 8 } else { 16 });
            self.a.load(W::B8, r, m);
        }
        if framed_below {
            self.a.lea(RSP, c.frame(0));
        }
        if framed {
            self.a.pop(RBP);
        }
        self.a.ret();
        self.emit_literals();
        Ok(())
    }

    fn lower_stack(&mut self, bytes: i32) {
        const PAGE: i32 = 4096;
        // What a call takes below the frame is less than half a page.
        if !self.c.target.probe || bytes < PAGE / 2 {
            self.a.alu_ri(Alu::Sub, true, RSP, bytes);
            return;
        }
        let touch = Mem::new(RSP, 0);
        if bytes >= PAGE {
            self.a.mov_ri(S1, (bytes / PAGE) as u64);
            let next = self.a.new_label();
            self.a.bind(next);
            self.a.alu_ri(Alu::Sub, true, RSP, PAGE);
            self.a.store_imm(W::B4, touch, 0);
            self.a.alu_ri(Alu::Sub, false, S1, 1);
            self.a.jcc(Cc::Ne, next);
        }
        self.a.alu_ri(Alu::Sub, true, RSP, bytes % PAGE);
        self.a.store_imm(W::B4, touch, 0);
    }

    /// The memory a folded load reads.
    fn folded_mem(&mut self, l: Inst) -> (W, Mem) {
        let Op::Load {
            bytes, base, off, ..
        } = *self.c.f.op(l)
        else {
            unreachable!()
        };
        (size(bytes), self.mem_for(l, base, off))
    }

    /// Emit the compare `i`, made for `at`, and return the condition that
    /// holds when it is true.
    fn emit_cmp(&mut self, i: Inst, at: Inst) -> Cc {
        let f = self.c.f;
        let Op::Cmp(cond, x, y) = *f.op(i) else {
            unreachable!()
        };
        let t = self.ty(x);
        let (x, y) = (self.c.rv(x), self.c.rv(y));
        if let Some(&l) = self.c.own.folded.get(&at) {
            let other = if x == f.result(l) { y } else { x };
            let (w, m) = self.folded_mem(l);
            match self.loc(other) {
                Loc::Const(k) => self.a.alu_mi(Alu::Cmp, w, m, k as i32),
                _ => {
                    let r = self.reg_of(other, S1);
                    self.a.alu_mr(Alu::Cmp, w, m, r);
                }
            }
            return cc_of(cond);
        }
        let wide = t == Ty::I64;
        if cond.signed() && !wide {
            // Compare sign-extended copies.
            let w = size_of(t);
            let xr = self.reg_of(x, S1);
            self.a.sext_rr(w, S1, xr);
            let yr = self.reg_of(y, S2);
            self.a.sext_rr(w, S2, yr);
            self.a.alu_rr(Alu::Cmp, true, S1, S2);
            return cc_of(cond);
        }
        let wide = wide && (cond.signed() || self.c.kb(x) > 32 || self.c.kb(y) > 32);
        if let Some((w, m)) = self.in_memory(cond, x, y, wide) {
            let yr = self.reg_of(y, S2);
            self.a.alu_mr(Alu::Cmp, w, m, yr);
            return cc_of(cond);
        }
        let xr = self.reg_of(x, S1);
        if let Some((w, m)) = self.in_memory(cond, y, x, wide) {
            self.a.alu_rm_low(Alu::Cmp, w, xr, m);
            return cc_of(cond);
        }
        match self.loc(y) {
            Loc::Const(0) => self.a.test_rr(wide, xr, xr),
            Loc::Const(c) if !wide || fits_i32(c) => self.a.alu_ri(Alu::Cmp, wide, xr, c as i32),
            _ => {
                let yr = self.reg_of(y, S2);
                self.a.alu_rr(Alu::Cmp, wide, xr, yr);
            }
        }
        cc_of(cond)
    }

    /// Where `v`, without a register, is compared with `other` in place.
    fn in_memory(&self, cond: Cond, v: Value, other: Value, wide: bool) -> Option<(W, Mem)> {
        let Loc::Stack(o) = self.loc(v) else {
            return None;
        };
        // A constant compared in a register fuses with the jump after it.
        if matches!(self.loc(other), Loc::Const(_)) {
            return None;
        }
        match self.c.slot(o) {
            (W::B8, m) if wide => Some((W::B8, m)),
            (W::B8, m) => Some((W::B4, m)),
            (w, m) => (!cond.signed() && self.c.fits_mem(other, w.bytes())).then_some((w, m)),
        }
    }

    /// Set the flags for a branch or select and return the condition that
    /// picks its first side.
    fn emit_test(&mut self, i: Inst, cnd: Value, flags: Option<Cc>) -> Cc {
        let c = self.c;
        if c.own.packs.contains_key(&i) {
            self.emit_pack_test(i);
            self.held = None;
            return Cc::Ne;
        }
        let t = c.tests.get(&i).copied().unwrap_or(Test::Value(cnd));
        let held = self.held.filter(|h| h.0 == t).map(|h| h.1);
        let cc = match (flags, t) {
            (Some(cc), Test::Value(_)) => cc,
            _ if held.is_some() => held.expect("checked"),
            (_, Test::Cmp(d)) => self.emit_cmp(d, i),
            (_, Test::Bits(_, bits)) if c.own.folded.contains_key(&i) => {
                let (_, m) = self.folded_mem(c.own.folded[&i]);
                let lane = bits.trailing_zeros() / 8;
                let m = Mem {
                    disp: m.disp + lane as i32,
                    ..m
                };
                self.a.test_mi8(m, (bits >> (8 * lane)) as u8);
                Cc::Ne
            }
            (_, Test::Value(_)) if c.own.folded.contains_key(&i) => {
                let (w, m) = self.folded_mem(c.own.folded[&i]);
                self.a.alu_mi(Alu::Cmp, w, m, 0);
                Cc::Ne
            }
            (_, Test::Bits(v, m)) => {
                let r = self.reg_of(v, S2);
                if m <= i32::MAX as u64 {
                    self.a.test_ri(false, r, m as i32);
                    Cc::Ne
                } else {
                    self.a.bt_ri(r, m.trailing_zeros() as u8);
                    Cc::B
                }
            }
            (_, Test::Value(v)) => {
                let r = self.reg_of(v, S2);
                self.a.test_rr(c.kb(v) > 32, r, r);
                Cc::Ne
            }
        };
        self.held = Some((t, cc));
        if c.inverted.contains(&i) {
            cc.invert()
        } else {
            cc
        }
    }

    fn emit_inst(&mut self, i: Inst, next: Option<Block>, flags: Option<Cc>) -> Result<(), String> {
        let c = self.c;
        let f = c.f;
        if f.results(i)
            .first()
            .is_some_and(|r| c.consts.contains_key(r))
        {
            return Ok(());
        }
        match *f.op(i) {
            Op::Const(_) => {}
            Op::Cmp(..) => {
                let r = f.result(i);
                if c.fused.contains(&r) {
                    return Ok(());
                }
                let cc = self.emit_cmp(i, i);
                let d = self.dst_reg(r);
                self.a.setcc(cc, d);
                self.a.zext_rr(W::B1, d, d);
                self.finish_dst(r, d);
            }
            Op::Bin(op @ (Bin::Shl | Bin::Shr | Bin::Sar | Bin::Rotr), x, amt) => {
                let amt = c.rv(amt);
                let amt = match self.loc(amt) {
                    Loc::Const(k) => Operand::I(k),
                    _ => Operand::V(amt),
                };
                self.shift(op, f.result(i), c.rv(x), amt);
            }
            Op::Bin(op @ (Bin::Mulh | Bin::Udiv), x, y) => self.mul_div(op, f.result(i), x, y),
            Op::Bin(op, x, y) => {
                let r = f.result(i);
                let (x, y) = (c.rv(x), c.rv(y));
                if let Some(&l) = c.own.folded.get(&i) {
                    let other = if y == f.result(l) { x } else { y };
                    let wide = self.ty(r) == Ty::I64;
                    let (w, m) = self.folded_mem(l);
                    let w = if wide || w != W::B8 { w } else { W::B4 };
                    let d = self.dst_reg(r);
                    let from = self.loc(other);
                    // The copy into `d` must not take the address with it.
                    if from != Loc::Reg(d) && (m.base == d || m.index.is_some_and(|(x, _)| x == d))
                    {
                        self.a.load(w, S2, m);
                        self.mov_loc(Loc::Reg(d), from);
                        match alu_of(op) {
                            Some(alu) => self.a.alu_rr(alu, wide, d, S2),
                            None => self.a.imul_rr(wide, d, S2),
                        }
                    } else {
                        self.mov_loc(Loc::Reg(d), from);
                        match alu_of(op) {
                            Some(alu) => self.a.alu_rm_low(alu, w, d, m),
                            None => self.a.imul_rm(wide, d, m),
                        }
                    }
                    self.finish_dst(r, d);
                    return Ok(());
                }
                self.binop(op, r, x, Operand::V(y));
            }
            Op::Un(op, x) => {
                let r = f.result(i);
                let (from, t) = (self.ty(x), self.ty(r));
                let d = self.dst_reg(r);
                let s = self.reg_of(c.rv(x), d);
                match op {
                    Un::Neg | Un::Not => {
                        self.a.mov_rr(W::B8, d, s);
                        if op == Un::Neg {
                            self.a.neg(t == Ty::I64, d);
                        } else {
                            self.a.not(t == Ty::I64, d);
                        }
                        self.canon(t, d);
                    }
                    // Narrow values are held zero-extended, so a 64-bit
                    // count is the count of the narrow value.
                    Un::Popcnt => self.a.popcnt(d, s),
                    Un::Ctz => self.a.tzcnt(d, s),
                    Un::Bswap => {
                        self.a.mov_rr(W::B8, d, s);
                        self.a.bswap(d);
                    }
                    Un::Zext => self.a.mov_rr(W::B8, d, s),
                    Un::Trunc => self.a.zext_rr(size_of(t), d, s),
                    Un::Sext => {
                        self.a.sext_rr(size_of(from), d, s);
                        if t != Ty::I64 {
                            self.a.zext_rr(size_of(t), d, d);
                        }
                    }
                }
                self.finish_dst(r, d);
            }
            Op::Select(_, tv, fv) => {
                let r = f.result(i);
                let (cnd, tv, fv) = (c.cond_of(i), c.rv(tv), c.rv(fv));
                let cc = self.emit_test(i, cnd, flags);
                // Moves below leave the flags alone.
                let d = self.dst_reg(r);
                if let Some(&l) = c.own.arm.get(&i) {
                    let (keep, cc) = if tv == f.result(l) {
                        (fv, cc)
                    } else {
                        (tv, cc.invert())
                    };
                    let (w, m) = self.folded_mem(l);
                    let from = self.loc(keep);
                    // The copy into `d` must not take the address with it.
                    if from != Loc::Reg(d) && (m.base == d || m.index.is_some_and(|(x, _)| x == d))
                    {
                        self.a.load(w, S2, m);
                        self.mov_loc(Loc::Reg(d), from);
                        self.a.cmov(cc, true, d, S2);
                    } else {
                        self.mov_loc(Loc::Reg(d), from);
                        self.a.cmov_rm(cc, w == W::B8, d, m);
                    }
                    self.finish_dst(r, d);
                    return Ok(());
                }
                let (keep, other, cc) = if self.loc(tv) == Loc::Reg(d) {
                    (tv, fv, cc.invert())
                } else {
                    (fv, tv, cc)
                };
                let o = match self.loc(other) {
                    Loc::Reg(x) => x,
                    _ => self.reg_of(other, S2),
                };
                // `o` may be S2 holding the condition; it was consumed above.
                match self.loc(keep) {
                    Loc::Reg(x) => self.a.mov_rr(W::B8, d, x),
                    Loc::Stack(of) => self.reload(d, of),
                    Loc::Const(k) => self.a.mov_ri(d, k),
                    Loc::Flags => unreachable!(),
                }
                self.a.cmov(cc, true, d, o);
                self.finish_dst(r, d);
            }
            Op::Load {
                bytes,
                signed,
                base,
                off,
            } => {
                let r = f.result(i);
                if matches!(self.loc(r), Loc::Stack(o) if o >= HOME_SLOTS) {
                    return Ok(());
                }
                let t = self.ty(r);
                let m = self.mem_for(i, base, off);
                let d = self.dst_reg(r);
                if signed {
                    self.a.load_sx(size(bytes), d, m);
                    if t != Ty::I64 {
                        self.a.zext_rr(size_of(t), d, d);
                    }
                } else {
                    self.a.load(size(bytes), d, m);
                }
                self.finish_dst(r, d);
            }
            Op::Store {
                bytes,
                val,
                base,
                off,
            } => {
                if c.own.packs.contains_key(&i) {
                    self.emit_pack(i);
                    return Ok(());
                }
                let val = c.rv(val);
                let w = size(bytes);
                let m = self.mem_for(i, base, off);
                if let Some(&(op, y)) = c.own.rmw.get(&i) {
                    let alu = alu_of(op).expect("an update");
                    match self.loc(y) {
                        Loc::Const(k)
                            if w == W::B8
                                && !fits_i32(k)
                                && alu == Alu::Or
                                && k.is_power_of_two() =>
                        {
                            self.a.bts_mi(m, k.trailing_zeros() as u8);
                        }
                        Loc::Const(k) if w != W::B8 || fits_i32(k) => {
                            let imm = match w {
                                W::B1 => k as u8 as i32,
                                W::B2 => k as u16 as i16 as i32,
                                W::B4 => k as u32 as i32,
                                W::B8 => k as i64 as i32,
                            };
                            self.a.alu_mi(alu, w, m, imm);
                        }
                        _ => {
                            let r = self.reg_of(y, S1);
                            self.a.alu_mr(alu, w, m, r);
                        }
                    }
                    return Ok(());
                }
                match self.loc(val) {
                    Loc::Const(k) if w != W::B8 || fits_i32(k) => self.a.store_imm(w, m, k as i64),
                    at => {
                        let s = match at {
                            Loc::Stack(o) => self.just_spilled(o),
                            _ => None,
                        };
                        let s = s.unwrap_or_else(|| self.reg_of(val, S1));
                        self.a.store(w, m, s);
                    }
                }
            }
            Op::Symbol(s) => {
                let r = f.result(i);
                let d = self.dst_reg(r);
                self.a.mov_symbol(d, s);
                self.finish_dst(r, d);
            }
            Op::SlotAddr(slot, o) => {
                let r = f.result(i);
                let d = self.dst_reg(r);
                self.a.lea(d, c.frame(c.stack_slot_off[&slot] + o));
                self.finish_dst(r, d);
            }
            Op::Offset(x, k) => {
                let r = f.result(i);
                let d = self.dst_reg(r);
                let x = self.reg_of(c.rv(x), S2);
                self.a.lea(d, Mem::new(x, k));
                self.finish_dst(r, d);
            }
            Op::Jump(ref e) => self.follow(e, next),
            Op::Br(_, ref edges) => {
                let cnd = c.cond_of(i);
                if let Some(&k) = c.consts.get(&cnd) {
                    let taken = (k != 0) != c.inverted.contains(&i);
                    self.follow(&edges[!taken as usize], next);
                    return Ok(());
                }
                let cc = self.emit_test(i, cnd, flags);
                let [te, fe] = &**edges;
                let (tm, fm) = (self.edge_moves(te), self.edge_moves(fe));
                let (tb, fb) = (te.to, fe.to);
                let (tl, fl) = (self.label(tb), self.label(fb));
                if tm.is_empty() && fm.is_empty() && Some(tb) == next {
                    self.a.jcc(cc.invert(), fl);
                } else if tm.is_empty() {
                    self.a.jcc(cc, tl);
                    self.parallel_move(fm);
                    if Some(fb) != next {
                        self.a.jmp(fl);
                    }
                } else if fm.is_empty() {
                    self.a.jcc(cc.invert(), fl);
                    self.parallel_move(tm);
                    if Some(tb) != next {
                        self.a.jmp(tl);
                    }
                } else {
                    let edge = self.a.new_label();
                    self.a.jcc(cc, edge);
                    self.parallel_move(fm);
                    self.a.jmp(fl);
                    self.a.bind(edge);
                    self.parallel_move(tm);
                    self.a.jmp(tl);
                }
            }
            Op::Table(idx, ref edges) => {
                if edges.iter().any(|e| !e.args.is_empty()) {
                    return Err("a table with block arguments".into());
                }
                let idx = c.rv(idx);
                let wide = self.ty(idx) == Ty::I64;
                let ir_ = self.reg_of(idx, S2);
                let (default, edges) = edges.split_first().expect("has a default");
                let n = edges.len() as i32;
                let dl = self.label(default.to);
                self.a.alu_ri(Alu::Cmp, wide, ir_, n);
                self.a.jcc(Cc::Ae, dl);
                if !wide {
                    self.a.zext_rr(W::B4, S2, ir_);
                } else {
                    self.a.mov_rr(W::B8, S2, ir_);
                }
                let tl = self.a.new_label();
                self.a.lea_rip(S1, tl);
                self.a.load_sx(
                    W::B4,
                    S2,
                    Mem {
                        base: S1,
                        index: Some((S2, 4)),
                        disp: 0,
                    },
                );
                self.a.alu_rr(Alu::Add, true, S2, S1);
                self.a.jmp_r(S2);
                self.a.bind(tl);
                for e in edges {
                    let l = self.label(e.to);
                    self.a.table_entry(tl, l);
                }
            }
            Op::Return(v) => {
                self.emit_return(v);
                if c.returns_plainly() {
                    if next.is_some() {
                        self.a.ret();
                    }
                } else if next.is_some() {
                    self.a.jmp(self.epilogue);
                }
            }
            Op::Call(..) => self.call(i),
            Op::Other(ref why) => return Err(why.clone()),
        }
        Ok(())
    }

    fn binop(&mut self, op: Bin, r: Value, x: Value, y: Operand) {
        let t = self.ty(r);
        // Where the high halves are zero anyway, the shorter form will do.
        let low = |v: Value| self.c.kb(v) <= 32;
        let low_y = match y {
            Operand::V(v) => low(v),
            Operand::I(k) => k <= Ty::I32.mask(),
            _ => false,
        };
        let halves = match op {
            Bin::And => low(x) || low_y,
            Bin::Or | Bin::Xor => low(x) && low_y,
            _ => false,
        };
        let wide = t == Ty::I64 && !halves;
        let commutative = op != Bin::Sub;
        let d = self.dst_reg(r);
        if let Operand::V(yv) = y
            && let Loc::Const(k) = self.loc(yv)
            && op == Bin::And
            && let Some(w) = match k {
                0xff => Some(W::B1),
                0xffff => Some(W::B2),
                0xffff_ffff => Some(W::B4),
                _ => None,
            }
        {
            let s = self.reg_of(x, d);
            self.a.zext_rr(w, d, s);
            self.finish_dst(r, d);
            return;
        }
        // An addition into a third register needs no copy first.
        if op == Bin::Add
            && matches!(t, Ty::I64 | Ty::I32)
            && let (Loc::Reg(a), Operand::V(yv)) = (self.loc(x), y)
            && a != d
        {
            let m = match self.loc(yv) {
                Loc::Reg(b) if b != d => Some(Mem {
                    base: a,
                    index: Some((b, 1)),
                    disp: 0,
                }),
                Loc::Const(k) if !wide || fits_i32(k) => Some(Mem::new(a, k as i32)),
                _ => None,
            };
            if let Some(m) = m {
                self.a.lea_as(wide, d, m);
                self.finish_dst(r, d);
                return;
            }
        }
        let (mut x, mut y) = (Operand::V(x), y);
        // Keep `y` out of `d` before `x` is copied there.
        if let (Operand::V(xv), Operand::V(yv)) = (x, y)
            && self.loc(yv) == Loc::Reg(d)
            && self.loc(xv) != Loc::Reg(d)
        {
            if commutative {
                std::mem::swap(&mut x, &mut y);
            } else {
                self.a.mov_rr(W::B8, S2, d);
                y = Operand::R(S2);
            }
        }
        let in_d = match x {
            Operand::V(v) => Some(v),
            _ => None,
        };
        match x {
            Operand::V(xv) => {
                let l = self.loc(xv);
                self.mov_loc(Loc::Reg(d), l);
            }
            Operand::I(k) => self.a.mov_ri(d, k),
            Operand::R(s) => self.a.mov_rr(W::B8, d, s),
            Operand::M(o) => self.reload(d, o),
        }
        let yk = match y {
            Operand::V(yv) => match self.loc(yv) {
                Loc::Const(k) => Operand::I(k),
                Loc::Reg(s) => Operand::R(s),
                Loc::Stack(o) => Operand::M(o),
                Loc::Flags => unreachable!(),
            },
            other => other,
        };
        // Below 64 bits only the low half of a constant counts.
        let yk = match yk {
            Operand::I(k) if !wide => Operand::I(k & Ty::I32.mask()),
            y => y,
        };
        let imm = |k: u64| !wide || fits_i32(k);
        let alu = alu_of(op);
        match (alu, yk) {
            (Some(a), Operand::I(k)) if imm(k) => self.a.alu_ri(a, wide, d, k as i32),
            (Some(a), Operand::R(s)) => self.a.alu_rr(a, wide, d, s),
            (Some(a), Operand::M(o)) => match self.c.slot(o) {
                (W::B8, m) => self.a.alu_rm(a, wide, d, m),
                (w, m) if in_d.is_some_and(|v| self.c.fits_low(op, v, w.bytes())) => {
                    self.a.alu_rm_low(a, w, d, m)
                }
                (w, m) => {
                    self.a.load(w, S2, m);
                    self.a.alu_rr(a, wide, d, S2);
                }
            },
            (Some(a), Operand::I(k)) => {
                self.a.mov_ri(S2, k);
                self.a.alu_rr(a, wide, d, S2);
            }
            (None, Operand::I(k)) if k.is_power_of_two() => {
                self.a
                    .shift_ri(Shift::Shl, wide, d, k.trailing_zeros() as u8)
            }
            (None, Operand::I(k)) if imm(k) => self.a.imul_rri(wide, d, d, k as i32),
            (None, Operand::R(s)) => self.a.imul_rr(wide, d, s),
            (None, Operand::M(o)) => {
                self.reload(S2, o);
                self.a.imul_rr(wide, d, S2);
            }
            (None, Operand::I(k)) => {
                self.a.mov_ri(S2, k);
                self.a.imul_rr(wide, d, S2);
            }
            (_, Operand::V(_)) => unreachable!(),
        }
        if matches!(op, Bin::Add | Bin::Sub | Bin::Mul) {
            self.canon(t, d);
        }
        self.finish_dst(r, d);
    }

    /// The two that work on `RDX:RAX`.
    fn mul_div(&mut self, op: Bin, r: Value, x: Value, y: Value) {
        let to = self.loc(r);
        let (x, y) = (self.loc(x), self.loc(y));
        self.mov_loc(Loc::Reg(RCX), y);
        let kept = [(RAX, S2), (RDX, S1)].map(|(r, s)| (to != Loc::Reg(r)).then_some((r, s)));
        for (r, s) in kept.into_iter().flatten() {
            self.a.mov_rr(W::B8, s, r);
        }
        self.mov_loc(Loc::Reg(RAX), x);
        if op == Bin::Mulh {
            self.a.mul(RCX);
            self.a.mov_rr(W::B8, RCX, RDX);
        } else {
            // What is by zero is zero, which `RCX` then holds.
            let done = self.a.new_label();
            self.a.test_rr(true, RCX, RCX);
            self.a.jcc(Cc::E, done);
            self.a.mov_ri(RDX, 0);
            self.a.div(RCX);
            self.a.mov_rr(W::B8, RCX, RAX);
            self.a.bind(done);
        }
        for (r, s) in kept.into_iter().flatten() {
            self.a.mov_rr(W::B8, r, s);
        }
        match to {
            Loc::Reg(d) => self.a.mov_rr(W::B8, d, RCX),
            _ => self.finish_dst(r, RCX),
        }
    }

    fn shift(&mut self, op: Bin, r: Value, x: Value, amt: Operand) {
        let t = self.ty(r);
        let bits = t.bits() as u64;
        let d = self.dst_reg(r);
        let sh = shift_of(op);
        // RCX is never allocated, so nothing is lost by loading it first.
        let amt_reg = match amt {
            Operand::V(v) => {
                let l = self.loc(v);
                self.mov_loc(Loc::Reg(RCX), l);
                if bits < 32 || (sh == Shift::Sar && bits < 64) {
                    self.a.alu_ri(Alu::And, false, RCX, (bits - 1) as i32);
                }
                true
            }
            _ => false,
        };
        let l = self.loc(x);
        self.mov_loc(Loc::Reg(d), l);
        if sh == Shift::Sar && bits < 64 {
            self.a.sext_rr(size_of(t), d, d);
        }
        // Narrow types shift in 64 bits after sign extension, else 32/64.
        let wide = t == Ty::I64 || (sh == Shift::Sar);
        if amt_reg {
            self.a.shift_cl(sh, wide, d);
        } else if let Operand::I(k) = amt {
            let n = (k & (bits - 1)) as u8;
            if n != 0 {
                self.a.shift_ri(sh, wide, d, n);
            }
        }
        if sh != Shift::Shr {
            if bits < 32 {
                self.canon(t, d);
            } else if bits == 32 && sh == Shift::Sar {
                self.a.zext_rr(W::B4, d, d);
            }
        }
        self.finish_dst(r, d);
    }

    fn call(&mut self, i: Inst) {
        let c = self.c;
        let f = c.f;
        let ip = c.pos[&i];
        let args = c.args(i);
        let (callee, rest) = args.split_first().expect("has a callee");
        let results: Vec<Value> = f.results(i).to_vec();
        self.vectors = Default::default();
        self.near.clear();
        // Compiled Rust pays for vector registers left half in use, here or
        // by an earlier function.
        if x64::vectors() {
            self.a.vzeroupper();
        }
        // Save caller-saved registers holding values live past the call.
        let kept = self.kept.get(&ip).into_iter().flatten();
        let saved = kept.filter(|(v, _)| !results.contains(v)).map(|e| e.1);
        // Values in caller-saved registers have no spill slot of their own;
        // give each register a save cell below the frame.
        let mut save_cells = Vec::new();
        for (k, r) in saved.enumerate() {
            let cell = -c.frame_bytes - 8 * (k as i32 + 1);
            save_cells.push((r, cell));
        }
        if !save_cells.is_empty() {
            // Make room so the call does not overwrite the cells.
            let room = ((8 * save_cells.len() as i32) + 15) / 16 * 16;
            self.a.alu_ri(Alu::Sub, true, RSP, room);
            for &(r, cell) in &save_cells {
                self.a.store(W::B8, self.c.frame(cell), r);
            }
            let moves: Vec<(Loc, Loc)> = rest
                .iter()
                .zip(c.target.args.iter().copied())
                .map(|(&a, r)| (Loc::Reg(r), self.call_src(a, &save_cells)))
                .collect();
            let callee_loc = self.call_src(*callee, &save_cells);
            self.mov_loc(Loc::Reg(S2), callee_loc);
            self.parallel_move(moves);
            self.a.call_r(S2);
            if let Some(&res) = results.first() {
                self.a.mov_rr(W::B8, S1, RAX);
                for &(r, cell) in &save_cells {
                    self.a.load(W::B8, r, self.c.frame(cell));
                }
                self.a.alu_ri(Alu::Add, true, RSP, room);
                let l = self.loc(res);
                self.mov_loc(l, Loc::Reg(S1));
            } else {
                for &(r, cell) in &save_cells {
                    self.a.load(W::B8, r, self.c.frame(cell));
                }
                self.a.alu_ri(Alu::Add, true, RSP, room);
            }
        } else {
            let moves: Vec<(Loc, Loc)> = rest
                .iter()
                .zip(c.target.args.iter().copied())
                .map(|(&a, r)| (Loc::Reg(r), self.loc(a)))
                .collect();
            let callee_loc = self.loc(*callee);
            self.mov_loc(Loc::Reg(S2), callee_loc);
            self.parallel_move(moves);
            self.a.call_r(S2);
            if let Some(&res) = results.first() {
                let l = self.loc(res);
                self.mov_loc(l, Loc::Reg(RESULT));
            }
        }
    }

    /// A call argument's source, reading saved registers from their cells:
    /// the argument moves may overwrite them.
    fn call_src(&self, v: Value, cells: &[(R, i32)]) -> Loc {
        match self.loc(v) {
            Loc::Reg(r) => cells
                .iter()
                .find(|(s, _)| *s == r)
                .map(|&(_, cell)| Loc::Stack(cell))
                .unwrap_or(Loc::Reg(r)),
            l => l,
        }
    }
}

#[derive(Clone, Copy)]
enum Operand {
    V(Value),
    I(u64),
    R(R),
    M(i32),
}
