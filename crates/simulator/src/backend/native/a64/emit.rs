//! Instructions for allocated code.

use super::anchor::anchor_of;
use super::*;

struct Emitter<'c, 'a> {
    c: &'c Compiler<'a, Machine>,
    a: Asm,
    labels: HashMap<Block, Label>,
    epilogue: Label,
    /// Per call position, the registers the callee may overwrite that hold
    /// values live across it.
    kept: Kept,
    /// The block and position being emitted, which pick a split value's
    /// register.
    cur: (Block, u32),
    /// The test the flags still hold the outcome of, and the condition that
    /// is then true.
    held: Option<(Test, Cc)>,
    /// Per position, the split values to load into their registers first.
    reloads: HashMap<u32, Vec<(R, i32)>>,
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
        reloads: HashMap::default(),
    };
    e.emit()?;
    e.a.finish_symbols()
}

fn cc_of(cc: Cond) -> Cc {
    match cc {
        Cond::Eq => Cc::Eq,
        Cond::Ne => Cc::Ne,
        Cond::Slt => Cc::Lt,
        Cond::Sge => Cc::Ge,
        Cond::Sgt => Cc::Gt,
        Cond::Sle => Cc::Le,
        Cond::Ult => Cc::Lo,
        Cond::Uge => Cc::Hs,
        Cond::Ugt => Cc::Hi,
        Cond::Ule => Cc::Ls,
    }
}

fn alu_of(op: Bin) -> Alu {
    match op {
        Bin::And => Alu::And,
        Bin::Or => Alu::Orr,
        Bin::Xor => Alu::Eor,
        Bin::Add => Alu::Add,
        Bin::Sub => Alu::Sub,
        Bin::Mul => Alu::Mul,
        Bin::Mulh => Alu::Umulh,
        Bin::Udiv => Alu::Udiv,
        Bin::Shl => Alu::Lsl,
        Bin::Shr => Alu::Lsr,
        Bin::Sar => Alu::Asr,
        Bin::Rotr => Alu::Ror,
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

    fn konst(&self, v: Value) -> Option<u64> {
        match self.loc(v) {
            Loc::Const(k) => Some(k),
            _ => None,
        }
    }

    /// Enter position `p` of block `b`, loading the split values whose
    /// register starts here.  Nothing that does so touches the flags.
    fn enter(&mut self, b: Block, p: u32) {
        self.cur = (b, p);
        if let Some(rs) = self.reloads.get(&p).cloned() {
            for (r, o) in rs {
                self.reload(r, o);
            }
        }
    }

    /// Reads a slot into `r`.
    fn reload(&mut self, r: R, o: i32) {
        let Ok(k) = usize::try_from(o - HOME_SLOTS) else {
            let m = self.reach(W::B8, SP, o, r);
            self.a.load(W::B8, r, m);
            return;
        };
        match self.c.homes[k] {
            Home::Mem(base, disp, w) => {
                let tmp = if r == base { AT } else { r };
                let m = self.reach(w, base, disp, tmp);
                self.a.load(w, r, m);
            }
            Home::Offset(base, at) => {
                let base = self.reg_of(base, r);
                self.add(r, base, at);
            }
        }
    }

    fn store_slot(&mut self, o: i32, r: R) {
        let m = self.reach(W::B8, SP, o, AT);
        self.a.store(W::B8, m, r);
    }

    fn spill(&mut self, o: i32, r: R) {
        if o < HOME_SLOTS {
            self.store_slot(o, r);
        }
    }

    /// `d = base + k`; `base` is no scratch register when `k` is out of an
    /// addition's reach.
    fn add(&mut self, d: R, base: R, k: i32) {
        if k.unsigned_abs() < 1 << 24 {
            self.a.add_ri(true, d, base, k);
            return;
        }
        let t = if d == base { S2 } else { d };
        self.a.mov_ri(t, k as i64 as u64);
        self.a.alu(Alu::Add, true, d, base, t);
    }

    /// The place `disp` past `base`, by way of `tmp` when it is too far.
    fn reach(&mut self, w: W, base: R, disp: i32, tmp: R) -> Mem {
        match anchor_of(w, disp) {
            None => Mem::new(base, disp),
            Some(at) => {
                self.add(tmp, base, at);
                Mem::new(tmp, disp - at)
            }
        }
    }

    fn label(&mut self, b: Block) -> Label {
        if let Some(&l) = self.labels.get(&b) {
            return l;
        }
        let l = self.a.new_label();
        self.labels.insert(b, l);
        l
    }

    /// Puts `v` in a register: its own, or `scratch`.
    fn reg_of(&mut self, v: Value, scratch: R) -> R {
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

    /// The same for an operand that may be the zero register.
    fn src(&mut self, v: Value, scratch: R) -> R {
        match self.loc(v) {
            Loc::Const(0) => ZR,
            _ => self.reg_of(v, scratch),
        }
    }

    /// The place of a load or store, made in `AT` where it takes more than
    /// the instruction.
    fn mem_for(&mut self, i: Inst, w: W, addr: Value, off: i32) -> Mem {
        let c = self.c;
        if let Some(&(v, at)) = c.own.anchor.get(&i)
            && let Loc::Reg(r) = self.loc(v)
        {
            let (_, _, disp) = c.addr[&i];
            return Mem::new(r, disp - at);
        }
        let (base, idx, disp) = c.addr.get(&i).copied().unwrap_or((c.rv(addr), None, off));
        let mut b = self.reg_of(base, AT);
        if let Some(x) = idx {
            let x = self.reg_of(x, S2);
            let k = c.own.scale.get(&i).copied().unwrap_or(0);
            self.a.alu_shifted(Alu::Add, true, AT, b, x, (Alu::Lsl, k));
            b = AT;
        }
        self.reach(w, b, disp, AT)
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
        if matches!(t, Ty::I8 | Ty::I16) {
            self.a.zext(size_of(t), r, r);
        }
    }

    fn mov_loc(&mut self, dst: Loc, src: Loc) {
        if dst == src {
            return;
        }
        match (dst, src) {
            (Loc::Reg(d), Loc::Reg(s)) => self.a.mov(d, s),
            (Loc::Reg(d), Loc::Stack(o)) => self.reload(d, o),
            (Loc::Reg(d), Loc::Const(c)) => self.a.mov_ri(d, c),
            (Loc::Stack(o), Loc::Reg(s)) => self.store_slot(o, s),
            (Loc::Stack(o), Loc::Stack(p)) => {
                self.reload(S2, p);
                self.store_slot(o, S2);
            }
            (Loc::Stack(o), Loc::Const(0)) => self.store_slot(o, ZR),
            (Loc::Stack(o), Loc::Const(c)) => {
                self.a.mov_ri(S2, c);
                self.store_slot(o, S2);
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
            if let Some(k) = ready {
                let (d, s) = pending.remove(k);
                self.mov_loc(d, s);
                continue;
            }
            let s = pending[0].1;
            self.mov_loc(Loc::Reg(S1), s);
            for m in pending.iter_mut().filter(|m| m.1 == s) {
                m.1 = Loc::Reg(S1);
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

    /// The moves and jump of an edge that ends its block.
    fn follow(&mut self, e: &Edge, next: Option<Block>) {
        let moves = self.edge_moves(e);
        self.parallel_move(moves);
        if Some(e.to) == next {
            return;
        }
        if let [last] = self.c.live[&e.to][..]
            && let Op::Return(v) = *self.c.f.op(last)
            && self.c.returns_at_once()
        {
            let cur = self.cur;
            self.enter(e.to, self.c.pos[&last]);
            self.emit_return(v);
            self.cur = cur;
            self.a.ret();
            return;
        }
        let l = self.label(e.to);
        self.a.b(l);
    }

    fn emit_return(&mut self, v: Option<Value>) {
        if let Some(v) = v {
            let l = self.loc(v);
            self.mov_loc(Loc::Reg(RESULT), l);
        }
    }

    fn lower_stack(&mut self, bytes: i32) {
        const PAGE: i32 = 4096;
        if !self.c.target.probe || bytes < PAGE {
            self.a.add_ri(true, SP, SP, -bytes);
            return;
        }
        let touch = Mem::new(SP, 0);
        self.a.mov_ri(S1, (bytes / PAGE) as u64);
        let next = self.a.new_label();
        self.a.bind(next);
        self.a.add_ri(true, SP, SP, -PAGE);
        self.a.store(W::B8, touch, ZR);
        self.a.add_ri(true, S1, S1, -1);
        let more = If::Word {
            r: S1,
            wide: true,
            nonzero: true,
        };
        self.a.b_if(more, next);
        if bytes % PAGE > 0 {
            self.a.add_ri(true, SP, SP, -(bytes % PAGE));
            self.a.store(W::B8, touch, ZR);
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
                let o = c.frame_bytes + s - PARAM_SLOTS;
                self.reloads.entry(p).or_default().push((r, o));
            }
        }
        // Prologue.
        if c.frame_bytes > 0 {
            self.lower_stack(c.frame_bytes);
        }
        if !c.leaf {
            self.a.store(W::B8, Mem::new(SP, 0), LR);
        }
        self.epilogue = self.a.new_label();
        let moves: Vec<(Loc, Loc)> = f
            .params(c.blocks[0])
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
            let next = c.blocks.get(bi + 1).copied();
            let insts = &c.live[&b];
            for (k, &i) in insts.iter().enumerate() {
                let fused = k > 0 && {
                    let p = insts[k - 1];
                    matches!(f.op(p), Op::Cmp(..)) && c.fused.contains(&f.result(p))
                };
                let flags = fused.then(|| {
                    // The compare reads its operands where it stands.
                    self.cur = (b, c.pos[&insts[k - 1]]);
                    self.emit_cmp(insts[k - 1])
                });
                self.enter(b, c.pos[&i]);
                self.emit_inst(i, next, flags)?;
                let moves = match f.op(i) {
                    Op::Select(..) | Op::Const(_) | Op::Store { .. } | Op::Offset(..) => true,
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
        }
        // Epilogue.
        self.a.bind(self.epilogue);
        for &r in &c.restore {
            let k = c.target.bases.iter().position(|&b| b == r).expect("a base");
            self.reload(r, c.frame_bytes + entry::param_at(k));
        }
        if !c.leaf {
            self.a.load(W::B8, LR, Mem::new(SP, 0));
        }
        if c.frame_bytes > 0 {
            self.a.add_ri(true, SP, SP, c.frame_bytes);
        }
        self.a.ret();
        Ok(())
    }

    /// Compares `x` with the constant `k`.
    fn cmp_const(&mut self, wide: bool, x: R, k: u64) {
        if !self.a.cmp_ri(wide, x, k) {
            self.a.mov_ri(S2, k);
            self.a.alu(Alu::Subs, wide, ZR, x, S2);
        }
    }

    /// Emit the compare `i` and return the condition that holds when it is
    /// true.
    fn emit_cmp(&mut self, i: Inst) -> Cc {
        let Op::Cmp(cond, x, y) = *self.c.f.op(i) else {
            unreachable!()
        };
        let t = self.ty(x);
        let wide = t == Ty::I64;
        let xr = self.reg_of(x, S1);
        if cond.signed() && matches!(t, Ty::I8 | Ty::I16) {
            let yr = self.reg_of(y, S2);
            self.a.sext(size_of(t), S1, xr);
            self.a.sext(size_of(t), S2, yr);
            self.a.alu(Alu::Subs, true, ZR, S1, S2);
        } else if let Some(k) = self.konst(y) {
            self.cmp_const(wide, xr, k);
        } else {
            let yr = self.reg_of(y, S2);
            self.a.alu(Alu::Subs, wide, ZR, xr, yr);
        }
        cc_of(cond)
    }

    /// Sets the flags to what `i` tests, unless they hold it, and returns
    /// the condition that picks its first side.
    fn emit_test(&mut self, i: Inst, flags: Option<Cc>) -> Cc {
        let c = self.c;
        let t = self.test(i);
        let held = self.held.filter(|h| h.0 == t).map(|h| h.1);
        let cc = match (flags, t) {
            (Some(cc), Test::Value(_)) => cc,
            _ if held.is_some() => held.expect("checked"),
            (_, Test::Cmp(d)) => self.emit_cmp(d),
            (_, Test::Bits(v, m)) => {
                let r = self.reg_of(v, S1);
                if !self.a.logic_ri(Alu::Ands, true, ZR, r, m) {
                    self.a.mov_ri(S2, m);
                    self.a.alu(Alu::Ands, true, ZR, r, S2);
                }
                Cc::Ne
            }
            (_, Test::Value(v)) => {
                let r = self.reg_of(v, S1);
                self.cmp_const(true, r, 0);
                Cc::Ne
            }
        };
        self.held = Some((t, cc));
        match c.inverted.contains(&i) {
            true => cc.invert(),
            false => cc,
        }
    }

    fn test(&self, i: Inst) -> Test {
        let t = self.c.tests.get(&i).copied();
        t.unwrap_or_else(|| Test::Value(self.c.cond_of(i)))
    }

    /// What the branch `i` goes by: a register where one shows it.
    fn emit_if(&mut self, i: Inst, flags: Option<Cc>) -> If {
        let t = self.test(i);
        if flags.is_none() && self.held.is_none_or(|h| h.0 != t) {
            let on = !self.c.inverted.contains(&i);
            match t {
                Test::Value(v) => {
                    let r = self.reg_of(v, S1);
                    return If::Word {
                        r,
                        wide: true,
                        nonzero: on,
                    };
                }
                Test::Bits(v, m) if m.is_power_of_two() => {
                    let r = self.reg_of(v, S1);
                    let bit = m.trailing_zeros() as u8;
                    return If::Bit { r, bit, set: on };
                }
                _ => {}
            }
        }
        If::Flags(self.emit_test(i, flags))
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
        // Read back from where it is, or made where it is used.
        if let &[r] = f.results(i)
            && matches!(self.loc(r), Loc::Stack(o) if o >= HOME_SLOTS)
            && matches!(f.op(i), Op::Load { .. } | Op::Offset(..))
        {
            return Ok(());
        }
        if let Some(&j) = c.own.joins.get(&i) {
            self.joined(i, j);
            return Ok(());
        }
        match *f.op(i) {
            Op::Const(_) => {}
            Op::Cmp(..) => {
                let r = f.result(i);
                if c.fused.contains(&r) {
                    return Ok(());
                }
                let cc = self.emit_cmp(i);
                let d = self.dst_reg(r);
                self.a.cset(d, cc);
                self.finish_dst(r, d);
            }
            Op::Bin(op @ (Bin::Shl | Bin::Shr | Bin::Sar | Bin::Rotr), x, amt) => {
                self.shift(op, f.result(i), x, amt);
            }
            Op::Bin(op, x, y) => self.binop(op, f.result(i), x, y),
            Op::Un(op, x) => self.unop(op, f.result(i), x),
            Op::Offset(x, k) => {
                let r = f.result(i);
                let d = self.dst_reg(r);
                let x = self.reg_of(x, AT);
                self.add(d, x, k);
                self.finish_dst(r, d);
            }
            Op::Select(_, tv, fv) => {
                let r = f.result(i);
                let cc = self.emit_test(i, flags);
                let d = self.dst_reg(r);
                match (self.konst(tv), self.konst(fv)) {
                    (Some(1), Some(0)) => self.a.cset(d, cc),
                    (Some(0), Some(1)) => self.a.cset(d, cc.invert()),
                    (_, Some(1)) => {
                        let t = self.src(tv, S1);
                        self.a.csinc(d, t, ZR, cc);
                    }
                    (Some(1), _) => {
                        let e = self.src(fv, S1);
                        self.a.csinc(d, e, ZR, cc.invert());
                    }
                    _ => {
                        let t = self.src(tv, S1);
                        let e = self.src(fv, S2);
                        self.a.csel(d, t, e, cc);
                    }
                }
                self.finish_dst(r, d);
            }
            Op::Load {
                bytes,
                signed,
                base,
                off,
            } => {
                let r = f.result(i);
                let t = self.ty(r);
                let w = size(bytes);
                let m = self.mem_for(i, w, base, off);
                let d = self.dst_reg(r);
                if signed {
                    self.a.load_sx(w, d, m);
                    if t != Ty::I64 {
                        self.a.zext(size_of(t), d, d);
                    }
                } else {
                    self.a.load(w, d, m);
                }
                self.finish_dst(r, d);
            }
            Op::Store {
                bytes,
                val,
                base,
                off,
            } => {
                let val = c.rv(val);
                let w = size(bytes);
                let m = self.mem_for(i, w, base, off);
                let s = self.src(val, S1);
                self.a.store(w, m, s);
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
                self.a.add_ri(true, d, SP, c.stack_slot_off[&slot] + o);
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
                let go = self.emit_if(i, flags);
                let [te, fe] = &**edges;
                let (tm, fm) = (self.edge_moves(te), self.edge_moves(fe));
                let (tl, fl) = (self.label(te.to), self.label(fe.to));
                if tm.is_empty() && fm.is_empty() && Some(te.to) == next {
                    self.a.b_if(go.invert(), fl);
                } else if tm.is_empty() {
                    self.a.b_if(go, tl);
                    self.parallel_move(fm);
                    if Some(fe.to) != next {
                        self.a.b(fl);
                    }
                } else if fm.is_empty() {
                    self.a.b_if(go.invert(), fl);
                    self.parallel_move(tm);
                    if Some(te.to) != next {
                        self.a.b(tl);
                    }
                } else {
                    let edge = self.a.new_label();
                    self.a.b_if(go, edge);
                    self.parallel_move(fm);
                    self.a.b(fl);
                    self.a.bind(edge);
                    self.parallel_move(tm);
                    self.a.b(tl);
                }
            }
            Op::Table(idx, ref edges) => {
                if edges.iter().any(|e| !e.args.is_empty()) {
                    return Err("a table with block arguments".into());
                }
                let wide = self.ty(idx) == Ty::I64;
                let mut x = self.reg_of(idx, S1);
                if !wide {
                    self.a.zext(size_of(self.ty(idx)), S1, x);
                    x = S1;
                }
                let (default, edges) = edges.split_first().expect("has a default");
                let dl = self.label(default.to);
                self.cmp_const(wide, x, edges.len() as u64);
                self.a.b_if(If::Flags(Cc::Hs), dl);
                let tl = self.a.new_label();
                self.a.adr(S2, tl);
                self.a.load_sw_at(S1, S2, x);
                self.a.alu(Alu::Add, true, S2, S2, S1);
                self.a.br(S2);
                self.a.bind(tl);
                for e in edges {
                    let l = self.label(e.to);
                    self.a.table_entry(tl, l);
                }
            }
            Op::Return(v) => {
                self.emit_return(v);
                match next {
                    Some(_) if c.returns_at_once() => self.a.ret(),
                    Some(_) => self.a.b(self.epilogue),
                    None => {}
                }
            }
            Op::Call(..) => self.call(i),
            Op::Other(ref why) => return Err(why.clone()),
        }
        Ok(())
    }

    fn joined(&mut self, i: Inst, j: Join) {
        let Op::Bin(op, ..) = *self.c.f.op(i) else {
            unreachable!("only those are joined")
        };
        let r = self.c.f.result(i);
        let wide = self.ty(r) == Ty::I64;
        let d = self.dst_reg(r);
        match j {
            Join::Shifted { x, y, by, k } => {
                let (x, y) = (self.reg_of(x, S1), self.reg_of(y, S2));
                self.a
                    .alu_shifted(alu_of(op), wide, d, x, y, (alu_of(by), k));
            }
            Join::Inverted { x, y } => {
                let (x, y) = (self.reg_of(x, S1), self.reg_of(y, S2));
                self.a.alu_not(alu_of(op), wide, d, x, y);
            }
            Join::Field { x, lo, n } => {
                let x = self.reg_of(x, S1);
                self.a.bits(wide, d, x, lo, n);
            }
            Join::Placed { x, to, n } => {
                let x = self.reg_of(x, S1);
                self.a.bits_to(wide, d, x, to, n);
            }
            Join::Across { high, low, k } => {
                let (high, low) = (self.reg_of(high, S1), self.reg_of(low, S2));
                self.a.extract(wide, d, high, low, k);
            }
            Join::Product { a, x, y } => {
                let a = self.reg_of(a, AT);
                let (x, y) = (self.reg_of(x, S1), self.reg_of(y, S2));
                self.a.product(op == Bin::Sub, wide, d, a, x, y);
            }
        }
        self.finish_dst(r, d);
    }

    fn unop(&mut self, op: Un, r: Value, x: Value) {
        let (from, t) = (self.ty(x), self.ty(r));
        let wide = t == Ty::I64;
        let d = self.dst_reg(r);
        let s = self.reg_of(x, S2);
        match op {
            Un::Neg => self.a.alu(Alu::Sub, wide, d, ZR, s),
            Un::Not => {
                self.a.logic_not(wide, d, s);
            }
            // Narrow values are held zero-extended, so a 64-bit count is
            // the count of the narrow value.
            Un::Popcnt => self.a.popcnt(d, s),
            Un::Ctz => {
                self.a.un(Un1::Rbit, true, d, s);
                self.a.un(Un1::Clz, true, d, d);
            }
            Un::Bswap => self.a.rev(d, s),
            Un::Zext => self.a.mov(d, s),
            Un::Trunc => self.a.zext(size_of(t), d, s),
            Un::Sext => {
                self.a.sext(size_of(from), d, s);
                if t != Ty::I64 {
                    self.a.zext(size_of(t), d, d);
                }
            }
        }
        if matches!(op, Un::Neg | Un::Not) {
            self.canon(t, d);
        }
        self.finish_dst(r, d);
    }

    fn binop(&mut self, op: Bin, r: Value, x: Value, y: Value) {
        let t = self.ty(r);
        let wide = t == Ty::I64;
        let d = self.dst_reg(r);
        // A constant goes second where either may.
        let (x, y) = match !matches!(op, Bin::Sub | Bin::Udiv) && self.konst(x).is_some() {
            true => (y, x),
            false => (x, y),
        };
        let done = self.konst(y).is_some_and(|k| {
            let k = if wide { k } else { k & Ty::I32.mask() };
            match op {
                Bin::Add | Bin::Sub => {
                    let k = if wide {
                        k as i64
                    } else {
                        k as u32 as i32 as i64
                    };
                    let k = if op == Bin::Add { k } else { k.wrapping_neg() };
                    let m = k.unsigned_abs();
                    let one = m < 1 << 12 || m < 1 << 24 && m & 0xfff == 0;
                    if one {
                        let xr = self.reg_of(x, S1);
                        self.a.add_ri(wide, d, xr, k as i32);
                    }
                    one
                }
                Bin::Mul if k.is_power_of_two() => {
                    let xr = self.reg_of(x, S1);
                    self.a.shift_ri(Alu::Lsl, wide, d, xr, k.trailing_zeros());
                    true
                }
                Bin::Mul | Bin::Mulh | Bin::Udiv => false,
                _ => {
                    bitmask(k, wide).is_some() && {
                        let xr = self.reg_of(x, S1);
                        self.a.logic_ri(alu_of(op), wide, d, xr, k)
                    }
                }
            }
        });
        if !done {
            let xr = self.src(x, S1);
            let yr = self.src(y, S2);
            self.a.alu(alu_of(op), wide, d, xr, yr);
        }
        if matches!(op, Bin::Add | Bin::Sub | Bin::Mul) {
            self.canon(t, d);
        }
        self.finish_dst(r, d);
    }

    fn shift(&mut self, op: Bin, r: Value, x: Value, amt: Value) {
        let t = self.ty(r);
        let bits = t.bits();
        let narrow = bits < 32;
        let wide = t == Ty::I64;
        let d = self.dst_reg(r);
        let alu = alu_of(op);
        let mut s = self.reg_of(x, S1);
        if narrow && op == Bin::Sar {
            self.a.sext(size_of(t), S1, s);
            s = S1;
        }
        match self.konst(amt) {
            Some(k) => {
                let k = k as u32 & (bits - 1);
                self.a.shift_ri(alu, wide, d, s, k);
            }
            None => {
                let mut n = self.reg_of(amt, S2);
                if narrow {
                    self.a.logic_ri(Alu::And, false, S2, n, bits as u64 - 1);
                    n = S2;
                }
                self.a.alu(alu, wide, d, s, n);
            }
        }
        self.canon(t, d);
        self.finish_dst(r, d);
    }

    fn call(&mut self, i: Inst) {
        let c = self.c;
        let args = c.args(i);
        let (callee, rest) = args.split_first().expect("has a callee");
        let result = c.f.results(i).first().copied();
        let saved: Vec<R> = self
            .kept
            .get(&c.pos[&i])
            .into_iter()
            .flatten()
            .filter(|&&(v, _)| Some(v) != result)
            .map(|&(_, r)| r)
            .collect();
        for (k, &r) in saved.iter().enumerate() {
            self.store_slot(c.own.saves_at + 8 * k as i32, r);
        }
        let moves = rest
            .iter()
            .zip(c.target.args)
            .map(|(&a, &r)| (Loc::Reg(r), self.loc(a)))
            .collect();
        let callee = self.loc(*callee);
        self.mov_loc(Loc::Reg(S2), callee);
        self.parallel_move(moves);
        self.a.blr(S2);
        if let Some(r) = result
            && let Some(&l) = c.loc.get(&r)
        {
            let to = match self.loc(r) {
                Loc::Reg(r) => Loc::Reg(r),
                _ => l,
            };
            // Out of the way of what is put back.
            self.a.mov(S1, RESULT);
            self.put_back(&saved);
            self.mov_loc(to, Loc::Reg(S1));
        } else {
            self.put_back(&saved);
        }
    }

    fn put_back(&mut self, saved: &[R]) {
        for (k, &r) in saved.iter().enumerate() {
            self.reload(r, self.c.own.saves_at + 8 * k as i32);
        }
    }
}
