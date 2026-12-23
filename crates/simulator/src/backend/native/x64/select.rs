//! The passes that fit code to x86-64: operands in memory, flags, and the
//! frame.

use super::*;

impl Compiler<'_> {
    /// Updates memory in place where a store writes back what the load of
    /// the same place became, nothing touching memory between.
    pub(in super::super) fn fold_updates(&mut self) {
        let f = self.f;
        let n = self.use_counts();
        let single = |v: Value| n.get(&v) == Some(&1);
        let mut rmw = IdMap::default();
        let mut absorbed = IdSet::default();
        for &b in &self.blocks {
            let insts = &self.live[&b];
            let pos: HashMap<Inst, usize> =
                insts.iter().enumerate().map(|(k, &i)| (i, k)).collect();
            for (si, &s) in insts.iter().enumerate() {
                let Op::Store {
                    bytes,
                    val,
                    base,
                    off,
                } = *f.op(s)
                else {
                    continue;
                };
                let (v, a) = (self.store_val(s, val), self.rv(base));
                if !single(v) || self.consts.contains_key(&v) {
                    continue;
                }
                let Some(oi) = self.def_of(v) else { continue };
                let Op::Bin(bop, x, y) = *f.op(oi) else {
                    continue;
                };
                if alu_of(bop).is_none() {
                    continue;
                }
                let (x, y) = (self.rv(x), self.rv(y));
                let is_load = |c: &Self, l: Value| -> Option<Inst> {
                    let li = c.def_of(l)?;
                    let Op::Load {
                        bytes: lw,
                        signed: false,
                        base,
                        off: lo,
                    } = *f.op(li)
                    else {
                        return None;
                    };
                    (c.rv(base) == a && lo == off && lw == bytes && single(l)).then_some(li)
                };
                let (li, other) = match (is_load(self, x), is_load(self, y)) {
                    (Some(li), _) => (li, y),
                    (None, Some(li)) if bop != Bin::Sub => (li, x),
                    _ => continue,
                };
                if other == x && other == y {
                    continue;
                }
                let (Some(&lp), Some(&op_p)) = (pos.get(&li), pos.get(&oi)) else {
                    continue;
                };
                if !(lp < op_p && op_p < si) {
                    continue;
                }
                let clean = insts[lp + 1..si]
                    .iter()
                    .all(|&m| !f.op(m).is_store() && !f.op(m).is_call());
                if !clean {
                    continue;
                }
                rmw.insert(s, (bop, other));
                absorbed.insert(li);
                absorbed.insert(oi);
            }
        }
        self.rmw = rmw;
        self.absorbed = absorbed;
    }

    /// Lets the only reader of a load read the memory itself, when nothing
    /// between them writes.
    pub(in super::super) fn fold_loads(&mut self) {
        let f = self.f;
        let n = self.use_counts();
        let mut folded = IdMap::default();
        let mut arms = IdMap::default();
        for &b in &self.blocks {
            let mut open: HashMap<Value, (Inst, i32)> = HashMap::default();
            for &i in &self.live[&b] {
                let op = f.op(i);
                let load = |v: Value| {
                    let v = self.rv(v);
                    (!self.consts.contains_key(&v))
                        .then(|| open.get(&v).copied())
                        .flatten()
                };
                let result_const = f
                    .results(i)
                    .first()
                    .is_some_and(|r| self.consts.contains_key(r));
                let hit = match *op {
                    _ if result_const => None,
                    Op::Br(..) | Op::Select(..) => self.test_load(i, &load),
                    Op::Cmp(cond, x, y) if !cond.signed() => {
                        let fits = |l: Option<(Inst, i32)>, other: Value| {
                            l.filter(|&(_, w)| self.fits_mem(other, w))
                        };
                        fits(load(x), y).or_else(|| {
                            matches!(cond, Cond::Eq | Cond::Ne)
                                .then(|| fits(load(y), x))
                                .flatten()
                        })
                    }
                    Op::Bin(op, x, y)
                        if matches!(f.ty(f.result(i)), Ty::I64 | Ty::I32)
                            && (alu_of(op).is_some() || op == Bin::Mul)
                            && ![x, y]
                                .iter()
                                .any(|&a| self.consts.contains_key(&self.rv(a))) =>
                    {
                        load(y)
                            .or_else(|| (op != Bin::Sub).then(|| load(x)).flatten())
                            .filter(|&(_, w)| w == 8 || w == 4 && f.ty(f.result(i)) == Ty::I32)
                    }
                    _ => None,
                };
                if let Some((l, _)) = hit {
                    folded.insert(i, l);
                    open.remove(&f.result(l));
                } else if let Op::Select(_, x, y) = *op
                    && !result_const
                    && !self.packs.contains_key(&i)
                    && let Some((l, _)) = [(x, y), (y, x)].into_iter().find_map(|(a, other)| {
                        load(a).filter(|&(l, w)| {
                            self.addr.contains_key(&l) && (w == 8 || w == 4 && self.kb(other) <= 32)
                        })
                    })
                {
                    arms.insert(i, l);
                    open.remove(&f.result(l));
                }
                if op.is_plain_load() {
                    let r = f.result(i);
                    if n.get(&r) == Some(&1) && !self.consts.contains_key(&r) {
                        open.insert(r, (i, op.width()));
                    }
                } else if op.is_store() || op.is_call() {
                    open.clear();
                }
            }
        }
        self.absorbed
            .extend(folded.values().chain(arms.values()).copied());
        self.folded = folded;
        self.arm = arms;
    }

    /// The load a brif or select can test in memory.
    pub(in super::super) fn test_load(
        &self,
        i: Inst,
        load: &dyn Fn(Value) -> Option<(Inst, i32)>,
    ) -> Option<(Inst, i32)> {
        match self.tests.get(&i) {
            Some(&Test::Cmp(d)) => {
                let Op::Cmp(cond, x, y) = *self.f.op(d) else {
                    return None;
                };
                load(x).filter(|&(_, w)| !cond.signed() && self.fits_mem(y, w))
            }
            Some(&Test::Bits(v, m)) => load(v).filter(|&(_, w)| {
                let lane = m.trailing_zeros() / 8;
                lane < w as u32 && m >> (8 * lane) <= 0xff
            }),
            _ => load(self.cond_of(i)),
        }
    }

    /// Whether comparing `v` with `w` bytes of memory at that width is the
    /// same as with their zero extension.
    pub(in super::super) fn fits_mem(&self, v: Value, w: i32) -> bool {
        let v = self.rv(v);
        match self.consts.get(&v) {
            // A 16-bit immediate stalls the decoder.
            Some(&c) if w == 2 => c <= 127,
            Some(&c) if w == 8 => fits_i32(c),
            Some(&c) => c < 1 << (8 * w),
            None => self.kb(v) <= 8 * w as u32,
        }
    }

    /// Whether the last thing `p` does is set the flags to `v != 0`.
    pub(in super::super) fn leaves_flags(&self, p: Inst, v: Value) -> bool {
        let f = self.f;
        let Op::Bin(op, x, y) = *f.op(p) else {
            return false;
        };
        f.result(p) == v
            && f.ty(v) == Ty::I64
            && !self.consts.contains_key(&v)
            && (matches!(op, Bin::Or | Bin::Xor)
                || op == Bin::And
                    && ![x, y]
                        .iter()
                        .any(|&a| self.consts.contains_key(&self.rv(a))))
    }

    /// A block's parameter without a register that only its first
    /// instruction stores: RCX takes it there, free as it is between blocks.
    pub(in super::super) fn pass_to_stores(&mut self) {
        let f = self.f;
        let uses = self.use_counts();
        for &b in &self.blocks {
            let first = self.live[&b].iter().copied().find(|i| {
                !self.absorbed.contains(i)
                    && !matches!(f.op(*i), Op::Const(_))
                    && !f.results(*i).iter().any(|r| self.consts.contains_key(r))
            });
            let Some(i) = first else { continue };
            let Op::Store { val, .. } = *f.op(i) else {
                continue;
            };
            let v = self.store_val(i, val);
            let plain = matches!(self.addr.get(&i), Some((_, None, _)))
                && !self.rmw.contains_key(&i)
                && !self.packs.contains_key(&i);
            if plain
                && matches!(f.def(v), Def::Param(at, _) if at == b)
                && b != self.blocks[0]
                && uses.get(&v) == Some(&1)
                && !self.split.contains_key(&(v, b))
                && matches!(self.loc.get(&v), Some(&Loc::Stack(o)) if o < PARAM_SLOTS)
            {
                self.loc.insert(v, Loc::Reg(RCX));
            }
        }
    }

    /// Whether nothing has to be put back before a return.
    pub(in super::super) fn returns_plainly(&self) -> bool {
        self.abi == Abi::Cell
            && self.leaf
            && (self.frame_bytes == 0 || self.red_zone)
            && self.restore.is_empty()
    }

    pub(in super::super) fn check_x64(&self, i: Inst) -> Result<(), String> {
        match self.f.op(i) {
            Op::Other(why) => Err(why.clone()),
            // tzcnt counts a narrow zero as 64, not as its width.
            Op::Un(Un::Ctz, _) if self.f.ty(self.f.result(i)) != Ty::I64 => {
                Err("narrow ctz".into())
            }
            _ => Ok(()),
        }
    }

    /// The frame slot at `o` from the frame's origin.
    pub(in super::super) fn frame(&self, o: i32) -> Mem {
        if self.leaf {
            let below = if self.red_zone { 0 } else { self.frame_bytes };
            Mem::new(RSP, o + 8 * self.used_callee.len() as i32 + below)
        } else {
            Mem::new(RBP, o)
        }
    }

    /// Where a spilled value is read from.
    pub(in super::super) fn slot(&self, o: i32) -> (W, Mem) {
        match usize::try_from(o - HOME_SLOTS) {
            Ok(k) => {
                let Home::Mem(r, disp, w) = self.homes[k] else {
                    unreachable!("nothing here is out of reach")
                };
                (w, Mem::new(r, disp))
            }
            Err(_) => (W::B8, self.frame(o)),
        }
    }

    pub(in super::super) fn layout_frame(&mut self) {
        // Below the frame's origin (RBP, or RSP on entry in a leaf):
        // callee-saved pushes, then spill slots, then the stack slots.
        // Above it: the saved RBP outside leaves, the return address, and
        // the block of a cell's caller.
        let above = if self.leaf { 8 } else { 16 };
        let mut off = 8 * self.used_callee.len() as i32;
        let spill_base = off;
        // Turn spill slot numbers into rbp offsets.
        for l in self.loc.values_mut() {
            if let Loc::Stack(s) = l
                && *s < HOME_SLOTS
            {
                *s = match *s - PARAM_SLOTS {
                    at if at >= 0 => above + at,
                    _ => -(spill_base + 8 * (*s + 1)),
                };
            }
        }
        for s in self.slot_of.values_mut() {
            *s = -(spill_base + 8 * (*s + 1));
        }
        off += 8 * self.spill_slots;
        for (k, &(size, align)) in self.f.slots.iter().enumerate() {
            let align = 1i32 << align.max(3);
            off += size as i32;
            off = (off + align - 1) / align * align;
            self.stack_slot_off.insert(Slot(k as u32), -off);
        }
        // The vector registers have no allocator to say which are used.
        let saved = 16 * (16 - self.target.kept_vectors) as i32;
        if self.abi == Abi::Outer && !self.packs.is_empty() && saved > 0 {
            off += saved;
            self.vectors_at = Some(-off);
        }
        // rsp is 16-aligned after `push rbp`; keep it so after the frame.
        let below = off - 8 * self.used_callee.len() as i32;
        let total = 8 * self.used_callee.len() as i32 + below;
        // Only a call or a stack slot needs the alignment.
        let pad = if self.call_pos.is_empty() && self.stack_slot_off.is_empty() {
            0
        } else {
            (16 - total % 16) % 16
        };
        self.frame_bytes = below + pad;
        // A leaf's small frame stays below RSP, where signal handlers do
        // not reach.
        self.red_zone = self.leaf && self.frame_bytes <= self.target.red_zone;
    }
}
