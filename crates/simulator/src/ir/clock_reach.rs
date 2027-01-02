//! Which bits of the comb follow the input clocks: the values they take once
//! the statements have run in order, rather than what each statement reads,
//! which would tie together all a block or a reused variable ever holds.

use crate::HashMap;
use crate::ir::big_array::BigArrayFold;
use crate::ir::expression::{ProtoDynamicBitSelect, ProtoExpression};
use crate::ir::statement::{CompiledBlockStatement, ProtoStatement};
use crate::ir::variable::VarOffset;
use veryl_analyzer::ir::{Op, VarId};
use veryl_analyzer::value::Value;

/// A set of input clocks, past the last bit all in one.
type Clocks = u64;

/// What the bits of a value follow: sorted disjoint `[from, to)` with the
/// clocks of each, the rest following none.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
struct Bits(Vec<(usize, usize, Clocks)>);

impl Bits {
    fn all(width: usize, clocks: Clocks) -> Self {
        match clocks {
            0 => Bits::default(),
            _ => Bits(vec![(0, width, clocks)]),
        }
    }

    fn any(&self) -> Clocks {
        self.0.iter().fold(0, |a, r| a | r.2)
    }

    fn push(&mut self, from: usize, to: usize, clocks: Clocks) {
        if from >= to || clocks == 0 {
            return;
        }
        match self.0.last_mut() {
            Some(l) if l.1 == from && l.2 == clocks => l.1 = to,
            _ => self.0.push((from, to, clocks)),
        }
    }

    /// Bits `[from, to)` as a value of their own.
    fn slice(&self, from: usize, to: usize) -> Self {
        let mut out = Bits::default();
        for &(a, b, c) in &self.0 {
            let (a, b) = (a.max(from), b.min(to));
            if a < b {
                out.push(a - from, b - from, c);
            }
        }
        out
    }

    fn up(&self, by: usize) -> Self {
        let up = |x: usize| x.saturating_add(by);
        Bits(self.0.iter().map(|r| (up(r.0), up(r.1), r.2)).collect())
    }

    fn join(&self, other: &Self) -> Self {
        if self.0.is_empty() {
            return other.clone();
        }
        if other.0.is_empty() {
            return self.clone();
        }
        let both = || self.0.iter().chain(&other.0);
        let mut cuts: Vec<usize> = both().flat_map(|r| [r.0, r.1]).collect();
        cuts.sort_unstable();
        cuts.dedup();
        let (mut i, mut j) = (0, 0);
        let at = |of: &Self, k: &mut usize, x: usize| {
            while of.0.get(*k).is_some_and(|r| r.1 <= x) {
                *k += 1;
            }
            of.0.get(*k).filter(|r| r.0 <= x).map_or(0, |r| r.2)
        };
        let mut out = Bits::default();
        for w in cuts.windows(2) {
            out.push(w[0], w[1], at(self, &mut i, w[0]) | at(other, &mut j, w[0]));
        }
        out
    }

    /// This with bits `[from, to)` replaced by `new`.
    fn put(&self, from: usize, to: usize, new: &Self) -> Self {
        let mut out = self.slice(0, from);
        for &(a, b, c) in &new.slice(0, to - from).0 {
            out.push(a + from, b + from, c);
        }
        for &(a, b, c) in &self.0 {
            out.push(a.max(to), b, c);
        }
        out
    }

    fn resize(&self, from: usize, to: usize, signed: bool) -> Self {
        let mut out = self.slice(0, from.min(to));
        if signed && from < to && from > 0 {
            out.push(from, to, self.slice(from - 1, from).any());
        }
        out
    }
}

#[derive(Default)]
struct Offsets(Vec<u64>);

impl Offsets {
    fn place(off: VarOffset) -> usize {
        off.raw() as usize * 2 + usize::from(off.is_ff())
    }

    fn has(&self, off: VarOffset) -> bool {
        let i = Self::place(off);
        self.0.get(i / 64).is_some_and(|w| w >> (i % 64) & 1 != 0)
    }

    fn set(&mut self, off: VarOffset, on: bool) {
        let i = Self::place(off);
        if i / 64 >= self.0.len() {
            if !on {
                return;
            }
            self.0.resize(i / 64 + 1, 0);
        }
        let bit = 1 << (i % 64);
        match on {
            true => self.0[i / 64] |= bit,
            false => self.0[i / 64] &= !bit,
        }
    }
}

/// The offsets that follow a clock.
type State = HashMap<VarOffset, Bits>;
/// A template's body and what the offsets it touches follow before it runs,
/// from where the instance starts.
type Call = (*const ProtoStatement, Vec<(VarOffset, Bits)>);

pub(crate) struct ClockReach {
    state: State,
    clocks: Vec<VarId>,
}

impl ClockReach {
    /// `clocks` are the input clocks no statement writes.
    pub(crate) fn new(stmts: &[ProtoStatement], mut clocks: Vec<(VarOffset, VarId)>) -> Self {
        clocks.sort_unstable_by_key(|c| c.0.to_pair());
        let mut run = Run::default();
        for (i, (off, _)) in clocks.iter().enumerate() {
            run.set(*off, Bits::all(usize::MAX, 1 << i.min(63)));
        }
        let mut last = State::default();
        // Each pass only adds to the one before.
        loop {
            run.again = false;
            run.list(stmts);
            if !run.again || run.state == last {
                break;
            }
            last = run.state.clone();
        }
        ClockReach {
            state: run.state,
            clocks: clocks.into_iter().map(|c| c.1).collect(),
        }
    }

    /// The clocks the value at `off` follows.
    pub(crate) fn of(&self, off: VarOffset) -> impl Iterator<Item = VarId> + '_ {
        let set = self.state.get(&off).map_or(0, Bits::any);
        let clocks = self.clocks.iter().enumerate();
        clocks
            .filter(move |(i, _)| set >> (*i).min(63) & 1 != 0)
            .map(|(_, v)| *v)
    }
}

#[derive(Default)]
struct Run {
    state: State,
    /// The keys of `state`.
    follows: Offsets,
    read: Offsets,
    /// Something changed after it was read, so another pass may see more.
    again: bool,
    /// What the offsets changed in the branch being run held before.
    log: Vec<(VarOffset, Bits)>,
    branches: u32,
    /// What decides whether the statement runs.
    under: Clocks,
    /// What moves an offset the statements name, `(ff, comb)`.
    base: (isize, isize),
    calls: HashMap<Call, Vec<(VarOffset, Bits)>>,
}

impl Run {
    fn get(&mut self, off: VarOffset) -> Bits {
        self.read.set(off, true);
        match self.follows.has(off) {
            true => self.state[&off].clone(),
            false => Bits::default(),
        }
    }

    fn set(&mut self, off: VarOffset, to: Bits) {
        let had = self.follows.has(off);
        if !had && to.0.is_empty() || had && self.state[&off] == to {
            return;
        }
        self.again |= self.read.has(off);
        self.follows.set(off, !to.0.is_empty());
        let old = match to.0.is_empty() {
            true => self.state.remove(&off),
            false => self.state.insert(off, to),
        };
        if self.branches > 0 {
            self.log.push((off, old.unwrap_or_default()));
        }
    }

    fn add(&mut self, off: VarOffset, more: &Bits) {
        if !more.0.is_empty() {
            let now = self.state.get(&off).map_or_else(Bits::default, Bits::clone);
            self.set(off, now.join(more));
        }
    }

    fn list(&mut self, stmts: &[ProtoStatement]) {
        stmts.iter().for_each(|s| self.stmt(s));
    }

    fn stmt(&mut self, s: &ProtoStatement) {
        match s {
            ProtoStatement::Assign(a) if a.comb_direct || !a.dst.is_ff() => {
                let value = self.value(&a.expr, a.rhs_select, a.select, a.dst_width);
                let off = self.moved(a.dst);
                match &a.dynamic_select {
                    Some(d) => {
                        let clocks = value.any() | self.index(d);
                        self.add(off, &Bits::all(a.dst_width, clocks));
                    }
                    None => {
                        let (from, to) = span(a.select, a.dst_width);
                        let old = match self.follows.has(off) {
                            true => self.state[&off].put(from, to, &value),
                            false => value.up(from),
                        };
                        self.set(off, old);
                    }
                }
            }
            ProtoStatement::AssignDynamic(a) if a.comb_direct || !a.dst_base.is_ff() => {
                let value = self.value(&a.expr, a.rhs_select, a.select, a.dst_width);
                let mut clocks = self.expr(&a.dst_index_expr).any();
                let mut value = value.up(span(a.select, a.dst_width).0);
                if let Some(d) = &a.dynamic_select {
                    clocks |= value.any() | self.index(d);
                }
                value = value.join(&Bits::all(a.dst_width, clocks));
                if !value.0.is_empty() {
                    for i in 0..a.dst_num_elements as isize {
                        let by = i * a.dst_stride;
                        self.add(self.moved(a.dst_base.adjust(by, by)), &value);
                    }
                }
            }
            ProtoStatement::Assign(_) | ProtoStatement::AssignDynamic(_) => {}
            ProtoStatement::If(x) => {
                let (mut x, mut clocks, mut arms) = (x, 0, Vec::new());
                loop {
                    clocks |= x.cond.as_ref().map_or(0, |c| self.expr(c).any());
                    arms.push(&x.true_side[..]);
                    match &x.false_side[..] {
                        [ProtoStatement::If(next)] => x = next,
                        rest => {
                            arms.push(rest);
                            break;
                        }
                    }
                }
                self.either(clocks, arms);
            }
            ProtoStatement::Case(x) => {
                let conds = x.arms.iter().map(|a| self.expr(&a.cond).any());
                let clocks = conds.fold(0, |a, c| a | c);
                let arms = x.arms.iter().map(|a| &a.body[..]);
                self.either(clocks, arms.chain([&x.default[..]]).collect());
            }
            ProtoStatement::SequentialBlock(b) => self.list(b),
            ProtoStatement::CompiledBlock(cb) if cb.hier.is_some() => self.call(s, cb),
            ProtoStatement::CompiledBlock(cb) if cb.has_originals() => {
                self.list(&cb.original_stmts)
            }
            _ => self.opaque(s),
        }
    }

    /// Runs one of `arms`, which `clocks` decide.
    fn either(&mut self, clocks: Clocks, arms: Vec<&[ProtoStatement]>) {
        let under = self.under;
        self.under |= clocks;
        let start = self.log.len();
        // By offset: how many arms changed it, and what it follows after any.
        let mut after: HashMap<VarOffset, (usize, Bits)> = HashMap::default();
        let n = arms.len();
        for arm in arms {
            self.branches += 1;
            self.list(arm);
            self.branches -= 1;
            let changed = self.log.split_off(start);
            // The first entry of an offset is what it held before the arm.
            let mut before: HashMap<VarOffset, Bits> = HashMap::default();
            for (off, old) in changed {
                before.entry(off).or_insert(old);
            }
            for (off, old) in before {
                let new = self.state.get(&off).map_or_else(Bits::default, Bits::clone);
                let all = after.entry(off).or_default();
                *all = (all.0 + 1, all.1.join(&new));
                self.follows.set(off, !old.0.is_empty());
                match old.0.is_empty() {
                    true => self.state.remove(&off),
                    false => self.state.insert(off, old),
                };
            }
        }
        self.under = under;
        for (off, (changed, all)) in after {
            match changed < n {
                true => self.add(off, &all),
                false => self.set(off, all),
            }
        }
    }

    /// Runs the body of a template, or repeats what it did for an instance
    /// whose offsets followed the same.
    fn call(&mut self, s: &ProtoStatement, cb: &CompiledBlockStatement) {
        let (body, ff, comb) = cb.unshifted_originals();
        let base = (self.base.0 + ff, self.base.1 + comb);
        let back = |x: VarOffset| x.adjust(-base.0, -base.1);
        let (mut ins, mut outs) = self.touched(s);
        for &x in &ins {
            self.read.set(x, true);
        }
        ins.extend_from_slice(&outs);
        ins.retain(|&x| self.follows.has(x));
        if ins.is_empty() && self.under == 0 {
            return;
        }
        ins.sort_unstable_by_key(VarOffset::to_pair);
        ins.dedup();
        let before = ins.iter().map(|x| (back(*x), self.state[x].clone()));
        let key = (body.as_ptr(), before.collect::<Vec<_>>());
        let known = (self.under == 0).then(|| self.calls.get(&key)).flatten();
        if let Some(after) = known.cloned() {
            for x in ins {
                if outs.contains(&x) && !after.iter().any(|a| a.0 == back(x)) {
                    self.set(x, Bits::default());
                }
            }
            for (x, bits) in after {
                self.set(x.adjust(base.0, base.1), bits);
            }
            return;
        }
        let outer = std::mem::replace(&mut self.base, base);
        self.list(body);
        self.base = outer;
        if self.under == 0 {
            outs.retain(|&x| self.follows.has(x));
            outs.sort_unstable_by_key(VarOffset::to_pair);
            outs.dedup();
            let after = outs.iter().map(|x| (back(*x), self.state[x].clone()));
            self.calls.insert(key, after.collect());
        }
    }

    /// Takes all that `s`, such as a loop the conversion kept, writes to
    /// follow all that it reads.
    fn opaque(&mut self, s: &ProtoStatement) {
        let (ins, outs) = self.touched(s);
        let clocks = ins.iter().fold(self.under, |a, &x| a | self.get(x).any());
        for x in outs {
            self.add(x, &Bits::all(usize::MAX, clocks));
        }
    }

    /// The offsets `s` reads and writes.
    fn touched(&self, s: &ProtoStatement) -> (Vec<VarOffset>, Vec<VarOffset>) {
        let (mut ins, mut outs) = (Vec::new(), Vec::new());
        s.gather_variable_offsets_expanded(&BigArrayFold::default(), &mut ins, &mut outs);
        for x in ins.iter_mut().chain(&mut outs) {
            *x = self.moved(*x);
        }
        (ins, outs)
    }

    fn moved(&self, off: VarOffset) -> VarOffset {
        off.adjust(self.base.0, self.base.1)
    }

    /// What an assignment stores in the bits `select` of its destination.
    fn value(
        &mut self,
        e: &ProtoExpression,
        part: Option<(usize, usize)>,
        select: Option<(usize, usize)>,
        width: usize,
    ) -> Bits {
        let (from, to) = span(select, width);
        let bits = self.expr(e);
        let (a, b) = span(part, e.width());
        let signed = part.is_none() && e.expr_context().signed;
        let bits = bits.slice(a, b).resize(b - a, to - from, signed);
        bits.join(&Bits::all(to - from, self.under))
    }

    fn index(&mut self, d: &ProtoDynamicBitSelect) -> Clocks {
        self.expr(&d.index_expr).any()
    }

    /// The bits a read of `bits` selects.
    fn selected(
        &mut self,
        bits: Bits,
        select: Option<(usize, usize)>,
        dynamic: &Option<Box<ProtoDynamicBitSelect>>,
        width: usize,
    ) -> Bits {
        match dynamic {
            Some(d) => Bits::all(width, bits.any() | self.index(d)),
            None => {
                let (from, to) = span(select, width);
                bits.slice(from, to)
            }
        }
    }

    fn expr(&mut self, e: &ProtoExpression) -> Bits {
        let width = e.width();
        match e {
            ProtoExpression::Value { .. } => Bits::default(),
            ProtoExpression::Variable {
                var_offset,
                select,
                dynamic_select,
                ..
            } => {
                let bits = self.get(self.moved(*var_offset));
                self.selected(bits, *select, dynamic_select, width)
            }
            ProtoExpression::DynamicVariable {
                base_offset,
                stride,
                index_expr,
                num_elements,
                select,
                dynamic_select,
                ..
            } => {
                let mut bits = Bits::default();
                for i in 0..*num_elements as isize {
                    let x = self.moved(base_offset.adjust(i * stride, i * stride));
                    self.read.set(x, true);
                    if self.follows.has(x) {
                        bits = bits.join(&self.state[&x]);
                    }
                }
                let clocks = self.expr(index_expr).any();
                self.selected(bits, *select, dynamic_select, width)
                    .join(&Bits::all(width, clocks))
            }
            ProtoExpression::Resize { x, sign_extend, .. } => {
                self.expr(x).resize(x.width(), width, *sign_extend)
            }
            ProtoExpression::Unary {
                op: Op::BitNot, x, ..
            } => self.operand(x, width),
            ProtoExpression::Binary {
                x,
                op: Op::BitAnd,
                y,
                ..
            } => {
                let (a, b) = (self.operand(x, width), self.operand(y, width));
                let bits = a.join(&b);
                match (&**x, &**y) {
                    (ProtoExpression::Value { value, .. }, other)
                    | (other, ProtoExpression::Value { value, .. }) => {
                        let signed = value.signed() && other.expr_context().signed;
                        passed(&bits, &value.expand(width, signed))
                    }
                    _ => bits,
                }
            }
            ProtoExpression::Binary {
                x,
                op: Op::BitOr | Op::BitXor | Op::BitXnor,
                y,
                ..
            } => self.operand(x, width).join(&self.operand(y, width)),
            ProtoExpression::Binary {
                x,
                op: op @ (Op::LogicShiftL | Op::ArithShiftL | Op::LogicShiftR | Op::ArithShiftR),
                y,
                ..
            } if matches!(&**y, ProtoExpression::Value { value, .. } if value.to_usize().is_some()) =>
            {
                let ProtoExpression::Value { value, .. } = &**y else {
                    unreachable!("matched above")
                };
                let by = value.to_usize().unwrap();
                let bits = self.operand(x, width);
                match op {
                    Op::LogicShiftR => bits.slice(by, width),
                    Op::ArithShiftR => {
                        let by = by.min(width.saturating_sub(1));
                        let signed = x.expr_context().signed;
                        bits.slice(by, width).resize(width - by, width, signed)
                    }
                    _ => bits.up(by).slice(0, width),
                }
            }
            ProtoExpression::Concatenation { elements, .. } => {
                let (mut out, mut at) = (Bits::default(), 0);
                for (x, repeat, w) in elements.iter().rev() {
                    let bits = self.expr(x).slice(0, *w);
                    if !bits.0.is_empty() {
                        for i in 0..*repeat {
                            for &(a, b, c) in &bits.0 {
                                out.push(at + i * w + a, at + i * w + b, c);
                            }
                        }
                    }
                    at += repeat * w;
                }
                out
            }
            ProtoExpression::Ternary {
                cond,
                true_expr,
                false_expr,
                ..
            } => {
                let clocks = self.expr(cond).any();
                let (a, b) = (
                    self.operand(true_expr, width),
                    self.operand(false_expr, width),
                );
                a.join(&b).join(&Bits::all(width, clocks))
            }
            ProtoExpression::Unary { x, .. } => Bits::all(width, self.expr(x).any()),
            ProtoExpression::Binary { x, y, .. } => {
                let clocks = self.expr(x).any() | self.expr(y).any();
                Bits::all(width, clocks)
            }
            ProtoExpression::StringBytes { .. }
            | ProtoExpression::String { .. }
            | ProtoExpression::HierVariable(_) => {
                let mut ins = Vec::new();
                e.gather_variable_offsets_expanded(&BigArrayFold::default(), &mut ins);
                let clocks = ins
                    .iter()
                    .fold(0, |a, o| a | self.get(self.moved(*o)).any());
                Bits::all(width, clocks)
            }
        }
    }

    fn operand(&mut self, e: &ProtoExpression, width: usize) -> Bits {
        let signed = e.expr_context().signed;
        self.expr(e).resize(e.width(), width, signed)
    }
}

/// The bits a static select of a value `width` bits wide takes.
fn span(select: Option<(usize, usize)>, width: usize) -> (usize, usize) {
    select.map_or((0, width), |(a, b)| (a.min(b), a.max(b) + 1))
}

/// `bits` where the constant they are masked with is not zero.
fn passed(bits: &Bits, mask: &Value) -> Bits {
    let Value::U64(m) = mask else {
        return bits.clone();
    };
    let m = m.payload | m.mask_xz;
    let mut out = Bits::default();
    for &(a, b, c) in &bits.0 {
        for at in a..b.min(64) {
            out.push(at, at + 1, c * (m >> at & 1));
        }
    }
    out
}
