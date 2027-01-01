//! Event code through the LIR. An event is long and mostly rarely-taken
//! branches, so an `if` keeps its two sides as code instead of merging their
//! values.

use super::cell::words_differ;
use super::conv::{Conv, R};
use super::emit::Em;
use super::eval::nw;
use super::shared::{Bits, From, Shared, SharedMarks, Word};
use super::{At, Func, Item, Kind, Loc, Mem, Op, Print, Push, Region, V};
use crate::backend::lir::eq_chain::eq_chain_keys;
use crate::backend::native::build::Words;
use crate::backend::native::wir::{self, Bin, Block, Cond, Slot, Symbol, Un, Value};
use crate::backend::runtime::{dirty_sink_words, load_pieces};
use crate::ir::interp::PRINT_FINISH;
use crate::ir::variable::native_bytes;
use crate::ir::{VarOffset, sir};
use crate::marks::{GateBits, StoreMarks, ff_push_hits, store_hits};
use crate::write_log::*;
use crate::{HashMap, HashSet};
use std::collections::BTreeMap;

/// The parameter the write log is.
const LOG: usize = 2;
/// Values per function: facts are dropped past it, which bounds how far a
/// value lives.
const MAX_VALUES: usize = 1 << 14;
/// Covered ranges a dead-store scan carries.
const MAX_DEAD: usize = 64;
/// Longer `else if` cascades are taken as a `case`, whose arms do not nest.
const MAX_NEST: usize = 32;
/// Tests of one value against at least this many constants, all below the
/// table's size, become a jump table.
const TABLE_ARMS: usize = 4;
const TABLE_SIZE: u64 = 256;

/// Converts the statements of an event, or of a part of one, with or without
/// their gates.
pub fn convert_event(stmts: &[sir::Statement], four: bool, gates: bool) -> R<Vec<Func>> {
    convert(stmts, &[], four, true, gates)
}

/// Converts statements that run in order, split where the values pile up;
/// nothing reads `dead_at_exit` after them.
pub fn convert_code(stmts: &[sir::Statement], dead_at_exit: &[Loc], four: bool) -> R<Vec<Func>> {
    convert(stmts, dead_at_exit, four, false, false)
}

fn convert(
    stmts: &[sir::Statement],
    dead_at_exit: &[Loc],
    four: bool,
    whole: bool,
    gates: bool,
) -> R<Vec<Func>> {
    let list = flat(stmts);
    let mut out = Vec::new();
    let mut i = 0;
    while i < list.len() {
        let mut c = Conv::event(four);
        c.whole = whole;
        c.gates = gates;
        while i < list.len() && c.f.vals.len() < MAX_VALUES {
            i = c.step(&list, i)?;
        }
        out.push(c.f);
    }
    let mut dead = dead_at_exit;
    for f in out.iter_mut().rev() {
        f.finish_event(std::mem::take(&mut dead));
    }
    if crate::backend::native::diag() {
        report(&out);
    }
    Ok(out)
}

/// Prints what the event became.
fn report(parts: &[Func]) {
    let mut n = std::collections::BTreeMap::<String, usize>::new();
    for f in parts {
        let lists = std::iter::once(&f.body).chain(f.regions.iter().flat_map(|r| &r.sides));
        for it in lists.flatten() {
            let k = match it {
                Item::Def(_) => continue,
                Item::Write(..) => "store".to_string(),
                Item::WriteAt(..) => "store at".to_string(),
                Item::Push(_) => "push".to_string(),
                Item::PushAt(..) => "push at".to_string(),
                Item::Break => "break".to_string(),
                Item::Print(_) => "print".to_string(),
                Item::Open(_) => "open".to_string(),
                Item::Region(r) => match &f.regions[*r as usize].kind {
                    Kind::If(_) => "if",
                    Kind::Gate(_) => "gate",
                    Kind::Case { table: None, .. } => "case",
                    Kind::Case { .. } => "table",
                    Kind::Loop { .. } => "loop",
                }
                .to_string(),
            };
            *n.entry(k).or_default() += 1;
        }
    }
    let mut n: Vec<(String, usize)> = n.into_iter().collect();
    n.sort_by_key(|x| std::cmp::Reverse(x.1));
    let n: Vec<String> = n.iter().take(16).map(|(k, v)| format!("{k}={v}")).collect();
    eprintln!("[lir] event parts={} {}", parts.len(), n.join("; "));
}

fn flat(stmts: &[sir::Statement]) -> Vec<&sir::Statement> {
    fn go<'a>(stmts: &'a [sir::Statement], out: &mut Vec<&'a sir::Statement>) {
        for s in stmts {
            match s {
                sir::Statement::SequentialBlock(b) => go(b, out),
                _ => out.push(s),
            }
        }
    }
    let mut out = Vec::new();
    go(stmts, &mut out);
    out
}

/// The arms of an `else if` cascade, and what runs when none does.
type Cascade<'a> = (
    Vec<(&'a sir::Expression, &'a [sir::Statement])>,
    &'a [sir::Statement],
);

fn cascade(mut x: &sir::IfStatement) -> Cascade<'_> {
    let mut arms = Vec::new();
    loop {
        if let Some(c) = &x.cond {
            arms.push((c, x.true_side.as_slice()));
        }
        match x.false_side.as_slice() {
            [sir::Statement::If(next)] => x = next,
            rest => return (arms, rest),
        }
    }
}

impl Conv {
    /// Converts the statement at `i`, with the ones after it that test the
    /// same condition, and returns the next index.
    fn step(&mut self, list: &[&sir::Statement], i: usize) -> R<usize> {
        match list[i] {
            sir::Statement::Assign(_) => {
                self.stmt(list[i])?;
                Ok(i + 1)
            }
            sir::Statement::If(x) => {
                let Some(cond) = &x.cond else {
                    self.list(&x.false_side)?;
                    return Ok(i + 1);
                };
                let dense = eq_chain_keys(x, TABLE_ARMS)
                    .is_some_and(|keys| keys.iter().all(|&k| k < TABLE_SIZE));
                if dense || matches!(x.false_side.as_slice(), [sir::Statement::If(_)]) {
                    let (arms, default) = cascade(x);
                    if dense || arms.len() > MAX_NEST {
                        self.arms(&arms, default)?;
                        return Ok(i + 1);
                    }
                }
                let (c, inverted) = self.cond(cond)?;
                let mut sides = [Vec::new(), Vec::new()];
                let mut add = |x: &sir::IfStatement, inverted: bool| {
                    let (t, e) = (flat(&x.true_side), flat(&x.false_side));
                    let (t, e) = if inverted { (e, t) } else { (t, e) };
                    sides[0].extend(t.into_iter().cloned());
                    sides[1].extend(e.into_iter().cloned());
                };
                add(x, inverted);
                let mut writes = Vec::new();
                let (mut last, mut j) = (list[i], i + 1);
                while let Some(sir::Statement::If(y)) = list.get(j) {
                    let Some(yc) = &y.cond else { break };
                    if !self.touched(last, &mut Vec::new(), &mut writes) {
                        break;
                    }
                    let mut reads = Vec::new();
                    if !expr_reads(yc, self.planes(), &mut reads)
                        || reads.iter().any(|r| writes.iter().any(|w| r.overlaps(w)))
                    {
                        break;
                    }
                    match self.cond(yc) {
                        Ok((d, inv)) if d == c => add(y, inv),
                        _ => break,
                    }
                    last = list[j];
                    j += 1;
                }
                let [t, e] = sides;
                self.region(c, |s| s.list(&t), |s| s.list(&e))?;
                Ok(j)
            }
            sir::Statement::Case(x) => {
                let arms: Vec<_> = x
                    .arms
                    .iter()
                    .map(|a| (&a.cond, a.body.as_slice()))
                    .collect();
                self.arms(&arms, &x.default)?;
                Ok(i + 1)
            }
            sir::Statement::Gated(mark, body) => {
                if self.gates {
                    let opens = mark.opens.iter().map(|&g| Item::Open(g));
                    self.f.body.extend(opens);
                }
                match mark.id.filter(|_| self.gates) {
                    Some(gate) => {
                        let body = self.side(|c| c.list(body))?;
                        self.add_region(Kind::Gate(gate), vec![body, Vec::new()], Vec::new());
                    }
                    None => self.list(body)?,
                }
                Ok(i + 1)
            }
            sir::Statement::AssignDynamic(_) => {
                self.stmt(list[i])?;
                Ok(i + 1)
            }
            sir::Statement::For(x) => {
                self.count(list[i], x)?;
                Ok(i + 1)
            }
            // The rest of an unrolled loop is not told from what follows it.
            sir::Statement::Break if self.loops == 0 => Err("break outside a loop"),
            sir::Statement::Break => {
                self.f.body.push(Item::Break);
                Ok(i + 1)
            }
            sir::Statement::SystemFunctionCall(sir::SystemFunctionCall::Display {
                format_str,
                args,
            }) => {
                self.print(format_str, args, 1)?;
                Ok(i + 1)
            }
            sir::Statement::SystemFunctionCall(sir::SystemFunctionCall::Write {
                format_str,
                args,
            }) => {
                self.print(format_str, args, 0)?;
                Ok(i + 1)
            }
            sir::Statement::SystemFunctionCall(sir::SystemFunctionCall::Finish) if self.whole => {
                self.print("", &[], PRINT_FINISH)?;
                Ok(i + 1)
            }
            _ => Err("statement"),
        }
    }

    fn list(&mut self, stmts: &[sir::Statement]) -> R<()> {
        let list = flat(stmts);
        let mut i = 0;
        while i < list.len() {
            i = self.step(&list, i)?;
        }
        Ok(())
    }

    /// A condition without its inversion, and whether it had one.
    fn cond(&mut self, e: &sir::Expression) -> R<(V, bool)> {
        let e = self.expr(e)?;
        let c = self.truth(e)?;
        Ok(match *self.f.op(c) {
            Op::Not(x) => (x, true),
            _ => (c, false),
        })
    }

    /// The body of the first arm whose condition holds, else `default`.
    fn arms(
        &mut self,
        arms: &[(&sir::Expression, &[sir::Statement])],
        default: &[sir::Statement],
    ) -> R<()> {
        let mut conds = Vec::new();
        let mut bodies = Vec::new();
        let mut last = default;
        for &(cond, body) in arms {
            let e = self.expr(cond)?;
            let v = self.truth(e)?;
            match self.f.konst(v) {
                Some(k) if k[0] == 0 => continue,
                Some(_) => {
                    last = body;
                    break;
                }
                None => {
                    conds.push(v);
                    bodies.push(body);
                }
            }
        }
        if conds.is_empty() {
            return self.list(last);
        }
        bodies.push(last);
        let table = self.table(&conds);
        let sides = bodies
            .into_iter()
            .map(|b| self.side(|c| c.list(b)))
            .collect::<R<Vec<_>>>()?;
        self.add_region(Kind::Case { conds, table }, sides, Vec::new());
        Ok(())
    }

    /// The side per value of the one selector all of `conds` compare with
    /// constants.
    fn table(&self, conds: &[V]) -> Option<(V, Vec<u32>)> {
        let mut sel = None;
        let mut tests: Vec<(u64, u32)> = Vec::new();
        for (side, &c) in conds.iter().enumerate() {
            let mut stack = vec![c];
            while let Some(c) = stack.pop() {
                match *self.f.op(c) {
                    Op::Or(a, b) => stack.extend([a, b]),
                    Op::Eq(a, b) => {
                        let (x, k) = match (self.f.konst(a), self.f.konst(b)) {
                            (None, Some(k)) => (a, k),
                            (Some(k), None) => (b, k),
                            _ => return None,
                        };
                        if self.f.w(x) > 64 || k[0] >= TABLE_SIZE || *sel.get_or_insert(x) != x {
                            return None;
                        }
                        tests.push((k[0], side as u32));
                    }
                    _ => return None,
                }
            }
        }
        if tests.len() < TABLE_ARMS {
            return None;
        }
        let max = tests.iter().map(|t| t.0).max()?;
        let mut table = vec![conds.len() as u32; max as usize + 1];
        for &(k, side) in &tests {
            let at = &mut table[k as usize];
            *at = side.min(*at);
        }
        Some((sel?, table))
    }

    pub(super) fn region(
        &mut self,
        c: V,
        then: impl FnOnce(&mut Self) -> R<()>,
        other: impl FnOnce(&mut Self) -> R<()>,
    ) -> R<()> {
        if let Some(k) = self.f.konst(c) {
            return if k[0] != 0 { then(self) } else { other(self) };
        }
        let sides = vec![self.side(then)?, self.side(other)?];
        self.add_region(Kind::If(c), sides, Vec::new());
        Ok(())
    }

    fn add_region(&mut self, kind: Kind, sides: Vec<Vec<Item>>, reads: Vec<Loc>) {
        let mut writes = Vec::new();
        for it in sides.iter().flatten() {
            match *it {
                Item::Write(l, _) => writes.push(l),
                Item::WriteAt(at, _) => writes.push(at.all),
                Item::Region(r) => writes.extend(&self.f.regions[r as usize].writes),
                Item::Def(_)
                | Item::Push(_)
                | Item::PushAt(..)
                | Item::Break
                | Item::Print(_)
                | Item::Open(_) => {}
            }
        }
        writes.sort_unstable_by_key(|l| (l.ff, l.off, l.nb));
        writes.dedup();
        for l in &writes {
            self.f.mem.forget(l);
        }
        self.f.body.push(Item::Region(self.f.regions.len() as u32));
        self.f.regions.push(Region {
            kind,
            sides,
            writes,
            reads,
        });
    }

    /// A counted loop: the bounds are read once, the variable holds the
    /// counter during the body and its last value after it.
    fn count(&mut self, s: &sir::Statement, x: &sir::ForStatement) -> R<()> {
        if x.var_offset.is_ff() {
            return Err("loop counter in a register");
        }
        let (mut reads, mut writes) = (Vec::new(), Vec::new());
        if !self.touched(s, &mut reads, &mut writes) {
            return Err("unknown storage");
        }
        let (start, end, inclusive, step, reverse, op) = match &x.range {
            sir::ForRange::Forward {
                start,
                end,
                inclusive,
                step,
            } => (start, end, *inclusive, *step, false, None),
            sir::ForRange::Reverse {
                start,
                end,
                inclusive,
                step,
            } => (start, end, *inclusive, *step, true, None),
            sir::ForRange::Stepped {
                start,
                end,
                inclusive,
                step,
                op,
            } => (start, end, *inclusive, *step, false, Some(*op)),
        };
        // A step that stops making progress ends the loop elsewhere.
        if op.is_some() && (start.as_const().is_none() || end.as_const().is_none()) {
            return Err("runtime bound of a stepped loop");
        }
        let vw = (x.var_width as u32, x.var_signed);
        let first = self.bound(start)?;
        let last = self.bound(end)?;
        let one = self.f.cnst(vec![1], 64);
        let init = match (reverse, inclusive) {
            (false, _) => first,
            (true, true) => last,
            (true, false) => self.f.mk(Op::Sub(last, one), 64),
        };
        let init = self.extended(init, vw);
        let var = self.f.mk(Op::Var(self.counters), 64);
        self.counters += 1;

        let (limit, shape) = if reverse {
            (first, start.shape())
        } else {
            (last, end.shape())
        };
        let signed = x.var_signed && shape.1;
        let (a, b) = if signed {
            (var, limit)
        } else {
            let a = self.extended(var, (vw.0, false));
            (a, self.extended(limit, (shape.0 as u32, false)))
        };
        let less = |c: &mut Self, a, b| {
            let op = if signed { Op::Slt(a, b) } else { Op::Ult(a, b) };
            c.f.mk(op, 1)
        };
        let cond = if reverse {
            let l = less(self, a, b);
            self.f.mk(Op::Not(l), 1)
        } else if inclusive {
            let l = less(self, b, a);
            self.f.mk(Op::Not(l), 1)
        } else {
            less(self, a, b)
        };

        let k = self.f.cnst(vec![step], 64);
        use crate::ir::Op as O;
        let next = match op {
            _ if reverse => Op::Sub(var, k),
            None | Some(O::Add) => Op::Add(var, k),
            Some(O::Sub) => Op::Sub(var, k),
            Some(O::Mul) => Op::Mul(var, k),
            Some(O::Div) => Op::Udiv(var, k),
            Some(O::Rem) => Op::Urem(var, k),
            Some(O::BitAnd) => Op::And(var, k),
            Some(O::BitOr) => Op::Or(var, k),
            Some(O::BitXor) => Op::Xor(var, k),
            Some(O::LogicShiftL | O::ArithShiftL) => Op::Shl(var, k),
            Some(O::LogicShiftR | O::ArithShiftR) => Op::Lshr(var, k),
            Some(_) => return Err("loop step"),
        };
        let next = self.f.mk(next, 64);
        let next = self.extended(next, vw);

        for l in &writes {
            self.f.mem.forget(l);
        }
        let l = place(x.var_offset, x.var_native_bytes, 1).ok_or("offset")?;
        let bits = 8 * l.nb;
        self.loops += 1;
        let body = self.side(|c| {
            let v = if bits > 64 {
                c.f.mk(Op::Zext(var), bits)
            } else {
                c.f.mk(Op::Extract(var, 0), bits)
            };
            c.f.write(l, v);
            if c.four {
                let known = c.f.zero(bits);
                c.f.write(super::conv::beside(l), known);
            }
            c.list(&x.body)
        });
        self.loops -= 1;
        let body = body?;
        let kind = Kind::Loop {
            var,
            init,
            cond,
            next,
        };
        self.add_region(kind, vec![body], reads);
        Ok(())
    }

    fn print(&mut self, format: &str, args: &[sir::Expression], kind: u32) -> R<()> {
        let mut values = Vec::new();
        for a in args {
            // What prints them takes 16 bits of width.
            let w = u32::from(u16::try_from(a.width()).map_err(|_| "wide output")?);
            let v = self.known_bits(a, w)?;
            values.push((v, w, a.expr_context().signed));
        }
        self.f.body.push(Item::Print(self.f.prints.len() as u32));
        self.f.prints.push(Print {
            format: format.into(),
            args: values,
            kind,
        });
        Ok(())
    }

    fn planes(&self) -> usize {
        1 + self.four as usize
    }

    fn touched(&self, s: &sir::Statement, reads: &mut Vec<Loc>, writes: &mut Vec<Loc>) -> bool {
        touched(s, self.planes(), reads, writes)
    }

    fn bound(&mut self, b: &sir::ForBound) -> R<V> {
        let e = match b {
            sir::ForBound::Const(k, _) => return Ok(self.f.cnst(vec![*k], 64)),
            sir::ForBound::Dynamic(e) => e,
        };
        let (w, signed) = b.shape();
        if w == 0 || w > 64 {
            return Err("wide loop bound");
        }
        let v = self.expr(e)?;
        let v = self.truncated(v, w as u32)?;
        let op = if signed { Op::Sext(v) } else { Op::Zext(v) };
        Ok(self.f.mk(op, 64))
    }

    /// The low bits of a 64-bit value, extended again.
    fn extended(&mut self, v: V, (w, signed): (u32, bool)) -> V {
        if w == 0 || w >= 64 {
            return v;
        }
        let v = self.f.mk(Op::Extract(v, 0), w);
        let op = if signed { Op::Sext(v) } else { Op::Zext(v) };
        self.f.mk(op, 64)
    }

    fn side(&mut self, run: impl FnOnce(&mut Self) -> R<()>) -> R<Vec<Item>> {
        let outer = std::mem::take(&mut self.f.body);
        let mark = self.f.mem.open();
        self.last_push = [None; 2];
        let done = run(self);
        self.last_push = [None; 2];
        self.f.mem.close(mark);
        let body = std::mem::replace(&mut self.f.body, outer);
        done.map(|()| body)
    }
}

/// The storage of a variable of `planes` times `nb` bytes.
fn place(o: VarOffset, nb: usize, planes: usize) -> Option<Loc> {
    let l = Loc {
        ff: o.is_ff(),
        off: u32::try_from(o.raw()).ok()?,
        nb: u32::try_from(nb * planes).ok()?,
    };
    i32::try_from(l.off as u64 + l.nb as u64).ok()?;
    Some(l)
}

fn span(base: VarOffset, stride: isize, n: usize, nb: usize, planes: usize) -> Option<Loc> {
    let (lo, hi) = crate::ir::strided_span(base.raw(), stride, n, nb * planes)?;
    place(
        VarOffset::new(base.is_ff(), lo),
        usize::try_from(hi - lo).ok()?,
        1,
    )
}

/// Adds the storage `e` reads; false when it cannot be told.
fn expr_reads(e: &sir::Expression, planes: usize, out: &mut Vec<Loc>) -> bool {
    match e {
        sir::Expression::Variable {
            var_offset,
            select,
            dynamic_select,
            width,
            var_full_width,
            ..
        } => {
            let w = (*var_full_width)
                .max(*width)
                .max(select.map_or(0, |s| s.0 + 1));
            let Some(l) = place(*var_offset, native_bytes(w), planes) else {
                return false;
            };
            out.push(l);
            dynamic_select
                .as_ref()
                .is_none_or(|d| expr_reads(&d.index_expr, planes, out))
        }
        sir::Expression::DynamicVariable {
            base_offset,
            stride,
            element_native_bytes,
            index_expr,
            num_elements,
            dynamic_select,
            width,
            ..
        } => {
            let nb = (*element_native_bytes).max(native_bytes(*width));
            let Some(l) = span(*base_offset, *stride, *num_elements, nb, planes) else {
                return false;
            };
            out.push(l);
            expr_reads(index_expr, planes, out)
                && dynamic_select
                    .as_ref()
                    .is_none_or(|d| expr_reads(&d.index_expr, planes, out))
        }
        sir::Expression::Value { .. } => true,
        sir::Expression::Unary { x, .. } | sir::Expression::Resize { x, .. } => {
            expr_reads(x, planes, out)
        }
        sir::Expression::Binary { x, y, .. } => {
            expr_reads(x, planes, out) && expr_reads(y, planes, out)
        }
        sir::Expression::Concatenation { elements, .. } => {
            elements.iter().all(|(x, ..)| expr_reads(x, planes, out))
        }
        sir::Expression::Ternary {
            cond,
            true_expr,
            false_expr,
            ..
        } => {
            expr_reads(cond, planes, out)
                && expr_reads(true_expr, planes, out)
                && expr_reads(false_expr, planes, out)
        }
        _ => false,
    }
}

/// Adds the storage `s` reads and writes, a partly written variable to both;
/// false when it cannot be told. FF log pushes write no storage here.
fn touched(s: &sir::Statement, planes: usize, reads: &mut Vec<Loc>, writes: &mut Vec<Loc>) -> bool {
    let all = |b: &[sir::Statement], r: &mut Vec<Loc>, w: &mut Vec<Loc>| {
        b.iter().all(|s| touched(s, planes, r, w))
    };
    match s {
        sir::Statement::SequentialBlock(b) | sir::Statement::Gated(_, b) => all(b, reads, writes),
        sir::Statement::Assign(a) => {
            let nb = native_bytes(a.dst_width);
            let Some(l) = place(a.dst, nb, planes) else {
                return false;
            };
            reads.push(l);
            if a.dst.is_ff() && !a.comb_direct {
                let Some(cur) = place(VarOffset::Ff(a.dst_ff_current_offset), nb, planes) else {
                    return false;
                };
                reads.push(cur);
                if a.dst.raw() != a.dst_ff_current_offset {
                    writes.push(l);
                }
            } else {
                writes.push(l);
            }
            expr_reads(&a.expr, planes, reads)
                && a.dynamic_select
                    .as_ref()
                    .is_none_or(|d| expr_reads(&d.index_expr, planes, reads))
        }
        sir::Statement::AssignDynamic(a) => {
            let nb = native_bytes(a.dst_width);
            let Some(l) = span(a.dst_base, a.dst_stride, a.dst_num_elements, nb, planes) else {
                return false;
            };
            reads.push(l);
            writes.push(l);
            if a.dst_base.is_ff() {
                let cur = VarOffset::Ff(a.dst_ff_current_base_offset);
                let Some(cur) = span(cur, a.dst_stride, a.dst_num_elements, nb, planes) else {
                    return false;
                };
                reads.push(cur);
            }
            expr_reads(&a.expr, planes, reads)
                && expr_reads(&a.dst_index_expr, planes, reads)
                && a.dynamic_select
                    .as_ref()
                    .is_none_or(|d| expr_reads(&d.index_expr, planes, reads))
        }
        sir::Statement::If(x) => {
            x.cond.as_ref().is_none_or(|c| expr_reads(c, planes, reads))
                && all(&x.true_side, reads, writes)
                && all(&x.false_side, reads, writes)
        }
        sir::Statement::Case(x) => {
            x.arms
                .iter()
                .all(|a| expr_reads(&a.cond, planes, reads) && all(&a.body, reads, writes))
                && all(&x.default, reads, writes)
        }
        sir::Statement::For(x) => {
            let Some(l) = place(x.var_offset, x.var_native_bytes, planes) else {
                return false;
            };
            reads.push(l);
            writes.push(l);
            x.range
                .dynamic_bounds()
                .all(|e| expr_reads(e, planes, reads))
                && all(&x.body, reads, writes)
        }
        sir::Statement::Break => true,
        sir::Statement::SystemFunctionCall(
            sir::SystemFunctionCall::Display { args, .. }
            | sir::SystemFunctionCall::Write { args, .. },
        ) => args.iter().all(|e| expr_reads(e, planes, reads)),
        sir::Statement::SystemFunctionCall(sir::SystemFunctionCall::Finish) => true,
        _ => false,
    }
}

/// What is written again before anything reads it.
#[derive(Clone, Default)]
struct Dead {
    stores: Vec<Loc>,
    logs: Vec<Push>,
}

impl Func {
    /// Drops the writes a later one covers with no read between, and the
    /// regions left with nothing to do.
    pub(super) fn finish_event(&mut self, dead_at_exit: &[Loc]) {
        let mut used = vec![false; self.vals.len()];
        let mut stack: Vec<V> = Vec::new();
        let lists = std::iter::once(&self.body).chain(self.regions.iter().flat_map(|r| &r.sides));
        for it in lists.flatten() {
            stack.extend(self.needs(it));
        }
        while let Some(v) = stack.pop() {
            if !std::mem::replace(&mut used[v as usize], true) {
                stack.extend(self.op(v).args());
            }
        }
        let mut body = std::mem::take(&mut self.body);
        let after = Dead {
            stores: dead_at_exit.to_vec(),
            logs: Vec::new(),
        };
        self.drop_dead(&mut body, after, &used);
        self.body = body;
    }

    /// The values an item needs itself, not the code inside it.
    fn needs(&self, it: &Item) -> Vec<V> {
        match *it {
            Item::Def(_) | Item::Break | Item::Open(_) => Vec::new(),
            Item::Write(_, v) | Item::Push(Push { v, .. }) => vec![v],
            Item::WriteAt(at, v) | Item::PushAt(at, v, _) => vec![at.i, v],
            Item::Region(r) => self.regions[r as usize].kind.roots(),
            Item::Print(p) => self.prints[p as usize].args.iter().map(|a| a.0).collect(),
        }
    }

    /// Scans `items` backwards from what is written again after them, and
    /// returns what is written again from their start.
    fn drop_dead(&mut self, items: &mut Vec<Item>, after: Dead, used: &[bool]) -> Dead {
        let Dead {
            stores: mut dead,
            mut logs,
        } = after;
        let mut keep = vec![true; items.len()];
        for (i, it) in items.iter().enumerate().rev() {
            match *it {
                Item::Def(v) => {
                    if used[v as usize]
                        && let Some(l) = self.op(v).reads()
                    {
                        dead.retain(|d| !d.overlaps(&l));
                    }
                }
                Item::Write(l, _) => {
                    if dead.iter().any(|d| d.covers(&l)) {
                        keep[i] = false;
                    } else {
                        if dead.len() == MAX_DEAD {
                            dead.remove(0);
                        }
                        dead.push(l);
                    }
                }
                Item::Print(_) | Item::Open(_) => {}
                // What follows does not run, and past the loop nothing is known.
                Item::Break => (dead, logs) = Default::default(),
                Item::WriteAt(at, _) => keep[i] = !dead.iter().any(|d| d.covers(&at.all)),
                Item::PushAt(at, _, wide) => {
                    keep[i] = !logs.iter().any(|q| q.wide == wide && q.to.covers(&at.all));
                }
                Item::Push(p) => {
                    let hides = |q: &&Push| q.wide == p.wide && q.to.covers(&p.to);
                    if logs.iter().any(|q| hides(&q)) {
                        keep[i] = false;
                    } else {
                        if logs.len() == MAX_DEAD {
                            logs.remove(0);
                        }
                        logs.push(p);
                    }
                }
                Item::Region(r) => {
                    let mut sides = std::mem::take(&mut self.regions[r as usize].sides);
                    if let Kind::Loop { .. } = self.regions[r as usize].kind {
                        self.drop_dead(&mut sides[0], Dead::default(), used);
                        let reads = &self.regions[r as usize].reads;
                        dead.retain(|d| !reads.iter().any(|l| l.overlaps(d)));
                    } else {
                        let after = Dead { stores: dead, logs };
                        let mut ends: Vec<Dead> = sides
                            .iter_mut()
                            .map(|s| self.drop_dead(s, after.clone(), used))
                            .collect();
                        let all = ends.pop().unwrap();
                        (dead, logs) = (all.stores, all.logs);
                        dead.retain(|l| {
                            let hides = |e: &Dead| e.stores.iter().any(|m| m.covers(l));
                            ends.iter().all(hides)
                        });
                        logs.retain(|p| {
                            let hides = |q: &Push| q.wide == p.wide && q.to.covers(&p.to);
                            ends.iter().all(|e| e.logs.iter().any(hides))
                        });
                    }
                    keep[i] = sides.iter().flatten().any(|it| !matches!(it, Item::Def(_)));
                    self.regions[r as usize].sides = sides;
                }
            }
        }
        let mut k = keep.into_iter();
        items.retain(|_| k.next().unwrap());
        Dead { stores: dead, logs }
    }
}

/// Reads made but not loaded yet, each to load before its bytes change.
#[derive(Default)]
struct Pending {
    reads: BTreeMap<(bool, u32, u32), V>,
    longest: u32,
    loads: Vec<(Loc, V)>,
}

impl Pending {
    fn take(&mut self, l: &Loc) -> Vec<V> {
        let from = l.off.saturating_sub(self.longest);
        let hit: Vec<(bool, u32, u32)> = self
            .reads
            .range((l.ff, from, 0)..(l.ff, l.off + l.nb, 0))
            .map(|(&k, _)| k)
            .filter(|&(_, off, nb)| l.off < off + nb)
            .collect();
        let mut out: Vec<V> = hit.iter().map(|k| self.reads.remove(k).unwrap()).collect();
        self.loads.retain(|&(m, v)| {
            let hit = m.overlaps(l);
            if hit {
                out.push(v);
            }
            !hit
        });
        out
    }
}

/// A piece of an event's function, in the order they run.
pub enum Step {
    Code(Box<Func>),
    /// Calls the shared body whose address is the first number for one of its
    /// instances.
    Call(u32, u32),
}

/// Where the emitted code finds the simulation's state.
struct Site {
    ff: Value,
    comb: Value,
    log: Value,
    /// Room for every push is made on entry.
    reserved: bool,
    marks: Marks,
    /// The dirty words, or where marks go unread when nothing settles.
    dirty: Option<Value>,
    /// The dirty words, zero when nothing settles.
    settles: Option<Value>,
    /// Holds the bytes of a wide push for the slow path.
    tray: Option<Slot>,
    /// How far from the registers the code names the log finds them.
    moved: Option<Value>,
    /// Whether that may be back.
    back: bool,
    /// What finds each input of a shared body.
    inputs: Vec<Value>,
    /// The last word it marks.
    top_mark: u32,
    gates: Option<Gates>,
}

/// Where the gates' bits are, for those of the statements.
struct Gates {
    bits: GateBits,
    /// The word the first gate is in, and the bit in there.
    word: Value,
    bit: Result<u32, Value>,
    /// The last word before any instance's first gate.
    top: u32,
}

/// The readers a store marks.
enum Marks {
    None,
    Whole(StoreMarks),
    Shared(SharedMarks),
}

/// The entries `items` adds to the two logs at most, or `None` where a loop
/// adds them.
fn pushes(f: &Func, items: &[Item], looped: bool, n: &mut [u32; 2]) -> Option<()> {
    for it in items {
        let (nb, wide) = match *it {
            Item::Push(p) => (p.to.nb, p.wide),
            Item::PushAt(at, _, wide) => (at.nb, wide),
            Item::Region(r) => {
                let r = &f.regions[r as usize];
                let looped = looped || matches!(r.kind, Kind::Loop { .. });
                for s in &r.sides {
                    pushes(f, s, looped, n)?;
                }
                continue;
            }
            _ => continue,
        };
        if looped {
            return None;
        }
        n[wide as usize] += if wide {
            nb.div_ceil(WRITE_LOG_WIDE_ENTRY_PAYLOAD_BYTES as u32)
        } else {
            nw(8 * nb) as u32
        };
    }
    Some(())
}

/// Makes room in the logs for `n` entries.
fn reserve(b: &mut Words, log: Value, n: [u32; 2]) {
    let n = n.map(|n| b.word32(n));
    let mut short = |count, capacity, n| {
        let c = b.load32(log, count);
        let k = b.load32(log, capacity);
        let free = b.bin(Bin::Sub, k, c);
        b.cmp(Cond::Ult, free, n)
    };
    let x = short(
        WRITE_LOG_NARROW_OFFSET_COUNT,
        WRITE_LOG_NARROW_OFFSET_CAPACITY,
        n[0],
    );
    let y = short(
        WRITE_LOG_WIDE_OFFSET_COUNT,
        WRITE_LOG_WIDE_OFFSET_CAPACITY,
        n[1],
    );
    let c = b.bin(Bin::Or, x, y);
    let (grow, next) = (b.block(), b.block());
    b.br(c, grow, next);
    b.enter(grow);
    let f = b.load(8, log, WRITE_LOG_OFFSET_RESERVE);
    b.call_changing(LOG, f, &[log, n[0], n[1]]);
    b.jump(next, &[]);
    b.enter(next);
}

/// The function of an event; `None` where it marks more words than there is
/// room for. It takes no notice of its fourth argument.
pub fn event(steps: &[Step], marks: Option<StoreMarks>) -> Option<wir::Func> {
    let (mut words, [ff, comb, log, _]) = Words::new();
    let b = &mut words;
    // A body called fills the log itself, so room made before is gone after.
    let calls = steps.iter().any(|s| matches!(s, Step::Call(..)));
    let code = steps.iter().filter_map(|s| match s {
        Step::Code(f) => Some(&**f),
        _ => None,
    });
    let reserved = !calls && make_room(code, log, b);
    let (settles, dirty) = marks.is_some().then(|| dirty_words(log, b)).unzip();
    let bits = marks.as_ref().map(|m| m.gates);
    let gates = bits.zip(dirty).map(|(bits, dirty)| Gates {
        bits,
        word: dirty,
        bit: Ok(0),
        top: 0,
    });
    let mut site = Site {
        ff,
        comb,
        log,
        reserved,
        marks: marks.map_or(Marks::None, Marks::Whole),
        dirty,
        settles,
        tray: None,
        moved: None,
        back: true,
        inputs: Vec::new(),
        top_mark: 0,
        gates,
    };
    for s in steps {
        match s {
            Step::Code(f) => {
                if calls {
                    site.reserved = make_room(std::iter::once(&**f), log, b);
                }
                emit(f, &mut site, b);
            }
            &Step::Call(body, instance) => {
                let f = b.symbol(Symbol::Given(body));
                let instance = b.word(instance as u64);
                let caller = b.symbol(Symbol::Caller);
                b.call_at(caller, &[ff, comb, log, instance, f], false);
            }
        }
    }
    site.marks_fit().then(|| words.finish(None))
}

/// Makes room for all that `parts` log, if they log so much at most.
fn make_room<'a>(mut parts: impl Iterator<Item = &'a Func>, log: Value, b: &mut Words) -> bool {
    let mut n = [0; 2];
    let bounded = parts.all(|f| pushes(f, &f.body, false, &mut n).is_some());
    if bounded && n != [0; 2] {
        reserve(b, log, n);
    }
    bounded
}

fn dirty_words(log: Value, b: &mut Words) -> (Value, Value) {
    let d = b.load(8, log, WRITE_LOG_OFFSET_DF_DIRTY);
    let sink = b.symbol(Symbol::DirtySink);
    (d, b.select(d, d, sink))
}

/// The function of a body the instances in `of` share, its fourth argument
/// the number of one; `None` where some part of it does not move with them.
pub fn shared_event(parts: &[Func], of: &Shared, marks: Option<StoreMarks>) -> Option<wir::Func> {
    if !parts.iter().all(|f| of.reaches_all(f)) {
        return None;
    }
    let (mut words, [ff, comb, log, instance]) = Words::new();
    let b = &mut words;
    let reserved = make_room(parts.iter(), log, b);
    let mut table = of.table(instance, b);
    let by = |f: &dyn Fn(&super::Instance) -> isize| -> Vec<u64> {
        of.instances.iter().map(|x| f(x) as u64).collect()
    };
    let moved = table.value(by(&|x| x.ff), b);
    let comb_moved = table.value(by(&|x| x.comb), b);
    let inputs = (0..of.inputs.len())
        .map(|k| {
            let ahead = super::input_at(k).raw();
            let at = table.value(by(&|x| x.inputs[k] - ahead), b);
            let buffer = if of.inputs[k].1 { ff } else { comb };
            b.bin(Bin::Add, buffer, at)
        })
        .collect();
    let (settles, dirty) = marks.is_some().then(|| dirty_words(log, b)).unzip();
    let first: Vec<u32> = of.instances.iter().map(|x| x.first_gate).collect();
    let gated = |f: &Func| f.regions.iter().any(|r| matches!(r.kind, Kind::Gate(_)));
    let bits = marks.as_ref().map(|m| m.gates);
    let bits = bits.filter(|_| parts.iter().any(gated));
    let gates = bits.zip(dirty).map(|(bits, dirty)| {
        let by = first.iter().map(|g| (g / 64 * 8) as u64).collect();
        let by = table.value(by, b);
        let bit = table.word(first.iter().map(|g| (g % 64) as u64).collect(), b);
        Gates {
            bits,
            word: b.bin(Bin::Add, dirty, by),
            bit: match bit {
                Word::Same(n) => Ok(n as u32),
                Word::Of(c) => Err(table.load(c, b)),
            },
            top: first.iter().map(|g| g / 64).max().unwrap_or(0),
        }
    });
    let marks = match (marks, dirty) {
        (Some(m), Some(dirty)) => {
            Marks::Shared(SharedMarks::new(m, of, table, &stored(parts), dirty, b))
        }
        _ => Marks::None,
    };
    let mut site = Site {
        ff: b.bin(Bin::Add, ff, moved),
        comb: b.bin(Bin::Add, comb, comb_moved),
        log,
        reserved,
        marks,
        dirty,
        settles,
        tray: None,
        moved: Some(moved),
        back: of.instances.iter().any(|x| x.ff < 0),
        inputs,
        top_mark: 0,
        gates,
    };
    for f in parts {
        emit(f, &mut site, b);
    }
    site.marks_fit().then(|| words.finish(None))
}

/// The storage `parts` write and log.
fn stored(parts: &[Func]) -> Vec<Loc> {
    let mut out = Vec::new();
    for f in parts {
        let lists = std::iter::once(&f.body).chain(f.regions.iter().flat_map(|r| &r.sides));
        out.extend(lists.flatten().filter_map(|it| match *it {
            Item::Write(l, _) | Item::Push(Push { to: l, .. }) => Some(l),
            Item::WriteAt(at, _) | Item::PushAt(at, ..) => Some(at.all),
            _ => None,
        }));
    }
    out
}

impl Site {
    /// Whether what stands in for the dirty words has all it marks; every
    /// mark is also so many bytes past one register.
    fn marks_fit(&self) -> bool {
        let fits = matches!(self.marks, Marks::None)
            || (self.top_mark as usize) < dirty_sink_words().min(1 << 28);
        if !fits && crate::backend::native::diag() {
            eprintln!("[lir] event decline mark in word {}", self.top_mark);
        }
        fits
    }
}

/// Whether running `parts` never logs.
pub fn logs_nothing(parts: &[Func]) -> bool {
    let mut n = [0; 2];
    let mut all = parts.iter().map(|f| pushes(f, &f.body, false, &mut n));
    all.all(|p| p.is_some()) && n == [0; 2]
}

/// The code of `parts` for a cell, which has no log and marks by itself.
pub(super) fn body(parts: &[Func], [ff, comb, log, _]: [Value; 4], b: &mut Words) {
    debug_assert!(logs_nothing(parts));
    let mut site = Site {
        ff,
        comb,
        log,
        reserved: false,
        marks: Marks::None,
        dirty: None,
        settles: None,
        tray: None,
        moved: None,
        back: false,
        inputs: Vec::new(),
        top_mark: 0,
        gates: None,
    };
    for f in parts {
        emit(f, &mut site, b);
    }
}

impl Site {
    /// The word `gate` is in, how far what is new to it and what it has seen
    /// are from there, and its bit.
    fn gate(&mut self, gate: u32, b: &mut Words) -> (Value, i32, i32, Value) {
        let g = self.gates.as_ref().expect("gates come with marks");
        let new = g.bits.first + gate / 64;
        let seen = new + g.bits.words;
        self.top_mark = self.top_mark.max(g.top + seen);
        let bit = match g.bit {
            Ok(n) => b.word(1 << (n + gate % 64)),
            Err(by) => {
                let bit = b.word(1 << (gate % 64));
                b.bin(Bin::Shl, bit, by)
            }
        };
        (g.word, new as i32 * 8, seen as i32 * 8, bit)
    }
}

/// Runs what follows if something marked the gate since it last ran, and
/// gives the block after it.  A mark still to be turned counts: what a store
/// ahead changed, the statements see at once.
fn enter_gate(site: &mut Site, gate: u32, b: &mut Words) -> Block {
    let settles = site.settles.unwrap();
    let (at, new, seen, bit) = site.gate(gate, b);
    let set = b.load(8, at, seen);
    let more = b.load(8, at, new);
    let any = b.bin(Bin::Or, set, more);
    let any = b.bin(Bin::And, any, bit);
    let zero = b.word(0);
    let any = b.cmp(Cond::Ne, any, zero);
    let blind = b.cmp(Cond::Eq, settles, zero);
    let run = b.bin(Bin::Or, any, blind);
    let (body, after) = (b.block(), b.block());
    b.br(run, body, after);
    b.enter(body);
    let all = b.word(u64::MAX);
    let others = b.bin(Bin::Xor, bit, all);
    let left = b.bin(Bin::And, set, others);
    b.store(8, left, at, seen);
    after
}

/// Has the gate run what it covers when the event fires next.
fn open_gate(site: &mut Site, gate: u32, b: &mut Words) {
    let (at, _, seen, bit) = site.gate(gate, b);
    let set = b.load(8, at, seen);
    let set = b.bin(Bin::Or, set, bit);
    b.store(8, set, at, seen);
}

struct Ev<'a, 'c> {
    e: Em<'a>,
    site: &'c mut Site,
    /// Per value, the last item that needs it.
    last: Vec<u32>,
    pos: u32,
    pending: Pending,
    /// The value each range of storage holds, where known.
    content: Mem,
    queue: Vec<Queued>,
    /// Where each loop around this code goes on after it.
    exits: Vec<Block>,
}

/// Up to 8 bytes for the narrow log, disjoint from the others waiting.
struct Queued {
    off: u32,
    nb: u32,
    word: Value,
    /// The value it is all of.
    whole: Option<V>,
}

/// Longer queues only keep more values alive.
const MAX_QUEUED: usize = 16;

/// Writes the code of `f` where `b` is.
fn emit(f: &Func, site: &mut Site, b: &mut Words) {
    let mut last = vec![0; f.vals.len()];
    fn uses(f: &Func, items: &[Item], pos: &mut u32, last: &mut [u32]) {
        for it in items {
            *pos += 1;
            for v in f.needs(it) {
                last[v as usize] = *pos;
            }
            if let Item::Region(r) = *it {
                let r = &f.regions[r as usize];
                for s in &r.sides {
                    uses(f, s, pos, last);
                }
                // A loop tests and steps after its body.
                if let Kind::Loop { cond, next, .. } = r.kind {
                    *pos += 1;
                    last[cond as usize] = *pos;
                    last[next as usize] = *pos;
                }
            }
        }
    }
    uses(f, &f.body, &mut 0, &mut last);
    for v in (0..f.vals.len()).rev() {
        let at = last[v];
        if at > 0 {
            for a in f.vals[v].op.args() {
                last[a as usize] = last[a as usize].max(at);
            }
        }
    }
    let mut e = Em::new(f, site.ff, site.comb, b);
    e.inputs.clone_from(&site.inputs);
    let lists = std::iter::once(&f.body).chain(f.regions.iter().flat_map(|r| &r.sides));
    for v in lists.flatten().flat_map(|it| f.needs(it)) {
        e.root(v);
    }
    e.find_users();
    let mut ev = Ev {
        e,
        site,
        last,
        pos: 0,
        pending: Pending::default(),
        content: Mem::default(),
        queue: Vec::new(),
        exits: Vec::new(),
    };
    ev.items(f, &f.body);
}

impl Ev<'_, '_> {
    /// Loads what still has a use after this item before `l` changes.
    fn due(&mut self, l: &Loc) {
        for v in self.pending.take(l) {
            if self.last[v as usize] > self.pos {
                self.e.get(v);
            }
        }
    }

    fn items(&mut self, f: &Func, items: &[Item]) {
        for it in items {
            self.pos += 1;
            match *it {
                Item::Def(v) => {
                    if self.last[v as usize] == 0 {
                        continue;
                    }
                    match *f.op(v) {
                        Op::Read(l) => {
                            self.pending.longest = self.pending.longest.max(l.nb);
                            self.pending.reads.insert((l.ff, l.off, l.nb), v);
                            self.content.set(l, Some(v));
                        }
                        Op::Load(l, ..) => self.pending.loads.push((l, v)),
                        _ => {}
                    }
                }
                Item::Write(l, v) => self.write(l, v),
                Item::Push(p) => self.push(f, p),
                Item::WriteAt(at, v) => self.write_at(at, v),
                Item::PushAt(at, v, wide) => {
                    self.flush(f);
                    self.push_at(at, v, wide);
                }
                Item::Print(p) => self.print(&f.prints[p as usize]),
                Item::Open(gate) => open_gate(self.site, gate, self.e.b),
                Item::Break => {
                    self.flush(f);
                    let exit = *self.exits.last().expect("a loop to leave");
                    self.e.b.jump(exit, &[]);
                    let never = self.e.b.block();
                    self.e.b.enter(never);
                }
                Item::Region(r) => {
                    self.flush(f);
                    let r = &f.regions[r as usize];
                    for l in &r.writes {
                        self.due(l);
                    }
                    match r.kind {
                        Kind::If(c) => self.branch(f, c, r),
                        Kind::Gate(gate) => {
                            let after = enter_gate(self.site, gate, self.e.b);
                            let body = self.e.b.block();
                            self.e.b.jump(body, &[]);
                            self.side(f, body, &r.sides[0], r);
                            self.e.b.jump(after, &[]);
                            self.e.b.enter(after);
                        }
                        Kind::Case {
                            ref conds,
                            ref table,
                        } => self.case(f, conds, table, r),
                        Kind::Loop {
                            var,
                            init,
                            cond,
                            next,
                        } => self.repeat(f, (var, init, cond, next), r),
                    }
                }
            }
        }
        self.flush(f);
    }

    fn print(&mut self, p: &Print) {
        let values: Vec<Vec<Value>> = p.args.iter().map(|a| self.e.get(a.0)).collect();
        let n = p.args.len() as u32;
        let words = values.iter().map(|v| v.len() as u32).sum::<u32>();
        let b = &mut *self.e.b;
        let (mut at, mut kinds) = (b.word(0), b.word(0));
        if n > 0 {
            let s = b.slot(8 * words);
            at = b.addr(s);
            for (i, &x) in values.iter().flatten().enumerate() {
                b.store(8, x, at, 8 * i as i32);
            }
            let s = b.slot((4 * n).next_multiple_of(8));
            kinds = b.addr(s);
            for (i, &(_, w, signed)) in p.args.iter().enumerate() {
                let k = b.word32(w | (signed as u32) << 16);
                b.store(4, k, kinds, 4 * i as i32);
            }
        }
        let args = [
            b.text(&p.format),
            b.word(p.format.len() as u64),
            at,
            kinds,
            b.word(n as u64),
            b.word32(p.kind),
        ];
        let f = b.symbol(Symbol::Print);
        b.call_at(f, &args, false);
    }

    fn write(&mut self, l: Loc, v: V) {
        let new = self.e.get(v);
        self.due(&l);
        let held = self.content.get(&l);
        for (m, _) in self.content.overlapping(&l) {
            self.content.set(m, None);
        }
        self.content.set(l, Some(v));
        if held == Some(v) {
            return;
        }
        let hit = self.readers(l);
        let Some((a, b, words)) = hit else {
            self.e.store(l, v);
            return;
        };
        let (a, b) = (a.max(l.off) - l.off, b.min(l.off + l.nb) - l.off);
        let old: Vec<Value> = match held {
            Some(h) if !self.e.words[h as usize].is_empty() => self.e.words[h as usize].clone(),
            _ => {
                let base = self.e.base(l);
                self.e.load(base, l.off, l.nb)
            }
        };
        let whole = a == 0 && b == l.nb;
        let pairs: Vec<(Value, Value, u64)> = (0..nw(l.nb * 8))
            .filter_map(|j| {
                let m = if whole {
                    !0
                } else {
                    super::eval::range_mask(j, 8 * a, 8 * b)
                };
                (m != 0).then_some((old[j], new[j], m))
            })
            .collect();
        // Storage that already holds the value needs no store.
        if whole {
            let changed = words_differ(self.e.b, &pairs);
            let base = self.e.base(l);
            self.mark(changed, &words, |b| {
                super::emit::store_words(b, base, l, &new)
            });
        } else {
            self.e.store(l, v);
            let changed = words_differ(self.e.b, &pairs);
            self.mark(changed, &words, |_| {});
        }
    }

    fn push(&mut self, f: &Func, p: Push) {
        let new = self.e.get(p.v);
        let (l, nb) = (p.to, p.to.nb);
        if let Some(words) = self.ff_readers(l) {
            let held = self.content.get(&l).filter(|_| nb <= 8);
            let mut pairs = Vec::new();
            match held.map(|h| self.e.words[h as usize].clone()) {
                Some(old) if !old.is_empty() => pairs.push((old[0], new[0], !0)),
                _ => {
                    let base = self.e.base(l);
                    for (o, n) in load_pieces(0, nb) {
                        let old = self.e.b.load(n, base, (l.off + o) as i32);
                        let x = self.piece(&new, o, n, nb);
                        pairs.push((old, x, !0));
                    }
                }
            }
            let changed = words_differ(self.e.b, &pairs);
            self.mark(changed, &words, |_| {});
        }
        if p.wide {
            return self.log(l.off, None, &new, nb, true);
        }
        let hits = |q: &Queued| q.off < l.off + nb && l.off < q.off + q.nb;
        if self.queue.len() >= MAX_QUEUED || self.queue.iter().any(hits) {
            self.flush(f);
        }
        for (k, &word) in new.iter().enumerate() {
            self.queue.push(Queued {
                off: l.off + 8 * k as u32,
                nb: nb.min(8),
                word,
                whole: (nb <= 8).then_some(p.v),
            });
        }
    }

    /// Logs what waits, neighbouring bytes together.
    fn flush(&mut self, f: &Func) {
        let mut queue = std::mem::take(&mut self.queue);
        queue.sort_unstable_by_key(|q| q.off);
        let mut entries = Vec::new();
        for run in queue.chunk_by(|a, b| a.off + a.nb == b.off) {
            let (lo, last) = (run[0].off, &run[run.len() - 1]);
            let hi = last.off + last.nb;
            let class = match hi - lo {
                8.. => 8,
                4.. => 4,
                n => n.min(2),
            };
            let mut at = lo;
            while at < hi {
                // The last window may repeat bytes of the one before.
                let start = at.min(hi - class);
                entries.push((start, self.window(f, run, start, class), class));
                at = start + class;
            }
        }
        if !self.site.reserved {
            for (off, x, class) in entries {
                self.log_word(off, None, x, class);
            }
            return;
        }
        if entries.is_empty() {
            return;
        }
        let heads: Vec<Value> = entries.iter().map(|e| self.head(e.0, None, e.2)).collect();
        let log = self.site.log;
        let b = &mut *self.e.b;
        let n = b.load32(log, WRITE_LOG_NARROW_OFFSET_COUNT);
        let k = b.word32(entries.len() as u32);
        let more = b.bin(Bin::Add, n, k);
        b.store(4, more, log, WRITE_LOG_NARROW_OFFSET_COUNT);
        let first = b.load(8, log, WRITE_LOG_NARROW_OFFSET_ENTRIES_PTR);
        let n = b.un(Un::Zext, n);
        let size = b.word(WRITE_LOG_ENTRY_SIZE as u64);
        let by = b.bin(Bin::Mul, n, size);
        let to = b.bin(Bin::Add, first, by);
        for (i, ((_, x, _), head)) in entries.into_iter().zip(heads).enumerate() {
            let at = i as i32 * WRITE_LOG_ENTRY_SIZE;
            b.store(8, head, to, at);
            b.store(8, x, to, at + WRITE_LOG_ENTRY_OFFSET_PAYLOAD);
        }
    }

    /// The `n` bytes from `at` of a run without gaps.
    fn window(&mut self, f: &Func, run: &[Queued], at: u32, n: u32) -> Value {
        let inside = || run.iter().filter(|q| q.off < at + n && at < q.off + q.nb);
        // Registers taking the values of others laid out alike.
        let source = |q: &Queued| match *f.op(q.whole?) {
            Op::Read(l) if l.nb == q.nb && self.content.get(&l) == q.whole => {
                Some((l.ff, l.off as i64 - q.off as i64))
            }
            _ => None,
        };
        let mut from = inside().map(source);
        let first = from.next().flatten();
        if inside().count() > 1
            && let Some((ff, by)) = first
            && from.all(|s| s == first)
        {
            let off = (at as i64 + by) as u32;
            let base = self.e.base(Loc { ff, off, nb: n });
            return self.e.b.load(n, base, off as i32);
        }
        let b = &mut *self.e.b;
        let mut all = None;
        for q in inside() {
            let mut x = q.word;
            if q.off < at {
                let k = b.word(8 * (at - q.off) as u64);
                x = b.bin(Bin::Shr, x, k);
            } else if q.off > at {
                let k = b.word(8 * (q.off - at) as u64);
                x = b.bin(Bin::Shl, x, k);
            }
            all = Some(match all {
                Some(y) => b.bin(Bin::Or, y, x),
                None => x,
            });
        }
        let all = all.expect("a window lies in its run");
        if n == 8 || run.iter().all(|q| q.off + q.nb <= at + n) {
            return all;
        }
        let m = b.word((1 << (8 * n)) - 1);
        b.bin(Bin::And, all, m)
    }

    /// The bytes of comb storage `l` whose change marks these words.
    fn readers(&mut self, l: Loc) -> Option<(u32, u32, Vec<Bits>)> {
        match &mut self.site.marks {
            _ if l.ff => None,
            Marks::None => None,
            Marks::Whole(m) => {
                let (a, b, words) = store_hits(m, l.off, l.off + l.nb)?;
                Some((a, b, words.into_iter().map(Bits::at).collect()))
            }
            Marks::Shared(m) => m.readers(l, self.e.b),
        }
    }

    /// The words a change of the registers in `l` marks.
    fn ff_readers(&mut self, l: Loc) -> Option<Vec<Bits>> {
        match &mut self.site.marks {
            Marks::None => None,
            Marks::Whole(m) => {
                let (.., words) = ff_push_hits(m, l.off, l.off + l.nb)?;
                Some(words.into_iter().map(Bits::at).collect())
            }
            Marks::Shared(m) => m.readers(l, self.e.b).map(|(.., words)| words),
        }
    }

    /// Sets the bits of `words` where `changed` is nonzero, and runs `store`
    /// at least then.
    fn mark(&mut self, changed: Value, words: &[Bits], store: impl FnOnce(&mut Words)) {
        let dirty = self.site.dirty.expect("marks have a place");
        let b = &mut *self.e.b;
        let (yes, next) = (b.block(), b.block());
        b.br(changed, yes, next);
        b.enter(yes);
        store(b);
        for x in words {
            self.site.top_mark = self.site.top_mark.max(x.top);
            let mut value = |c| match &self.site.marks {
                Marks::Shared(m) => m.table.load(c, b),
                _ => unreachable!("only a shared body has a table"),
            };
            let mask = match x.mask {
                Word::Same(m) => Err(m),
                Word::Of(c) => Ok(value(c)),
            };
            let from = match x.from {
                From::Start => dirty,
                From::Column(c) => {
                    let by = value(c);
                    b.bin(Bin::Add, dirty, by)
                }
                From::Home => match &self.site.marks {
                    Marks::Shared(m) => m.home_at,
                    _ => unreachable!("only a shared body has a home"),
                },
            };
            let off = x.word * 8;
            let v = b.load(8, from, off);
            let m = mask.unwrap_or_else(|m| b.word(m));
            let v = b.bin(Bin::Or, v, m);
            b.store(8, v, from, off);
        }
        b.jump(next, &[]);
        b.enter(next);
    }

    /// Logs `new` for the `nb` bytes at `off`, moved by `by`.
    fn log(&mut self, off: u32, by: Option<Value>, new: &[Value], nb: u32, wide: bool) {
        const ROOM: usize = WRITE_LOG_WIDE_ENTRY_PAYLOAD_BYTES;
        let by = match (by, self.site.moved) {
            (Some(a), Some(b)) => Some(self.e.b.bin(Bin::Add, a, b)),
            (a, b) => a.or(b),
        };
        if wide {
            for (k, chunk) in new.chunks(ROOM / 8).enumerate() {
                let o = (k * ROOM) as u32;
                let mut at = self.e.b.word((off + o) as u64);
                if let Some(by) = by {
                    at = self.e.b.bin(Bin::Add, at, by);
                }
                self.log_wide(at, chunk, (nb - o).min(ROOM as u32));
            }
        } else {
            for (k, &x) in new.iter().enumerate() {
                self.log_word(off + 8 * k as u32, by, x, nb.min(8));
            }
        }
    }

    /// Runs `slow` where the log at `count` is full, else takes its next
    /// entry of `size` bytes and gives `fast` the address.
    fn entry(
        &mut self,
        [count, capacity, entries]: [i32; 3],
        size: i32,
        slow: impl FnOnce(&mut Self),
        fast: impl FnOnce(&mut Words, Value),
    ) {
        let log = self.site.log;
        let n = self.e.b.load32(log, count);
        let next = (!self.site.reserved).then(|| {
            let b = &mut *self.e.b;
            let (grow, room, next) = (b.block(), b.block(), b.block());
            let k = b.load32(log, capacity);
            let full = b.cmp(Cond::Uge, n, k);
            b.br(full, grow, room);
            b.enter(grow);
            slow(self);
            self.e.b.jump(next, &[]);
            self.e.b.enter(room);
            next
        });
        let b = &mut *self.e.b;
        let one = b.word32(1);
        let more = b.bin(Bin::Add, n, one);
        b.store(4, more, log, count);
        let first = b.load(8, log, entries);
        let n = b.un(Un::Zext, n);
        let size = b.word(size as u64);
        let by = b.bin(Bin::Mul, n, size);
        let to = b.bin(Bin::Add, first, by);
        fast(b, to);
        if let Some(next) = next {
            b.jump(next, &[]);
            b.enter(next);
        }
    }

    /// An entry's fields before the payload.
    fn head(&mut self, off: u32, by: Option<Value>, class: u32) -> Value {
        // An entry's fields before the payload, with no mask, as one word.
        const { assert!(WRITE_LOG_ENTRY_OFFSET_OFFSET == 0 && WRITE_LOG_ENTRY_OFFSET_PAYLOAD == 8) };
        let class_at = 8 * WRITE_LOG_ENTRY_OFFSET_WIDTH_CLASS;
        let whole = off as u64 | (class as u64) << class_at;
        let by = by.or(self.site.moved);
        match by {
            // The distance may be negative.
            Some(by) if self.site.moved.is_some() && self.site.back => {
                let off = self.e.b.word(off as u64);
                let at = self.e.b.bin(Bin::Add, off, by);
                let low = self.e.b.word(u32::MAX as u64);
                let at = self.e.b.bin(Bin::And, at, low);
                let class = self.e.b.word((class as u64) << class_at);
                self.e.b.bin(Bin::Or, at, class)
            }
            Some(by) => {
                let head = self.e.b.word(whole);
                self.e.b.bin(Bin::Add, head, by)
            }
            None => self.e.b.word(whole),
        }
    }

    /// `by` includes how far the registers moved, if it is given.
    fn log_word(&mut self, off: u32, by: Option<Value>, x: Value, class: u32) {
        let log = self.site.log;
        let head = self.head(off, by, class);
        let fields = [
            WRITE_LOG_NARROW_OFFSET_COUNT,
            WRITE_LOG_NARROW_OFFSET_CAPACITY,
            WRITE_LOG_NARROW_OFFSET_ENTRIES_PTR,
        ];
        let slow = |s: &mut Self| {
            let b = &mut *s.e.b;
            let f = b.load(8, log, WRITE_LOG_OFFSET_GROW_PUSH_NARROW);
            let (off, class) = (b.low32(head), b.word32(class));
            b.call_changing(LOG, f, &[log, off, x, class]);
        };
        self.entry(fields, WRITE_LOG_ENTRY_SIZE, slow, |b, to| {
            b.store(8, head, to, 0);
            b.store(8, x, to, WRITE_LOG_ENTRY_OFFSET_PAYLOAD);
        });
    }

    fn log_wide(&mut self, off: Value, new: &[Value], nb: u32) {
        let log = self.site.log;
        let fields = [
            WRITE_LOG_WIDE_OFFSET_COUNT,
            WRITE_LOG_WIDE_OFFSET_CAPACITY,
            WRITE_LOG_WIDE_OFFSET_ENTRIES_PTR,
        ];
        let slow = |s: &mut Self| {
            let f = s.e.b.load(8, log, WRITE_LOG_OFFSET_GROW_PUSH_WIDE);
            let tray = *s
                .site
                .tray
                .get_or_insert_with(|| s.e.b.slot(WRITE_LOG_WIDE_ENTRY_PAYLOAD_BYTES as u32));
            let p = s.e.b.addr(tray);
            for (i, &x) in new.iter().enumerate() {
                s.e.b.store(8, x, p, 8 * i as i32);
            }
            let (off, n) = (s.e.b.low32(off), s.e.b.word32(nb));
            s.e.b.call_changing(LOG, f, &[log, off, p, n]);
        };
        self.entry(fields, WRITE_LOG_WIDE_ENTRY_SIZE, slow, |b, to| {
            b.store(4, off, to, WRITE_LOG_WIDE_ENTRY_OFFSET_OFFSET);
            let n = b.word32(nb);
            b.store(1, n, to, WRITE_LOG_WIDE_ENTRY_OFFSET_NB);
            for (o, n) in load_pieces(0, nb) {
                let mut x = new[o as usize / 8];
                if !o.is_multiple_of(8) {
                    let k = b.word(8 * (o as u64 % 8));
                    x = b.bin(Bin::Shr, x, k);
                }
                let at = WRITE_LOG_WIDE_ENTRY_OFFSET_PAYLOAD + o as i32;
                b.store(n, x, to, at);
            }
        });
    }

    /// The distance of an element from its array's first byte.
    fn distance(&mut self, at: &At) -> Value {
        let i = self.e.get(at.i)[0];
        if at.stride == 1 {
            return i;
        }
        let k = self.e.c(at.stride as u64);
        self.e.b.bin(Bin::Mul, i, k)
    }

    /// The pairs of old and new words of an element at `base + off`.
    fn against(
        &mut self,
        base: Value,
        off: u32,
        new: &[Value],
        nb: u32,
    ) -> Vec<(Value, Value, u64)> {
        let old = self.e.load(base, off, nb);
        old.into_iter().zip(new).map(|(o, &n)| (o, n, !0)).collect()
    }

    fn write_at(&mut self, at: At, v: V) {
        let new = self.e.get(v);
        let by = self.distance(&at);
        let l = at.all;
        self.due(&l);
        self.content.forget(&l);
        let base = self.e.base(l);
        let base = self.e.b.bin(Bin::Add, base, by);
        let to = Loc { nb: at.nb, ..l };
        let hit = self.readers(l);
        let store = |b: &mut Words| super::emit::store_words(b, base, to, &new);
        let Some((.., words)) = hit else {
            store(self.e.b);
            return;
        };
        // However wide: a gate marked by what it stores itself would never
        // rest.
        let pairs = self.against(base, l.off, &new, at.nb);
        let changed = words_differ(self.e.b, &pairs);
        self.mark(changed, &words, store);
    }

    fn push_at(&mut self, at: At, v: V, wide: bool) {
        let new = self.e.get(v);
        let by = self.distance(&at);
        let l = at.all;
        if let Some(words) = self.ff_readers(l) {
            let base = self.e.base(l);
            let base = self.e.b.bin(Bin::Add, base, by);
            let pairs = self.against(base, l.off, &new, at.nb);
            let changed = words_differ(self.e.b, &pairs);
            self.mark(changed, &words, |_| {});
        }
        self.log(l.off, Some(by), &new, at.nb, wide);
    }

    /// Bytes `[o, o + n)` of the `nb`-byte value `words`, inside one word.
    fn piece(&mut self, words: &[Value], o: u32, n: u32, nb: u32) -> Value {
        let mut x = words[(o / 8) as usize];
        if !o.is_multiple_of(8) {
            let k = self.e.b.word(8 * (o as u64 % 8));
            x = self.e.b.bin(Bin::Shr, x, k);
        }
        // Above the value's last byte its words are zero.
        if n < 8 && o + n < nb {
            let m = self.e.b.word((1 << (8 * n)) - 1);
            x = self.e.b.bin(Bin::And, x, m);
        }
        x
    }

    /// Emits one side in `block`, with what it made and knew forgotten.
    fn side(&mut self, f: &Func, block: Block, items: &[Item], r: &Region) {
        self.e.b.enter(block);
        let mark = self.e.mark();
        self.items(f, items);
        self.e.forget_since(mark);
        for l in &r.writes {
            self.content.forget(l);
        }
    }

    fn branch(&mut self, f: &Func, c: V, r: &Region) {
        let c = self.e.get(c)[0];
        let then = self.e.b.block();
        let other = self.e.b.block();
        let join = self.e.b.block();
        self.e.b.br(c, then, other);
        for (block, items) in [then, other].into_iter().zip(&r.sides) {
            self.side(f, block, items, r);
            self.e.b.jump(join, &[]);
        }
        self.e.b.enter(join);
    }

    fn case(&mut self, f: &Func, conds: &[V], table: &Option<(V, Vec<u32>)>, r: &Region) {
        let join = self.e.b.block();
        let blocks: Vec<Block> = r.sides.iter().map(|_| self.e.b.block()).collect();
        let mark = self.e.mark();
        if let Some((sel, sides)) = table {
            let mut x = self.e.get(*sel)[0];
            if f.w(*sel) > 32 {
                let past = self.e.c(sides.len() as u64);
                let c = self.e.b.cmp(Cond::Ult, x, past);
                x = self.e.b.select(c, x, past);
            }
            let x = self.e.b.low32(x);
            let to = std::iter::once(conds.len()).chain(sides.iter().map(|&s| s as usize));
            self.e.b.table(x, to.map(|s| blocks[s]));
            for (&block, items) in blocks.iter().zip(&r.sides) {
                self.side(f, block, items, r);
                self.e.b.jump(join, &[]);
            }
        } else {
            // The last side's block follows the last test.
            for (k, &c) in conds.iter().enumerate() {
                let c = self.e.get(c)[0];
                let last = k + 1 == conds.len();
                let next = if last {
                    blocks[k + 1]
                } else {
                    self.e.b.block()
                };
                self.e.b.br(c, blocks[k], next);
                self.side(f, blocks[k], &r.sides[k], r);
                self.e.b.jump(join, &[]);
                if !last {
                    self.e.b.enter(next);
                }
            }
            self.side(f, blocks[conds.len()], &r.sides[conds.len()], r);
            self.e.b.jump(join, &[]);
        }
        self.e.forget_since(mark);
        self.e.b.enter(join);
    }

    fn repeat(&mut self, f: &Func, (var, init, cond, next): (V, V, V, V), r: &Region) {
        for l in &r.writes {
            self.content.forget(l);
        }
        self.hoist(f, [cond, next], r);
        let init = self.e.get(init)[0];
        let head = self.e.b.block();
        let body = self.e.b.block();
        let done = self.e.b.block();
        let i = self.e.b.param(head);
        self.e.b.jump(head, &[init]);
        self.e.b.enter(head);
        let mark = self.e.mark();
        self.e.set(var, vec![i]);
        let c = self.e.get(cond)[0];
        self.e.b.br(c, body, done);
        self.e.b.enter(body);
        self.exits.push(done);
        self.items(f, &r.sides[0]);
        self.exits.pop();
        self.pos += 1;
        let next = self.e.get(next)[0];
        self.e.b.jump(head, &[next]);
        self.e.forget_since(mark);
        for l in &r.writes {
            self.content.forget(l);
        }
        self.e.b.enter(done);
    }

    /// Makes ahead of a loop what its code needs and no run of it changes.
    fn hoist(&mut self, f: &Func, roots: [V; 2], r: &Region) {
        /// Gathers what `items` need, and the loads on a side of a branch,
        /// which may be in range only there.
        fn inside(f: &Func, items: &[Item], roots: &mut Vec<V>, sided: &mut HashSet<V>) {
            for it in items {
                roots.extend(f.needs(it));
                if let Item::Region(r) = *it {
                    for s in &f.regions[r as usize].sides {
                        sided.extend(s.iter().filter_map(|it| match *it {
                            Item::Def(v) if matches!(f.op(v), Op::Load(..)) => Some(v),
                            _ => None,
                        }));
                        inside(f, s, roots, sided);
                    }
                }
            }
        }
        let mut needed = roots.to_vec();
        let mut sided = HashSet::default();
        inside(f, &r.sides[0], &mut needed, &mut sided);
        let mut stack = needed.clone();
        let mut cone: Vec<V> = Vec::new();
        let mut seen: HashSet<V> = HashSet::default();
        while let Some(v) = stack.pop() {
            if self.e.words[v as usize].is_empty() && seen.insert(v) {
                cone.push(v);
                stack.extend(f.op(v).args());
                if let Some(&g) = f.group_of.get(&v) {
                    stack.extend(f.groups[g].1.iter().map(|x| x.0));
                }
            }
        }
        // Operands come before what uses them.
        cone.sort_unstable();
        // The selects of a group are made together, so none of them is made
        // ahead when one has to wait.
        let mut fixed: HashMap<V, bool> = HashMap::default();
        let mut waits: HashSet<usize> = HashSet::default();
        loop {
            for &v in &cone {
                let op = f.op(v);
                let kept = match op {
                    Op::Var(_) => false,
                    Op::Load(..) if sided.contains(&v) => false,
                    _ => op
                        .reads()
                        .is_none_or(|l| !r.writes.iter().any(|w| w.overlaps(&l))),
                };
                let kept = kept && f.group_of.get(&v).is_none_or(|g| !waits.contains(g));
                let args = op.args();
                let kept = kept && args.iter().all(|a| fixed.get(a).copied().unwrap_or(true));
                fixed.insert(v, kept);
            }
            let known = waits.len();
            let moving = cone.iter().filter(|v| !fixed[v]);
            waits.extend(moving.filter_map(|v| f.group_of.get(v)));
            if waits.len() == known {
                break;
            }
        }
        let mut ahead: Vec<V> = Vec::new();
        for &v in &cone {
            if !fixed[&v] {
                ahead.extend(f.op(v).args());
            }
        }
        ahead.extend(needed);
        for v in ahead {
            if fixed.get(&v) == Some(&true) && f.konst(v).is_none() {
                self.e.get(v);
            }
        }
    }
}
