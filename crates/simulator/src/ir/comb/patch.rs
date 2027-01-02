//! An edit of the comb logic, put into the order the last build left.
//!
//! Only the statements around the edit go through the passes again. They are
//! closed under what the passes join: with a statement come all others that
//! write what it writes, and all that touch a variable the passes did away
//! with. The rest of the last order then depends on them by the values in
//! storage alone.

use crate::HashMap;
use crate::fingerprint::Fp128;
use crate::ir::analysis::deps::{Dep, StmtDeps, collect_stmt_spans};
use crate::ir::comb::ordered::{Ordered, Outside, loop_places};
use crate::ir::opt::field_unfuse;
use crate::ir::variable::{VarOffset, native_bytes, value_size};
use crate::ir::{Context, Event, sir};
use crate::parallel::{parallelism, spread};
use std::hash::Hash;
use veryl_parser::resource_table::StrId;

/// A statement the passes were given.
#[derive(serde::Serialize, serde::Deserialize)]
struct Made {
    hash: u64,
    /// `None` when it does more than to write comb storage.
    writes: Option<Spans>,
    /// The places it touches that bring in all others touching them.
    joints: Vec<u32>,
}

/// Bytes of comb storage, as `(start, end)`.
pub(crate) type Spans = Vec<(u32, u32)>;

#[derive(Default)]
pub(crate) struct Touched {
    pub ins: Spans,
    pub outs: Spans,
}

fn spans(deps: &[Dep]) -> Spans {
    let mut v: Spans = deps
        .iter()
        .filter(|d| !d.off.is_ff() && d.off.raw() >= 0)
        .map(|d| {
            let at = d.off.raw() as u32;
            (at, at + d.bytes.map_or(8, |b| b.max(1)))
        })
        .collect();
    v.sort_unstable();
    v.dedup();
    v
}

/// All that `s` reads and writes in comb storage. A read left out here is one
/// an edit may leave without its value.
pub(crate) fn touched(s: &sir::Statement) -> Touched {
    let mut d = StmtDeps::default();
    collect_stmt_spans(s, 8, &mut d);
    call_reads(s, &mut d.ins);
    Touched {
        ins: spans(&d.ins),
        outs: spans(&d.outs),
    }
}

/// What the arguments of calls read, which `collect_stmt_spans` leaves out.
fn call_reads(s: &sir::Statement, out: &mut Vec<Dep>) {
    let mut of = |exprs: Vec<&sir::Expression>| {
        let mut ins = Vec::new();
        exprs
            .iter()
            .for_each(|e| e.gather_reads_ranged(8, &mut ins));
        out.extend(ins.into_iter().map(|(off, _, nb)| Dep {
            off,
            bytes: Some(nb as u32),
        }));
    };
    match s {
        sir::Statement::SystemFunctionCall(x) => of(x.exprs()),
        sir::Statement::TbMethodCall { method, .. } => of(method.exprs()),
        sir::Statement::If(x) => {
            let all = x.true_side.iter().chain(&x.false_side);
            all.for_each(|s| call_reads(s, out));
        }
        sir::Statement::Case(x) => {
            let arms = x.arms.iter().flat_map(|a| &a.body);
            arms.chain(&x.default).for_each(|s| call_reads(s, out));
        }
        sir::Statement::For(x) => x.body.iter().for_each(|s| call_reads(s, out)),
        sir::Statement::SequentialBlock(x) | sir::Statement::Gated(_, x) => {
            x.iter().for_each(|s| call_reads(s, out))
        }
        sir::Statement::TemplateCall(x) => out.extend(x.hier.summary.comb_reads(x).map(|at| Dep {
            off: VarOffset::Comb(at),
            bytes: Some(1),
        })),
        sir::Statement::Assign(_)
        | sir::Statement::AssignDynamic(_)
        | sir::Statement::Break
        | sir::Statement::HierAssign(_)
        | sir::Statement::HierEvents(_) => {}
    }
}

/// `f` of each statement, in order.
pub(crate) fn each<S: Sync, T: Send>(stmts: &[S], f: impl Fn(&S) -> T + Sync) -> Vec<T> {
    let threads = if stmts.len() < 1 << 14 {
        1
    } else {
        parallelism().min(8)
    };
    spread(stmts.chunks(1 << 11).collect(), threads, |c| {
        c.iter().map(&f).collect::<Vec<T>>()
    })
    .into_iter()
    .flatten()
    .collect()
}

pub(crate) struct Marks(Vec<bool>);

impl Marks {
    pub fn new(len: usize) -> Self {
        Self(vec![false; len])
    }

    pub fn at(&self, at: isize) -> bool {
        usize::try_from(at).is_ok_and(|at| self.0.get(at) == Some(&true))
    }

    fn part(&self, (a, b): (u32, u32)) -> &[bool] {
        let end = self.0.len();
        &self.0[(a as usize).min(end)..(b as usize).min(end)]
    }

    pub fn any(&self, s: &[(u32, u32)]) -> bool {
        s.iter().any(|&s| self.part(s).contains(&true))
    }

    pub fn set(&mut self, s: &[(u32, u32)]) {
        let end = self.0.len();
        for &(a, b) in s {
            self.0[(a as usize).min(end)..(b as usize).min(end)].fill(true);
        }
    }

    fn found(&self, s: &[(u32, u32)], out: &mut Vec<u32>) {
        for &(a, b) in s {
            let found = self.part((a, b)).iter().enumerate();
            out.extend(found.filter(|x| *x.1).map(|(k, _)| a + k as u32));
        }
    }
}

/// The statements by the bytes they touch.
struct Touching {
    /// `(start, end, statement, whether it writes them)`, by start.
    spans: Vec<(u32, u32, u32, bool)>,
    /// The furthest end in each block of that.
    ends: Vec<u32>,
}

impl Touching {
    const BLOCK: usize = 64;

    fn new(deps: &[Touched]) -> Self {
        let mut spans = Vec::new();
        for (k, d) in deps.iter().enumerate() {
            let of = |s: &(u32, u32), out| (s.0, s.1, k as u32, out);
            spans.extend(d.ins.iter().map(|s| of(s, false)));
            spans.extend(d.outs.iter().map(|s| of(s, true)));
        }
        spans.sort_unstable();
        let furthest = |c: &[(u32, u32, u32, bool)]| c.iter().map(|s| s.1).max().unwrap_or(0);
        let ends = spans.chunks(Self::BLOCK).map(furthest).collect();
        Self { spans, ends }
    }

    /// Those that touch any of `a..b`, or write it.
    fn at(&self, (a, b): (u32, u32), writing: bool, out: &mut Vec<usize>) {
        let n = self.spans.partition_point(|s| s.0 < b);
        let blocks = self.spans[..n].chunks(Self::BLOCK).zip(&self.ends);
        for (block, _) in blocks.filter(|x| *x.1 > a) {
            let hits = block.iter().filter(|s| s.1 > a && (s.3 || !writing));
            out.extend(hits.map(|s| s.2 as usize));
        }
    }
}

fn hash(s: &sir::Statement, d: &Touched) -> u64 {
    let mut h = Fp128::new();
    match s {
        // The order takes a template's call as it is now, so only what it
        // touches counts.
        sir::Statement::TemplateCall(cb) => {
            let class = (cb.hier.class, cb.hier.run);
            (class, cb.ff_delta_bytes, cb.comb_delta_bytes).hash(&mut h);
            (&d.ins, &d.outs).hash(&mut h);
        }
        _ => {
            s.hash(&mut h);
            loop_places(s, &mut h);
        }
    }
    h.finish_128() as u64
}

/// Whether all `s` does is to write comb storage.
fn is_plain(s: &sir::Statement) -> bool {
    match s {
        sir::Statement::Assign(x) => !x.dst.is_ff(),
        sir::Statement::AssignDynamic(x) => {
            !x.dst_base.is_ff() && x.dst_stride >= 0 && x.dst_num_elements > 0
        }
        sir::Statement::If(x) => x.true_side.iter().chain(&x.false_side).all(is_plain),
        sir::Statement::Case(x) => {
            let arms = x.arms.iter().flat_map(|a| &a.body);
            arms.chain(&x.default).all(is_plain)
        }
        sir::Statement::For(x) => !x.var_offset.is_ff() && x.body.iter().all(is_plain),
        sir::Statement::SequentialBlock(x) | sir::Statement::Gated(_, x) => x.iter().all(is_plain),
        sir::Statement::Break => true,
        _ => false,
    }
}

/// The variables that are not simply in storage, as one writer left them.
fn joints(stmts: &[sir::Statement], deps: &[Touched], order: &Ordered, len: usize) -> Marks {
    // Bits with two writers: a reader may stand between them, so storage does
    // not tell which value it takes.
    let mut all: Spans = deps.iter().flat_map(|d| &d.outs).copied().collect();
    all.sort_unstable();
    let mut again = Marks::new(len);
    let mut m = Marks::new(len);
    let mut reach = 0;
    for of_one in all.chunk_by(|x, y| x.0 == y.0) {
        let (a, b) = of_one[of_one.len() - 1];
        if of_one.len() > 1 {
            again.set(&[(a, a + 1)]);
        }
        // An array, and an element of it.
        if reach > a {
            m.set(&[(a, b.min(reach))]);
        }
        reach = reach.max(b);
    }
    // `(variable, low bit, high bit, statement, end)`.
    let mut bits: Vec<(u32, usize, usize, usize, u32)> = Vec::new();
    let mut outs = Vec::new();
    for (k, (s, d)) in stmts.iter().zip(deps).enumerate() {
        if !d.outs.iter().any(|o| again.at(o.0 as isize)) {
            continue;
        }
        outs.clear();
        crate::ir::analysis::access::gather_bit_aware_outputs(s, &mut outs);
        for &(a, b) in d.outs.iter().filter(|o| again.at(o.0 as isize)) {
            let own = outs.iter().filter(|x| x.0 == VarOffset::Comb(a as isize));
            let before = bits.len();
            bits.extend(own.map(|x| {
                let (high, low) = x.1.unwrap_or((usize::MAX, 0));
                (a, low, high, k, b)
            }));
            if bits.len() == before {
                bits.push((a, 0, usize::MAX, k, b));
            }
        }
    }
    bits.sort_unstable();
    for of_one in bits.chunk_by(|x, y| x.0 == y.0) {
        // The furthest bit so far, and who writes it.
        let mut reach: Option<(usize, usize)> = None;
        for &(a, low, high, k, b) in of_one {
            if reach.is_some_and(|r| low <= r.0 && k != r.1) {
                m.set(&[(a, b)]);
            }
            if reach.is_none_or(|r| high > r.0) {
                reach = Some((high, k));
            }
        }
    }
    let dead = order.dead.iter().filter(|d| !d.is_ff()).map(|d| d.raw());
    let split = order.unfuse_reloc.iter().map(|r| r.0);
    let folded = order.fused.iter().chain(&order.copied).copied();
    for at in dead.chain(folded).chain(split) {
        if let Some(x) = usize::try_from(at).ok().and_then(|at| m.0.get_mut(at)) {
            *x = true;
        }
    }
    m
}

/// What `order` came from, for a later `patch`. The temporaries start at `len`.
pub(crate) fn made(stmts: &[sir::Statement], order: &Ordered, len: usize) -> Vec<u8> {
    let deps = each(stmts, touched);
    let joints = joints(stmts, &deps, order, len);
    let at: Vec<usize> = (0..stmts.len()).collect();
    let made: Vec<Made> = each(&at, |&k| {
        let mut found = Vec::new();
        joints.found(&deps[k].ins, &mut found);
        joints.found(&deps[k].outs, &mut found);
        found.sort_unstable();
        found.dedup();
        Made {
            hash: hash(&stmts[k], &deps[k]),
            writes: is_plain(&stmts[k]).then(|| deps[k].outs.clone()),
            joints: found,
        }
    });
    postcard::to_allocvec(&(len as u64, made)).unwrap_or_default()
}

/// `order`, the last build's, which left `last` of `made`, changed into one of
/// `stmts`; else why there is none. Of what the passes did away with, `missing` has to be back.
pub(crate) fn patch(
    context: &mut Context,
    last: &[u8],
    stmts: &[sir::Statement],
    order: Ordered,
    outside: &Outside,
    missing: &[isize],
    name: StrId,
) -> Result<Ordered, &'static str> {
    let t0 = std::time::Instant::now();
    let len = context.comb_total_bytes;
    let (len0, made): (u64, Vec<Made>) =
        postcard::from_bytes(last).map_err(|_| "unreadable statements")?;
    if len0 != len as u64 {
        return Err("temporaries elsewhere");
    }

    let deps = each(stmts, touched);
    let at: Vec<usize> = (0..stmts.len()).collect();
    let hashes = each(&at, |&k| hash(&stmts[k], &deps[k]));
    let mut at: HashMap<u64, Vec<usize>> = HashMap::default();
    for (k, m) in made.iter().enumerate().rev() {
        at.entry(m.hash).or_default().push(k);
    }
    let from: Vec<Option<usize>> = hashes
        .iter()
        .map(|h| at.get_mut(h).and_then(Vec::pop))
        .collect();
    if !from.iter().flatten().is_sorted() {
        return Err("statements in another order");
    }

    let joints = joints(stmts, &deps, &order, len);
    let mut inside: Vec<bool> = from.iter().map(Option::is_none).collect();
    let mut written = Marks::new(len);
    let mut joined = Marks::new(len);
    for at in missing {
        if let Some(x) = joined.0.get_mut(*at as usize) {
            *x = true;
        }
    }
    for k in at.values().flatten() {
        written.set(
            made[*k]
                .writes
                .as_ref()
                .ok_or("a statement of another kind")?,
        );
        for &j in &made[*k].joints {
            joined.0[j as usize] = true;
        }
    }
    let mut fresh: Vec<usize> = (0..stmts.len())
        .filter(|&k| inside[k] || joined.any(&deps[k].ins) || joined.any(&deps[k].outs))
        .collect();
    // Each edit leaves temporaries behind and folds less than the passes
    // would over everything, so the limit is on all since then.
    let mut region = order.apart;
    let mut found = Vec::new();
    // All are looked at while the region grows by leaps, then only what
    // touches the bytes it newly takes in: a chain of statements comes in one
    // by one.
    let mut rounds = 0;
    let mut touching: Option<Touching> = None;
    while !fresh.is_empty() {
        rounds += 1;
        if rounds == 8 {
            touching = Some(Touching::new(&deps));
        }
        let mut next = Vec::new();
        region += fresh.len();
        if region > stmts.len() / 8 + 64 {
            return Err("too much around the edits");
        }
        for k in fresh.drain(..) {
            if !is_plain(&stmts[k]) {
                return Err("a statement of another kind");
            }
            inside[k] = true;
            found.clear();
            joints.found(&deps[k].ins, &mut found);
            joints.found(&deps[k].outs, &mut found);
            if let Some(t) = &touching {
                for &s in &deps[k].outs {
                    if written.part(s).contains(&false) {
                        t.at(s, true, &mut next);
                    }
                }
                for &j in found.iter().filter(|&&j| !joined.0[j as usize]) {
                    t.at((j, j + 1), false, &mut next);
                }
            }
            written.set(&deps[k].outs);
            found.iter().for_each(|&j| joined.0[j as usize] = true);
        }
        let joins = |k: &usize| {
            let d = &deps[*k];
            !inside[*k] && (written.any(&d.outs) || joined.any(&d.ins) || joined.any(&d.outs))
        };
        match touching {
            Some(_) => {
                next.sort_unstable();
                next.dedup();
                fresh.extend(next.into_iter().filter(|&k| !inside[k]));
            }
            None => fresh.extend((0..stmts.len()).filter(joins)),
        }
    }
    let own = region - order.apart;
    let t_region = t0.elapsed();

    // What others see of the region has to stay in its place.
    let mut seen = Marks::new(len);
    let mut touches = Marks::new(len);
    let mut names: Vec<isize> = Vec::new();
    for (k, d) in deps.iter().enumerate() {
        if inside[k] {
            touches.set(&d.ins);
            touches.set(&d.outs);
            names.extend(d.ins.iter().chain(&d.outs).map(|s| s.0 as isize));
        } else {
            seen.set(&d.ins);
            seen.set(&d.outs);
        }
    }
    for d in &outside.touched {
        seen.set(&d.ins);
        seen.set(&d.outs);
    }
    names.sort_unstable();
    names.dedup();
    names.retain(|&at| seen.at(at));
    let mut whole = outside.whole.clone();
    whole.extend(&names);
    let mut protect = outside.protect.clone();
    protect.extend(names.iter().map(|&at| VarOffset::Comb(at)));
    let t_outside = t0.elapsed();

    let part: Vec<sir::Statement> = stmts
        .iter()
        .zip(&inside)
        .filter(|x| *x.1)
        .map(|x| x.0.clone())
        .collect();
    let taken = order.unfuse_bytes + order.temp_bytes;
    let of: HashMap<isize, isize> = order
        .unfuse_reloc
        .iter()
        .chain(&order.temp_reloc)
        .map(|r| (r.1, r.0))
        .collect();
    let origin = |mut at: isize| {
        while let Some(&o) = of.get(&at) {
            at = o;
        }
        at
    };
    let old_deps = each(&order.stmts, touched);
    let mut kept = Vec::with_capacity(order.stmts.len());
    let mut kept_deps = Vec::with_capacity(order.stmts.len());
    // Where in the last order a variable was written.
    let mut was: HashMap<isize, u32> = HashMap::default();
    for (s, d) in order.stmts.into_iter().zip(old_deps) {
        let mut own = d.outs.iter().map(|o| written.at(origin(o.0 as isize)));
        if !own.any(|x| x) {
            // A temporary of the region is gone with it.
            let mut temps = d.ins.iter().filter(|i| i.0 as usize >= len);
            if temps.any(|i| written.at(origin(i.0 as isize))) {
                return Err("a reader outside of the region");
            }
            kept.push(s);
            kept_deps.push(d);
            continue;
        }
        for o in &d.outs {
            let at = origin(o.0 as isize);
            if !written.at(at) {
                return Err("a statement across the region");
            }
            was.insert(at, kept.len() as u32);
        }
    }
    // A block kept whole may need to go both before and after a kept statement.
    // The second try has it cut into parts.
    let mut placed = Err("");
    for cut in [false, true] {
        context.comb_total_bytes = len + taken;
        let (whole, protect) = (&whole, &protect);
        let made = pass(
            context,
            part.clone(),
            whole,
            protect,
            outside.external,
            cut,
            name,
        );
        let total = std::mem::replace(&mut context.comb_total_bytes, len);
        placed = made.and_then(|(new, split)| {
            let slots = place(&kept, &kept_deps, &new.stmts, &was, total)?;
            Ok((new, split, slots, total))
        });
        if placed.is_ok() {
            break;
        }
    }
    let (new, split, slots, total) = placed?;
    let t_place = t0.elapsed();

    let mut out = Vec::with_capacity(kept.len() + new.stmts.len());
    let mut by_slot: Vec<(u32, sir::Statement)> = slots.into_iter().zip(new.stmts).collect();
    by_slot.sort_by_key(|x| x.0);
    let (n_new, n_kept) = (by_slot.len(), kept.len());
    let mut rest = by_slot.into_iter().peekable();
    for (k, s) in kept.into_iter().enumerate() {
        while let Some(x) = rest.next_if(|x| x.0 as usize <= k) {
            out.push(x.1);
        }
        out.push(s);
    }
    out.extend(rest.map(|x| x.1));

    let mut dead = order.dead;
    dead.retain(|d| d.is_ff() || !touches.at(d.raw()));
    dead.extend(new.dead);
    let mut fused = order.fused;
    fused.retain(|&at| !touches.at(at));
    fused.extend(new.fused);
    let mut copied = order.copied;
    copied.retain(|&at| !touches.at(at));
    copied.extend(new.copied);
    let mut unfuse_reloc = order.unfuse_reloc;
    unfuse_reloc.retain(|r| !touches.at(r.0));
    unfuse_reloc.extend(split);
    let mut temp_reloc = order.temp_reloc;
    temp_reloc.extend(new.temp_reloc);
    log::debug!(
        "{name}: comb order patched: {own} of {} statements, {n_new} into {n_kept}; region {t_region:.1?} outside {t_outside:.1?} place {t_place:.1?} all {:.1?}",
        stmts.len(),
        t0.elapsed()
    );
    Ok(Ordered {
        stmts: out,
        passes: 1,
        multi_pass: None,
        nontrivial_scc: 0,
        dead,
        fused,
        copied,
        unfuse_bytes: order.unfuse_bytes,
        unfuse_reloc,
        temp_bytes: total - len - order.unfuse_bytes,
        temp_reloc,
        apart: region,
    })
}

type Relocs = Vec<(isize, isize, usize)>;

/// The passes over `part`, and the fields they split off.
fn pass(
    context: &mut Context,
    mut part: Vec<sir::Statement>,
    whole: &crate::HashSet<isize>,
    protect: &crate::HashSet<VarOffset>,
    external: &[VarOffset],
    cut: bool,
    name: StrId,
) -> Result<(Ordered, Relocs), &'static str> {
    let four = context.config.use_4state;
    let mut events: HashMap<Event, Vec<sir::Statement>> = HashMap::default();
    let mut split = Vec::new();
    if field_unfuse::enabled(four) {
        let total = &mut context.comb_total_bytes;
        let mut alloc = |width: usize| {
            let at = *total as isize;
            *total += value_size(native_bytes(width), four);
            at
        };
        field_unfuse::run(&mut part, &events, whole, &mut alloc, &mut split, four);
    }
    let mut external = external.to_vec();
    external.extend(split.iter().map(|r| VarOffset::Comb(r.1)));
    let order = crate::ir::comb::build::order_comb(
        context,
        part,
        &mut events,
        protect,
        Some(&external),
        None,
        cut,
        name,
    );
    match order {
        Ok(order) if order.passes == 1 => Ok((order, split)),
        _ => Err("the region has no order"),
    }
}

/// How many of `kept` go before each of `new`, whose own order stays where
/// it matters.
fn place(
    kept: &[sir::Statement],
    kept_deps: &[Touched],
    new: &[sir::Statement],
    was: &HashMap<isize, u32>,
    total: usize,
) -> Result<Vec<u32>, &'static str> {
    let new_deps: Vec<Touched> = new.iter().map(touched).collect();
    let mut near = Marks::new(total);
    for d in &new_deps {
        near.set(&d.ins);
        near.set(&d.outs);
    }
    let around: Vec<usize> = (0..kept.len())
        .filter(|&k| near.any(&kept_deps[k].ins) || near.any(&kept_deps[k].outs))
        .collect();
    let mut both: Vec<sir::Statement> = around.iter().map(|&k| kept[k].clone()).collect();
    both.extend_from_slice(new);
    let edges = crate::ir::comb::order::passes::comb_edges(&both);
    let first = around.len();
    let mut low = vec![0u32; new.len()];
    let mut high = vec![kept.len() as u32; new.len()];
    for (r, writers) in edges.iter().enumerate() {
        for &w in writers {
            if r >= first && w < first {
                low[r - first] = low[r - first].max(around[w] as u32 + 1);
            } else if r < first && w >= first {
                high[w - first] = high[w - first].min(around[r] as u32);
            }
        }
    }
    // By byte: the least slot of a later reader, and of a later writer.
    let mut read = vec![u32::MAX; total];
    let mut wrote = vec![u32::MAX; total];
    for (k, d) in new_deps.iter().enumerate().rev() {
        let least = |v: &[u32], s: &Spans| {
            let all = s.iter().flat_map(|&(a, b)| &v[a as usize..b as usize]);
            all.copied().min().unwrap_or(u32::MAX)
        };
        let after = least(&read, &d.outs)
            .min(least(&wrote, &d.outs))
            .min(least(&wrote, &d.ins));
        high[k] = high[k].min(after);
        for (v, s) in [(&mut read, &d.ins), (&mut wrote, &d.outs)] {
            for &(a, b) in s {
                v[a as usize..b as usize]
                    .iter_mut()
                    .for_each(|x| *x = high[k].min(*x));
            }
        }
    }
    let mut read = vec![0u32; total];
    let mut wrote = vec![0u32; total];
    let mut slots = Vec::with_capacity(new.len());
    for (k, d) in new_deps.iter().enumerate() {
        let most = |v: &[u32], s: &Spans| {
            let all = s.iter().flat_map(|&(a, b)| &v[a as usize..b as usize]);
            all.copied().max().unwrap_or(0)
        };
        let from = low[k]
            .max(most(&read, &d.outs))
            .max(most(&wrote, &d.outs))
            .max(most(&wrote, &d.ins));
        if from > high[k] {
            return Err("the last order runs against the edit");
        }
        let last = d.outs.iter().find_map(|o| was.get(&(o.0 as isize)));
        let wish = match last {
            Some(&at) => at,
            None if (high[k] as usize) < kept.len() => high[k],
            None => from,
        };
        let slot = wish.clamp(from, high[k]);
        for (v, s) in [(&mut read, &d.ins), (&mut wrote, &d.outs)] {
            for &(a, b) in s {
                v[a as usize..b as usize]
                    .iter_mut()
                    .for_each(|x| *x = slot.max(*x));
            }
        }
        slots.push(slot);
    }
    Ok(slots)
}
