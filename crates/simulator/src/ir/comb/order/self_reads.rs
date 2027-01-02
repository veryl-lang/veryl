//! Statements that read bits of a variable they also write, cut so that the
//! reads come after the writes they see.

use crate::HashMap;
use crate::ir::analysis::access::{BitRange, SortedOffsets, gather_bit_aware_outputs};
use crate::ir::comb::order::permute_in_place;
use crate::ir::comb::order::split::{bit_parallel_sources, reads_written_window};
use crate::ir::sir;
use crate::ir::variable::VarOffset;
use std::collections::{BTreeSet, VecDeque};

/// The comb bits an assign writes, if they are static.
fn static_comb_window(a: &sir::AssignStatement) -> Option<(usize, usize)> {
    if a.dst.is_ff() || a.dynamic_select.is_some() || a.rhs_select.is_some() {
        return None;
    }
    let (hi, lo) = a.select.unwrap_or((a.dst_width.checked_sub(1)?, 0));
    (lo <= hi).then_some((hi, lo))
}

/// The assigns one source statement became: an array literal is one per
/// element.
fn assigns_of_one_source(x: &sir::Statement) -> Option<Vec<&sir::AssignStatement>> {
    let body = match x {
        sir::Statement::SequentialBlock(body) => body.as_slice(),
        _ => std::slice::from_ref(x),
    };
    let assigns: Option<Vec<_>> = body
        .iter()
        .map(|x| match x {
            sir::Statement::Assign(a) => static_comb_window(a).map(|_| a),
            _ => None,
        })
        .collect();
    assigns.filter(|x| x.windows(2).all(|x| x[0].token == x[1].token))
}

/// Cut each assign that reads bits it writes itself, as a ripple carry
/// `c = g | (p & {c[6:0], ci})` does, into parts that read only what earlier
/// parts wrote: one evaluation of the whole would read stale bits.
///
/// Only where nothing else writes those bits. Otherwise the read can mean the
/// value a statement before it left.
pub(crate) fn split_self_reads(statements: Vec<sir::Statement>) -> Vec<sir::Statement> {
    let late: Vec<bool> = statements
        .iter()
        .map(|x| assigns_of_one_source(x).is_some_and(|x| reads_later_write(&x)))
        .collect();
    if !late.contains(&true) {
        return statements;
    }
    let mut writes: HashMap<VarOffset, WrittenWindows> = HashMap::default();
    let mut written = SortedOffsets::default();
    for (x, _) in statements.iter().zip(&late).filter(|(_, late)| **late) {
        for a in assigns_of_one_source(x).into_iter().flatten() {
            writes.insert(a.dst, WrittenWindows::default());
            written.push(a.dst);
        }
    }
    written.finish();
    let mut ranges = vec![];
    let mut spans = vec![];
    let mut interior = vec![];
    for x in &statements {
        ranges.clear();
        gather_bit_aware_outputs(x, &mut ranges);
        spans.clear();
        x.gather_dynamic_write_spans(&mut spans);
        interior.clear();
        for &(base, stride, num) in &spans {
            written.interior_of(base, stride, num, &mut interior);
        }
        ranges.extend(interior.iter().map(|x| (*x, None)));
        for (dst, range) in &ranges {
            if let Some(x) = writes.get_mut(dst) {
                x.push(*range);
            }
        }
    }
    for x in writes.values_mut() {
        x.finish();
    }
    let mut ret = Vec::with_capacity(statements.len());
    for (x, late) in statements.into_iter().zip(late) {
        let assigns = assigns_of_one_source(&x).filter(|_| late);
        let parts = assigns
            .filter(|x| x.iter().all(|a| writes[&a.dst].is_sole(a.select)))
            .and_then(|x| {
                let parts = x.into_iter().map(cut_self_read);
                let parts: Option<Vec<_>> = parts.collect();
                order_by_reads(parts?.concat())
            });
        match parts {
            Some(parts) => ret.extend(parts.into_iter().map(sir::Statement::Assign)),
            None => ret.push(x),
        }
    }
    ret
}

/// Whether one of `assigns`, which write no bit twice, reads what itself or a
/// later one writes.
fn reads_later_write(assigns: &[&sir::AssignStatement]) -> bool {
    let mut writes: HashMap<VarOffset, Vec<(usize, usize, usize)>> = HashMap::default();
    for (i, a) in assigns.iter().enumerate() {
        let (lo, hi) = bit_window(a.select);
        writes.entry(a.dst).or_default().push((lo, hi, i));
    }
    for x in writes.values_mut() {
        x.sort_unstable();
        if x.windows(2).any(|x| x[1].0 <= x[0].1) {
            return false;
        }
    }
    let mut reads = vec![];
    assigns.iter().enumerate().any(|(i, a)| {
        reads.clear();
        a.expr.gather_reads_with_ranges(&mut reads);
        reads.iter().any(|(var, range)| {
            let Some(writes) = writes.get(var) else {
                return false;
            };
            let (low, high) = bit_window(*range);
            let first = writes.partition_point(|(_, hi, _)| *hi < low);
            let mut read = writes[first..].iter().take_while(|(lo, ..)| *lo <= high);
            read.any(|(_, _, writer)| *writer >= i)
        })
    })
}

/// `(low, high)` of a range, the whole variable being unbounded.
fn bit_window(range: BitRange) -> (usize, usize) {
    range.map_or((0, usize::MAX), |(hi, lo)| (lo, hi))
}

/// The windows of one variable that statements write.
#[derive(Default)]
struct WrittenWindows {
    /// `(low, high)`, sorted by `finish`.
    windows: Vec<(usize, usize)>,
    /// Whether no other window overlaps the one at the same index.
    sole: Vec<bool>,
}

impl WrittenWindows {
    fn push(&mut self, range: BitRange) {
        self.windows.push(bit_window(range));
    }

    fn finish(&mut self) {
        self.windows.sort_unstable();
        let mut end = None;
        for (i, (low, high)) in self.windows.iter().enumerate() {
            let next = self.windows.get(i + 1);
            self.sole
                .push(end.is_none_or(|x| x < *low) && next.is_none_or(|x| *high < x.0));
            end = end.max(Some(*high));
        }
    }

    fn is_sole(&self, range: BitRange) -> bool {
        self.windows
            .binary_search(&bit_window(range))
            .is_ok_and(|x| self.sole[x])
    }
}

/// The statements of one comb block, with each assign that reads its own bits
/// cut into parts that settle in one run.
pub(crate) fn order_comb_block(body: Vec<sir::Statement>) -> Vec<sir::Statement> {
    let one_statement = body.len() == 1;
    let body = order_self_reads(body);
    // The parts of a lone assign need no order but that of their reads, and
    // taking them for versions of one variable costs a copy of it for each.
    if body.len() < 2 || one_statement && writes_each_bit_once(&body) {
        body
    } else {
        vec![sir::Statement::SequentialBlock(body)]
    }
}

fn writes_each_bit_once(body: &[sir::Statement]) -> bool {
    let mut writes: HashMap<VarOffset, WrittenWindows> = HashMap::default();
    for x in body {
        let sir::Statement::Assign(a) = x else {
            return false;
        };
        if a.dynamic_select.is_some() {
            return false;
        }
        writes.entry(a.dst).or_default().push(a.select);
    }
    writes.values_mut().all(|x| {
        x.finish();
        x.sole.iter().all(|x| *x)
    })
}

/// `split_self_reads` within the body of one comb block: each source statement
/// keeps its place among the others.
fn order_self_reads(body: Vec<sir::Statement>) -> Vec<sir::Statement> {
    let token = |x: &sir::Statement| match x {
        sir::Statement::Assign(a) => Some(a.token),
        _ => None,
    };
    let mut groups: Vec<Vec<sir::Statement>> = vec![];
    for x in body {
        match groups.last_mut() {
            Some(group) if token(&x).is_some() && token(&group[0]) == token(&x) => group.push(x),
            _ => groups.push(vec![x]),
        }
    }
    let groups = groups.into_iter().map(|mut x| match x.len() {
        1 => x.remove(0),
        _ => sir::Statement::SequentialBlock(x),
    });
    let mut ret = vec![];
    for x in split_self_reads(groups.collect()) {
        match x {
            sir::Statement::SequentialBlock(x) => ret.extend(x),
            x => ret.push(x),
        }
    }
    ret
}

/// The parts `a` has to be cut into so that none reads the bits it writes, as
/// far as its expression allows. `None` if it cannot be cut.
fn cut_self_read(a: &sir::AssignStatement) -> Option<Vec<sir::AssignStatement>> {
    /// Bits `[at + width - 1:at]` of the value.
    struct Element<'a> {
        expr: &'a sir::Expression,
        at: usize,
        width: usize,
        bit_parallel: bool,
    }

    let (hi, lo) = static_comb_window(a)?;
    if !reads_written_window(a, lo, hi) {
        return Some(vec![a.clone()]);
    }
    let width = hi - lo + 1;
    if a.expr.width() != width {
        return None;
    }
    let mut sources = vec![];
    let mut elements = vec![];
    if bit_parallel_sources(&a.expr, 0, &mut sources) {
        elements.push(Element {
            expr: &a.expr,
            at: 0,
            width,
            bit_parallel: true,
        });
    } else {
        let sir::Expression::Concatenation { elements: x, .. } = &a.expr else {
            return None;
        };
        sources.clear();
        // Elements are most-significant first.
        let mut at = width;
        for (expr, repeat, width) in x {
            for _ in 0..*repeat {
                at = at.checked_sub(*width)?;
                if *width == 0 || expr.width() != *width {
                    return None;
                }
                let mut inner = vec![];
                let bit_parallel = bit_parallel_sources(expr, at, &mut inner);
                if bit_parallel {
                    sources.append(&mut inner);
                }
                elements.push(Element {
                    expr,
                    at,
                    width: *width,
                    bit_parallel,
                });
            }
        }
        if at != 0 {
            return None;
        }
    }
    sources.retain(|x| x.var == a.dst);

    // A cut of the destination is a cut of every part that reads it there.
    let mut cuts: BTreeSet<usize> = elements.iter().map(|x| x.at).collect();
    for x in &sources {
        cuts.extend([x.at, x.at + x.width]);
        // Where the window starts and ends within the bits read.
        for bound in [lo, hi + 1] {
            if (x.base..x.base + x.width).contains(&bound) {
                cuts.insert(bound - x.base + x.at);
            }
        }
    }
    let mut work: Vec<usize> = cuts.iter().copied().collect();
    while let Some(cut) = work.pop() {
        for x in &sources {
            let Some(bit) = (lo + cut).checked_sub(x.base).filter(|b| *b < x.width) else {
                continue;
            };
            if cuts.insert(x.at + bit) {
                work.push(x.at + bit);
            }
        }
    }
    cuts.insert(width);

    elements.sort_by_key(|x| x.at);
    let cuts: Vec<usize> = cuts.into_iter().collect();
    let mut parts = vec![];
    for x in &elements {
        let end = x.at + x.width;
        let first = cuts.partition_point(|c| *c < x.at);
        let bounds: &[usize] = if x.bit_parallel {
            &cuts[first..=cuts.partition_point(|c| *c < end)]
        } else {
            &[x.at, end]
        };
        for w in bounds.windows(2) {
            let (low, high) = (w[0], w[1] - 1);
            let expr = if x.bit_parallel {
                x.expr.bit_parallel_window(high - x.at, low - x.at)?
            } else {
                x.expr.clone()
            };
            parts.push(sir::AssignStatement {
                select: Some((lo + high, lo + low)),
                expr,
                ..a.clone()
            });
        }
    }
    Some(parts)
}

/// `parts` in an order that evaluates each after the ones it reads, or `None`
/// if there is none. No two write the same bit.
fn order_by_reads(mut parts: Vec<sir::AssignStatement>) -> Option<Vec<sir::AssignStatement>> {
    let mut writers: HashMap<VarOffset, Vec<(usize, usize, usize)>> = HashMap::default();
    for (i, x) in parts.iter().enumerate() {
        let (hi, lo) = static_comb_window(x)?;
        writers.entry(x.dst).or_default().push((lo, hi, i));
    }
    for x in writers.values_mut() {
        x.sort_unstable();
    }
    let mut readers: Vec<Vec<usize>> = vec![vec![]; parts.len()];
    let mut pending = vec![0usize; parts.len()];
    let mut reads = vec![];
    for (i, x) in parts.iter().enumerate() {
        reads.clear();
        x.expr.gather_reads_with_ranges(&mut reads);
        for (var, range) in &reads {
            let Some(writers) = writers.get(var) else {
                continue;
            };
            let (high, low) = range.unwrap_or((usize::MAX, 0));
            let first = writers.partition_point(|(_, hi, _)| *hi < low);
            for (_, _, writer) in writers[first..].iter().take_while(|(lo, ..)| *lo <= high) {
                readers[*writer].push(i);
                pending[i] += 1;
            }
        }
    }
    let mut ready: VecDeque<usize> = (0..parts.len()).filter(|i| pending[*i] == 0).collect();
    let mut order = Vec::with_capacity(parts.len());
    while let Some(i) = ready.pop_front() {
        order.push(i);
        for &reader in &readers[i] {
            pending[reader] -= 1;
            if pending[reader] == 0 {
                ready.push_back(reader);
            }
        }
    }
    if order.len() != parts.len() {
        return None;
    }
    permute_in_place(&mut parts, &order);
    Some(parts)
}
