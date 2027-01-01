//! What differs between the instances of a template that share an event's
//! code: how far their storage moved, where they read the inputs taken from
//! the parent, their gates, and the readers their stores mark. The code finds
//! it in a table with a column per difference and a row per instance.

use super::{Func, Loc, Op};
use crate::HashMap;
use crate::backend::native::build::Words;
use crate::backend::native::wir::{Bin, Symbol, Value};
use crate::ir::VarOffset;
use crate::marks::{StoreMarks, ff_push_hits, store_hits};

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Instance {
    pub ff: isize,
    pub comb: isize,
    /// Where it reads each input.
    pub inputs: Vec<isize>,
    /// The number of its first gate.
    pub first_gate: u32,
}

pub struct Shared {
    /// The inputs' own storage, which the code must not read, and whether
    /// registers of the parent stand in for it.
    pub inputs: Vec<(VarOffset, bool)>,
    pub instances: Vec<Instance>,
}

/// Inputs stand past any comb storage, apart enough that no two are read as
/// one.
const INPUTS: u32 = 0x7000_0000;
const INPUT_BYTES: u32 = 64;

/// Where the statements of a shared body name its `k`th input, which takes
/// no more than `INPUT_BYTES`.
pub fn input_at(k: usize) -> VarOffset {
    VarOffset::Comb((INPUTS + k as u32 * INPUT_BYTES) as isize)
}

pub(super) fn input_of(l: Loc) -> Option<usize> {
    (!l.ff && l.off >= INPUTS).then(|| ((l.off - INPUTS) / INPUT_BYTES) as usize)
}

impl Shared {
    /// Whether `f` reads its inputs only where `input_at` puts them.
    pub(super) fn reaches_all(&self, f: &Func) -> bool {
        f.vals.iter().all(|v| match (&v.op, v.op.reads()) {
            (_, None) => true,
            (op, Some(l)) if input_of(l).is_some() => {
                let within = (l.off - INPUTS) % INPUT_BYTES + l.nb <= INPUT_BYTES;
                matches!(op, Op::Read(_)) && within && input_of(l) < Some(self.inputs.len())
            }
            (_, Some(l)) => !self.inputs.iter().any(|(o, _)| {
                let at = o.raw() as u32;
                o.is_ff() == l.ff && l.off <= at && at < l.off + l.nb
            }),
        })
    }

    /// An empty table, with its row for the instance numbered `i`.
    pub(super) fn table(&self, i: Value, b: &mut Words) -> Table {
        let three = b.word(3);
        let by = b.bin(Bin::Shl, i, three);
        let start = b.symbol(Symbol::Data(0));
        Table {
            row: b.bin(Bin::Add, start, by),
            columns: HashMap::default(),
        }
    }
}

pub(super) struct Table {
    row: Value,
    /// Each column so far, and how far it is.
    columns: HashMap<Vec<u64>, u32>,
}

/// A number the code needs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Word {
    Same(u64),
    /// In this column.
    Of(u32),
}

impl Table {
    pub(super) fn word(&mut self, of: Vec<u64>, b: &mut Words) -> Word {
        if of.iter().all(|&x| x == of[0]) {
            return Word::Same(of[0]);
        }
        let column = self.columns.entry(of);
        Word::Of(*column.or_insert_with_key(|of| b.table_of(of)))
    }

    pub(super) fn load(&self, column: u32, b: &mut Words) -> Value {
        b.load(8, self.row, column as i32)
    }

    pub(super) fn value(&mut self, of: Vec<u64>, b: &mut Words) -> Value {
        match self.word(of, b) {
            Word::Same(x) => b.word(x),
            Word::Of(c) => self.load(c, b),
        }
    }
}

/// Dirty bits to set.
#[derive(Debug)]
pub(super) struct Bits {
    pub(super) from: From,
    /// The word, counted from there.
    pub(super) word: i32,
    pub(super) mask: Word,
    /// The last word any instance means.
    pub(super) top: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum From {
    Start,
    /// The instance's own word of `SharedMarks::home`.
    Home,
    /// So many bytes past the start as this column has.
    Column(u32),
}

impl Bits {
    pub(super) fn at((word, mask): (u32, u64)) -> Bits {
        Bits {
            from: From::Start,
            word: word as i32,
            mask: Word::Same(mask),
            top: word,
        }
    }
}

pub(super) struct SharedMarks {
    marks: StoreMarks,
    moved: Vec<(isize, isize)>,
    /// A word per instance that most of its readers are equally far from.
    home: Vec<u32>,
    pub(super) home_at: Value,
    pub(super) table: Table,
}

/// Per instance, the words to mark and the bits in each.
type Lists = Vec<Vec<(u32, u64)>>;

/// Places looked at for `home`.
const SAMPLES: usize = 256;

impl SharedMarks {
    pub(super) fn new(
        marks: StoreMarks,
        of: &Shared,
        table: Table,
        stored: &[Loc],
        dirty: Value,
        b: &mut Words,
    ) -> SharedMarks {
        let moved = of.instances.iter().map(|x| (x.ff, x.comb)).collect();
        let mut m = SharedMarks {
            marks,
            moved,
            home: vec![0; of.instances.len()],
            home_at: dirty,
            table,
        };
        let mut found: HashMap<Vec<i64>, (usize, Vec<u32>)> = HashMap::default();
        for &l in stored.iter().step_by(stored.len() / SAMPLES + 1) {
            let Some((.., lists)) = m.hits(l) else {
                continue;
            };
            let last: Option<Vec<u32>> = lists.iter().map(|x| Some(x.last()?.0)).collect();
            if let Some(last) = last {
                let apart = last.iter().map(|&w| w as i64 - last[0] as i64).collect();
                found.entry(apart).or_insert((0, last)).0 += 1;
            }
        }
        // Of equals the smallest, for the same code every time.
        let best = found.into_iter().max_by(|a, b| {
            let by_count = a.1.0.cmp(&b.1.0);
            by_count.then_with(|| b.0.cmp(&a.0))
        });
        if let Some((_, (_, home))) = best {
            let by = home.iter().map(|&w| 8 * w as u64).collect();
            let by = m.table.value(by, b);
            m.home_at = b.bin(Bin::Add, dirty, by);
            m.home = home;
        }
        m
    }

    /// The bytes that any instance has readers of around `l`, and the readers.
    fn hits(&self, l: Loc) -> Option<(u32, u32, Lists)> {
        let mut span: Option<(u32, u32)> = None;
        let mut lists = Vec::with_capacity(self.moved.len());
        for &(ff, comb) in &self.moved {
            let by = if l.ff { ff } else { comb };
            let lo = (l.off as isize + by) as u32;
            let hit = if l.ff {
                ff_push_hits(&self.marks, lo, lo + l.nb)
            } else {
                store_hits(&self.marks, lo, lo + l.nb)
            };
            let Some((from, to, words)) = hit else {
                lists.push(Vec::new());
                continue;
            };
            // Bytes the store does not write are of no interest.
            let back = |x: u32| (x.clamp(lo, lo + l.nb) as isize - by) as u32;
            let (from, to) = (back(from), back(to));
            span = Some(span.map_or((from, to), |(a, b)| (a.min(from), b.max(to))));
            lists.push(words);
        }
        span.map(|(a, b)| (a, b, lists))
    }

    /// The bytes of `l` to compare, and what to mark when they change.
    pub(super) fn readers(&mut self, l: Loc, b: &mut Words) -> Option<(u32, u32, Vec<Bits>)> {
        let (from, to, mut lists) = self.hits(l)?;
        let first: Vec<u32> = lists[0].iter().map(|x| x.0).collect();
        let mut out = Vec::new();
        for word in first {
            let far = word as i32 - self.home[0] as i32;
            let at: Option<Vec<usize>> = lists
                .iter()
                .zip(&self.home)
                .map(|(x, &h)| x.iter().position(|&(w, _)| w as i32 - h as i32 == far))
                .collect();
            let Some(at) = at else { continue };
            let mut top = 0;
            let mut masks = Vec::with_capacity(at.len());
            for (x, k) in lists.iter_mut().zip(at) {
                let (w, m) = x.remove(k);
                top = top.max(w);
                masks.push(m);
            }
            out.push(Bits {
                from: From::Home,
                word: far,
                mask: self.table.word(masks, b),
                top,
            });
        }
        // The rest side by side, one with fewer marking nothing in word 0.
        for k in 0..lists.iter().map(Vec::len).max().unwrap_or(0) {
            let row: Vec<(u32, u64)> = lists
                .iter()
                .map(|x| x.get(k).copied().unwrap_or((0, 0)))
                .collect();
            let first = row[0].0;
            let apart = |&(w, _): &(u32, u64)| (8 * (w as i64 - first as i64)) as u64;
            let from = match self.table.word(row.iter().map(apart).collect(), b) {
                Word::Same(_) => From::Start,
                Word::Of(c) => From::Column(c),
            };
            out.push(Bits {
                from,
                word: first as i32,
                mask: self.table.word(row.iter().map(|x| x.1).collect(), b),
                top: row.iter().map(|x| x.0).max().unwrap_or(0),
            });
        }
        Some((from, to, out))
    }
}
