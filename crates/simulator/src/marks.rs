//! Who reads which bytes: what the planner finds, compiled code marks and a
//! settle runs by.
//!
//! A reader is a bit in the dirty words.  Whatever changes a byte sets the
//! bits of its readers.

use crate::HashMap;

/// A byte range `[lo, hi)` with the `(word, mask)` dirty bits of the cells
/// reading it.
pub type MarkSpan = (u32, u32, Vec<(u32, u64)>);
/// Mark spans sorted by start.
pub type MarkTable = Vec<MarkSpan>;

/// A byte range and the cells that read it.
pub type Readers = Vec<(u32, u32, Vec<u32>)>;

pub(crate) fn mark_readers(table: &Readers, dirty: &mut [u64], a: usize, b: usize) {
    for_each_reader(table, a, b, |c| dirty[(c / 64) as usize] |= 1 << (c % 64));
}

/// Every cell `table` lists as reading bytes `[a, b)`, repeats included.
pub(crate) fn for_each_reader(table: &Readers, a: usize, b: usize, mut f: impl FnMut(u32)) {
    let (a, b) = (a as u32, b as u32);
    let first = table.partition_point(|t| t.1 <= a);
    for (s, _, readers) in &table[first..] {
        if *s >= b {
            break;
        }
        for &c in readers {
            f(c);
        }
    }
}

/// The marks event code sets: at comb stores, and at FF log pushes whose
/// value differs from the current one.
#[derive(Hash)]
pub struct EventMarks {
    pub comb: MarkTable,
    pub ff: MarkTable,
    pub gates: GateBits,
}

pub type StoreMarks = std::sync::Arc<EventMarks>;

/// The marked ranges `[lo, hi)` overlaps: their combined span and the dirty
/// bits of all of them.  `None` when it overlaps none.
pub fn store_hits(marks: &StoreMarks, lo: u32, hi: u32) -> Option<MarkSpan> {
    table_hits(&marks.comb, lo, hi)
}

/// `store_hits` for the FF bytes `[lo, hi)` a log push writes.
pub fn ff_push_hits(marks: &StoreMarks, lo: u32, hi: u32) -> Option<MarkSpan> {
    table_hits(&marks.ff, lo, hi)
}

fn table_hits(table: &MarkTable, lo: u32, hi: u32) -> Option<MarkSpan> {
    let first = table.partition_point(|t| t.1 <= lo);
    let hit: Vec<&MarkSpan> = table[first..].iter().take_while(|t| t.0 < hi).collect();
    let (a, b) = (hit.first()?.0, hit.last()?.1);
    let words = merge_word_masks(hit.iter().flat_map(|(_, _, c)| c.iter().copied()));
    Some((a, b, words))
}

/// Where the gates' bits are.  A mark goes to the first `words` from `first`
/// on and moves to the next `words` at the end of a settle or a commit: an
/// event marks what its pushes will change, and a gate that ran before the
/// commit has yet to see it.
#[derive(Clone, Copy, Debug, Default, Hash)]
pub struct GateBits {
    pub first: u32,
    pub words: u32,
}

impl GateBits {
    /// Has the gates see the marks so far.
    #[inline]
    pub fn turn(self, dirty: &mut [u64]) {
        for w in self.first as usize..(self.first + self.words) as usize {
            dirty[w + self.words as usize] |= std::mem::take(&mut dirty[w]);
        }
    }

    /// Has every gate run.
    pub fn set_all(self, dirty: &mut [u64]) {
        let at = (self.first + self.words) as usize;
        dirty[at..at + self.words as usize].fill(u64::MAX);
    }
}

/// `(word, mask)` pairs ORed per word, in first-seen order.  The lists can
/// reach thousands of words (a store into a big array a whole subtree
/// reads), so past a few words the lookup goes through an index.
pub(crate) fn merge_word_masks(pairs: impl IntoIterator<Item = (u32, u64)>) -> Vec<(u32, u64)> {
    const LINEAR_WORDS: usize = 16;
    let mut words: Vec<(u32, u64)> = Vec::new();
    let mut at: Option<HashMap<u32, usize>> = None;
    for (w, m) in pairs {
        let i = match &mut at {
            Some(at) => *at.entry(w).or_insert(words.len()),
            None => words.iter().position(|x| x.0 == w).unwrap_or(words.len()),
        };
        if i == words.len() {
            words.push((w, m));
        } else {
            words[i].1 |= m;
        }
        if at.is_none() && words.len() > LINEAR_WORDS {
            at = Some(words.iter().enumerate().map(|(i, x)| (x.0, i)).collect());
        }
    }
    words
}

pub(crate) fn add_word_mask(list: &mut Vec<(u32, u64)>, w: u32, m: u64) {
    match list.iter_mut().find(|x| x.0 == w) {
        Some(x) => x.1 |= m,
        None => list.push((w, m)),
    }
}
