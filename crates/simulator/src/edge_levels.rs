//! The levels of the derived clock and reset nets, one bit each, so that a
//! step looks for edges a word at a time.

use crate::ir::Ir;
use crate::ir::variable::VarOffset;
use smallvec::SmallVec;

/// A set of derived clocks or resets by their number in the schedule.
#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct NetSet(SmallVec<u64, 4>);

impl NetSet {
    fn new(nets: usize) -> Self {
        let mut words = SmallVec::new();
        words.resize(nets.div_ceil(64), 0);
        NetSet(words)
    }

    #[inline]
    fn put(&mut self, i: usize, on: bool) {
        let bit = 1u64 << (i % 64);
        let word = &mut self.0[i / 64];
        *word = if on { *word | bit } else { *word & !bit };
    }

    #[inline]
    pub fn insert(&mut self, i: usize) {
        self.put(i, true);
    }

    pub fn is_empty(&self) -> bool {
        self.0.iter().all(|&w| w == 0)
    }

    #[inline]
    pub fn and(&self, other: &NetSet) -> NetSet {
        NetSet(self.0.iter().zip(&other.0).map(|(a, b)| a & b).collect())
    }

    #[inline]
    pub fn minus(&self, other: &NetSet) -> NetSet {
        NetSet(self.0.iter().zip(&other.0).map(|(a, b)| a & !b).collect())
    }

    #[inline]
    pub fn copy_from(&mut self, other: &NetSet) {
        self.0.copy_from_slice(&other.0);
    }

    /// Ascending.
    #[inline]
    pub fn iter(&self) -> impl Iterator<Item = usize> + '_ {
        self.0.iter().enumerate().flat_map(|(w, &bits)| {
            let rest = |b: &u64| Some(b & (b - 1)).filter(|&b| b != 0);
            std::iter::successors(Some(bits).filter(|&b| b != 0), rest)
                .map(move |b| w * 64 + b.trailing_zeros() as usize)
        })
    }
}

#[derive(Default)]
pub(crate) struct EdgeLevels {
    /// The clocks that read their active level, and the resets that read
    /// asserted, when last looked at.
    pub clocks: NetSet,
    pub resets: NetSet,
    /// The same at the end of the previous step.
    pub prev_clocks: NetSet,
    /// The same at the last check: after every commit within a step, not once
    /// per step, as a commit is what asserts a reset and the block it reaches
    /// must run before anything samples the state that commit produced.
    pub prev_resets: NetSet,
    /// Combinational clocks that follow a master: they fire with it.
    pub master_gated: NetSet,
    /// Whether that is all of them.
    pub all_master_gated: bool,
    /// Scratch: which nets to read, a word each as in the dirty words.
    changed: Vec<u64>,
}

impl EdgeLevels {
    pub fn new(ir: &Ir) -> Self {
        let schedule = &ir.derived_clock_schedule;
        let (n, n_rst) = (schedule.clocks.len(), schedule.resets.len());
        let mut master_gated = NetSet::new(n);
        for (i, clk) in schedule.clocks.iter().enumerate() {
            master_gated.put(i, clk.master_gated && !clk.current_offset.is_ff());
        }
        EdgeLevels {
            clocks: NetSet::new(n),
            resets: NetSet::new(n_rst),
            prev_clocks: NetSet::new(n),
            prev_resets: NetSet::new(n_rst),
            all_master_gated: master_gated.iter().count() == n,
            master_gated,
            changed: vec![0; n.div_ceil(64) + n_rst.div_ceil(64)],
        }
    }

    /// An empty set of clocks.
    pub fn no_clocks(&self) -> NetSet {
        NetSet::new(self.master_gated.0.len() * 64)
    }

    /// Reads the nets that may have changed since the last look.
    pub fn refresh(&mut self, ir: &Ir) {
        let schedule = &ir.derived_clock_schedule;
        ir.take_net_marks(&mut self.changed);
        let clock_words = self.clocks.0.len();
        for (w, &bits) in self.changed.iter().enumerate() {
            let mut bits = bits;
            while bits != 0 {
                let i = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                if w < clock_words {
                    let i = w * 64 + i;
                    if let Some(clk) = schedule.clocks.get(i) {
                        self.clocks.put(i, clock_active(ir, clk));
                    }
                } else {
                    let i = (w - clock_words) * 64 + i;
                    if let Some(rst) = schedule.resets.get(i) {
                        self.resets.put(i, reset_asserted(ir, rst));
                    }
                }
            }
        }
        #[cfg(debug_assertions)]
        self.check(ir);
    }

    /// Every net reads what the marks led to.
    #[cfg(debug_assertions)]
    fn check(&self, ir: &Ir) {
        let schedule = &ir.derived_clock_schedule;
        let mut clocks = NetSet::new(schedule.clocks.len());
        for (i, clk) in schedule.clocks.iter().enumerate() {
            clocks.put(i, clock_active(ir, clk));
        }
        let mut resets = NetSet::new(schedule.resets.len());
        for (i, rst) in schedule.resets.iter().enumerate() {
            resets.put(i, reset_asserted(ir, rst));
        }
        assert_eq!(self.clocks, clocks, "a derived clock changed unmarked");
        assert_eq!(self.resets, resets, "a derived reset changed unmarked");
    }
}

/// Whether a derived clock reads its ACTIVE level, so every edge test is a
/// rise whichever edge the declared type selects.  X/Z is inactive (matches
/// the posedge SV rule).
fn clock_active(ir: &Ir, clk: &crate::ir::DerivedClock) -> bool {
    read_level(ir, clk.current_offset, clk.native_bytes).unwrap_or(false) != clk.negedge
}

/// Whether a derived reset reads its ASSERTED level, so the assertion is a
/// rise whichever polarity the net has.  An unknown level asserts neither:
/// `if (!rst_n)` takes the data branch on X/Z just as `if (rst)` does.
fn reset_asserted(ir: &Ir, rst: &crate::ir::DerivedReset) -> bool {
    read_level(ir, rst.current_offset, rst.native_bytes).is_some_and(|l| l != rst.active_low)
}

/// Bit 0 of the net, `None` when it is X/Z.
fn read_level(ir: &Ir, offset: VarOffset, native_bytes: usize) -> Option<bool> {
    let buf: &[u8] = if offset.is_ff() {
        &ir.ff_values
    } else {
        &ir.comb_values
    };
    let Ok(off) = usize::try_from(offset.raw()) else {
        return Some(false);
    };
    let bit = |at: usize| buf.get(at).is_some_and(|b| b & 1 != 0);
    (!(ir.use_4state && bit(off + native_bytes))).then(|| bit(off))
}
