//! Helper functions for wide (>128-bit) arithmetic operations.
//! Called from JIT-compiled code via `call_indirect`.
//! All data is stored as little-endian u64 chunks.
//!
//! Safety: These functions are called from JIT-compiled code via function pointers.
//! The caller guarantees that pointers are valid and that `nb` is a multiple of 8
//! matching the buffer sizes; window helpers also handle short native storage.
//! Pointers may NOT be 8-byte aligned (variable layout
//! gives slots no alignment guarantee), so all accesses use
//! read_unaligned / write_unaligned.

#![allow(clippy::missing_safety_doc)]

/// The widest value the helpers that take a packed `nb`/`width` can address.
/// The backends leave anything wider to the interpreter.
pub const MAX_PACKED_WIDTH: usize = 0xFFFF;

/// Whether a `width`-bit value, rounded up to its whole storage as some
/// helpers are given it, fits the packed `width`.
pub fn fits_packed_width(width: usize) -> bool {
    crate::ir::variable::native_bytes(width) * 8 <= MAX_PACKED_WIDTH
}

/// Pack nb (byte count) and width (bit count) into a single u32.
#[inline]
pub fn pack_nb_width(nb: usize, width: usize) -> u32 {
    debug_assert!(nb <= MAX_PACKED_WIDTH && width <= MAX_PACKED_WIDTH);
    (nb as u32) | ((width as u32) << 16)
}

/// Unpack nb and width from a packed u32.
#[inline]
fn unpack_nb_width(packed: u32) -> (u32, u32) {
    (packed & 0xFFFF, packed >> 16)
}

#[inline]
fn nw(nb: u32) -> usize {
    nb as usize / 8
}

#[inline]
unsafe fn rd(ptr: *const u8, i: usize) -> u64 {
    #[cfg(debug_assertions)]
    debug_assert!(i.checked_mul(8).is_some(), "wide_ops rd: stride overflow");
    unsafe { (ptr.add(i * 8) as *const u64).read_unaligned() }
}

#[inline]
unsafe fn wr(ptr: *mut u8, i: usize, v: u64) {
    #[cfg(debug_assertions)]
    debug_assert!(i.checked_mul(8).is_some(), "wide_ops wr: stride overflow");
    unsafe { (ptr.add(i * 8) as *mut u64).write_unaligned(v) }
}

// ── Per-op call profiling (VERYL_WIDE_OP_PROFILE=1) ──────────────────
// Cranelift calls one of these helpers per wide (>128-bit) op, and the run cost
// of a wide op is dominated by the per-call glue (operand pointer setup, the
// call, and the comb-buffer load/store round trip) — which scales with call
// count, not arithmetic. So per-op call counts (+ words = data volume) are the
// right signal for picking which op to attack in codegen. Gated behind a cached
// bool: a normal run pays only a predictable never-taken branch, no atomics.
use std::sync::atomic::{AtomicU64, Ordering};

/// Op indices into the profiling counters; order matches [`WIDE_OP_NAMES`].
#[repr(usize)]
enum ProfOp {
    Resize,
    Band,
    Bor,
    Bxor,
    BxorNot,
    BandNot,
    Bnot,
    Add,
    Sub,
    Mul,
    Negate,
    Copy,
    Eq,
    Ne,
    Ucmp,
    Scmp,
    ScmpAsym,
    Shl,
    Lshr,
    Ashr,
    IsNonzero,
    IsAllOnes,
    PopcntParity,
    ApplyMask,
    FillOnes,
    WindowStore,
}

const N_WIDE_OPS: usize = 26;
pub const WIDE_OP_NAMES: [&str; N_WIDE_OPS] = [
    "resize",
    "band",
    "bor",
    "bxor",
    "bxor_not",
    "band_not",
    "bnot",
    "add",
    "sub",
    "mul",
    "negate",
    "copy",
    "eq",
    "ne",
    "ucmp",
    "scmp",
    "scmp_asym",
    "shl",
    "lshr",
    "ashr",
    "is_nonzero",
    "is_all_ones",
    "popcnt_parity",
    "apply_mask",
    "fill_ones",
    "window_store",
];

#[allow(clippy::declare_interior_mutable_const)]
const ATOMIC_ZERO: AtomicU64 = AtomicU64::new(0);
static WIDE_OP_COUNTS: [AtomicU64; N_WIDE_OPS] = [ATOMIC_ZERO; N_WIDE_OPS];

fn wide_op_profile_on() -> bool {
    use std::sync::OnceLock;
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var("VERYL_WIDE_OP_PROFILE").as_deref() == Ok("1"))
}

#[inline(always)]
fn record(op: ProfOp) {
    // Compiled out entirely without the `profile` feature, so a normal `veryl
    // test` run pays nothing on the wide hot path (billions of calls at scale).
    #[cfg(feature = "profile")]
    if wide_op_profile_on() {
        WIDE_OP_COUNTS[op as usize].fetch_add(1, Ordering::Relaxed);
    }
    let _ = op;
}

/// Print per-op call counts, sorted descending. Per-call glue (pointer setup +
/// call + comb-buffer round trip) dominates wide run cost, so call count is the
/// attribution signal. Call once at process end; no-op unless
/// `VERYL_WIDE_OP_PROFILE=1`.
pub fn dump_wide_op_profile() {
    if !wide_op_profile_on() {
        return;
    }
    let mut rows: Vec<(u64, &str)> = (0..N_WIDE_OPS)
        .map(|i| (WIDE_OP_COUNTS[i].load(Ordering::Relaxed), WIDE_OP_NAMES[i]))
        .filter(|(c, _)| *c > 0)
        .collect();
    rows.sort_unstable_by_key(|(c, _)| std::cmp::Reverse(*c));
    let total: u64 = rows.iter().map(|(c, _)| *c).sum();
    eprintln!("=== wide_op profile (per-op call counts; total={total}) ===");
    for (calls, name) in rows {
        let pct = if total > 0 {
            calls as f64 * 100.0 / total as f64
        } else {
            0.0
        };
        eprintln!("  wide_{name:<14} calls={calls:>13} ({pct:5.1}%)");
    }
}

/// Copy `src` into `dst` (`dst_nb` bytes), zero- or sign-extending from the
/// source's `pack_nb_width` info.  `src_info` packs (nb, width) in the low
/// 32 bits and the signed flag in bit 32.  Reads only words covered by the
/// source width, so a narrower operand never over-reads its allocation.
pub unsafe extern "C" fn wide_resize(dst: *mut u8, src: *const u8, src_info: u64, dst_nb: u32) {
    record(ProfOp::Resize);
    let (_, src_w) = unpack_nb_width(src_info as u32);
    let signed = (src_info >> 32) & 1 == 1;
    unsafe {
        if src_w == 0 {
            for i in 0..nw(dst_nb) {
                wr(dst, i, 0);
            }
            return;
        }
        let sign = if signed {
            (rd(src, (src_w as usize - 1) / 64) >> ((src_w as usize - 1) % 64)) & 1
        } else {
            0
        };
        for i in 0..nw(dst_nb) {
            wr(dst, i, sext_word(src, i, src_w, sign));
        }
    }
}

// ── Bitwise binary ops ─────────────────────────────────────────────

pub unsafe extern "C" fn wide_band(dst: *mut u8, a: *const u8, b: *const u8, nb: u32) {
    record(ProfOp::Band);
    unsafe {
        for i in 0..nw(nb) {
            wr(dst, i, rd(a, i) & rd(b, i));
        }
    }
}

pub unsafe extern "C" fn wide_bor(dst: *mut u8, a: *const u8, b: *const u8, nb: u32) {
    record(ProfOp::Bor);
    unsafe {
        for i in 0..nw(nb) {
            wr(dst, i, rd(a, i) | rd(b, i));
        }
    }
}

pub unsafe extern "C" fn wide_bxor(dst: *mut u8, a: *const u8, b: *const u8, nb: u32) {
    record(ProfOp::Bxor);
    unsafe {
        for i in 0..nw(nb) {
            wr(dst, i, rd(a, i) ^ rd(b, i));
        }
    }
}

pub unsafe extern "C" fn wide_bxor_not(dst: *mut u8, a: *const u8, b: *const u8, nb: u32) {
    record(ProfOp::BxorNot);
    unsafe {
        for i in 0..nw(nb) {
            wr(dst, i, !(rd(a, i) ^ rd(b, i)));
        }
    }
}

pub unsafe extern "C" fn wide_band_not(dst: *mut u8, a: *const u8, b: *const u8, nb: u32) {
    record(ProfOp::BandNot);
    unsafe {
        for i in 0..nw(nb) {
            wr(dst, i, rd(a, i) & !rd(b, i));
        }
    }
}

// ── Bitwise unary ops ───────────────────────────────────────────────

pub unsafe extern "C" fn wide_bnot(dst: *mut u8, a: *const u8, nb: u32) {
    record(ProfOp::Bnot);
    unsafe {
        for i in 0..nw(nb) {
            wr(dst, i, !rd(a, i));
        }
    }
}

// ── Arithmetic ──────────────────────────────────────────────────────

pub unsafe extern "C" fn wide_add(dst: *mut u8, a: *const u8, b: *const u8, nb: u32) {
    record(ProfOp::Add);
    unsafe {
        let mut carry = 0u64;
        for i in 0..nw(nb) {
            let (sum1, c1) = rd(a, i).overflowing_add(rd(b, i));
            let (sum2, c2) = sum1.overflowing_add(carry);
            wr(dst, i, sum2);
            carry = (c1 as u64) + (c2 as u64);
        }
    }
}

pub unsafe extern "C" fn wide_sub(dst: *mut u8, a: *const u8, b: *const u8, nb: u32) {
    record(ProfOp::Sub);
    unsafe {
        let mut borrow = 0u64;
        for i in 0..nw(nb) {
            let (diff1, b1) = rd(a, i).overflowing_sub(rd(b, i));
            let (diff2, b2) = diff1.overflowing_sub(borrow);
            wr(dst, i, diff2);
            borrow = (b1 as u64) + (b2 as u64);
        }
    }
}

pub unsafe extern "C" fn wide_mul(dst: *mut u8, a: *const u8, b: *const u8, nb: u32) {
    record(ProfOp::Mul);
    unsafe {
        let n = nw(nb);
        for i in 0..n {
            wr(dst, i, 0);
        }
        for i in 0..n {
            let ai = rd(a, i);
            if ai == 0 {
                continue;
            }
            let mut carry = 0u128;
            for j in 0..n {
                if i + j >= n {
                    break;
                }
                let prod = (ai as u128) * (rd(b, j) as u128) + (rd(dst, i + j) as u128) + carry;
                wr(dst, i + j, prod as u64);
                carry = prod >> 64;
            }
        }
    }
}

pub unsafe extern "C" fn wide_negate(dst: *mut u8, a: *const u8, nb: u32) {
    record(ProfOp::Negate);
    unsafe {
        let mut carry = 1u64;
        for i in 0..nw(nb) {
            let (sum, c) = (!rd(a, i)).overflowing_add(carry);
            wr(dst, i, sum);
            carry = c as u64;
        }
    }
}

// ── Memory ──────────────────────────────────────────────────────────

pub unsafe extern "C" fn wide_copy(dst: *mut u8, src: *const u8, nb: u32) {
    record(ProfOp::Copy);
    unsafe {
        for i in 0..nw(nb) {
            wr(dst, i, rd(src, i));
        }
    }
}

/// `dst[amount +: width] = src[0 +: width]` over the words the window
/// covers, dropping bits at or above `dst_width`.  `packed_width` carries
/// `width | dst_width << 32`; `log_and_flags` carries the write-log offset
/// of `dst`'s current slot in its low 32 bits and bit 32 = write `dst` in
/// place.  A null `log_buf` skips the log; without in place the merged
/// words reach the log alone (a packed FF's next value).
pub unsafe extern "C" fn wide_window_store(
    log_buf: *mut crate::ir::write_log::WriteLogBuffer,
    dst: *mut u8,
    src: *const u8,
    amount: u64,
    packed_width: u64,
    log_and_flags: u64,
) {
    record(ProfOp::WindowStore);
    let width = (packed_width & 0xffff_ffff) as usize;
    let dst_width = (packed_width >> 32) as usize;
    let in_place = (log_and_flags >> 32) & 1 == 1;
    let log_offset = (log_and_flags & 0xffff_ffff) as u32;
    let amount = amount as usize;
    if width == 0 || amount >= dst_width {
        return;
    }
    let width = width.min(dst_width - amount);
    let src_words = width.div_ceil(64);
    let w0 = amount / 64;
    let w1 = (amount + width - 1) / 64;
    let n = w1 - w0 + 1;
    // Runs per executed statement, and a window is a handful of words: only a
    // very wide one reaches the heap.
    let mut merged: smallvec::SmallVec<u64, 16> = smallvec::SmallVec::new();
    merged.resize(n, 0);
    unsafe {
        for (k, out) in merged.iter_mut().enumerate() {
            let word = w0 + k;
            let lo = (word * 64).max(amount);
            let hi = ((word + 1) * 64).min(amount + width);
            let shift = lo - word * 64;
            let cnt = hi - lo;
            let mask = if cnt >= 64 {
                u64::MAX
            } else {
                ((1u64 << cnt) - 1) << shift
            };
            let sbit = lo - amount;
            let (sw, sb) = (sbit / 64, sbit % 64);
            let s_lo = if sw < src_words { rd(src, sw) } else { 0 };
            let s_hi = if sw + 1 < src_words {
                rd(src, sw + 1)
            } else {
                0
            };
            let sv = if sb == 0 {
                s_lo
            } else {
                (s_lo >> sb) | (s_hi << (64 - sb))
            };
            let old = rd(dst as *const u8, word);
            *out = (old & !mask) | ((sv << shift) & mask);
        }
        if in_place {
            for (k, &v) in merged.iter().enumerate() {
                wr(dst, w0 + k, v);
            }
        }
        if !log_buf.is_null() {
            (*log_buf).push_wide_range(
                log_offset + (w0 * 8) as u32,
                merged.as_ptr() as *const u8,
                n * 8,
            );
        }
    }
}

/// Window store starting at `src_bit` in a source buffer covering that bit range.
#[allow(clippy::too_many_arguments)]
pub unsafe extern "C" fn wide_window_store_from(
    log_buf: *mut crate::ir::write_log::WriteLogBuffer,
    dst: *mut u8,
    src: *const u8,
    amount: u64,
    packed_width: u64,
    log_and_flags: u64,
    src_bit: u64,
) {
    record(ProfOp::WindowStore);
    let width = (packed_width & 0xffff_ffff) as usize;
    let dst_width = (packed_width >> 32) as usize;
    let in_place = (log_and_flags >> 32) & 1 == 1;
    let log_offset = (log_and_flags & 0xffff_ffff) as u32;
    let amount = amount as usize;
    if width == 0 || amount >= dst_width {
        return;
    }
    let width = width.min(dst_width - amount);
    let src_bit = src_bit as usize;
    let src_words = (src_bit + width).div_ceil(64);
    let dst_nb = crate::ir::native_bytes(dst_width);
    let w0 = amount / 64;
    let w1 = (amount + width - 1) / 64;
    let n = w1 - w0 + 1;
    // Runs per executed statement, and a window is a handful of words: only a
    // very wide one reaches the heap.
    let mut merged: smallvec::SmallVec<u64, 16> = smallvec::SmallVec::new();
    merged.resize(n, 0);
    unsafe {
        for (k, out) in merged.iter_mut().enumerate() {
            let word = w0 + k;
            let lo = (word * 64).max(amount);
            let hi = ((word + 1) * 64).min(amount + width);
            let shift = lo - word * 64;
            let cnt = hi - lo;
            let mask = if cnt >= 64 {
                u64::MAX
            } else {
                ((1u64 << cnt) - 1) << shift
            };
            let sbit = src_bit + lo - amount;
            let (sw, sb) = (sbit / 64, sbit % 64);
            let s_lo = if sw < src_words { rd(src, sw) } else { 0 };
            let s_hi = if sw + 1 < src_words {
                rd(src, sw + 1)
            } else {
                0
            };
            let sv = if sb == 0 {
                s_lo
            } else {
                (s_lo >> sb) | (s_hi << (64 - sb))
            };
            let old = select_word(dst, dst_nb, word);
            *out = (old & !mask) | ((sv << shift) & mask);
        }
        if in_place {
            for (k, &v) in merged.iter().enumerate() {
                let offset = (w0 + k) * 8;
                let bytes = (dst_nb - offset).min(8);
                std::ptr::copy_nonoverlapping(v.to_le_bytes().as_ptr(), dst.add(offset), bytes);
            }
        }
        if !log_buf.is_null() {
            // Match whole-element writes so commit preserves statement order.
            if dst_nb <= 16 {
                for (k, &value) in merged.iter().enumerate() {
                    crate::ir::write_log::write_log_grow_push_narrow(
                        log_buf,
                        log_offset + ((w0 + k) * 8) as u32,
                        value,
                        dst_nb.min(8) as u32,
                    );
                }
            } else {
                (*log_buf).push_wide_range(
                    log_offset + (w0 * 8) as u32,
                    merged.as_ptr() as *const u8,
                    (dst_nb - w0 * 8).min(n * 8),
                );
            }
        }
    }
}

unsafe fn select_word(src: *const u8, nb: usize, word: usize) -> u64 {
    let offset = word * 8;
    if offset >= nb {
        return 0;
    }
    let mut bytes = [0; 8];
    unsafe {
        std::ptr::copy_nonoverlapping(src.add(offset), bytes.as_mut_ptr(), (nb - offset).min(8));
    }
    u64::from_le_bytes(bytes)
}

/// Read a bounded source window into `dst[skip +: count]`, filling other bits.
/// `start + count <= source_width` and `skip + count <= window` when count is nonzero.
#[allow(clippy::too_many_arguments)]
pub unsafe extern "C" fn wide_window_read(
    dst: *mut u8,
    src: *const u8,
    source_width: u64,
    window: u64,
    start: u64,
    skip: u64,
    count: u64,
    fill: u64,
) {
    let (window, start, skip, count) = (
        window as usize,
        start as usize,
        skip as usize,
        count as usize,
    );
    let nb = crate::ir::native_bytes(window);
    let src_nb = crate::ir::native_bytes(source_width as usize);
    let mask = |bits: usize| {
        if bits >= 64 {
            u64::MAX
        } else {
            (1u64 << bits) - 1
        }
    };
    unsafe {
        for word in 0..window.div_ceil(64) {
            let out = word * 64;
            let lo = out.max(skip);
            let hi = (out + 64).min(skip + count).min(window);
            let mut value = fill & mask((window - out).min(64));
            if lo < hi {
                let bit = start + lo - skip;
                let shift = bit % 64;
                let low = select_word(src, src_nb, bit / 64);
                let selected = if shift == 0 {
                    low
                } else {
                    (low >> shift) | (select_word(src, src_nb, bit / 64 + 1) << (64 - shift))
                };
                let valid = mask(hi - lo) << (lo - out);
                value = (value & !valid) | ((selected << (lo - out)) & valid);
            }
            std::ptr::copy_nonoverlapping(
                value.to_le_bytes().as_ptr(),
                dst.add(out / 8),
                (nb - out / 8).min(8),
            );
        }
    }
}

// ── Comparisons ─────────────────────────────────────────────────────

pub unsafe extern "C" fn wide_eq(a: *const u8, b: *const u8, nb: u32) -> i64 {
    record(ProfOp::Eq);
    unsafe {
        for i in 0..nw(nb) {
            if rd(a, i) != rd(b, i) {
                return 0;
            }
        }
        1
    }
}

pub unsafe extern "C" fn wide_ne(a: *const u8, b: *const u8, nb: u32) -> i64 {
    record(ProfOp::Ne);
    unsafe {
        for i in 0..nw(nb) {
            if rd(a, i) != rd(b, i) {
                return 1;
            }
        }
        0
    }
}

/// Unsigned compare: returns -1 if a < b, 0 if a == b, 1 if a > b.
pub unsafe extern "C" fn wide_ucmp(a: *const u8, b: *const u8, nb: u32) -> i64 {
    record(ProfOp::Ucmp);
    unsafe {
        for i in (0..nw(nb)).rev() {
            let ai = rd(a, i);
            let bi = rd(b, i);
            if ai < bi {
                return -1;
            }
            if ai > bi {
                return 1;
            }
        }
        0
    }
}

/// Signed compare using the sign bit at position (width-1).
pub unsafe extern "C" fn wide_scmp(a: *const u8, b: *const u8, packed_nb_width: u32) -> i64 {
    record(ProfOp::Scmp);
    let (nb, width) = unpack_nb_width(packed_nb_width);
    if width == 0 || nb == 0 {
        return 0;
    }
    unsafe {
        let sign_word = (width as usize - 1) / 64;
        let sign_bit = (width as usize - 1) % 64;
        let a_sign = (rd(a, sign_word) >> sign_bit) & 1;
        let b_sign = (rd(b, sign_word) >> sign_bit) & 1;
        if a_sign != b_sign {
            return if a_sign == 1 { -1 } else { 1 };
        }
        wide_ucmp(a, b, nb)
    }
}

/// Sign-extended `i`-th 64-bit word of a `width`-bit value stored zero-padded in
/// its buffer. Words at/above `width` read as all-sign; the word straddling the
/// sign bit gets its high bits filled with `sign`. OOB-safe: never reads a word
/// whose lowest bit is at/above `width`.
#[inline]
unsafe fn sext_word(ptr: *const u8, i: usize, width: u32, sign: u64) -> u64 {
    let bits_below = i * 64;
    if bits_below >= width as usize {
        return if sign == 1 { u64::MAX } else { 0 };
    }
    let raw = unsafe { rd(ptr, i) };
    let top = width as usize - bits_below;
    if top >= 64 {
        return raw;
    }
    let mask = (1u64 << top) - 1;
    (raw & mask) | (if sign == 1 { !mask } else { 0 })
}

/// Signed compare of two operands that share a buffer size but may have
/// different value widths. `a_packed`/`b_packed` each carry `(buffer-nb, value
/// width)`; each operand is sign-extended from its OWN width, so a negative
/// narrower operand compares correctly (a single common width mislocates its
/// sign). Reads only within each operand's own buffer (OOB-safe).
pub unsafe extern "C" fn wide_scmp_asym(
    a: *const u8,
    b: *const u8,
    a_packed: u32,
    b_packed: u32,
) -> i64 {
    record(ProfOp::ScmpAsym);
    let (a_nb, a_w) = unpack_nb_width(a_packed);
    let (b_nb, b_w) = unpack_nb_width(b_packed);
    if a_w == 0 || b_w == 0 || a_nb == 0 || b_nb == 0 {
        return 0;
    }
    unsafe {
        let a_sign = (rd(a, (a_w as usize - 1) / 64) >> ((a_w as usize - 1) % 64)) & 1;
        let b_sign = (rd(b, (b_w as usize - 1) / 64) >> ((b_w as usize - 1) % 64)) & 1;
        if a_sign != b_sign {
            return if a_sign == 1 { -1 } else { 1 };
        }
        // Same sign: compare sign-extended words from the MSW down (same-sign
        // two's complement keeps its order under an unsigned word comparison).
        let words = nw(a_nb).max(nw(b_nb));
        for i in (0..words).rev() {
            let av = sext_word(a, i, a_w, a_sign);
            let bv = sext_word(b, i, b_w, b_sign);
            if av < bv {
                return -1;
            }
            if av > bv {
                return 1;
            }
        }
        0
    }
}

// ── Shifts ───────────────────────────────────────────────────────────

pub unsafe extern "C" fn wide_shl(dst: *mut u8, a: *const u8, amount: u64, nb: u32) {
    record(ProfOp::Shl);
    unsafe {
        let n = nw(nb);
        let word_shift = (amount / 64) as usize;
        let bit_shift = (amount % 64) as u32;

        if word_shift >= n {
            for i in 0..n {
                wr(dst, i, 0);
            }
            return;
        }

        for i in (0..n).rev() {
            let src_idx = i as isize - word_shift as isize;
            let lo = if src_idx >= 0 {
                rd(a, src_idx as usize)
            } else {
                0
            };
            let hi = if src_idx > 0 {
                rd(a, src_idx as usize - 1)
            } else {
                0
            };
            wr(
                dst,
                i,
                if bit_shift == 0 {
                    lo
                } else {
                    (lo << bit_shift) | (hi >> (64 - bit_shift))
                },
            );
        }
    }
}

pub unsafe extern "C" fn wide_lshr(dst: *mut u8, a: *const u8, amount: u64, nb: u32) {
    record(ProfOp::Lshr);
    unsafe {
        let n = nw(nb);
        let word_shift = (amount / 64) as usize;
        let bit_shift = (amount % 64) as u32;

        if word_shift >= n {
            for i in 0..n {
                wr(dst, i, 0);
            }
            return;
        }

        for i in 0..n {
            let src_idx = i + word_shift;
            let lo = if src_idx < n { rd(a, src_idx) } else { 0 };
            let hi = if src_idx + 1 < n {
                rd(a, src_idx + 1)
            } else {
                0
            };
            wr(
                dst,
                i,
                if bit_shift == 0 {
                    lo
                } else {
                    (lo >> bit_shift) | (hi << (64 - bit_shift))
                },
            );
        }
    }
}

/// Arithmetic shift right: fills with sign bit at position (width-1).
pub unsafe extern "C" fn wide_ashr(dst: *mut u8, a: *const u8, amount: u64, packed_nb_width: u32) {
    record(ProfOp::Ashr);
    let (nb, width) = unpack_nb_width(packed_nb_width);
    if nb == 0 || width == 0 {
        return;
    }
    unsafe {
        let n = nw(nb);
        let sign_word = (width as usize - 1) / 64;
        let sign_bit = (width as usize - 1) % 64;
        let sign = (rd(a, sign_word) >> sign_bit) & 1;

        wide_lshr(dst, a, amount, nb);

        if sign == 1 && amount > 0 {
            let fill_start = if amount >= width as u64 {
                0
            } else {
                (width as u64 - amount) as usize
            };
            for bit_pos in fill_start..width as usize {
                let word = bit_pos / 64;
                let bit = bit_pos % 64;
                if word < n {
                    wr(dst, word, rd(dst as *const u8, word) | (1u64 << bit));
                }
            }
        }
    }
}

// ── Reductions ───────────────────────────────────────────────────────

pub unsafe extern "C" fn wide_is_nonzero(a: *const u8, nb: u32) -> i64 {
    record(ProfOp::IsNonzero);
    unsafe {
        for i in 0..nw(nb) {
            if rd(a, i) != 0 {
                return 1;
            }
        }
        0
    }
}

/// Check if all bits in [0..width) are set.
pub unsafe extern "C" fn wide_is_all_ones(a: *const u8, packed_nb_width: u32) -> i64 {
    record(ProfOp::IsAllOnes);
    let (_nb, width) = unpack_nb_width(packed_nb_width);
    if width == 0 {
        return 1;
    }
    unsafe {
        let full_words = width as usize / 64;
        let remaining = width as usize % 64;
        for i in 0..full_words {
            if rd(a, i) != u64::MAX {
                return 0;
            }
        }
        if remaining > 0 {
            let mask = (1u64 << remaining) - 1;
            if (rd(a, full_words) & mask) != mask {
                return 0;
            }
        }
        1
    }
}

/// Parity of popcount (reduction XOR): returns 0 or 1.
pub unsafe extern "C" fn wide_popcnt_parity(a: *const u8, nb: u32) -> i64 {
    record(ProfOp::PopcntParity);
    unsafe {
        let mut total = 0u32;
        for i in 0..nw(nb) {
            total ^= rd(a, i).count_ones();
        }
        (total & 1) as i64
    }
}

/// Apply a width mask: clear bits >= width in dst.
pub unsafe extern "C" fn wide_apply_mask(dst: *mut u8, _unused: *const u8, packed_nb_width: u32) {
    record(ProfOp::ApplyMask);
    let (nb, width) = unpack_nb_width(packed_nb_width);
    if width == 0 || nb == 0 {
        return;
    }
    unsafe {
        let n = nw(nb);
        let full_words = width as usize / 64;
        let remaining = width as usize % 64;
        if remaining > 0 && full_words < n {
            let mask = (1u64 << remaining) - 1;
            wr(dst, full_words, rd(dst as *const u8, full_words) & mask);
        }
        for i in (full_words + if remaining > 0 { 1 } else { 0 })..n {
            wr(dst, i, 0);
        }
    }
}

/// Fill dst with all-ones for width bits, zero above.
pub unsafe extern "C" fn wide_fill_ones(dst: *mut u8, _unused: *const u8, packed_nb_width: u32) {
    record(ProfOp::FillOnes);
    let (nb, width) = unpack_nb_width(packed_nb_width);
    if nb == 0 {
        return;
    }
    unsafe {
        let n = nw(nb);
        let full_words = width as usize / 64;
        let remaining = width as usize % 64;
        for i in 0..full_words.min(n) {
            wr(dst, i, u64::MAX);
        }
        if remaining > 0 && full_words < n {
            wr(dst, full_words, (1u64 << remaining) - 1);
        }
        for i in (full_words + if remaining > 0 { 1 } else { 0 })..n {
            wr(dst, i, 0);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_buf(words: &[u64]) -> Vec<u8> {
        let mut buf = vec![0u8; words.len() * 8];
        for (i, &w) in words.iter().enumerate() {
            buf[i * 8..(i + 1) * 8].copy_from_slice(&w.to_le_bytes());
        }
        buf
    }

    fn read_words(buf: &[u8]) -> Vec<u64> {
        buf.chunks(8)
            .map(|c| u64::from_le_bytes(c.try_into().unwrap()))
            .collect()
    }

    #[test]
    fn test_wide_add() {
        let a = make_buf(&[u64::MAX, u64::MAX, 0, 0]);
        let b = make_buf(&[1, 0, 0, 0]);
        let mut dst = make_buf(&[0, 0, 0, 0]);
        unsafe { wide_add(dst.as_mut_ptr(), a.as_ptr(), b.as_ptr(), 32) };
        assert_eq!(read_words(&dst), vec![0, 0, 1, 0]);
    }

    #[test]
    fn test_wide_sub() {
        let a = make_buf(&[0, 0, 1, 0]);
        let b = make_buf(&[1, 0, 0, 0]);
        let mut dst = make_buf(&[0, 0, 0, 0]);
        unsafe { wide_sub(dst.as_mut_ptr(), a.as_ptr(), b.as_ptr(), 32) };
        assert_eq!(read_words(&dst), vec![u64::MAX, u64::MAX, 0, 0]);
    }

    #[test]
    fn test_wide_mul() {
        let a = make_buf(&[3, 0, 0, 0]);
        let b = make_buf(&[5, 0, 0, 0]);
        let mut dst = make_buf(&[0, 0, 0, 0]);
        unsafe { wide_mul(dst.as_mut_ptr(), a.as_ptr(), b.as_ptr(), 32) };
        assert_eq!(read_words(&dst), vec![15, 0, 0, 0]);
    }

    #[test]
    fn test_wide_shl() {
        let a = make_buf(&[1, 0, 0, 0]);
        let mut dst = make_buf(&[0, 0, 0, 0]);
        unsafe { wide_shl(dst.as_mut_ptr(), a.as_ptr(), 65, 32) };
        assert_eq!(read_words(&dst), vec![0, 2, 0, 0]);
    }

    #[test]
    fn test_wide_lshr() {
        let a = make_buf(&[0, 2, 0, 0]);
        let mut dst = make_buf(&[0, 0, 0, 0]);
        unsafe { wide_lshr(dst.as_mut_ptr(), a.as_ptr(), 65, 32) };
        assert_eq!(read_words(&dst), vec![1, 0, 0, 0]);
    }

    #[test]
    fn test_wide_ucmp() {
        let a = make_buf(&[0, 0, 1, 0]);
        let b = make_buf(&[u64::MAX, u64::MAX, 0, 0]);
        assert_eq!(unsafe { wide_ucmp(a.as_ptr(), b.as_ptr(), 32) }, 1);
        assert_eq!(unsafe { wide_ucmp(b.as_ptr(), a.as_ptr(), 32) }, -1);
        assert_eq!(unsafe { wide_ucmp(a.as_ptr(), a.as_ptr(), 32) }, 0);
    }

    #[test]
    fn test_wide_negate() {
        let a = make_buf(&[1, 0, 0, 0]);
        let mut dst = make_buf(&[0, 0, 0, 0]);
        unsafe { wide_negate(dst.as_mut_ptr(), a.as_ptr(), 32) };
        assert_eq!(
            read_words(&dst),
            vec![u64::MAX, u64::MAX, u64::MAX, u64::MAX]
        );
    }

    #[test]
    fn test_wide_popcnt_parity() {
        let a = make_buf(&[0b111, 0, 0, 0]);
        assert_eq!(unsafe { wide_popcnt_parity(a.as_ptr(), 32) }, 1);
        let b = make_buf(&[0b11, 0, 0, 0]);
        assert_eq!(unsafe { wide_popcnt_parity(b.as_ptr(), 32) }, 0);
    }

    #[test]
    fn test_unaligned_access() {
        let mut buf = vec![0u8; 36]; // 32 + 4 padding
        let ptr = unsafe { buf.as_mut_ptr().add(4) }; // 4-byte aligned, not 8
        unsafe { wide_add(ptr, ptr as *const u8, ptr as *const u8, 32) };
    }

    // These helpers gained a new caller via the AOT-C `veryl_wideops` table;
    // unit-test the ones with non-trivial boundary logic directly so a helper
    // bug is isolated from an emit bug.

    #[test]
    fn test_wide_apply_mask() {
        // width=130: keep bits [0,130), clear the rest.  nb=24 (3 words).
        let mut dst = make_buf(&[u64::MAX, u64::MAX, u64::MAX]);
        let packed = pack_nb_width(24, 130);
        unsafe { wide_apply_mask(dst.as_mut_ptr(), std::ptr::null(), packed) };
        // word 2 keeps low 2 bits (130 - 128), words 0/1 full.
        assert_eq!(read_words(&dst), vec![u64::MAX, u64::MAX, 0b11]);
    }

    #[test]
    fn test_wide_fill_ones() {
        // width=130 over nb=24: words 0/1 all-ones, word 2 low 2 bits.
        let mut dst = make_buf(&[0, 0, 0]);
        unsafe { wide_fill_ones(dst.as_mut_ptr(), std::ptr::null(), pack_nb_width(24, 130)) };
        assert_eq!(read_words(&dst), vec![u64::MAX, u64::MAX, 0b11]);
    }

    #[test]
    fn test_wide_is_all_ones() {
        // width=130 → nb=24 (3 words): bits [0,130) = words 0,1 full + word 2
        // low 2 bits.
        let all = make_buf(&[u64::MAX, u64::MAX, 0b11]);
        assert_eq!(
            unsafe { wide_is_all_ones(all.as_ptr(), pack_nb_width(24, 130)) },
            1
        );
        let not_all = make_buf(&[u64::MAX, u64::MAX, 0b01]);
        assert_eq!(
            unsafe { wide_is_all_ones(not_all.as_ptr(), pack_nb_width(24, 130)) },
            0
        );
    }

    #[test]
    fn test_wide_ashr_sign_fill() {
        // width=130, value = sign bit (bit 129) set only → arithmetic >>1 must
        // fill bit 129 back (sign) plus shift, giving bits 128 and 129 set.
        let a = make_buf(&[0, 0, 0b10]); // bit 129
        let mut dst = make_buf(&[0, 0, 0]);
        unsafe { wide_ashr(dst.as_mut_ptr(), a.as_ptr(), 1, pack_nb_width(24, 130)) };
        // >>1 moves bit129→128; sign fill sets bit129 again.
        assert_eq!(read_words(&dst), vec![0, 0, 0b11]);

        // Non-negative (sign bit clear) → plain logical shift, no fill.
        let p = make_buf(&[0b100, 0, 0]);
        let mut d2 = make_buf(&[0, 0, 0]);
        unsafe { wide_ashr(d2.as_mut_ptr(), p.as_ptr(), 1, pack_nb_width(24, 130)) };
        assert_eq!(read_words(&d2), vec![0b10, 0, 0]);
    }

    #[test]
    fn test_wide_scmp_signed() {
        // width=130: a has sign bit (129) set (negative), b is small positive.
        let a = make_buf(&[1, 0, 0b10]); // negative
        let b = make_buf(&[5, 0, 0]); // positive
        let packed = pack_nb_width(24, 130);
        assert_eq!(unsafe { wide_scmp(a.as_ptr(), b.as_ptr(), packed) }, -1);
        assert_eq!(unsafe { wide_scmp(b.as_ptr(), a.as_ptr(), packed) }, 1);
        assert_eq!(unsafe { wide_scmp(a.as_ptr(), a.as_ptr(), packed) }, 0);
    }

    #[test]
    fn test_wide_xnor_and_band_not() {
        let a = make_buf(&[0b1010, 0]);
        let b = make_buf(&[0b1100, 0]);
        let mut dst = make_buf(&[0, 0]);
        unsafe { wide_bxor_not(dst.as_mut_ptr(), a.as_ptr(), b.as_ptr(), 16) };
        // ~(a^b): a^b = 0b0110 → ~ = ...11111001 (all high bits set).
        assert_eq!(read_words(&dst), vec![!0b0110u64, u64::MAX]);
        let mut d2 = make_buf(&[0, 0]);
        unsafe { wide_band_not(d2.as_mut_ptr(), a.as_ptr(), b.as_ptr(), 16) };
        // a & ~b = 0b1010 & ~0b1100 = 0b0010.
        assert_eq!(read_words(&d2), vec![0b0010, 0]);
    }
}
