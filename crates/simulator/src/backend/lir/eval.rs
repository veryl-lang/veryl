//! Arithmetic on values held as little-endian 64-bit words, normalized to
//! their width (the bits at and above the width are zero). Constant folding
//! and the reference interpreter share it.

pub fn nw(w: u32) -> usize {
    (w as usize).div_ceil(64).max(1)
}

pub fn top_mask(w: u32) -> u64 {
    match w % 64 {
        0 => !0,
        r => (1u64 << r) - 1,
    }
}

pub fn norm(mut v: Vec<u64>, w: u32) -> Vec<u64> {
    v.resize(nw(w), 0);
    let n = v.len();
    v[n - 1] &= top_mask(w);
    v
}

pub fn zero(w: u32) -> Vec<u64> {
    vec![0; nw(w)]
}

pub fn ones(w: u32) -> Vec<u64> {
    norm(vec![!0; nw(w)], w)
}

pub fn is_zero(v: &[u64]) -> bool {
    v.iter().all(|&x| x == 0)
}

pub fn bit(v: &[u64], i: u32) -> bool {
    v.get(i as usize / 64)
        .is_some_and(|x| x >> (i % 64) & 1 == 1)
}

/// The 64 bits of `v` from bit `start` up; bits outside `v` read as zero.
pub fn window(v: &[u64], start: i64) -> u64 {
    if start <= -64 {
        return 0;
    }
    if start < 0 {
        return v[0] << (-start);
    }
    let k = (start / 64) as usize;
    let s = start % 64;
    let lo = v.get(k).copied().unwrap_or(0);
    if s == 0 {
        return lo;
    }
    let hi = v.get(k + 1).copied().unwrap_or(0);
    (lo >> s) | (hi << (64 - s))
}

/// A mask of the bits `[a, b)` that fall in word `j`.
pub fn range_mask(j: usize, a: u32, b: u32) -> u64 {
    let wlo = j as u64 * 64;
    let lo = (a as u64).max(wlo);
    let hi = (b as u64).min(wlo + 64);
    if lo >= hi {
        return 0;
    }
    let n = hi - lo;
    let m = if n == 64 { !0 } else { (1u64 << n) - 1 };
    m << (lo - wlo)
}

pub fn extract(v: &[u64], lo: u32, w: u32) -> Vec<u64> {
    let r = (0..nw(w))
        .map(|j| window(v, lo as i64 + 64 * j as i64))
        .collect();
    norm(r, w)
}

pub fn insert(b: &[u64], lo: u32, x: &[u64], xw: u32) -> Vec<u64> {
    let mut r = b.to_vec();
    for (j, word) in r.iter_mut().enumerate() {
        let m = range_mask(j, lo, lo + xw);
        if m != 0 {
            let piece = window(x, 64 * j as i64 - lo as i64);
            *word = (*word & !m) | (piece & m);
        }
    }
    r
}

pub fn zext(v: &[u64], w: u32) -> Vec<u64> {
    norm(v.to_vec(), w)
}

pub fn sext(v: &[u64], vw: u32, w: u32) -> Vec<u64> {
    if !bit(v, vw - 1) {
        return zext(v, w);
    }
    let mut r = v.to_vec();
    r.resize(nw(w), !0);
    let k = nw(vw) - 1;
    r[k] |= !top_mask(vw);
    norm(r, w)
}

pub fn concat(h: &[u64], l: &[u64], lw: u32, w: u32) -> Vec<u64> {
    insert(&zext(l, w), lw, h, w - lw)
}

pub fn not(v: &[u64], w: u32) -> Vec<u64> {
    norm(v.iter().map(|x| !x).collect(), w)
}

pub fn and(a: &[u64], b: &[u64]) -> Vec<u64> {
    a.iter().zip(b).map(|(x, y)| x & y).collect()
}

pub fn or(a: &[u64], b: &[u64]) -> Vec<u64> {
    a.iter().zip(b).map(|(x, y)| x | y).collect()
}

pub fn xor(a: &[u64], b: &[u64]) -> Vec<u64> {
    a.iter().zip(b).map(|(x, y)| x ^ y).collect()
}

pub fn add(a: &[u64], b: &[u64], w: u32) -> Vec<u64> {
    let mut c = 0u64;
    let r = a
        .iter()
        .zip(b)
        .map(|(&x, &y)| {
            let (s, c1) = x.overflowing_add(y);
            let (s, c2) = s.overflowing_add(c);
            c = (c1 | c2) as u64;
            s
        })
        .collect();
    norm(r, w)
}

pub fn sub(a: &[u64], b: &[u64], w: u32) -> Vec<u64> {
    add(a, &add(&not(b, w), &one(w), w), w)
}

pub fn one(w: u32) -> Vec<u64> {
    let mut r = zero(w);
    r[0] = 1;
    r
}

pub fn mul(a: &[u64], b: &[u64], w: u32) -> Vec<u64> {
    let n = nw(w);
    let mut r = vec![0u64; n];
    for i in 0..n {
        let mut carry = 0u128;
        for j in 0..n - i {
            let t = r[i + j] as u128 + a[i] as u128 * b[j] as u128 + carry;
            r[i + j] = t as u64;
            carry = t >> 64;
        }
    }
    norm(r, w)
}

/// A shift amount: the value, saturated to `u64::MAX`.
pub fn amount(v: &[u64]) -> u64 {
    if v[1..].iter().any(|&x| x != 0) {
        u64::MAX
    } else {
        v[0]
    }
}

pub fn shl(v: &[u64], w: u32, amt: u64) -> Vec<u64> {
    if amt >= w as u64 {
        return zero(w);
    }
    let a = amt as u32;
    insert(&zero(w), a, &extract(v, 0, w - a), w - a)
}

pub fn lshr(v: &[u64], w: u32, amt: u64) -> Vec<u64> {
    if amt >= w as u64 {
        return zero(w);
    }
    let a = amt as u32;
    zext(&extract(v, a, w - a), w)
}

pub fn ashr(v: &[u64], w: u32, amt: u64) -> Vec<u64> {
    if !bit(v, w - 1) {
        return lshr(v, w, amt);
    }
    if amt >= w as u64 {
        return ones(w);
    }
    let a = amt as u32;
    sext(&extract(v, a, w - a), w - a, w)
}

pub fn ult(a: &[u64], b: &[u64]) -> bool {
    for (x, y) in a.iter().zip(b).rev() {
        if x != y {
            return x < y;
        }
    }
    false
}

pub fn slt(a: &[u64], b: &[u64], w: u32) -> bool {
    match (bit(a, w - 1), bit(b, w - 1)) {
        (true, false) => true,
        (false, true) => false,
        _ => ult(a, b),
    }
}

pub fn from_bool(b: bool) -> Vec<u64> {
    vec![b as u64]
}

/// `Op::Udiv` and the like on 64-bit values.
pub extern "C" fn udiv64(a: u64, b: u64, _: u32) -> u64 {
    a.checked_div(b).unwrap_or(0)
}

pub extern "C" fn urem64(a: u64, b: u64, _: u32) -> u64 {
    a.checked_rem(b).unwrap_or(0)
}

pub extern "C" fn sdiv64(a: u64, b: u64, _: u32) -> u64 {
    if b == 0 {
        return 0;
    }
    (a as i64).wrapping_div(b as i64) as u64
}

pub extern "C" fn srem64(a: u64, b: u64, _: u32) -> u64 {
    if b == 0 {
        return 0;
    }
    (a as i64).wrapping_rem(b as i64) as u64
}

/// `a` times itself `b` times, modulo 2^64.
pub extern "C" fn pow64(mut a: u64, mut b: u64, _: u32) -> u64 {
    let mut r = 1u64;
    while b != 0 {
        if b & 1 != 0 {
            r = r.wrapping_mul(a);
        }
        a = a.wrapping_mul(a);
        b >>= 1;
    }
    r
}

pub fn pow(a: &[u64], b: &[u64], w: u32) -> Vec<u64> {
    norm(vec![pow64(a[0], b[0], 0)], w)
}

pub fn udiv(a: &[u64], b: &[u64]) -> Vec<u64> {
    vec![udiv64(a[0], b[0], 0)]
}

pub fn urem(a: &[u64], b: &[u64]) -> Vec<u64> {
    vec![urem64(a[0], b[0], 0)]
}

pub fn sdiv(a: &[u64], b: &[u64], w: u32) -> Vec<u64> {
    let (a, b) = (sext(a, w, 64)[0], sext(b, w, 64)[0]);
    norm(vec![sdiv64(a, b, 0)], w)
}

pub fn srem(a: &[u64], b: &[u64], w: u32) -> Vec<u64> {
    let (a, b) = (sext(a, w, 64)[0], sext(b, w, 64)[0]);
    norm(vec![srem64(a, b, 0)], w)
}
