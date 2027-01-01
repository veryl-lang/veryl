//! The wide (>128-bit) operation compiled code makes a call for.
//!
//! Values are little-endian u64 chunks at any alignment: the variable layout
//! gives slots none.

#[inline]
fn nw(nb: u32) -> usize {
    nb as usize / 8
}

#[inline]
unsafe fn rd(ptr: *const u8, i: usize) -> u64 {
    unsafe { (ptr.add(i * 8) as *const u64).read_unaligned() }
}

#[inline]
unsafe fn wr(ptr: *mut u8, i: usize, v: u64) {
    unsafe { (ptr.add(i * 8) as *mut u64).write_unaligned(v) }
}

crate::helper::helper_fn! {
/// `dst = a * b` on `nb` bytes, a multiple of 8.
///
/// # Safety
/// `a` and `b` must be valid for reads of `nb` bytes, and `dst`, which
/// overlaps neither, for writes.
pub unsafe fn wide_mul(dst: *mut u8, a: *const u8, b: *const u8, nb: u32) {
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
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wide_mul_carries_across_words_and_drops_what_overflows() {
        let bytes = |v: [u64; 3]| v.map(u64::to_le_bytes).concat();
        for (a, b, want) in [
            ([3, 0, 0], [5, 0, 0], [15, 0, 0]),
            ([u64::MAX, 0, 0], [u64::MAX, 0, 0], [1, u64::MAX - 1, 0]),
            ([0, 0, 2], [3, 7, 0], [0, 0, 6]),
        ] {
            // One byte in, so nothing is aligned.
            let (mut x, mut y, mut dst) = (vec![0], vec![0], vec![0; 25]);
            x.extend(bytes(a));
            y.extend(bytes(b));
            unsafe { wide_mul(dst[1..].as_mut_ptr(), x[1..].as_ptr(), y[1..].as_ptr(), 24) };
            assert_eq!(dst[1..], bytes(want));
        }
    }
}
