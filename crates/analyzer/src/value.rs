use crate::ir::{Shape, Type, TypeKind};
use crate::{BigInt, BigUint, HashMap, Sign};
use num_traits::{Num, One, ToPrimitive, Zero, one, zero};
use serde::{Deserialize, Serialize};
use std::borrow::Cow;
use std::cell::LazyCell;
use std::{fmt, str};
use veryl_parser::veryl_grammar_trait as syntax_tree;

/// Strip surrounding quotes and process escape sequences in a string literal.
fn unescape_string_literal(s: &str) -> Vec<u8> {
    let inner = if s.starts_with('"') && s.ends_with('"') && s.len() >= 2 {
        &s[1..s.len() - 1]
    } else {
        s
    };
    let mut bytes = Vec::new();
    let mut chars = inner.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some('n') => bytes.push(0x0a),
                Some('t') => bytes.push(0x09),
                Some('r') => bytes.push(0x0d),
                Some('b') => bytes.push(0x08),
                Some('f') => bytes.push(0x0c),
                Some('\\') => bytes.push(b'\\'),
                Some('"') => bytes.push(b'"'),
                Some('/') => bytes.push(b'/'),
                Some('u') => {
                    let hex: String = chars.by_ref().take(4).collect();
                    if hex.len() == 4
                        && let Ok(code) = u32::from_str_radix(&hex, 16)
                        && let Some(ch) = char::from_u32(code)
                    {
                        let mut buf = [0u8; 4];
                        let encoded = ch.encode_utf8(&mut buf);
                        bytes.extend_from_slice(encoded.as_bytes());
                    } else {
                        // Invalid \uXXXX sequence: preserve as-is
                        bytes.extend_from_slice(b"\\u");
                        bytes.extend_from_slice(hex.as_bytes());
                    }
                }
                Some(other) => {
                    bytes.push(b'\\');
                    let mut buf = [0u8; 4];
                    let encoded = other.encode_utf8(&mut buf);
                    bytes.extend_from_slice(encoded.as_bytes());
                }
                None => bytes.push(b'\\'),
            }
        } else {
            let mut buf = [0u8; 4];
            let encoded = c.encode_utf8(&mut buf);
            bytes.extend_from_slice(encoded.as_bytes());
        }
    }
    bytes
}

pub fn unescape_string_literal_to_string(s: &str) -> String {
    String::from_utf8_lossy(&unescape_string_literal(s)).into_owned()
}

/// Convert a string literal (with surrounding quotes) to a byte-packed Value.
/// e.g. "abc" → payload=0x616263, width=24, signed=false
pub fn string_to_byte_value(s: &str) -> Value {
    let bytes = unescape_string_literal(s);
    let width = bytes.len() * 8;
    if width == 0 {
        return Value::new(0, 0, false);
    }
    if bytes.len() <= 8 {
        let mut payload: u64 = 0;
        for &b in &bytes {
            payload = (payload << 8) | (b as u64);
        }
        Value::new(payload, width, false)
    } else {
        let mut big = BigUint::zero();
        for &b in &bytes {
            big = (big << 8) | BigUint::from(b as u64);
        }
        Value::new_biguint(big, width, false)
    }
}

/// The value's bytes, most significant first, zero-filled above its width.
fn byte_value_bytes(value: &Value, num_bytes: usize) -> Vec<u8> {
    let mut bytes = vec![0u8; num_bytes];
    match value {
        Value::U64(v) => {
            let mut payload = v.payload;
            for i in (0..num_bytes).rev() {
                bytes[i] = (payload & 0xff) as u8;
                payload >>= 8;
            }
        }
        Value::BigUint(v) => {
            let mut big = v.payload().clone();
            let mask = BigUint::from(0xffu64);
            for i in (0..num_bytes).rev() {
                bytes[i] = (&big & &mask).to_u64().unwrap_or(0) as u8;
                big >>= 8;
            }
        }
    }
    bytes
}

/// Convert a byte-packed Value back to a String (inverse of string_to_byte_value).
pub fn byte_value_to_string(value: &Value) -> Option<String> {
    let width = value.width();
    if width == 0 {
        return Some(String::new());
    }
    if !width.is_multiple_of(8) {
        return None;
    }
    String::from_utf8(byte_value_bytes(value, width / 8)).ok()
}

/// Text for a `%s` argument. Unlike `byte_value_to_string` this always
/// renders characters: a width that is not a whole number of bytes is
/// zero-extended to one, and bytes that are not valid UTF-8 are replaced.
/// Leading NUL bytes are the zero padding of text shorter than its storage
/// (a `string` variable sized for its longest value), so they are skipped.
pub fn byte_value_to_string_lossy(value: &Value) -> String {
    let num_bytes = value.width().div_ceil(8);
    let bytes = byte_value_bytes(value, num_bytes);
    let start = bytes.iter().position(|x| *x != 0).unwrap_or(bytes.len());
    String::from_utf8_lossy(&bytes[start..]).into_owned()
}

/// The low 64 bits of a BigUint; `to_u64` is `None` once a higher bit is set.
fn biguint_low_u64(v: &BigUint) -> u64 {
    v.iter_u64_digits().next().unwrap_or(0)
}

/// Convert a BigUint to u128. Returns the low 128 bits.
pub fn biguint_to_u128(v: &BigUint) -> u128 {
    let digits = v.to_u64_digits();
    match digits.len() {
        0 => 0,
        1 => digits[0] as u128,
        _ => (digits[0] as u128) | ((digits[1] as u128) << 64),
    }
}

/// Convert a u128 to BigUint.
pub fn u128_to_biguint(v: u128) -> BigUint {
    let lo = v as u64;
    let hi = (v >> 64) as u64;
    if hi == 0 {
        BigUint::from(lo)
    } else {
        BigUint::from(lo) | (BigUint::from(hi) << 64)
    }
}

/// Write a BigUint as little-endian bytes into `buf`, zero-filling unused bytes.
pub fn biguint_to_le_bytes(v: &BigUint, buf: &mut [u8]) {
    buf.fill(0);
    let digits = v.to_u64_digits();
    for (i, &d) in digits.iter().enumerate() {
        let offset = i * 8;
        if offset + 8 <= buf.len() {
            buf[offset..offset + 8].copy_from_slice(&d.to_le_bytes());
        }
    }
}

/// Construct a BigUint from a little-endian byte buffer.
pub fn biguint_from_le_bytes(buf: &[u8]) -> BigUint {
    // Read u32 chunks for BigUint::from_slice (which expects native-endian u32s)
    let n_u32 = buf.len() / 4;
    let mut digits = Vec::with_capacity(n_u32);
    for i in 0..n_u32 {
        let offset = i * 4;
        let d = u32::from_le_bytes([
            buf[offset],
            buf[offset + 1],
            buf[offset + 2],
            buf[offset + 3],
        ]);
        digits.push(d);
    }
    BigUint::from_slice(&digits)
}

// repr(C) is necessary for pointer access from compiled code
#[repr(C)]
#[derive(Clone, Debug, Default, Hash, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct ValueU64 {
    pub payload: u64,
    pub mask_xz: u64,
    pub width: u32,
    pub signed: bool,
}

impl ValueU64 {
    pub fn new(payload: u64, width: usize, signed: bool) -> Self {
        Self {
            payload,
            mask_xz: 0,
            width: width as u32,
            signed,
        }
    }

    pub fn new_x(width: usize, signed: bool) -> Self {
        let mask = Self::gen_mask(width);
        Self {
            payload: 0,
            mask_xz: mask,
            width: width as u32,
            signed,
        }
    }

    pub fn new_z(width: usize, signed: bool) -> Self {
        let mask = Self::gen_mask(width);
        Self {
            payload: mask,
            mask_xz: mask,
            width: width as u32,
            signed,
        }
    }

    pub fn new_bit_1x(is_one: bool, is_x: bool) -> Self {
        if is_one {
            Self::new(1, 1, false)
        } else if is_x {
            Self::new_x(1, false)
        } else {
            Self::new(0, 1, false)
        }
    }

    pub fn new_bit_0x(is_zero: bool, is_x: bool) -> Self {
        if is_zero {
            Self::new(0, 1, false)
        } else if is_x {
            Self::new_x(1, false)
        } else {
            Self::new(1, 1, false)
        }
    }

    pub fn new_bit_x1(is_x: bool, is_one: bool) -> Self {
        if is_x {
            Self::new_x(1, false)
        } else if is_one {
            Self::new(1, 1, false)
        } else {
            Self::new(0, 1, false)
        }
    }

    pub fn new_bit_x0(is_x: bool, is_zero: bool) -> Self {
        if is_x {
            Self::new_x(1, false)
        } else if is_zero {
            Self::new(0, 1, false)
        } else {
            Self::new(1, 1, false)
        }
    }

    pub fn is_xz(&self) -> bool {
        self.mask_xz != 0
    }

    pub fn gen_mask(width: usize) -> u64 {
        if width >= 64 {
            u64::MAX
        } else {
            (1u64 << width) - 1
        }
    }

    pub fn gen_mask_range(beg: usize, end: usize) -> u64 {
        let width = beg + 1;
        let beg = Self::gen_mask(width);
        let end = !Self::gen_mask(end);
        beg & end
    }

    pub fn trunc(&mut self, width: usize) {
        let mask = Self::gen_mask(width);
        self.payload &= mask;
        self.mask_xz &= mask;
        self.width = width as u32;
    }

    pub fn select(&self, beg: usize, end: usize) -> Self {
        if beg < end {
            Self::default()
        } else {
            let width = beg - end + 1;
            let mask = Self::gen_mask(width);

            // Test the declared width before shifting, including very large indices.
            if end >= self.width as usize {
                return Self {
                    payload: 0,
                    mask_xz: mask,
                    width: width as u32,
                    signed: false,
                };
            }

            let valid_width = (self.width as usize - end).min(width);
            let valid_mask = Self::gen_mask(valid_width);
            let mut ret = self.clone();

            ret.payload >>= end;
            ret.mask_xz >>= end;
            ret.payload &= valid_mask;
            ret.mask_xz = (ret.mask_xz & valid_mask) | (mask ^ valid_mask);
            ret.width = width as u32;
            ret.signed = false;

            ret
        }
    }

    pub fn assign(&mut self, mut value: Self, beg: usize, end: usize) {
        // Dynamic selects can reach here outside the declared width. Ignore
        // fully out-of-range writes and clip partially overlapping fields.
        // Clamp before gen_mask_range so even usize::MAX cannot overflow beg+1.
        if beg < end || end >= self.width as usize || end >= 64 {
            return;
        }
        let beg = beg.min(self.width as usize - 1);
        value.payload <<= end;
        value.mask_xz <<= end;

        let mask = Self::gen_mask(self.width as usize);
        let mask_range = Self::gen_mask_range(beg, end);
        let inv_mask = mask ^ mask_range;

        // Clip the shifted RHS to the [beg:end] window, not the whole dst: the
        // RHS is evaluated at the assignment width (`s.f[0] = ~(a==b)`), so its
        // extra bits would else leak into neighbouring fields.
        self.payload = (self.payload & inv_mask) | (value.payload & mask_range);
        self.mask_xz = (self.mask_xz & inv_mask) | (value.mask_xz & mask_range);
    }

    /// Extend a normalized value with source and target widths in 1..=64.
    pub fn expand(&self, width: usize, use_sign: bool) -> Self {
        if self.width as usize >= width {
            return self.clone();
        }
        let mut payload = self.payload;
        let mut mask_xz = self.mask_xz;

        if self.signed && use_sign {
            let msb = ((payload >> (self.width - 1)) & 1) == 1;
            let msb_xz = ((mask_xz >> (self.width - 1)) & 1) == 1;
            if msb | msb_xz {
                let mask0 = ValueU64::gen_mask(width);
                let mask1 = ValueU64::gen_mask(self.width as usize);
                let mask = mask0 ^ mask1;

                if msb {
                    payload |= mask;
                }
                if msb_xz {
                    mask_xz |= mask;
                }
            }
        }

        let signed = if use_sign { self.signed } else { false };

        Self {
            payload,
            mask_xz,
            width: width as u32,
            signed,
        }
    }

    /// Shift already-sized native bit planes, retaining four-state bits.
    pub fn shift_left(&self, amount: Option<usize>, width: usize, arithmetic: bool) -> Self {
        let Some(amount) = amount else {
            return Self::new_x(width, false);
        };
        let mask = Self::gen_mask(width);
        let mut ret = self.clone();
        if !arithmetic {
            ret.signed = false;
        }
        let s = amount.min(64) as u32;
        ret.payload = ret.payload.unbounded_shl(s);
        ret.mask_xz = ret.mask_xz.unbounded_shl(s);
        ret.payload &= mask;
        ret.mask_xz &= mask;
        ret
    }

    /// Arithmetic right shifts use the resolved expression signedness.
    pub fn shift_right(
        &self,
        amount: Option<usize>,
        width: usize,
        signed: bool,
        arithmetic: bool,
    ) -> Self {
        let Some(amount) = amount else {
            return Self::new_x(width, false);
        };
        let mut ret = self.clone();
        if !arithmetic {
            ret.signed = false;
        }
        let (ext_payload, ext_mask_xz) = if arithmetic && signed {
            let ext_mask = Self::gen_mask(width.saturating_sub(amount)) ^ Self::gen_mask(width);
            let payload_msb = ((self.payload >> (self.width - 1)) & 1) == 1;
            let mask_xz_msb = ((self.mask_xz >> (self.width - 1)) & 1) == 1;
            (
                if payload_msb { ext_mask } else { 0 },
                if mask_xz_msb { ext_mask } else { 0 },
            )
        } else {
            (0, 0)
        };
        let s = amount.min(64) as u32;
        ret.payload = ret.payload.unbounded_shr(s);
        ret.mask_xz = ret.mask_xz.unbounded_shr(s);
        ret.payload |= ext_payload;
        ret.mask_xz |= ext_mask_xz;
        ret
    }

    /// Compare normalized operands after sizing them to a common native width.
    pub fn equal(&self, rhs: &Self, wildcard: bool, negated: bool) -> Self {
        let compare_mask = if wildcard { !rhs.mask_xz } else { u64::MAX };
        let known_mask = compare_mask & !self.mask_xz & !rhs.mask_xz;
        let mismatch = (self.payload ^ rhs.payload) & known_mask != 0;
        let unknown = (self.mask_xz | rhs.mask_xz) & compare_mask != 0;
        if negated {
            Self::new_bit_1x(mismatch, unknown)
        } else {
            Self::new_bit_0x(mismatch, unknown)
        }
    }

    /// Order already-sized native operands using the resolved signedness.
    pub fn compare(&self, rhs: &Self, signed: bool, greater: bool, inclusive: bool) -> Self {
        let order = if signed {
            let sh = 64 - (self.width as usize).max(1);
            let lhs = ((self.payload << sh) as i64) >> sh;
            let rhs = ((rhs.payload << sh) as i64) >> sh;
            lhs.cmp(&rhs)
        } else {
            self.payload.cmp(&rhs.payload)
        };
        let relation = (if greater {
            order.is_gt()
        } else {
            order.is_lt()
        }) || (inclusive && order.is_eq());
        Self::new_bit_x1(self.is_xz() || rhs.is_xz(), relation)
    }

    pub fn bit_and(&self, rhs: &Self, width: usize) -> Self {
        let mut ret = Self::new(self.payload & rhs.payload, width, false);
        ret.mask_xz = (self.mask_xz & rhs.mask_xz)
            | (self.mask_xz & !rhs.mask_xz & rhs.payload)
            | (rhs.mask_xz & !self.mask_xz & self.payload);
        ret.payload &= !ret.mask_xz;
        ret
    }

    pub fn bit_or(&self, rhs: &Self, width: usize) -> Self {
        let mut ret = Self::new(self.payload | rhs.payload, width, false);
        ret.mask_xz = (self.mask_xz & rhs.mask_xz)
            | (self.mask_xz & !rhs.mask_xz & !rhs.payload)
            | (rhs.mask_xz & !self.mask_xz & !self.payload);
        ret.payload &= !ret.mask_xz;
        ret
    }

    pub fn bit_xor(&self, rhs: &Self, width: usize) -> Self {
        let mut ret = Self::new(self.payload ^ rhs.payload, width, false);
        ret.mask_xz = self.mask_xz | rhs.mask_xz;
        ret.payload &= !ret.mask_xz;
        ret
    }

    pub fn bit_xnor(&self, rhs: &Self, width: usize) -> Self {
        let mut ret = Self::new(
            self.payload ^ rhs.payload ^ Self::gen_mask(width),
            width,
            false,
        );
        ret.mask_xz = self.mask_xz | rhs.mask_xz;
        ret.payload &= !ret.mask_xz;
        ret
    }

    pub fn bit_not(&self, width: usize) -> Self {
        let mut ret = self.clone();
        let mask = Self::gen_mask(width);
        ret.payload ^= mask;
        ret.payload &= ret.mask_xz ^ mask;
        ret
    }

    pub fn reduce_and(&self, negated: bool) -> Self {
        let mask = Self::gen_mask(self.width as usize);
        let known_zero = self.payload | self.mask_xz != mask;
        if negated {
            Self::new_bit_1x(known_zero, self.is_xz())
        } else {
            Self::new_bit_0x(known_zero, self.is_xz())
        }
    }

    pub fn reduce_or(&self, negated: bool) -> Self {
        let mask = Self::gen_mask(self.width as usize);
        let known_one = self.payload & (self.mask_xz ^ mask) != 0;
        if negated {
            Self::new_bit_0x(known_one, self.is_xz())
        } else {
            Self::new_bit_1x(known_one, self.is_xz())
        }
    }

    pub fn reduce_xor(&self, negated: bool) -> Self {
        if self.is_xz() {
            Self::new_x(1, false)
        } else {
            let odd = self.payload.count_ones() % 2 == 1;
            Self::new(u64::from(odd != negated), 1, false)
        }
    }

    pub fn logical_binary(&self, rhs: &Self, conjunction: bool) -> Self {
        let lhs_one = self.payload & !self.mask_xz != 0;
        let rhs_one = rhs.payload & !rhs.mask_xz != 0;
        let unknown = self.is_xz() || rhs.is_xz();
        if conjunction {
            let known_zero =
                (self.payload == 0 && self.mask_xz == 0) || (rhs.payload == 0 && rhs.mask_xz == 0);
            Self::new_bit_1x(lhs_one && rhs_one, !known_zero && unknown)
        } else {
            Self::new_bit_1x(lhs_one || rhs_one, unknown)
        }
    }

    /// Evaluate prepared native operands modulo the operation width.
    pub fn add_sub(&self, rhs: &Self, width: usize, signed: bool, subtract: bool) -> Self {
        if self.is_xz() | rhs.is_xz() {
            Self::new_x(width, signed)
        } else {
            let payload = if subtract {
                self.payload.wrapping_sub(rhs.payload)
            } else {
                self.payload.wrapping_add(rhs.payload)
            };
            Self::new(payload & Self::gen_mask(width), width, signed)
        }
    }

    pub fn negate(&self, width: usize) -> Self {
        if self.is_xz() {
            Self::new_x(width, self.signed)
        } else {
            let mask = Self::gen_mask(width);
            let mut ret = self.clone();
            ret.payload ^= mask;
            // The final carry is discarded, including negation of zero at width 64.
            ret.payload = ret.payload.wrapping_add(1);
            ret.payload &= mask;
            ret
        }
    }

    pub fn multiply(&self, rhs: &Self, width: usize, signed: bool) -> Self {
        if self.is_xz() || rhs.is_xz() {
            Self::new_x(width, signed)
        } else {
            Self::new(
                self.payload.wrapping_mul(rhs.payload) & Self::gen_mask(width),
                width,
                signed,
            )
        }
    }

    pub fn divide_remainder(
        &self,
        rhs: &Self,
        width: usize,
        signed: bool,
        remainder: bool,
    ) -> Self {
        let mask = Self::gen_mask(width);
        if self.is_xz() || rhs.is_xz() || rhs.payload & mask == 0 {
            Self::new_x(width, signed)
        } else {
            let payload = if signed {
                let shift = 64 - width;
                let lhs = ((self.payload << shift) as i64) >> shift;
                let rhs = ((rhs.payload << shift) as i64) >> shift;
                // Minimum / -1 wraps to minimum; the corresponding remainder is zero.
                if remainder {
                    lhs.checked_rem(rhs).unwrap_or(0) as u64
                } else {
                    lhs.checked_div(rhs).unwrap_or(lhs) as u64
                }
            } else if remainder {
                self.payload % rhs.payload
            } else {
                self.payload / rhs.payload
            };
            Self::new(payload & mask, width, signed)
        }
    }

    pub fn power(&self, exponent: &Self, width: usize) -> Self {
        let mask = Self::gen_mask(width);
        if exponent.is_xz() {
            return Self::new_x(width, false);
        }
        if self.is_xz() {
            return Self::new_x(width, self.signed);
        }
        let negative = exponent.signed
            && exponent.width > 0
            && exponent.payload >> (exponent.width - 1) & 1 != 0;
        let payload = if negative {
            if self.payload == 0 {
                return Self::new_x(width, self.signed);
            }
            if self.payload == 1 {
                1
            } else if self.signed && self.payload == mask {
                if exponent.payload & 1 != 0 { mask } else { 1 }
            } else {
                0
            }
        } else {
            let mut base = self.payload;
            let mut exponent = exponent.payload;
            let mut result = 1u64;
            while exponent != 0 {
                if exponent & 1 != 0 {
                    result = result.wrapping_mul(base);
                }
                exponent >>= 1;
                base = base.wrapping_mul(base);
            }
            result & mask
        };
        Self::new(payload, width, self.signed)
    }

    pub fn truth(&self) -> Option<bool> {
        if self.payload & !self.mask_xz != 0 {
            Some(true)
        } else if self.mask_xz != 0 {
            None
        } else {
            Some(false)
        }
    }

    /// Size and select or merge normalized native branch values.
    pub fn conditional(
        &self,
        otherwise: &Self,
        condition: Option<bool>,
        context_width: usize,
        signed: bool,
    ) -> Self {
        let width = context_width
            .max(self.width as usize)
            .max(otherwise.width as usize);
        let on_true = self.expand(width, signed);
        let on_false = otherwise.expand(width, signed);
        let mut ret = match condition {
            Some(true) => on_true,
            Some(false) => on_false,
            None => {
                // IEEE 1800-2023 Table 11-20 preserves only common known bits.
                let mask = Self::gen_mask(width);
                let same = !((on_true.payload ^ on_false.payload)
                    | (on_true.mask_xz | on_false.mask_xz))
                    & mask;
                Self {
                    payload: on_true.payload & same,
                    mask_xz: (on_true.mask_xz & same) | (mask ^ same),
                    width: width as u32,
                    signed,
                }
            }
        };
        ret.signed = signed;
        ret
    }

    pub fn to_usize(&self) -> Option<usize> {
        if self.mask_xz != 0 {
            None
        } else {
            self.payload.to_usize()
        }
    }

    pub fn to_u32(&self) -> Option<u32> {
        if self.mask_xz != 0 {
            None
        } else {
            self.payload.to_u32()
        }
    }

    pub fn to_u64(&self) -> Option<u64> {
        if self.mask_xz != 0 {
            None
        } else {
            Some(self.payload)
        }
    }

    pub fn to_i64(&self) -> Option<i64> {
        if self.mask_xz != 0 {
            None
        } else if self.signed {
            let mask = Self::gen_mask(self.width as usize);
            let msb = ((self.payload >> (self.width - 1)) & 1) == 1;
            let ret = if msb {
                self.payload | !mask
            } else {
                self.payload
            };
            Some(ret as i64)
        } else {
            self.payload.to_i64()
        }
    }

    pub fn format_hex(&self) -> String {
        gen_hex_string(self.payload, self.mask_xz, self.width)
    }

    pub fn format_bin(&self) -> String {
        gen_bin_string(self.payload, self.mask_xz, self.width)
    }

    pub fn format_dec(&self) -> String {
        if self.mask_xz != 0 {
            "x".to_string()
        } else if self.signed {
            match self.to_i64() {
                Some(v) => format!("{v}"),
                None => "x".to_string(),
            }
        } else {
            format!("{}", self.payload)
        }
    }

    pub fn format_oct(&self) -> String {
        gen_oct_string(self.payload, self.mask_xz, self.width)
    }
}

fn gen_hex_string(payload: u64, mask_xz: u64, width: u32) -> String {
    let len = width.div_ceil(4) as usize;

    let first_full_bit_char = match width % 4 {
        0 => 'f',
        1 => '1',
        2 => '3',
        3 => '7',
        _ => unreachable!(),
    };

    let mask_x = mask_xz & !payload;
    let mask_z = mask_xz & payload;

    let payload = format!("{:01$x}", payload, len);
    let mask_x = format!("{:01$x}", mask_x, len);
    let mask_z = format!("{:01$x}", mask_z, len);

    let payload: Vec<_> = payload.chars().collect();
    let mask_x: Vec<_> = mask_x.chars().collect();
    let mask_z: Vec<_> = mask_z.chars().collect();

    let mut ret = String::new();
    for i in 0..len {
        if mask_x[i] != '0' {
            if mask_x[i] == 'f' || (i == 0 && mask_x[i] == first_full_bit_char) {
                ret.push('x');
            } else {
                ret.push('X');
            }
        } else if mask_z[i] != '0' {
            if mask_z[i] == 'f' || (i == 0 && mask_z[i] == first_full_bit_char) {
                ret.push('z');
            } else {
                ret.push('Z');
            }
        } else {
            ret.push(payload[i]);
        }
    }

    ret
}

fn gen_bin_string(payload: u64, mask_xz: u64, width: u32) -> String {
    let len = width as usize;

    let mask_x = mask_xz & !payload;
    let mask_z = mask_xz & payload;

    let payload = format!("{:01$b}", payload, len);
    let mask_x = format!("{:01$b}", mask_x, len);
    let mask_z = format!("{:01$b}", mask_z, len);

    let payload: Vec<_> = payload.chars().collect();
    let mask_x: Vec<_> = mask_x.chars().collect();
    let mask_z: Vec<_> = mask_z.chars().collect();

    let mut ret = String::new();
    for i in 0..len {
        if mask_x[i] != '0' {
            ret.push('x');
        } else if mask_z[i] != '0' {
            ret.push('z');
        } else {
            ret.push(payload[i]);
        }
    }

    ret
}

fn gen_oct_string(payload: u64, mask_xz: u64, width: u32) -> String {
    let len = width.div_ceil(3) as usize;

    let first_full_bit_char = match width % 3 {
        0 => '7',
        1 => '1',
        2 => '3',
        _ => unreachable!(),
    };

    let mask_x = mask_xz & !payload;
    let mask_z = mask_xz & payload;

    let payload = format!("{:01$o}", payload, len);
    let mask_x = format!("{:01$o}", mask_x, len);
    let mask_z = format!("{:01$o}", mask_z, len);

    let payload: Vec<_> = payload.chars().collect();
    let mask_x: Vec<_> = mask_x.chars().collect();
    let mask_z: Vec<_> = mask_z.chars().collect();

    let mut ret = String::new();
    for i in 0..len {
        if mask_x[i] != '0' {
            if mask_x[i] == '7' || (i == 0 && mask_x[i] == first_full_bit_char) {
                ret.push('x');
            } else {
                ret.push('X');
            }
        } else if mask_z[i] != '0' {
            if mask_z[i] == '7' || (i == 0 && mask_z[i] == first_full_bit_char) {
                ret.push('z');
            } else {
                ret.push('Z');
            }
        } else {
            ret.push(payload[i]);
        }
    }

    ret
}

impl fmt::LowerHex for ValueU64 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use std::fmt::Display;

        let ret = if self.width == 0 {
            if self.mask_xz == 0 {
                if self.payload == 0 {
                    "'0".to_string()
                } else {
                    "'1".to_string()
                }
            } else if self.payload == 0 {
                "'x".to_string()
            } else {
                "'z".to_string()
            }
        } else {
            let ret = gen_hex_string(self.payload, self.mask_xz, self.width);
            let signed = if self.signed { "s" } else { "" };
            format!("{}'{signed}h{ret}", self.width)
        };

        ret.fmt(f)
    }
}

impl fmt::Binary for ValueU64 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use std::fmt::Display;

        let ret = if self.width == 0 {
            if self.mask_xz == 0 {
                if self.payload == 0 {
                    "'0".to_string()
                } else {
                    "'1".to_string()
                }
            } else if self.payload == 0 {
                "'x".to_string()
            } else {
                "'z".to_string()
            }
        } else {
            let ret = gen_bin_string(self.payload, self.mask_xz, self.width);
            let signed = if self.signed { "s" } else { "" };
            format!("{}'{signed}b{ret}", self.width)
        };

        ret.fmt(f)
    }
}

#[derive(Clone, Debug, Default, Hash, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct ValueBigUint {
    pub payload: Box<BigUint>,
    pub mask_xz: Box<BigUint>,
    pub width: u32,
    pub signed: bool,
}

impl ValueBigUint {
    pub fn new(payload: u64, width: usize, signed: bool) -> Self {
        let payload = Box::new(BigUint::from(payload));
        let mask_xz = Box::new(BigUint::zero());
        Self {
            payload,
            mask_xz,
            width: width as u32,
            signed,
        }
    }

    pub fn new_biguint(payload: BigUint, width: usize, signed: bool) -> Self {
        let payload = Box::new(payload);
        let mask_xz = Box::new(BigUint::zero());
        Self {
            payload,
            mask_xz,
            width: width as u32,
            signed,
        }
    }

    pub fn new_bigint(payload: BigInt, width: usize, signed: bool) -> Self {
        let mask = Self::gen_mask(width);
        let payload = if payload.sign() == Sign::Minus {
            let val = payload.magnitude();
            ((val ^ &mask) + BigUint::one()) & &mask
        } else {
            // Mask a positive magnitude to `width` too: an overflowing value
            // (e.g. a constant `**` result) must not keep bits beyond width.
            payload.magnitude() & &mask
        };

        let payload = Box::new(payload);
        let mask_xz = Box::new(BigUint::zero());
        Self {
            payload,
            mask_xz,
            width: width as u32,
            signed,
        }
    }

    pub fn new_x(width: usize, signed: bool) -> Self {
        let payload = Box::new(BigUint::zero());
        let mask_xz = Box::new(Self::gen_mask(width));
        Self {
            payload,
            mask_xz,
            width: width as u32,
            signed,
        }
    }

    pub fn new_z(width: usize, signed: bool) -> Self {
        let payload = Box::new(Self::gen_mask(width));
        let mask_xz = Box::new(Self::gen_mask(width));
        Self {
            payload,
            mask_xz,
            width: width as u32,
            signed,
        }
    }

    pub fn is_xz(&self) -> bool {
        *self.mask_xz != BigUint::zero()
    }

    pub fn payload(&self) -> &BigUint {
        self.payload.as_ref()
    }

    pub fn mask_xz(&self) -> &BigUint {
        self.mask_xz.as_ref()
    }

    pub fn gen_mask(width: usize) -> BigUint {
        let mut ret = Vec::new();
        let mut remaining = width;
        loop {
            if remaining >= 32 {
                ret.push(0xffffffff);
                remaining -= 32;
            } else {
                ret.push((1u32 << remaining) - 1);
                break;
            }
        }
        BigUint::from_slice(&ret)
    }

    pub fn gen_mask_range(beg: usize, end: usize) -> BigUint {
        let width = beg + 1;
        let beg = Self::gen_mask(width);
        let mut end = Self::gen_mask(end);
        end ^= &beg;
        beg & end
    }

    pub fn trunc(&mut self, width: usize) {
        let mask = Self::gen_mask(width);
        *self.payload &= &mask;
        *self.mask_xz &= &mask;
        self.width = width as u32;
    }

    pub fn select(&self, beg: usize, end: usize) -> Self {
        if beg < end {
            Self::default()
        } else {
            let width = beg - end + 1;
            let mask = Self::gen_mask(width);
            if end >= self.width as usize {
                return Self::new_x(width, false);
            }
            let valid_width = (self.width as usize - end).min(width);
            let valid_mask = Self::gen_mask(valid_width);
            let mut ret = self.clone();

            *ret.payload >>= end;
            *ret.mask_xz >>= end;
            *ret.payload &= &valid_mask;
            *ret.mask_xz = (&*ret.mask_xz & &valid_mask) | (&mask ^ &valid_mask);
            ret.width = width as u32;
            ret.signed = false;

            ret
        }
    }

    pub fn assign(&mut self, mut value: Self, beg: usize, end: usize) {
        // Match the native path: an out-of-range dynamic write has no effect,
        // and a partially overlapping field only updates the declared bits.
        if beg < end || end >= self.width as usize {
            return;
        }
        let beg = beg.min(self.width as usize - 1);
        *value.payload <<= end;
        *value.mask_xz <<= end;

        let mask = Self::gen_mask(self.width as usize);
        let mask_range = Self::gen_mask_range(beg, end);
        let inv_mask = &mask ^ &mask_range;

        // Clip to the field window like `ValueU64::assign`.
        *self.payload = (self.payload() & &inv_mask) | (value.payload() & &mask_range);
        *self.mask_xz = (self.mask_xz() & &inv_mask) | (value.mask_xz() & &mask_range);
    }

    pub fn to_usize(&self) -> Option<usize> {
        if *self.mask_xz != BigUint::zero() {
            None
        } else {
            self.payload.to_usize()
        }
    }

    pub fn to_u32(&self) -> Option<u32> {
        if *self.mask_xz != BigUint::zero() {
            None
        } else {
            self.payload.to_u32()
        }
    }

    pub fn to_bigint(&self) -> Option<BigInt> {
        if *self.mask_xz != BigUint::zero() {
            None
        } else {
            let msb = self.payload.bit((self.width - 1) as u64);
            let sign = if msb { Sign::Minus } else { Sign::Plus };

            if msb {
                let mask = Self::gen_mask(self.width as usize);
                let val = ((self.payload.as_ref() ^ &mask) + BigUint::one()) & &mask;
                Some(BigInt::from_biguint(sign, val))
            } else {
                Some(BigInt::from_biguint(sign, self.payload.as_ref().clone()))
            }
        }
    }

    pub fn to_value_u64(&self) -> Option<ValueU64> {
        if self.width <= 64 {
            // width <=64 but the payload can need >64 bits (`1'h1ffffffffffffffff`);
            // return None so it stays a BigUint and the too-large diagnostic fires.
            Some(ValueU64 {
                payload: self.payload.to_u64()?,
                mask_xz: self.mask_xz.to_u64()?,
                width: self.width,
                signed: self.signed,
            })
        } else {
            None
        }
    }

    /// Convert payload to u128, returning 0 if the value doesn't fit.
    pub fn payload_u128(&self) -> u128 {
        biguint_to_u128(&self.payload)
    }

    /// Convert mask_xz to u128, returning 0 if the value doesn't fit.
    pub fn mask_xz_u128(&self) -> u128 {
        biguint_to_u128(&self.mask_xz)
    }

    pub fn format_hex(&self) -> String {
        let payload_digits = self.payload.to_u64_digits();
        let mask_xz_digits = self.mask_xz.to_u64_digits();
        let mut remaining = self.width;
        let mut i = 0;
        let mut ret = String::new();
        while remaining != 0 {
            let width = if remaining < 64 { remaining } else { 64 };
            let p = payload_digits.get(i).unwrap_or(&0);
            let m = mask_xz_digits.get(i).unwrap_or(&0);
            ret = format!("{}{ret}", gen_hex_string(*p, *m, width));
            remaining -= width;
            i += 1;
        }
        ret
    }

    pub fn format_bin(&self) -> String {
        let payload_digits = self.payload.to_u64_digits();
        let mask_xz_digits = self.mask_xz.to_u64_digits();
        let mut remaining = self.width;
        let mut i = 0;
        let mut ret = String::new();
        while remaining != 0 {
            let width = if remaining < 64 { remaining } else { 64 };
            let p = payload_digits.get(i).unwrap_or(&0);
            let m = mask_xz_digits.get(i).unwrap_or(&0);
            ret = format!("{}{ret}", gen_bin_string(*p, *m, width));
            remaining -= width;
            i += 1;
        }
        ret
    }

    pub fn format_dec(&self) -> String {
        if *self.mask_xz != BigUint::zero() {
            "x".to_string()
        } else if self.signed {
            match self.to_bigint() {
                Some(v) => format!("{v}"),
                None => "x".to_string(),
            }
        } else {
            format!("{}", self.payload)
        }
    }

    pub fn format_oct(&self) -> String {
        let payload_digits = self.payload.to_u64_digits();
        let mask_xz_digits = self.mask_xz.to_u64_digits();
        let mut remaining = self.width;
        let mut i = 0;
        let mut ret = String::new();
        while remaining != 0 {
            let width = if remaining < 64 { remaining } else { 64 };
            let p = payload_digits.get(i).unwrap_or(&0);
            let m = mask_xz_digits.get(i).unwrap_or(&0);
            ret = format!("{}{ret}", gen_oct_string(*p, *m, width));
            remaining -= width;
            i += 1;
        }
        ret
    }
}

impl fmt::LowerHex for ValueBigUint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use std::fmt::Display;

        let payload = self.payload.to_u64_digits();
        let mask_xz = self.mask_xz.to_u64_digits();

        let mut remaining = self.width;
        let mut i = 0;
        let mut ret = String::new();

        while remaining != 0 {
            let width = if remaining < 64 { remaining } else { 64 };
            let payload = payload.get(i).unwrap_or(&0);
            let mask_xz = mask_xz.get(i).unwrap_or(&0);
            ret = format!("{}{ret}", gen_hex_string(*payload, *mask_xz, width));
            remaining -= width;
            i += 1;
        }

        let signed = if self.signed { "s" } else { "" };
        format!("{}'{signed}h{ret}", self.width).fmt(f)
    }
}

impl fmt::Binary for ValueBigUint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use std::fmt::Display;

        let payload = self.payload.to_u64_digits();
        let mask_xz = self.mask_xz.to_u64_digits();

        let mut remaining = self.width;
        let mut i = 0;
        let mut ret = String::new();

        while remaining != 0 {
            let width = if remaining < 64 { remaining } else { 64 };
            let payload = payload.get(i).unwrap_or(&0);
            let mask_xz = mask_xz.get(i).unwrap_or(&0);
            ret = format!("{}{ret}", gen_bin_string(*payload, *mask_xz, width));
            remaining -= width;
            i += 1;
        }

        let signed = if self.signed { "s" } else { "" };
        format!("{}'{signed}b{ret}", self.width).fmt(f)
    }
}

#[derive(Clone, Debug, Hash, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Value {
    U64(ValueU64),
    BigUint(ValueBigUint),
}

impl Value {
    pub fn new(payload: u64, width: usize, signed: bool) -> Self {
        if width <= 64 {
            Self::U64(ValueU64::new(payload, width, signed))
        } else {
            Self::BigUint(ValueBigUint::new(payload, width, signed))
        }
    }

    pub fn new_biguint(payload: BigUint, width: usize, signed: bool) -> Self {
        if width <= 64 {
            Self::U64(ValueU64::new(payload.to_u64().unwrap(), width, signed))
        } else {
            Self::BigUint(ValueBigUint::new_biguint(payload, width, signed))
        }
    }

    /// Construct a Value from u128 payload and mask_xz.
    pub fn from_u128(payload: u128, mask_xz: u128, width: usize, signed: bool) -> Self {
        if width <= 64 {
            Self::U64(ValueU64 {
                payload: payload as u64,
                mask_xz: mask_xz as u64,
                width: width as u32,
                signed,
            })
        } else {
            Self::BigUint(ValueBigUint {
                payload: Box::new(u128_to_biguint(payload)),
                mask_xz: Box::new(u128_to_biguint(mask_xz)),
                width: width as u32,
                signed,
            })
        }
    }

    pub fn new_x(width: usize, signed: bool) -> Self {
        if width <= 64 {
            Self::U64(ValueU64::new_x(width, signed))
        } else {
            Self::BigUint(ValueBigUint::new_x(width, signed))
        }
    }

    pub fn new_z(width: usize, signed: bool) -> Self {
        if width <= 64 {
            Self::U64(ValueU64::new_z(width, signed))
        } else {
            Self::BigUint(ValueBigUint::new_z(width, signed))
        }
    }

    #[inline(always)]
    pub fn is_xz(&self) -> bool {
        match self {
            Self::U64(x) => x.is_xz(),
            Self::BigUint(x) => x.is_xz(),
        }
    }

    #[inline(always)]
    pub fn payload(&self) -> Cow<'_, BigUint> {
        match self {
            Self::U64(x) => {
                let ret = BigUint::from(x.payload);
                Cow::Owned(ret)
            }
            Self::BigUint(x) => Cow::Borrowed(&x.payload),
        }
    }

    #[inline(always)]
    pub fn mask_xz(&self) -> Cow<'_, BigUint> {
        match self {
            Self::U64(x) => {
                let ret = BigUint::from(x.mask_xz);
                Cow::Owned(ret)
            }
            Self::BigUint(x) => Cow::Borrowed(&x.mask_xz),
        }
    }

    pub fn select(&self, beg: usize, end: usize) -> Self {
        match self {
            // A select past the value's width can be wider than 64 bits.
            Self::U64(x) if beg >= end && beg - end >= 64 => {
                let x = ValueBigUint {
                    payload: Box::new(BigUint::from(x.payload)),
                    mask_xz: Box::new(BigUint::from(x.mask_xz)),
                    width: x.width,
                    signed: x.signed,
                };
                Self::BigUint(x.select(beg, end))
            }
            Self::U64(x) => Self::U64(x.select(beg, end)),
            Self::BigUint(x) => {
                let ret = x.select(beg, end);
                if let Some(x) = ret.to_value_u64() {
                    Self::U64(x)
                } else {
                    Self::BigUint(ret)
                }
            }
        }
    }

    pub fn trunc(&mut self, width: usize) {
        let self_width = self.width();
        if self_width == 0 {
            let Self::U64(x) = self else {
                unreachable!();
            };

            if width > 64 {
                let payload = if x.payload != 0 {
                    ValueBigUint::gen_mask(width)
                } else {
                    zero()
                };
                let mask_xz = if x.mask_xz != 0 {
                    ValueBigUint::gen_mask(width)
                } else {
                    zero()
                };
                *self = Self::BigUint(ValueBigUint {
                    payload: Box::new(payload),
                    mask_xz: Box::new(mask_xz),
                    width: width as u32,
                    signed: false,
                });
            } else {
                let payload = if x.payload != 0 {
                    ValueU64::gen_mask(width)
                } else {
                    0
                };
                let mask_xz = if x.mask_xz != 0 {
                    ValueU64::gen_mask(width)
                } else {
                    0
                };
                *self = Self::U64(ValueU64 {
                    payload,
                    mask_xz,
                    width: width as u32,
                    signed: false,
                });
            }
        } else {
            if self_width <= width {
                return;
            }

            match self {
                Self::U64(x) => x.trunc(width),
                Self::BigUint(x) => {
                    x.trunc(width);

                    if let Some(y) = x.to_value_u64() {
                        *self = Self::U64(y);
                    }
                }
            }
        }
    }

    /// Replicate a packed value with linear total bit-copying work. The
    /// geometrically growing blocks avoid copying every preceding repetition
    /// again. Concatenation also supplies the required unsigned result.
    pub fn repeat(&self, mut count: usize) -> Value {
        let mut result = Value::new(0, 0, false);
        let mut block = self.clone();
        while count != 0 {
            if count & 1 != 0 {
                result = result.concat(&block);
            }
            count >>= 1;
            if count != 0 {
                block = block.concat(&block);
            }
        }
        result
    }

    pub fn concat(&self, x: &Value) -> Value {
        let width = self.width() + x.width();
        #[cfg(test)]
        CONCATENATED_BITS.set(CONCATENATED_BITS.get().saturating_add(width));

        if width > 64 {
            let (mut payload, mut mask_xz) = match self {
                Self::U64(x) => (BigUint::from(x.payload), BigUint::from(x.mask_xz)),
                Self::BigUint(x) => (x.payload().clone(), x.mask_xz().clone()),
            };

            payload <<= x.width();
            mask_xz <<= x.width();

            match x {
                Self::U64(x) => {
                    payload |= BigUint::from(x.payload);
                    mask_xz |= BigUint::from(x.mask_xz);
                }
                Self::BigUint(x) => {
                    payload |= x.payload();
                    mask_xz |= x.mask_xz();
                }
            }

            Value::BigUint(ValueBigUint {
                payload: Box::new(payload),
                mask_xz: Box::new(mask_xz),
                width: width as u32,
                signed: false,
            })
        } else {
            let (mut payload, mut mask_xz) = if let Self::U64(x) = self {
                (x.payload, x.mask_xz)
            } else {
                unreachable!();
            };

            let shift = x.width();
            if shift != 64 {
                payload <<= shift;
                mask_xz <<= shift;
            }

            if let Self::U64(x) = x {
                payload |= x.payload;
                mask_xz |= x.mask_xz;
            } else {
                unreachable!();
            }

            Value::U64(ValueU64 {
                payload,
                mask_xz,
                width: width as u32,
                signed: false,
            })
        }
    }

    pub fn expand(&self, width: usize, use_sign: bool) -> Cow<'_, Self> {
        if self.width() >= width && self.width() != 0 {
            return Cow::Borrowed(self);
        }

        // Materialize the unsized all_bit sentinel (width == 0) by
        // replicating its 1-bit pattern across the target width.
        if self.width() == 0 {
            let Self::U64(x) = self else {
                unreachable!();
            };
            if width > 64 {
                let payload = if x.payload != 0 {
                    ValueBigUint::gen_mask(width)
                } else {
                    zero()
                };
                let mask_xz = if x.mask_xz != 0 {
                    ValueBigUint::gen_mask(width)
                } else {
                    zero()
                };
                return Cow::Owned(Value::BigUint(ValueBigUint {
                    payload: Box::new(payload),
                    mask_xz: Box::new(mask_xz),
                    width: width as u32,
                    signed: false,
                }));
            } else {
                let payload = if x.payload != 0 {
                    ValueU64::gen_mask(width)
                } else {
                    0
                };
                let mask_xz = if x.mask_xz != 0 {
                    ValueU64::gen_mask(width)
                } else {
                    0
                };
                return Cow::Owned(Value::U64(ValueU64 {
                    payload,
                    mask_xz,
                    width: width as u32,
                    signed: false,
                }));
            }
        }

        if width > 64 {
            let ret = match self {
                Self::U64(x) => {
                    let mut payload = Box::new(BigUint::from(x.payload));
                    let mut mask_xz = Box::new(BigUint::from(x.mask_xz));

                    if x.signed && use_sign {
                        let msb = payload.bit((x.width - 1) as u64);
                        let msb_xz = mask_xz.bit((x.width - 1) as u64);
                        if msb | msb_xz {
                            let mask0 = ValueBigUint::gen_mask(width);
                            let mask1 = ValueBigUint::gen_mask(x.width as usize);
                            let mask = mask0 ^ mask1;

                            if msb {
                                *payload |= &mask;
                            }
                            if msb_xz {
                                *mask_xz |= &mask;
                            }
                        }
                    }

                    let signed = if use_sign { x.signed } else { false };

                    ValueBigUint {
                        payload,
                        mask_xz,
                        width: width as u32,
                        signed,
                    }
                }
                Self::BigUint(x) => {
                    let mut ret = x.clone();

                    if x.signed && use_sign {
                        let msb = ret.payload.bit((x.width - 1) as u64);
                        let msb_xz = ret.mask_xz.bit((x.width - 1) as u64);
                        if msb | msb_xz {
                            let mask0 = ValueBigUint::gen_mask(width);
                            let mask1 = ValueBigUint::gen_mask(x.width as usize);
                            let mask = mask0 ^ mask1;

                            if msb {
                                *ret.payload |= &mask;
                            }
                            if msb_xz {
                                *ret.mask_xz |= &mask;
                            }
                        }
                    }

                    if !use_sign {
                        ret.signed = false;
                    }

                    ret.width = width as u32;
                    ret
                }
            };
            Cow::Owned(Value::BigUint(ret))
        } else if let Self::U64(x) = self {
            Cow::Owned(Value::U64(x.expand(width, use_sign)))
        } else {
            unreachable!();
        }
    }

    pub fn conditional(&self, on_true: &Self, on_false: &Self, width: usize, signed: bool) -> Self {
        let context_width = width;
        let width = context_width.max(on_true.width()).max(on_false.width());
        let condition = self.truth();
        // Width-zero all-bit literals need Value::expand materialization first.
        if width <= 64
            && let (Self::U64(a), Self::U64(b)) = (on_true, on_false)
            && a.width != 0
            && b.width != 0
        {
            return Self::U64(a.conditional(b, condition, context_width, signed));
        }
        let on_true = on_true.expand(width, signed);
        let on_false = on_false.expand(width, signed);
        match (on_true.as_ref(), on_false.as_ref()) {
            (Self::U64(a), Self::U64(b)) => Self::U64(a.conditional(b, condition, width, signed)),
            (Self::BigUint(a), Self::BigUint(b)) => {
                let mut ret = match condition {
                    Some(true) => a.clone(),
                    Some(false) => b.clone(),
                    None => {
                        let mask = ValueBigUint::gen_mask(width);
                        let different = (a.payload() ^ b.payload()) | a.mask_xz() | b.mask_xz();
                        let same = &mask ^ different;
                        ValueBigUint {
                            payload: Box::new(a.payload() & &same),
                            mask_xz: Box::new((a.mask_xz() & &same) | (&mask ^ same)),
                            width: width as u32,
                            signed,
                        }
                    }
                };
                ret.signed = signed;
                Self::BigUint(ret)
            }
            _ => unreachable!(),
        }
    }

    pub fn assign(&mut self, value: Value, beg: usize, end: usize) {
        match self {
            Self::U64(x) => {
                let value = match value {
                    Value::U64(v) => v,
                    Value::BigUint(v) => ValueU64 {
                        payload: biguint_low_u64(&v.payload),
                        mask_xz: biguint_low_u64(&v.mask_xz),
                        width: v.width,
                        signed: v.signed,
                    },
                };
                x.assign(value, beg, end)
            }
            Self::BigUint(x) => {
                let value = match value {
                    Value::BigUint(v) => v,
                    Value::U64(v) => ValueBigUint {
                        payload: Box::new(BigUint::from(v.payload)),
                        mask_xz: Box::new(BigUint::from(v.mask_xz)),
                        width: v.width,
                        signed: v.signed,
                    },
                };
                x.assign(value, beg, end)
            }
        }
    }

    pub fn set_value(&mut self, mut value: Value) {
        value.trunc(self.width());
        match self {
            Self::U64(x) => {
                let Value::U64(value) = value else {
                    unreachable!();
                };
                x.payload = value.payload;
                x.mask_xz = value.mask_xz;
            }
            Self::BigUint(x) => match value {
                Value::U64(value) => {
                    *x.payload = BigUint::from(value.payload);
                    *x.mask_xz = BigUint::from(value.mask_xz);
                }
                Value::BigUint(value) => {
                    x.payload = value.payload;
                    x.mask_xz = value.mask_xz;
                }
            },
        }
    }

    #[inline(always)]
    pub fn clear_xz(&mut self) {
        match self {
            Self::U64(x) => {
                x.mask_xz = 0;
            }
            Self::BigUint(x) => {
                *x.mask_xz = 0u32.into();
            }
        }
    }

    #[inline(always)]
    pub fn width(&self) -> usize {
        match self {
            Self::U64(x) => x.width as usize,
            Self::BigUint(x) => x.width as usize,
        }
    }

    #[inline(always)]
    pub fn signed(&self) -> bool {
        match self {
            Self::U64(x) => x.signed,
            Self::BigUint(x) => x.signed,
        }
    }

    #[inline(always)]
    pub fn set_signed(&mut self, signed: bool) {
        match self {
            Self::U64(x) => x.signed = signed,
            Self::BigUint(x) => x.signed = signed,
        }
    }

    #[inline(always)]
    pub fn to_usize(&self) -> Option<usize> {
        match self {
            Self::U64(x) => x.to_usize(),
            Self::BigUint(_) => None,
        }
    }

    /// The value as a signed integer, saturating past i64. x/z is `None`.
    pub fn to_i64_saturating(&self) -> Option<i64> {
        if self.is_xz() {
            return None;
        }
        match self {
            Self::U64(x) => Some(x.to_i64().unwrap_or(i64::MAX)),
            Self::BigUint(x) if x.signed => {
                let x = x.to_bigint()?;
                Some(x.to_i64().unwrap_or(if x.sign() == Sign::Minus {
                    i64::MIN
                } else {
                    i64::MAX
                }))
            }
            Self::BigUint(x) => Some(x.payload.to_i64().unwrap_or(i64::MAX)),
        }
    }

    /// The value as a count, index or bound, whatever its storage width:
    /// `to_usize` is `None` for every value wider than 64 bits, even a small
    /// one. A value past usize saturates to usize::MAX, so a bounds check or
    /// a shift clamp still sees it as too large. x/z is `None`.
    #[inline(always)]
    pub fn to_usize_saturating(&self) -> Option<usize> {
        match self {
            Self::U64(x) if x.is_xz() => None,
            Self::U64(x) => Some(x.payload.to_usize().unwrap_or(usize::MAX)),
            Self::BigUint(x) if x.is_xz() => None,
            Self::BigUint(x) => Some(x.payload.to_usize().unwrap_or(usize::MAX)),
        }
    }

    /// Logical value (IEEE 1800 11.4.7 and 12.4): `Some(true)` when any bit
    /// is a known 1, `Some(false)` when every bit is a known 0, and `None`
    /// when it is ambiguous (no known 1, some x/z).
    pub fn truth(&self) -> Option<bool> {
        let (known_one, xz) = match self {
            Self::U64(x) => return x.truth(),
            Self::BigUint(x) => {
                let known = x.payload.as_ref() ^ (x.payload.as_ref() & x.mask_xz.as_ref());
                (!known.is_zero(), !x.mask_xz.is_zero())
            }
        };
        if known_one {
            Some(true)
        } else if xz {
            None
        } else {
            Some(false)
        }
    }

    /// Whether an `if` takes its true branch: x/z alone reads as false.
    pub fn is_true(&self) -> bool {
        self.truth() == Some(true)
    }

    #[inline(always)]
    pub fn to_u32(&self) -> Option<u32> {
        match self {
            Self::U64(x) => x.to_u32(),
            Self::BigUint(_) => None,
        }
    }

    #[inline(always)]
    pub fn to_u64(&self) -> Option<u64> {
        match self {
            Self::U64(x) => x.to_u64(),
            Self::BigUint(_) => None,
        }
    }

    /// All-zero with no X/Z bits, at any width.  `to_u64() == Some(0)` is
    /// not this test: a wide value always converts to `None`.
    #[inline(always)]
    pub fn is_zero(&self) -> bool {
        match self {
            Self::U64(x) => x.mask_xz == 0 && x.payload == 0,
            Self::BigUint(x) => x.mask_xz.is_zero() && x.payload.is_zero(),
        }
    }

    pub fn format_hex(&self) -> String {
        match self {
            Self::U64(x) => x.format_hex(),
            Self::BigUint(x) => x.format_hex(),
        }
    }

    pub fn format_bin(&self) -> String {
        match self {
            Self::U64(x) => x.format_bin(),
            Self::BigUint(x) => x.format_bin(),
        }
    }

    pub fn format_dec(&self) -> String {
        match self {
            Self::U64(x) => x.format_dec(),
            Self::BigUint(x) => x.format_dec(),
        }
    }

    pub fn format_oct(&self) -> String {
        match self {
            Self::U64(x) => x.format_oct(),
            Self::BigUint(x) => x.format_oct(),
        }
    }

    pub fn payload_u64(&self) -> u64 {
        match self {
            Self::U64(x) => x.payload,
            Self::BigUint(x) => biguint_low_u64(&x.payload),
        }
    }

    pub fn payload_u128(&self) -> u128 {
        match self {
            Self::U64(x) => x.payload as u128,
            Self::BigUint(x) => biguint_to_u128(&x.payload),
        }
    }

    pub fn mask_xz_u128(&self) -> u128 {
        match self {
            Self::U64(x) => x.mask_xz as u128,
            Self::BigUint(x) => biguint_to_u128(&x.mask_xz),
        }
    }

    /// Write payload to a little-endian byte buffer.
    /// `buf` must be at least `nb` bytes (8-byte aligned).
    pub fn write_payload_to_bytes(&self, buf: &mut [u8]) {
        biguint_to_le_bytes(&self.payload(), buf);
    }

    /// Write mask_xz to a little-endian byte buffer.
    /// `buf` must be at least `nb` bytes (8-byte aligned).
    pub fn write_mask_xz_to_bytes(&self, buf: &mut [u8]) {
        biguint_to_le_bytes(&self.mask_xz(), buf);
    }

    /// Construct a Value from little-endian byte buffers.
    pub fn from_le_bytes(payload: &[u8], mask_xz: &[u8], width: usize, signed: bool) -> Value {
        let p = biguint_from_le_bytes(payload);
        let m = biguint_from_le_bytes(mask_xz);
        if width <= 64 {
            Value::U64(ValueU64 {
                payload: biguint_low_u64(&p),
                mask_xz: biguint_low_u64(&m),
                width: width as u32,
                signed,
            })
        } else {
            Value::BigUint(ValueBigUint {
                payload: Box::new(p),
                mask_xz: Box::new(m),
                width: width as u32,
                signed,
            })
        }
    }

    pub fn to_ir_type(&self) -> Type {
        let kind = if self.is_xz() {
            TypeKind::Logic
        } else {
            TypeKind::Bit
        };
        {
            let mut t = Type::new(kind);
            t.signed = self.signed();
            t.set_concrete_width(Shape::new(vec![Some(self.width())]));
            t
        }
    }

    pub fn to_vcd_value(&self, i: u64) -> vcd::Value {
        if self.mask_xz().bit(i) {
            if self.payload().bit(i) {
                vcd::Value::Z
            } else {
                vcd::Value::X
            }
        } else if self.payload().bit(i) {
            vcd::Value::V1
        } else {
            vcd::Value::V0
        }
    }

    /// Return MSB-first byte representation for FST signal changes.
    /// Each byte is an ASCII character: b'0', b'1', b'x', or b'z'.
    pub fn to_fst_bits(&self) -> Vec<u8> {
        let width = self.width() as u64;
        let mut bits = Vec::with_capacity(width as usize);
        for i in (0..width).rev() {
            bits.push(match self.to_vcd_value(i) {
                vcd::Value::V0 => b'0',
                vcd::Value::V1 => b'1',
                vcd::Value::X => b'x',
                vcd::Value::Z => b'z',
            });
        }
        bits
    }

    pub fn as_u64_ptr(&mut self) -> Option<*mut ValueU64> {
        if let Value::U64(x) = self {
            Some(x)
        } else {
            None
        }
    }

    pub fn is_positive(&self) -> bool {
        if self.is_xz() {
            return false;
        }

        match self {
            Value::U64(x) => x.payload > 0,
            Value::BigUint(x) => !x.payload.is_zero(),
        }
    }

    pub fn is_semantically_not_positive(&self) -> bool {
        if self.is_xz() {
            return false;
        }

        match self {
            Value::U64(x) => x.signed && x.to_i64().is_some_and(|v| v <= 0),
            Value::BigUint(x) => x.signed && x.to_bigint().is_some_and(|v| v <= 0.into()),
        }
    }
}

pub fn value_u64_offset() -> isize {
    let offset = LazyCell::new(|| {
        let x = Value::new(0, 64, false);
        let value_ptr = &x as *const Value as *const u8;

        if let Value::U64(ref inner) = x {
            let u64_ptr = inner as *const ValueU64 as *const u8;
            unsafe { u64_ptr.offset_from(value_ptr) }
        } else {
            unreachable!()
        }
    });
    *offset
}

impl fmt::LowerHex for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::U64(x) => x.fmt(f),
            Self::BigUint(x) => x.fmt(f),
        }
    }
}

impl fmt::Binary for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::U64(x) => x.fmt(f),
            Self::BigUint(x) => x.fmt(f),
        }
    }
}

/// Width of a width-less based literal as the emitter sizes it: a leading
/// zero digit raises the width as if it were 1 (`'h0F` -> 5'h0F).  Shared
/// with `crates/emitter` so the IR and emitted SV agree on concatenation
/// widths.  `None` when the width is indeterminable (a bare decimal zero),
/// which the emitter leaves unsized.
pub fn calc_emitted_width(number: &str, base: u32) -> Option<usize> {
    // strnum_bitwidth panics on a decimal zero written with underscores
    // (e.g. `'d0_0`); treat it as unsized like a plain `'d0`.
    if base == 10 && number.contains('_') && number.chars().all(|c| c == '0' || c == '_') {
        return None;
    }
    let width = strnum_bitwidth::bitwidth(number, base)?;

    let width_by_digits = if number.starts_with('0') {
        let number: String = number
            .chars()
            .enumerate()
            .map(|(i, s)| if i == 0 { '1' } else { s })
            .collect();
        strnum_bitwidth::bitwidth(&number, base)?
    } else {
        width
    };

    let width = width.max(width_by_digits);
    if width >= 1 { Some(width) } else { Some(0) }
}

/// Parse a based literal into its value and the bit width its payload digits
/// need.  The payload is truncated to the declared width so the `Value`
/// variant matches `width()` (an oversized BigUint paired with a same-width
/// U64 hits `unreachable!()` in pass2 eval).  x/z fill digits truncate
/// legally (`2'hx` == `2'bxx`), so they don't count toward the needed width.
pub(crate) fn parse_based(s: &str) -> (Value, usize) {
    let x = s.replace('_', "");

    let (width, rest) = x.split_once('\'').unwrap();
    let signed = &rest[0..1] == "s";
    let rest = if signed { &rest[1..] } else { rest };
    let (base, value) = rest.split_at(1);
    let (radix, char_len, all1_char) = match base {
        "b" => (2, 1, '1'),
        "o" => (8, 3, '7'),
        "d" => (10, 0, '0'),
        "h" => (16, 4, 'f'),
        _ => unreachable!(),
    };
    let lexical_width = value.len() * char_len;

    let payload_str = value.replace(['x', 'X', 'z', 'Z'], "0");
    let mask_x: String = value
        .chars()
        .map(|x| if x == 'x' || x == 'X' { all1_char } else { '0' })
        .collect();
    let mask_z: String = value
        .chars()
        .map(|x| if x == 'z' || x == 'Z' { all1_char } else { '0' })
        .collect();

    let payload = BigUint::from_str_radix(&payload_str, radix).unwrap_or(BigUint::from(0u32));
    let mut mask_x = BigUint::from_str_radix(&mask_x, radix).unwrap_or(BigUint::from(0u32));
    let mut mask_z = BigUint::from_str_radix(&mask_z, radix).unwrap_or(BigUint::from(0u32));

    let actual_width = payload.bits().max(mask_x.bits()).max(mask_z.bits()) as usize;

    let width = if let Ok(x) = str::parse::<usize>(width) {
        if x > lexical_width && lexical_width != 0 {
            let mask_x_msb = mask_x.bit(lexical_width as u64 - 1);
            let mask_z_msb = mask_z.bit(lexical_width as u64 - 1);

            if mask_x_msb {
                let mask = ValueBigUint::gen_mask(x);
                let inv_mask = ValueBigUint::gen_mask(lexical_width);
                let msb_expand = mask ^ inv_mask;
                mask_x |= msb_expand;
            }
            if mask_z_msb {
                let mask = ValueBigUint::gen_mask(x);
                let inv_mask = ValueBigUint::gen_mask(lexical_width);
                let msb_expand = mask ^ inv_mask;
                mask_z |= msb_expand;
            }
        }
        x
    } else {
        calc_emitted_width(value, radix)
            .map(|cw| cw.max(actual_width))
            .unwrap_or(1)
    };

    let mask_xz = &mask_x | &mask_z;
    let inv_mask = ValueBigUint::gen_mask(actual_width);
    let mut payload = (payload & (&mask_xz ^ inv_mask)) | mask_z;
    let mut mask_xz = mask_xz;
    // Significant non-x/z bits only: the 1-bits that survive outside the
    // mask are the ones a narrower declared width would lose.
    let payload_width =
        (&payload & (&mask_xz ^ ValueBigUint::gen_mask(actual_width))).bits() as usize;

    // Truncate digits wider than the declared width (e.g. 8'hffff_ffff_ffff_ffff_ff).
    if actual_width > width {
        let m = ValueBigUint::gen_mask(width);
        payload &= &m;
        mask_xz &= &m;
    }

    let ret = ValueBigUint {
        payload: Box::new(payload),
        mask_xz: Box::new(mask_xz),
        width: width as u32,
        signed,
    };

    let value = if let Some(x) = ret.to_value_u64() {
        Value::U64(x)
    } else {
        Value::BigUint(ret)
    };
    (value, payload_width)
}

fn from_based_str(s: &str) -> Value {
    parse_based(s).0
}

fn from_base_less_str(s: &str) -> Value {
    let x = s.replace('_', "");
    // A base-less decimal literal is 32-bit. Parse with u64 on the common
    // path; fall back to arbitrary precision (keeping the low bits) instead
    // of panicking when the literal exceeds u64::MAX.
    let x = match str::parse::<u64>(&x) {
        Ok(x) => x,
        Err(_) => BigUint::from_str_radix(&x, 10)
            .ok()
            .and_then(|b| b.to_u64_digits().first().copied())
            .unwrap_or(0),
    };
    Value::new(x, 32, true)
}

fn from_all_bit_str(s: &str) -> Value {
    let (width, rest) = s.split_once('\'').unwrap();
    let (payload, mask_xz, width) = if width.is_empty() {
        let width = 0;
        match rest {
            "0" => (zero(), zero(), width),
            "1" => (one(), zero(), width),
            "x" | "X" => (zero(), one(), width),
            "z" | "Z" => (one(), one(), width),
            _ => unreachable!(),
        }
    } else {
        // Strip underscores (the grammar allows `1_0'1`) before parsing, like
        // from_based_str; fall back to width 0 instead of panicking when the
        // width prefix overflows usize (degenerate literal like `999...'0`).
        let width = str::parse::<usize>(&width.replace('_', "")).unwrap_or(0);
        let mask = ValueBigUint::gen_mask(width);
        match rest {
            "0" => (zero(), zero(), width),
            "1" => (mask, zero(), width),
            "x" | "X" => (zero(), mask, width),
            "z" | "Z" => (mask.clone(), mask, width),
            _ => unreachable!(),
        }
    };

    let ret = ValueBigUint {
        payload: Box::new(payload),
        mask_xz: Box::new(mask_xz),
        width: width as u32,
        signed: false,
    };

    if let Some(x) = ret.to_value_u64() {
        Value::U64(x)
    } else {
        Value::BigUint(ret)
    }
}

fn from_fixed_point_str(s: &str) -> Value {
    if let Ok(x) = str::parse::<f64>(&s.replace('_', "")) {
        Value::new(x.to_bits(), 64, false)
    } else {
        Value::new(0, 64, false)
    }
}

fn from_exponent_str(s: &str) -> Value {
    if let Ok(x) = str::parse::<f64>(&s.replace('_', "")) {
        Value::new(x.to_bits(), 64, false)
    } else {
        Value::new(0, 64, false)
    }
}

impl str::FromStr for Value {
    type Err = ();
    fn from_str(s: &str) -> Result<Self, Self::Err> {
        let ret = if s.contains('\'') {
            let (_, rest) = s.split_once('\'').unwrap();
            if rest.starts_with(['s', 'b', 'o', 'd', 'h']) {
                from_based_str(s)
            } else {
                from_all_bit_str(s)
            }
        } else if s.contains('.') {
            from_fixed_point_str(s)
        } else {
            from_base_less_str(s)
        };
        Ok(ret)
    }
}

pub enum IntegralLiteral {
    Based(Value),
    BaseLess(Value),
    AllBit(Value),
}

/// Parses `s` when it is exactly one integral number literal, digits checked
/// against the base.
pub fn parse_integral_literal(s: &str) -> Option<IntegralLiteral> {
    fn is_digits(s: &str, is_digit: impl Fn(char) -> bool) -> bool {
        !s.is_empty()
            && s.split('_')
                .all(|x| !x.is_empty() && x.chars().all(&is_digit))
    }
    let is_xz = |c: char| matches!(c, 'x' | 'X' | 'z' | 'Z');

    let Some((width, rest)) = s.split_once('\'') else {
        return is_digits(s, |c| c.is_ascii_digit())
            .then(|| IntegralLiteral::BaseLess(from_base_less_str(s)));
    };
    if !width.is_empty() && !is_digits(width, |c| c.is_ascii_digit()) {
        return None;
    }
    if matches!(rest, "0" | "1") || (rest.len() == 1 && rest.chars().all(is_xz)) {
        return Some(IntegralLiteral::AllBit(from_all_bit_str(s)));
    }

    let rest = rest.strip_prefix('s').unwrap_or(rest);
    let mut chars = rest.chars();
    let radix = match chars.next()? {
        'b' => 2,
        'o' => 8,
        'd' => 10,
        'h' => 16,
        _ => return None,
    };
    is_digits(chars.as_str(), |c| {
        c.is_digit(radix) || (radix != 10 && is_xz(c))
    })
    .then(|| IntegralLiteral::Based(from_based_str(s)))
}

impl From<&syntax_tree::Based> for Value {
    fn from(value: &syntax_tree::Based) -> Self {
        let text = value.based_token.to_string();
        from_based_str(&text)
    }
}

impl From<&syntax_tree::BaseLess> for Value {
    fn from(value: &syntax_tree::BaseLess) -> Self {
        let text = value.base_less_token.to_string();
        from_base_less_str(&text)
    }
}

impl From<&syntax_tree::AllBit> for Value {
    fn from(value: &syntax_tree::AllBit) -> Self {
        let text = value.all_bit_token.to_string();
        from_all_bit_str(&text)
    }
}

impl From<&syntax_tree::FixedPoint> for Value {
    fn from(value: &syntax_tree::FixedPoint) -> Self {
        let text = value.fixed_point_token.to_string();
        from_fixed_point_str(&text)
    }
}

impl From<&syntax_tree::Exponent> for Value {
    fn from(value: &syntax_tree::Exponent) -> Self {
        let text = value.exponent_token.to_string();
        from_exponent_str(&text)
    }
}

impl From<&Value> for vcd::Value {
    fn from(value: &Value) -> Self {
        value.to_vcd_value(0)
    }
}

impl IntoIterator for &Value {
    type Item = vcd::Value;
    type IntoIter = VcdValueIter;
    fn into_iter(self) -> Self::IntoIter {
        VcdValueIter {
            pos: 0,
            value: self.clone(),
        }
    }
}

pub struct VcdValueIter {
    pos: u64,
    value: Value,
}

impl Iterator for VcdValueIter {
    type Item = vcd::Value;
    fn next(&mut self) -> Option<Self::Item> {
        let width = self.value.width() as u64;
        if self.pos < width {
            let value = self.value.to_vcd_value(width - self.pos - 1);
            self.pos += 1;
            Some(value)
        } else {
            None
        }
    }
}

/// Type for packed logic array defined by IEEE 1800-2023 H.10.1.2
#[repr(C)]
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct SvLogicVecVal {
    pub aval: u32,
    pub bval: u32,
}

impl From<&[SvLogicVecVal]> for Value {
    fn from(value: &[SvLogicVecVal]) -> Self {
        let width = (value.len() * 32) as u32;

        if width > 64 {
            let mut payload = BigUint::zero();
            let mut mask_xz = BigUint::zero();

            for val in value.iter().rev() {
                payload <<= 32;
                mask_xz <<= 32;
                payload |= BigUint::from(val.aval ^ val.bval);
                mask_xz |= BigUint::from(val.bval);
            }

            Value::BigUint(ValueBigUint {
                payload: Box::new(payload),
                mask_xz: Box::new(mask_xz),
                width,
                signed: false,
            })
        } else {
            let mut payload = 0u64;
            let mut mask_xz = 0u64;

            for val in value.iter().rev() {
                payload <<= 32;
                mask_xz <<= 32;
                payload |= (val.aval ^ val.bval) as u64;
                mask_xz |= val.bval as u64;
            }

            Value::U64(ValueU64 {
                payload,
                mask_xz,
                width,
                signed: false,
            })
        }
    }
}

impl From<&Value> for Vec<SvLogicVecVal> {
    fn from(value: &Value) -> Self {
        let mut ret = vec![];
        let len = if value.width().is_multiple_of(32) {
            value.width() / 32
        } else {
            value.width() / 32 + 1
        };

        match value {
            Value::U64(x) => {
                let mut payload = x.payload;
                let mut mask_xz = x.mask_xz;

                for _ in 0..len {
                    let payload_u32 = (payload & 0xffffffff) as u32;
                    let mask_xz_u32 = (mask_xz & 0xffffffff) as u32;
                    let aval = payload_u32 ^ mask_xz_u32;
                    let bval = mask_xz_u32;
                    ret.push(SvLogicVecVal { aval, bval });

                    payload >>= 32;
                    mask_xz >>= 32;
                }
            }
            Value::BigUint(x) => {
                let payload = x.payload.to_u32_digits();
                let mask_xz = x.mask_xz.to_u32_digits();

                for i in 0..len {
                    let payload_u32 = *payload.get(i).unwrap_or(&0);
                    let mask_xz_u32 = *mask_xz.get(i).unwrap_or(&0);
                    let aval = payload_u32 ^ mask_xz_u32;
                    let bval = mask_xz_u32;
                    ret.push(SvLogicVecVal { aval, bval });
                }
            }
        }

        ret
    }
}

#[derive(Clone, Debug, Default)]
pub struct MaskCache {
    table: HashMap<usize, BigUint>,
}

impl MaskCache {
    pub fn get(&mut self, width: usize) -> &BigUint {
        self.table
            .entry(width)
            .or_insert_with(|| ValueBigUint::gen_mask(width));

        self.table.get(&width).unwrap()
    }
}

#[cfg(test)]
thread_local! {
    static CONCATENATED_BITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{Op, TypeKind};
    use std::str::FromStr;

    #[test]
    fn select() {
        let x00 = Value::new(0x000, 10, false);
        let x01 = Value::new(0x01a, 10, false);
        let x02 = Value::new(0x3ff, 10, false);

        let x00 = x00.select(1, 0);
        let x01 = x01.select(4, 1);
        let x02 = x02.select(9, 8);

        assert_eq!(&format!("{:x}", x00), "2'h0");
        assert_eq!(&format!("{:x}", x01), "4'hd");
        assert_eq!(&format!("{:x}", x02), "2'h3");

        let x10 = Value::new_biguint(BigUint::from_slice(&[0xf0f0, 0xe0e0, 0xd0d0]), 80, false);
        let x11 = Value::new_biguint(BigUint::from_slice(&[0xf0f0, 0xe0e0, 0xd0d0]), 80, false);
        let x12 = Value::new_biguint(BigUint::from_slice(&[0xf0f0, 0xe0e0, 0xd0d0]), 80, false);

        let x10 = x10.select(15, 2);
        let x11 = x11.select(31, 3);
        let x12 = x12.select(79, 8);

        assert_eq!(&format!("{:x}", x10), "14'h3c3c");
        assert_eq!(&format!("{:x}", x11), "29'h00001e1e");
        assert_eq!(&format!("{:x}", x12), "72'hd0d00000e0e00000f0");
    }

    #[test]
    fn trunc() {
        let mut x00 = Value::new(0x000, 10, false);
        let mut x01 = Value::new(0x01a, 10, false);
        let mut x02 = Value::new(0x3ff, 10, false);

        x00.trunc(4);
        x01.trunc(5);
        x02.trunc(6);

        assert_eq!(&format!("{:x}", x00), "4'h0");
        assert_eq!(&format!("{:x}", x01), "5'h1a");
        assert_eq!(&format!("{:x}", x02), "6'h3f");

        let mut x10 = Value::new_biguint(BigUint::from_slice(&[0xf0f0, 0xe0e0, 0xd0d0]), 80, false);
        let mut x11 = Value::new_biguint(BigUint::from_slice(&[0xf0f0, 0xe0e0, 0xd0d0]), 80, false);
        let mut x12 = Value::new_biguint(BigUint::from_slice(&[0xf0f0, 0xe0e0, 0xd0d0]), 80, false);

        x10.trunc(16);
        x11.trunc(32);
        x12.trunc(72);

        assert_eq!(&format!("{:x}", x10), "16'hf0f0");
        assert_eq!(&format!("{:x}", x11), "32'h0000f0f0");
        assert_eq!(&format!("{:x}", x12), "72'hd00000e0e00000f0f0");
    }

    #[test]
    fn repeat_matches_bit_strings_and_preserves_xz() {
        for literal in [
            "1'b1",
            "8'b10xz0101",
            "37'h12xz89abc",
            "65'h123456789abcdefxz",
        ] {
            let mut value = from_based_str(literal);
            for signed in [false, true] {
                value.set_signed(signed);
                let pattern = format!("{:b}", value);
                let pattern = pattern.split_once('b').unwrap().1;
                for count in [0, 1, 2, 3, 7, 8, 9, 17] {
                    let repeated = value.repeat(count);
                    assert_eq!(repeated.width(), value.width() * count);
                    assert!(!repeated.signed());
                    if count != 0 {
                        assert_eq!(
                            format!("{:b}", repeated),
                            format!("{}'b{}", repeated.width(), pattern.repeat(count))
                        );
                    } else {
                        assert_eq!(repeated.to_u64(), Some(0));
                    }
                }
            }
        }
    }

    #[test]
    fn repeat_bit_copying_work_is_linear_in_result_width() {
        let value = from_based_str("8'b10xz0101");
        for count in [1, 31, 32, 33, 1024, 1_000_003] {
            CONCATENATED_BITS.set(0);
            let repeated = value.repeat(count);
            let work = CONCATENATED_BITS.get();
            assert!(work <= 4 * repeated.width(), "count={count}, work={work}");
            for index in [0, count / 2, count - 1] {
                assert_eq!(repeated.select(index * 8 + 7, index * 8), value);
            }
            eprintln!(
                "constant repeat count={count} width={} copied_bits={work}",
                repeated.width()
            );
        }
    }

    #[test]
    fn concat() {
        let x00 = Value::new(0x000, 10, false);
        let x01 = Value::new(0x01a, 10, false);
        let x02 = Value::new(0x3ff, 10, false);

        let x00 = x00.concat(&x01);
        let x01 = x01.concat(&x02);
        let x02 = x02.concat(&x00);

        assert_eq!(&format!("{:x}", x00), "20'h0001a");
        assert_eq!(&format!("{:x}", x01), "20'h06bff");
        assert_eq!(&format!("{:x}", x02), "30'h3ff0001a");

        let x10 = Value::new_biguint(BigUint::from_slice(&[0xf0f0, 0xe0e0, 0xd0d0]), 80, false);
        let x11 = Value::new_biguint(BigUint::from_slice(&[0xc0c0, 0xb0b0, 0xa0a0]), 80, false);
        let x12 = Value::new_biguint(BigUint::from_slice(&[0x9090, 0x8080, 0x7070]), 80, false);

        let x10 = x10.concat(&x11);
        let x11 = x11.concat(&x12);
        let x12 = x12.concat(&x10);

        assert_eq!(
            &format!("{:x}", x10),
            "160'hd0d00000e0e00000f0f0a0a00000b0b00000c0c0"
        );
        assert_eq!(
            &format!("{:x}", x11),
            "160'ha0a00000b0b00000c0c070700000808000009090"
        );
        assert_eq!(
            &format!("{:x}", x12),
            "240'h70700000808000009090d0d00000e0e00000f0f0a0a00000b0b00000c0c0"
        );
    }

    #[test]
    fn value_format() {
        let x00 = Value::new(0x000, 10, false);
        let x01 = Value::new(0x01a, 10, false);
        let x02 = Value::new(0x3ff, 10, false);

        assert_eq!(&format!("{:x}", x00), "10'h000");
        assert_eq!(&format!("{:x}", x01), "10'h01a");
        assert_eq!(&format!("{:x}", x02), "10'h3ff");
        assert_eq!(&format!("{:b}", x00), "10'b0000000000");
        assert_eq!(&format!("{:b}", x01), "10'b0000011010");
        assert_eq!(&format!("{:b}", x02), "10'b1111111111");

        let x10 = Value::new(0x000, 80, false);
        let x11 = Value::new(0x01a, 80, false);
        let x12 = Value::new(0x3ff, 80, false);
        let x13 = Value::new_biguint(BigUint::from_slice(&[0xf0f0, 0xe0e0, 0xd0d0]), 80, false);

        assert_eq!(&format!("{:x}", x10), "80'h00000000000000000000");
        assert_eq!(&format!("{:x}", x11), "80'h0000000000000000001a");
        assert_eq!(&format!("{:x}", x12), "80'h000000000000000003ff");
        assert_eq!(&format!("{:x}", x13), "80'hd0d00000e0e00000f0f0");
        assert_eq!(
            &format!("{:b}", x10),
            "80'b00000000000000000000000000000000000000000000000000000000000000000000000000000000"
        );
        assert_eq!(
            &format!("{:b}", x11),
            "80'b00000000000000000000000000000000000000000000000000000000000000000000000000011010"
        );
        assert_eq!(
            &format!("{:b}", x12),
            "80'b00000000000000000000000000000000000000000000000000000000000000000000001111111111"
        );
        assert_eq!(
            &format!("{:b}", x13),
            "80'b11010000110100000000000000000000111000001110000000000000000000001111000011110000"
        );

        let x20 = Value::new_x(10, false);
        let x21 = Value::new_z(10, false);
        let x22 = Value::new_x(80, false);
        let x23 = Value::new_z(80, false);

        assert_eq!(&format!("{:x}", x20), "10'hxxx");
        assert_eq!(&format!("{:x}", x21), "10'hzzz");
        assert_eq!(&format!("{:x}", x22), "80'hxxxxxxxxxxxxxxxxxxxx");
        assert_eq!(&format!("{:x}", x23), "80'hzzzzzzzzzzzzzzzzzzzz");
        assert_eq!(&format!("{:b}", x20), "10'bxxxxxxxxxx");
        assert_eq!(&format!("{:b}", x21), "10'bzzzzzzzzzz");
        assert_eq!(
            &format!("{:b}", x22),
            "80'bxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx"
        );
        assert_eq!(
            &format!("{:b}", x23),
            "80'bzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"
        );
    }

    #[test]
    fn shift_wide_amount() {
        // A shift amount whose operand type is wider than 64 bits is stored as a
        // BigUint, which to_usize() cannot read; an in-range amount must still
        // shift rather than give x (0 in 2-state).
        let mut mc = MaskCache::default();
        let x = Value::from_str("8'h80").unwrap();

        // In-range wide amount: 0x80 >> 1 == 0x40 (was 8'hxx).
        let amt1 = Value::from_str("70'd1").unwrap();
        let r = Op::LogicShiftR.eval_value_binary(&x, &amt1, 8, false, &mut mc);
        assert_eq!(format!("{:x}", r), "8'h40");

        // Out-of-range wide amount (>= width): logical shift saturates to 0.
        let amt256 = Value::from_str("70'd256").unwrap();
        let r = Op::LogicShiftR.eval_value_binary(&x, &amt256, 8, false, &mut mc);
        assert_eq!(format!("{:x}", r), "8'h00");
    }

    #[test]
    fn wide_value_truth_and_count() {
        let v = |s: &str| Value::from_str(s).unwrap();
        assert_eq!(v("128'h1_0000_0000_0000_0000").truth(), Some(true));
        assert_eq!(v("128'd1").truth(), Some(true));
        assert_eq!(v("128'd0").truth(), Some(false));
        assert_eq!(v("70'bx1").truth(), Some(true));
        assert_eq!(v("70'bx0").truth(), None);
        assert_eq!(v("4'b1x").truth(), Some(true));
        assert_eq!(v("4'b0z").truth(), None);

        assert_eq!(v("128'd2").to_usize_saturating(), Some(2));
        assert_eq!(
            v("128'h1_0000_0000_0000_0000").to_usize_saturating(),
            Some(usize::MAX)
        );
        assert_eq!(v("128'bx").to_usize_saturating(), None);

        // Writing a wider value into a narrow one keeps its low bits.
        let mut n = Value::new(0, 8, false);
        n.assign(v("128'h1_0000_0000_0000_00a5"), 7, 0);
        assert_eq!(n.to_u64(), Some(0xa5));
        assert_eq!(v("128'h1_0000_0000_0000_00a5").payload_u64(), 0xa5);
    }

    #[test]
    fn int_to_float_cast_keeps_sign() {
        use crate::ir::convert_cast;
        // A narrow signed value must sign-extend before reinterpreting: i8 -2
        // (0xFE) -> -2.0, not +254.0 (the width-masked payload read as positive).
        let v = Value::new(0xFE, 8, true);
        let r = convert_cast(v, &TypeKind::Bit, &TypeKind::F32, 32);
        assert_eq!(f32::from_bits(r.to_u64().unwrap() as u32), -2.0);

        let v = Value::new(0xFE, 8, true);
        let r = convert_cast(v, &TypeKind::Bit, &TypeKind::F64, 64);
        assert_eq!(f64::from_bits(r.to_u64().unwrap()), -2.0);

        // Unsigned stays positive.
        let v = Value::new(0xFE, 8, false);
        let r = convert_cast(v, &TypeKind::Bit, &TypeKind::F32, 32);
        assert_eq!(f32::from_bits(r.to_u64().unwrap() as u32), 254.0);
    }

    #[test]
    fn relational_width0_operands_no_overflow() {
        // Width-0 signed operands (the `'0`/`'1` unbased-unsized sentinels) made
        // the relational ops compute `64 - 0 == 64` and shift-overflow (debug
        // panic). All four comparisons must evaluate without overflow.
        let mut mc = MaskCache::default();
        let a = Value::new(0, 0, true);
        let b = Value::new(0, 0, true);
        for op in [Op::Greater, Op::GreaterEq, Op::Less, Op::LessEq] {
            let r = op.eval_value_binary(&a, &b, 1, true, &mut mc);
            // 0 vs 0: `>`/`<` are false, `>=`/`<=` are true; mainly: no panic.
            let expect = if matches!(op, Op::GreaterEq | Op::LessEq) {
                "1'h1"
            } else {
                "1'h0"
            };
            assert_eq!(format!("{:x}", r), expect, "{op:?}");
        }
    }

    #[test]
    fn xz_parse_format() {
        let x0 = Value::from_str("1'bx").unwrap();
        let x1 = Value::from_str("2'bx").unwrap();
        let x2 = Value::from_str("3'bx").unwrap();
        let x3 = Value::from_str("4'bx").unwrap();
        let x4 = Value::from_str("2'b0x").unwrap();
        let x5 = Value::from_str("3'b0x").unwrap();
        let x6 = Value::from_str("4'b0x").unwrap();

        assert_eq!(&format!("{:x}", x0), "1'hx");
        assert_eq!(&format!("{:x}", x1), "2'hx");
        assert_eq!(&format!("{:x}", x2), "3'hx");
        assert_eq!(&format!("{:x}", x3), "4'hx");
        assert_eq!(&format!("{:x}", x4), "2'hX");
        assert_eq!(&format!("{:x}", x5), "3'hX");
        assert_eq!(&format!("{:x}", x6), "4'hX");
        assert_eq!(&format!("{:b}", x0), "1'bx");
        assert_eq!(&format!("{:b}", x1), "2'bxx");
        assert_eq!(&format!("{:b}", x2), "3'bxxx");
        assert_eq!(&format!("{:b}", x3), "4'bxxxx");
        assert_eq!(&format!("{:b}", x4), "2'b0x");
        assert_eq!(&format!("{:b}", x5), "3'b00x");
        assert_eq!(&format!("{:b}", x6), "4'b000x");
    }

    #[test]
    fn integral_literal() {
        let parse = |s: &str| match parse_integral_literal(s) {
            Some(IntegralLiteral::Based(x)) => Some(("based", format!("{x:x}"))),
            Some(IntegralLiteral::BaseLess(x)) => Some(("base-less", format!("{x:x}"))),
            Some(IntegralLiteral::AllBit(x)) => Some(("all-bit", format!("{x:x}"))),
            None => None,
        };
        assert_eq!(parse("1_000"), Some(("base-less", "32'sh000003e8".into())));
        assert_eq!(parse("8'hff"), Some(("based", "8'hff".into())));
        assert_eq!(parse("4'sb1010"), Some(("based", "4'sha".into())));
        assert_eq!(parse("'hf"), Some(("based", "4'hf".into())));
        assert_eq!(parse("'1"), Some(("all-bit", "'1".into())));
        assert_eq!(parse("4'z"), Some(("all-bit", "4'hz".into())));

        for s in [
            "", "FOO", "-1", "1.5", " 8", "1__0", "_1", "8'", "8'h", "8'b2", "8'o8", "8'dx",
            "8'hg", "8'q1", "a'h1", "'01",
        ] {
            assert!(parse_integral_literal(s).is_none(), "{s:?}");
        }
    }

    #[test]
    fn parse() {
        let x00 = Value::from_str("10'b101").unwrap();
        let x01 = Value::from_str("10'o123").unwrap();
        let x02 = Value::from_str("10'd123").unwrap();
        let x03 = Value::from_str("10'h12f").unwrap();
        let x04 = Value::from_str("10'sb101").unwrap();
        let x05 = Value::from_str("10'so123").unwrap();
        let x06 = Value::from_str("10'sd123").unwrap();
        let x07 = Value::from_str("10'sh12f").unwrap();
        let x08 = Value::from_str("'0").unwrap();
        let x09 = Value::from_str("'1").unwrap();
        let x10 = Value::from_str("'x").unwrap();
        let x11 = Value::from_str("'z").unwrap();
        let x12 = Value::from_str("10'0").unwrap();
        let x13 = Value::from_str("10'1").unwrap();
        let x14 = Value::from_str("10'x").unwrap();
        let x15 = Value::from_str("10'z").unwrap();
        let x16 = Value::from_str("1").unwrap();
        let x17 = Value::from_str("10").unwrap();
        let x18 = Value::from_str("100").unwrap();
        let x19 = Value::from_str("1000").unwrap();
        let x20 = Value::from_str("1.0").unwrap();
        let x21 = Value::from_str("1.11").unwrap();
        let x22 = Value::from_str("1.0e10").unwrap();
        let x23 = Value::from_str("1.11e10").unwrap();

        assert_eq!(&format!("{:x}", x00), "10'h005");
        assert_eq!(&format!("{:x}", x01), "10'h053");
        assert_eq!(&format!("{:x}", x02), "10'h07b");
        assert_eq!(&format!("{:x}", x03), "10'h12f");
        assert_eq!(&format!("{:x}", x04), "10'sh005");
        assert_eq!(&format!("{:x}", x05), "10'sh053");
        assert_eq!(&format!("{:x}", x06), "10'sh07b");
        assert_eq!(&format!("{:x}", x07), "10'sh12f");
        assert_eq!(&format!("{:x}", x08), "'0");
        assert_eq!(&format!("{:x}", x09), "'1");
        assert_eq!(&format!("{:x}", x10), "'x");
        assert_eq!(&format!("{:x}", x11), "'z");
        assert_eq!(&format!("{:x}", x12), "10'h000");
        assert_eq!(&format!("{:x}", x13), "10'h3ff");
        assert_eq!(&format!("{:x}", x14), "10'hxxx");
        assert_eq!(&format!("{:x}", x15), "10'hzzz");
        assert_eq!(&format!("{:x}", x16), "32'sh00000001");
        assert_eq!(&format!("{:x}", x17), "32'sh0000000a");
        assert_eq!(&format!("{:x}", x18), "32'sh00000064");
        assert_eq!(&format!("{:x}", x19), "32'sh000003e8");
        assert_eq!(&format!("{:x}", x20), "64'h3ff0000000000000");
        assert_eq!(&format!("{:x}", x21), "64'h3ff1c28f5c28f5c3");
        assert_eq!(&format!("{:x}", x22), "64'h4202a05f20000000");
        assert_eq!(&format!("{:x}", x23), "64'h4204ace478000000");
    }

    #[test]
    fn test_mask() {
        assert_eq!(format!("{:x}", ValueU64::gen_mask(1)), "1");
        assert_eq!(format!("{:x}", ValueU64::gen_mask(2)), "3");
        assert_eq!(format!("{:x}", ValueU64::gen_mask(3)), "7");
        assert_eq!(format!("{:x}", ValueU64::gen_mask(10)), "3ff");
        assert_eq!(format!("{:x}", ValueU64::gen_mask(59)), "7ffffffffffffff");
        assert_eq!(
            format!("{:x}", ValueBigUint::gen_mask(90)),
            "3ffffffffffffffffffffff"
        );
    }

    #[test]
    fn bit_expand() {
        // x = 8'h11 ; $display("%b", x); // 0000000000010001
        // x = 8'hf2 ; $display("%b", x); // 0000000011110010
        // x = 8'hx3 ; $display("%b", x); // 00000000xxxx0011
        // x = 8'hz4 ; $display("%b", x); // 00000000zzzz0100
        // x = 8'sh15; $display("%b", x); // 0000000000010101
        // x = 8'shf6; $display("%b", x); // 1111111111110110
        // x = 8'shx7; $display("%b", x); // xxxxxxxxxxxx0111
        // x = 8'shz8; $display("%b", x); // zzzzzzzzzzzz1000

        let x00 = Value::from_str("8'h11").unwrap();
        let x01 = Value::from_str("8'hf2").unwrap();
        let x02 = Value::from_str("8'hx3").unwrap();
        let x03 = Value::from_str("8'hz4").unwrap();
        let x04 = Value::from_str("8'sh15").unwrap();
        let x05 = Value::from_str("8'shf6").unwrap();
        let x06 = Value::from_str("8'shx7").unwrap();
        let x07 = Value::from_str("8'shz8").unwrap();
        let x00 = x00.expand(16, true);
        let x01 = x01.expand(16, true);
        let x02 = x02.expand(16, true);
        let x03 = x03.expand(16, true);
        let x04 = x04.expand(16, true);
        let x05 = x05.expand(16, true);
        let x06 = x06.expand(16, true);
        let x07 = x07.expand(16, true);
        assert_eq!(format!("{:b}", x00.as_ref()), "16'b0000000000010001");
        assert_eq!(format!("{:b}", x01.as_ref()), "16'b0000000011110010");
        assert_eq!(format!("{:b}", x02.as_ref()), "16'b00000000xxxx0011");
        assert_eq!(format!("{:b}", x03.as_ref()), "16'b00000000zzzz0100");
        assert_eq!(format!("{:b}", x04.as_ref()), "16'sb0000000000010101");
        assert_eq!(format!("{:b}", x05.as_ref()), "16'sb1111111111110110");
        assert_eq!(format!("{:b}", x06.as_ref()), "16'sbxxxxxxxxxxxx0111");
        assert_eq!(format!("{:b}", x07.as_ref()), "16'sbzzzzzzzzzzzz1000");

        let x00 = Value::from_str("8'h11").unwrap();
        let x01 = Value::from_str("8'hf2").unwrap();
        let x02 = Value::from_str("8'hx3").unwrap();
        let x03 = Value::from_str("8'hz4").unwrap();
        let x04 = Value::from_str("8'sh15").unwrap();
        let x05 = Value::from_str("8'shf6").unwrap();
        let x06 = Value::from_str("8'shx7").unwrap();
        let x07 = Value::from_str("8'shz8").unwrap();
        let x00 = x00.expand(68, true);
        let x01 = x01.expand(68, true);
        let x02 = x02.expand(68, true);
        let x03 = x03.expand(68, true);
        let x04 = x04.expand(68, true);
        let x05 = x05.expand(68, true);
        let x06 = x06.expand(68, true);
        let x07 = x07.expand(68, true);
        assert_eq!(format!("{:x}", x00.as_ref()), "68'h00000000000000011");
        assert_eq!(format!("{:x}", x01.as_ref()), "68'h000000000000000f2");
        assert_eq!(format!("{:x}", x02.as_ref()), "68'h000000000000000x3");
        assert_eq!(format!("{:x}", x03.as_ref()), "68'h000000000000000z4");
        assert_eq!(format!("{:x}", x04.as_ref()), "68'sh00000000000000015");
        assert_eq!(format!("{:x}", x05.as_ref()), "68'shffffffffffffffff6");
        assert_eq!(format!("{:x}", x06.as_ref()), "68'shxxxxxxxxxxxxxxxx7");
        assert_eq!(format!("{:x}", x07.as_ref()), "68'shzzzzzzzzzzzzzzzz8");
    }

    #[test]
    fn all_bit_expand() {
        // Unsized all_bit literals (width=0) must be materialized by
        // replicating the 1-bit pattern across the target width, including
        // widths <= 64.
        let all0 = Value::from_str("'0").unwrap();
        let all1 = Value::from_str("'1").unwrap();
        let allx = Value::from_str("'x").unwrap();
        let allz = Value::from_str("'z").unwrap();

        assert_eq!(format!("{:b}", all0.expand(2, false).as_ref()), "2'b00");
        assert_eq!(format!("{:b}", all1.expand(2, false).as_ref()), "2'b11");
        assert_eq!(format!("{:b}", allx.expand(2, false).as_ref()), "2'bxx");
        assert_eq!(format!("{:b}", allz.expand(2, false).as_ref()), "2'bzz");

        assert_eq!(
            format!("{:x}", all0.expand(64, false).as_ref()),
            "64'h0000000000000000"
        );
        assert_eq!(
            format!("{:x}", all1.expand(64, false).as_ref()),
            "64'hffffffffffffffff"
        );

        assert_eq!(
            format!("{:x}", all0.expand(128, false).as_ref()),
            "128'h00000000000000000000000000000000"
        );
        assert_eq!(
            format!("{:x}", all1.expand(128, false).as_ref()),
            "128'hffffffffffffffffffffffffffffffff"
        );

        // `x == '1` must compare against the width-filled pattern, not 1.
        let two_b11 = Value::from_str("2'b11").unwrap();
        let two_b01 = Value::from_str("2'b01").unwrap();
        let mut cache = MaskCache::default();
        let eq_op = Op::Eq;
        let r0 = eq_op.eval_value_binary(&two_b11, &all1, 1, false, &mut cache);
        let r1 = eq_op.eval_value_binary(&two_b01, &all1, 1, false, &mut cache);
        assert_eq!(format!("{:b}", r0), "1'b1");
        assert_eq!(format!("{:b}", r1), "1'b0");
    }

    #[test]
    fn assign_into_all_x_biguint() {
        // Writing a 2-state bit (mask_xz=0) via `assign` into a single
        // position of a 4-state BigUint must clear mask_xz at that bit
        // even when the incoming value is a U64 (triggering variant
        // conversion).
        use num_bigint::BigUint;

        let all_ones: BigUint = (BigUint::from(1u8) << 128u32) - BigUint::from(1u8);
        let mut reversed = Value::BigUint(ValueBigUint {
            payload: Box::new(BigUint::from(0u64)),
            mask_xz: Box::new(all_ones.clone()),
            width: 128,
            signed: false,
        });

        for i in 0usize..128 {
            let j = 127 - i;
            let bit = if j == 127 { 1u64 } else { 0u64 };
            let v = Value::new(bit, 1, false);
            reversed.assign(v, i, i);
        }

        match reversed {
            Value::BigUint(r) => {
                assert_eq!(*r.payload, BigUint::from(1u64));
                assert_eq!(*r.mask_xz, BigUint::from(0u64));
            }
            Value::U64(_) => panic!("expected BigUint"),
        }
    }

    #[test]
    fn assign_mixed_u64_biguint() {
        // Assigning a narrow U64 into a BigUint target (and vice versa)
        // must succeed instead of hitting `unreachable!()` — this is what
        // `bits[i] = '1` on a logic<128> does.
        let mut target = Value::new(0, 128, false);
        let one_bit = Value::new(1, 1, false);
        target.assign(one_bit, 127, 127);
        assert_eq!(
            format!("{:x}", target),
            "128'h80000000000000000000000000000000"
        );

        let mut target = Value::new(0, 128, false);
        let one_bit = Value::new(1, 1, false);
        target.assign(one_bit, 63, 63);
        assert_eq!(
            format!("{:x}", target),
            "128'h00000000000000008000000000000000"
        );

        let mut target = Value::new(0, 128, false);
        let nibble = Value::new(0xf, 4, false);
        target.assign(nibble, 67, 64);
        assert_eq!(
            format!("{:x}", target),
            "128'h000000000000000f0000000000000000"
        );
    }

    #[test]
    fn signed_unsigned() {
        //x = 8'shf2 + 8'hf2           ; $display("%b", x); // 0000000111100100
        //x = (8'shf2 + 8'shf2) + 8'hf2; $display("%b", x); // 0000001011010110

        let op = Op::Add;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'shf2").unwrap();
        let x01 = Value::from_str("8'hf2").unwrap();
        let x10 = op.eval_value_binary(&x00, &x01, 16, false, &mut cache);
        let x11 = op.eval_value_binary(
            &op.eval_value_binary(&x00, &x00, 16, false, &mut cache),
            &x01,
            16,
            false,
            &mut cache,
        );
        assert_eq!(format!("{:b}", x10), "16'b0000000111100100");
        assert_eq!(format!("{:b}", x11), "16'b0000001011010110");
    }

    #[test]
    fn sv_logic_vec_val() {
        let x00 = Value::from_str("8'h11").unwrap();
        let x01 = Value::from_str("8'hf2").unwrap();
        let x02 = Value::from_str("8'hx3").unwrap();
        let x03 = Value::from_str("8'hz4").unwrap();
        let x04 = Value::from_str("68'h11").unwrap();
        let x05 = Value::from_str("68'hf2").unwrap();
        let x06 = Value::from_str("68'hx3").unwrap();
        let x07 = Value::from_str("68'hz4").unwrap();

        let x00: Vec<SvLogicVecVal> = (&x00).into();
        let x01: Vec<SvLogicVecVal> = (&x01).into();
        let x02: Vec<SvLogicVecVal> = (&x02).into();
        let x03: Vec<SvLogicVecVal> = (&x03).into();
        let x04: Vec<SvLogicVecVal> = (&x04).into();
        let x05: Vec<SvLogicVecVal> = (&x05).into();
        let x06: Vec<SvLogicVecVal> = (&x06).into();
        let x07: Vec<SvLogicVecVal> = (&x07).into();

        assert_eq!(x00[0].aval, 0x11);
        assert_eq!(x00[0].bval, 0);
        assert_eq!(x01[0].aval, 0xf2);
        assert_eq!(x01[0].bval, 0);
        assert_eq!(x02[0].aval, 0xf3);
        assert_eq!(x02[0].bval, 0xf0);
        assert_eq!(x03[0].aval, 0x4);
        assert_eq!(x03[0].bval, 0xf0);
        assert_eq!(x04[0].aval, 0x11);
        assert_eq!(x04[0].bval, 0);
        assert_eq!(x04[1].aval, 0);
        assert_eq!(x04[1].bval, 0);
        assert_eq!(x05[0].aval, 0xf2);
        assert_eq!(x05[0].bval, 0);
        assert_eq!(x05[1].aval, 0);
        assert_eq!(x05[1].bval, 0);
        assert_eq!(x06[0].aval, 0xfffffff3);
        assert_eq!(x06[0].bval, 0xfffffff0);
        assert_eq!(x06[1].aval, 0xffffffff);
        assert_eq!(x06[1].bval, 0xffffffff);
        assert_eq!(x07[0].aval, 0x4);
        assert_eq!(x07[0].bval, 0xfffffff0);
        assert_eq!(x07[1].aval, 0);
        assert_eq!(x07[1].bval, 0xffffffff);

        let x00: Value = x00.as_slice().into();
        let x01: Value = x01.as_slice().into();
        let x02: Value = x02.as_slice().into();
        let x03: Value = x03.as_slice().into();
        let x04: Value = x04.as_slice().into();
        let x05: Value = x05.as_slice().into();
        let x06: Value = x06.as_slice().into();
        let x07: Value = x07.as_slice().into();

        assert_eq!(format!("{:x}", x00), "32'h00000011");
        assert_eq!(format!("{:x}", x01), "32'h000000f2");
        assert_eq!(format!("{:x}", x02), "32'h000000x3");
        assert_eq!(format!("{:x}", x03), "32'h000000z4");
        assert_eq!(format!("{:x}", x04), "96'h000000000000000000000011");
        assert_eq!(format!("{:x}", x05), "96'h0000000000000000000000f2");
        assert_eq!(format!("{:x}", x06), "96'h0000000xxxxxxxxxxxxxxxx3");
        assert_eq!(format!("{:x}", x07), "96'h0000000zzzzzzzzzzzzzzzz4");
    }

    #[test]
    fn unary_add() {
        //x = +8'h11 ; $display("%b", x); // 0000000000010001
        //x = +8'hf2 ; $display("%b", x); // 0000000011110010
        //x = +8'hx3 ; $display("%b", x); // 00000000xxxx0011
        //x = +8'hz4 ; $display("%b", x); // 00000000zzzz0100
        //x = +8'sh15; $display("%b", x); // 0000000000010101
        //x = +8'shf6; $display("%b", x); // 1111111111110110
        //x = +8'shx7; $display("%b", x); // xxxxxxxxxxxx0111
        //x = +8'shz8; $display("%b", x); // zzzzzzzzzzzz1000

        let op = Op::Add;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'h11").unwrap();
        let x01 = Value::from_str("8'hf2").unwrap();
        let x02 = Value::from_str("8'hx3").unwrap();
        let x03 = Value::from_str("8'hz4").unwrap();
        let x04 = Value::from_str("8'sh15").unwrap();
        let x05 = Value::from_str("8'shf6").unwrap();
        let x06 = Value::from_str("8'shx7").unwrap();
        let x07 = Value::from_str("8'shz8").unwrap();
        let x00 = op.eval_value_unary(&x00, 16, false, &mut cache);
        let x01 = op.eval_value_unary(&x01, 16, false, &mut cache);
        let x02 = op.eval_value_unary(&x02, 16, false, &mut cache);
        let x03 = op.eval_value_unary(&x03, 16, false, &mut cache);
        let x04 = op.eval_value_unary(&x04, 16, true, &mut cache);
        let x05 = op.eval_value_unary(&x05, 16, true, &mut cache);
        let x06 = op.eval_value_unary(&x06, 16, true, &mut cache);
        let x07 = op.eval_value_unary(&x07, 16, true, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b0000000000010001");
        assert_eq!(format!("{:b}", x01), "16'b0000000011110010");
        assert_eq!(format!("{:b}", x02), "16'b00000000xxxx0011");
        assert_eq!(format!("{:b}", x03), "16'b00000000zzzz0100");
        assert_eq!(format!("{:b}", x04), "16'sb0000000000010101");
        assert_eq!(format!("{:b}", x05), "16'sb1111111111110110");
        assert_eq!(format!("{:b}", x06), "16'sbxxxxxxxxxxxx0111");
        assert_eq!(format!("{:b}", x07), "16'sbzzzzzzzzzzzz1000");

        let x00 = Value::from_str("8'h11").unwrap();
        let x01 = Value::from_str("8'hf2").unwrap();
        let x02 = Value::from_str("8'hx3").unwrap();
        let x03 = Value::from_str("8'hz4").unwrap();
        let x04 = Value::from_str("8'sh15").unwrap();
        let x05 = Value::from_str("8'shf6").unwrap();
        let x06 = Value::from_str("8'shx7").unwrap();
        let x07 = Value::from_str("8'shz8").unwrap();
        let x00 = op.eval_value_unary(&x00, 68, false, &mut cache);
        let x01 = op.eval_value_unary(&x01, 68, false, &mut cache);
        let x02 = op.eval_value_unary(&x02, 68, false, &mut cache);
        let x03 = op.eval_value_unary(&x03, 68, false, &mut cache);
        let x04 = op.eval_value_unary(&x04, 68, true, &mut cache);
        let x05 = op.eval_value_unary(&x05, 68, true, &mut cache);
        let x06 = op.eval_value_unary(&x06, 68, true, &mut cache);
        let x07 = op.eval_value_unary(&x07, 68, true, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'h00000000000000011");
        assert_eq!(format!("{:x}", x01), "68'h000000000000000f2");
        assert_eq!(format!("{:x}", x02), "68'h000000000000000x3");
        assert_eq!(format!("{:x}", x03), "68'h000000000000000z4");
        assert_eq!(format!("{:x}", x04), "68'sh00000000000000015");
        assert_eq!(format!("{:x}", x05), "68'shffffffffffffffff6");
        assert_eq!(format!("{:x}", x06), "68'shxxxxxxxxxxxxxxxx7");
        assert_eq!(format!("{:x}", x07), "68'shzzzzzzzzzzzzzzzz8");
    }

    #[test]
    fn unary_sub() {
        //x = -8'h11 ; $display("%b", x); // 1111111111101111
        //x = -8'hf2 ; $display("%b", x); // 1111111100001110
        //x = -8'hx3 ; $display("%b", x); // xxxxxxxxxxxxxxxx
        //x = -8'hz4 ; $display("%b", x); // xxxxxxxxxxxxxxxx
        //x = -8'sh15; $display("%b", x); // 1111111111101011
        //x = -8'shf6; $display("%b", x); // 0000000000001010
        //x = -8'shx7; $display("%b", x); // xxxxxxxxxxxxxxxx
        //x = -8'shz8; $display("%b", x); // xxxxxxxxxxxxxxxx

        let op = Op::Sub;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'h11").unwrap();
        let x01 = Value::from_str("8'hf2").unwrap();
        let x02 = Value::from_str("8'hx3").unwrap();
        let x03 = Value::from_str("8'hz4").unwrap();
        let x04 = Value::from_str("8'sh15").unwrap();
        let x05 = Value::from_str("8'shf6").unwrap();
        let x06 = Value::from_str("8'shx7").unwrap();
        let x07 = Value::from_str("8'shz8").unwrap();
        let x00 = op.eval_value_unary(&x00, 16, false, &mut cache);
        let x01 = op.eval_value_unary(&x01, 16, false, &mut cache);
        let x02 = op.eval_value_unary(&x02, 16, false, &mut cache);
        let x03 = op.eval_value_unary(&x03, 16, false, &mut cache);
        let x04 = op.eval_value_unary(&x04, 16, true, &mut cache);
        let x05 = op.eval_value_unary(&x05, 16, true, &mut cache);
        let x06 = op.eval_value_unary(&x06, 16, true, &mut cache);
        let x07 = op.eval_value_unary(&x07, 16, true, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b1111111111101111");
        assert_eq!(format!("{:b}", x01), "16'b1111111100001110");
        assert_eq!(format!("{:b}", x02), "16'bxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:b}", x03), "16'bxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:b}", x04), "16'sb1111111111101011");
        assert_eq!(format!("{:b}", x05), "16'sb0000000000001010");
        assert_eq!(format!("{:b}", x06), "16'sbxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:b}", x07), "16'sbxxxxxxxxxxxxxxxx");

        let x00 = Value::from_str("8'h11").unwrap();
        let x01 = Value::from_str("8'hf2").unwrap();
        let x02 = Value::from_str("8'hx3").unwrap();
        let x03 = Value::from_str("8'hz4").unwrap();
        let x04 = Value::from_str("8'sh15").unwrap();
        let x05 = Value::from_str("8'shf6").unwrap();
        let x06 = Value::from_str("8'shx7").unwrap();
        let x07 = Value::from_str("8'shz8").unwrap();
        let x00 = op.eval_value_unary(&x00, 68, false, &mut cache);
        let x01 = op.eval_value_unary(&x01, 68, false, &mut cache);
        let x02 = op.eval_value_unary(&x02, 68, false, &mut cache);
        let x03 = op.eval_value_unary(&x03, 68, false, &mut cache);
        let x04 = op.eval_value_unary(&x04, 68, true, &mut cache);
        let x05 = op.eval_value_unary(&x05, 68, true, &mut cache);
        let x06 = op.eval_value_unary(&x06, 68, true, &mut cache);
        let x07 = op.eval_value_unary(&x07, 68, true, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'hfffffffffffffffef");
        assert_eq!(format!("{:x}", x01), "68'hfffffffffffffff0e");
        assert_eq!(format!("{:x}", x02), "68'hxxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:x}", x03), "68'hxxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:x}", x04), "68'shfffffffffffffffeb");
        assert_eq!(format!("{:x}", x05), "68'sh0000000000000000a");
        assert_eq!(format!("{:x}", x06), "68'shxxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:x}", x07), "68'shxxxxxxxxxxxxxxxxx");
    }

    #[test]
    fn unary_bit_not() {
        //x = ~8'h11 ; $display("%b", x); // 1111111111101110
        //x = ~8'hf2 ; $display("%b", x); // 1111111100001101
        //x = ~8'hx3 ; $display("%b", x); // 11111111xxxx1100
        //x = ~8'hz4 ; $display("%b", x); // 11111111xxxx1011
        //x = ~8'sh15; $display("%b", x); // 1111111111101010
        //x = ~8'shf6; $display("%b", x); // 0000000000001001
        //x = ~8'shx7; $display("%b", x); // xxxxxxxxxxxx1000
        //x = ~8'shz8; $display("%b", x); // xxxxxxxxxxxx0111

        let op = Op::BitNot;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'h11").unwrap();
        let x01 = Value::from_str("8'hf2").unwrap();
        let x02 = Value::from_str("8'hx3").unwrap();
        let x03 = Value::from_str("8'hz4").unwrap();
        let x04 = Value::from_str("8'sh15").unwrap();
        let x05 = Value::from_str("8'shf6").unwrap();
        let x06 = Value::from_str("8'shx7").unwrap();
        let x07 = Value::from_str("8'shz8").unwrap();
        let x00 = op.eval_value_unary(&x00, 16, false, &mut cache);
        let x01 = op.eval_value_unary(&x01, 16, false, &mut cache);
        let x02 = op.eval_value_unary(&x02, 16, false, &mut cache);
        let x03 = op.eval_value_unary(&x03, 16, false, &mut cache);
        let x04 = op.eval_value_unary(&x04, 16, true, &mut cache);
        let x05 = op.eval_value_unary(&x05, 16, true, &mut cache);
        let x06 = op.eval_value_unary(&x06, 16, true, &mut cache);
        let x07 = op.eval_value_unary(&x07, 16, true, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b1111111111101110");
        assert_eq!(format!("{:b}", x01), "16'b1111111100001101");
        assert_eq!(format!("{:b}", x02), "16'b11111111xxxx1100");
        assert_eq!(format!("{:b}", x03), "16'b11111111xxxx1011");
        assert_eq!(format!("{:b}", x04), "16'sb1111111111101010");
        assert_eq!(format!("{:b}", x05), "16'sb0000000000001001");
        assert_eq!(format!("{:b}", x06), "16'sbxxxxxxxxxxxx1000");
        assert_eq!(format!("{:b}", x07), "16'sbxxxxxxxxxxxx0111");

        let x00 = Value::from_str("8'h11").unwrap();
        let x01 = Value::from_str("8'hf2").unwrap();
        let x02 = Value::from_str("8'hx3").unwrap();
        let x03 = Value::from_str("8'hz4").unwrap();
        let x04 = Value::from_str("8'sh15").unwrap();
        let x05 = Value::from_str("8'shf6").unwrap();
        let x06 = Value::from_str("8'shx7").unwrap();
        let x07 = Value::from_str("8'shz8").unwrap();
        let x00 = op.eval_value_unary(&x00, 68, false, &mut cache);
        let x01 = op.eval_value_unary(&x01, 68, false, &mut cache);
        let x02 = op.eval_value_unary(&x02, 68, false, &mut cache);
        let x03 = op.eval_value_unary(&x03, 68, false, &mut cache);
        let x04 = op.eval_value_unary(&x04, 68, true, &mut cache);
        let x05 = op.eval_value_unary(&x05, 68, true, &mut cache);
        let x06 = op.eval_value_unary(&x06, 68, true, &mut cache);
        let x07 = op.eval_value_unary(&x07, 68, true, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'hfffffffffffffffee");
        assert_eq!(format!("{:x}", x01), "68'hfffffffffffffff0d");
        assert_eq!(format!("{:x}", x02), "68'hfffffffffffffffxc");
        assert_eq!(format!("{:x}", x03), "68'hfffffffffffffffxb");
        assert_eq!(format!("{:x}", x04), "68'shfffffffffffffffea");
        assert_eq!(format!("{:x}", x05), "68'sh00000000000000009");
        assert_eq!(format!("{:x}", x06), "68'shxxxxxxxxxxxxxxxx8");
        assert_eq!(format!("{:x}", x07), "68'shxxxxxxxxxxxxxxxx7");
    }

    #[test]
    fn unary_bit_and() {
        //x = &8'h11; $display("%b", x); // 0000000000000000
        //x = &8'hff; $display("%b", x); // 0000000000000001
        //x = &8'hxx; $display("%b", x); // 000000000000000x
        //x = &8'hzz; $display("%b", x); // 000000000000000x
        //x = &8'h1x; $display("%b", x); // 0000000000000000
        //x = &8'h1z; $display("%b", x); // 0000000000000000
        //x = &8'hfx; $display("%b", x); // 000000000000000x
        //x = &8'hxz; $display("%b", x); // 000000000000000x

        let op = Op::BitAnd;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'h11").unwrap();
        let x01 = Value::from_str("8'hff").unwrap();
        let x02 = Value::from_str("8'hxx").unwrap();
        let x03 = Value::from_str("8'hzz").unwrap();
        let x04 = Value::from_str("8'h1x").unwrap();
        let x05 = Value::from_str("8'h1z").unwrap();
        let x06 = Value::from_str("8'hfx").unwrap();
        let x07 = Value::from_str("8'hxz").unwrap();
        let x00 = op.eval_value_unary(&x00, 16, false, &mut cache);
        let x01 = op.eval_value_unary(&x01, 16, false, &mut cache);
        let x02 = op.eval_value_unary(&x02, 16, false, &mut cache);
        let x03 = op.eval_value_unary(&x03, 16, false, &mut cache);
        let x04 = op.eval_value_unary(&x04, 16, false, &mut cache);
        let x05 = op.eval_value_unary(&x05, 16, false, &mut cache);
        let x06 = op.eval_value_unary(&x06, 16, false, &mut cache);
        let x07 = op.eval_value_unary(&x07, 16, false, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x01), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x02), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x03), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x04), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x05), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x06), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x07), "16'b000000000000000x");

        let x00 = Value::from_str("68'h11111111111111111").unwrap();
        let x01 = Value::from_str("68'hfffffffffffffffff").unwrap();
        let x02 = Value::from_str("68'hxxxxxxxxxxxxxxxxx").unwrap();
        let x03 = Value::from_str("68'hzzzzzzzzzzzzzzzzz").unwrap();
        let x04 = Value::from_str("68'h1111111111111111x").unwrap();
        let x05 = Value::from_str("68'h1111111111111111z").unwrap();
        let x06 = Value::from_str("68'hffffffffffffffffx").unwrap();
        let x07 = Value::from_str("68'hxxxxxxxxxxxxxxxxz").unwrap();
        let x00 = op.eval_value_unary(&x00, 68, false, &mut cache);
        let x01 = op.eval_value_unary(&x01, 68, false, &mut cache);
        let x02 = op.eval_value_unary(&x02, 68, false, &mut cache);
        let x03 = op.eval_value_unary(&x03, 68, false, &mut cache);
        let x04 = op.eval_value_unary(&x04, 68, false, &mut cache);
        let x05 = op.eval_value_unary(&x05, 68, false, &mut cache);
        let x06 = op.eval_value_unary(&x06, 68, false, &mut cache);
        let x07 = op.eval_value_unary(&x07, 68, false, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x01), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x02), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x03), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x04), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x05), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x06), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x07), "68'h0000000000000000X");
    }

    #[test]
    fn unary_bit_nand() {
        //x = ~&8'h11; $display("%b", x); // 0000000000000001
        //x = ~&8'hff; $display("%b", x); // 0000000000000000
        //x = ~&8'hxx; $display("%b", x); // 000000000000000x
        //x = ~&8'hzz; $display("%b", x); // 000000000000000x
        //x = ~&8'h1x; $display("%b", x); // 0000000000000001
        //x = ~&8'h1z; $display("%b", x); // 0000000000000001
        //x = ~&8'hfx; $display("%b", x); // 000000000000000x
        //x = ~&8'hxz; $display("%b", x); // 000000000000000x

        let op = Op::BitNand;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'h11").unwrap();
        let x01 = Value::from_str("8'hff").unwrap();
        let x02 = Value::from_str("8'hxx").unwrap();
        let x03 = Value::from_str("8'hzz").unwrap();
        let x04 = Value::from_str("8'h1x").unwrap();
        let x05 = Value::from_str("8'h1z").unwrap();
        let x06 = Value::from_str("8'hfx").unwrap();
        let x07 = Value::from_str("8'hxz").unwrap();
        let x00 = op.eval_value_unary(&x00, 16, false, &mut cache);
        let x01 = op.eval_value_unary(&x01, 16, false, &mut cache);
        let x02 = op.eval_value_unary(&x02, 16, false, &mut cache);
        let x03 = op.eval_value_unary(&x03, 16, false, &mut cache);
        let x04 = op.eval_value_unary(&x04, 16, false, &mut cache);
        let x05 = op.eval_value_unary(&x05, 16, false, &mut cache);
        let x06 = op.eval_value_unary(&x06, 16, false, &mut cache);
        let x07 = op.eval_value_unary(&x07, 16, false, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x01), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x02), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x03), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x04), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x05), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x06), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x07), "16'b000000000000000x");

        let x00 = Value::from_str("68'h11111111111111111").unwrap();
        let x01 = Value::from_str("68'hfffffffffffffffff").unwrap();
        let x02 = Value::from_str("68'hxxxxxxxxxxxxxxxxx").unwrap();
        let x03 = Value::from_str("68'hzzzzzzzzzzzzzzzzz").unwrap();
        let x04 = Value::from_str("68'h1111111111111111x").unwrap();
        let x05 = Value::from_str("68'h1111111111111111z").unwrap();
        let x06 = Value::from_str("68'hffffffffffffffffx").unwrap();
        let x07 = Value::from_str("68'hxxxxxxxxxxxxxxxxz").unwrap();
        let x00 = op.eval_value_unary(&x00, 68, false, &mut cache);
        let x01 = op.eval_value_unary(&x01, 68, false, &mut cache);
        let x02 = op.eval_value_unary(&x02, 68, false, &mut cache);
        let x03 = op.eval_value_unary(&x03, 68, false, &mut cache);
        let x04 = op.eval_value_unary(&x04, 68, false, &mut cache);
        let x05 = op.eval_value_unary(&x05, 68, false, &mut cache);
        let x06 = op.eval_value_unary(&x06, 68, false, &mut cache);
        let x07 = op.eval_value_unary(&x07, 68, false, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x01), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x02), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x03), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x04), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x05), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x06), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x07), "68'h0000000000000000X");
    }

    #[test]
    fn unary_bit_or() {
        //x = |8'h00; $display("%b", x); // 0000000000000000
        //x = |8'h11; $display("%b", x); // 0000000000000001
        //x = |8'hxx; $display("%b", x); // 000000000000000x
        //x = |8'hzz; $display("%b", x); // 000000000000000x
        //x = |8'h0x; $display("%b", x); // 000000000000000x
        //x = |8'h0z; $display("%b", x); // 000000000000000x
        //x = |8'h1x; $display("%b", x); // 0000000000000001
        //x = |8'h1z; $display("%b", x); // 0000000000000001

        let op = Op::BitOr;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'h00").unwrap();
        let x01 = Value::from_str("8'h11").unwrap();
        let x02 = Value::from_str("8'hxx").unwrap();
        let x03 = Value::from_str("8'hzz").unwrap();
        let x04 = Value::from_str("8'h0x").unwrap();
        let x05 = Value::from_str("8'h0z").unwrap();
        let x06 = Value::from_str("8'h1x").unwrap();
        let x07 = Value::from_str("8'h1z").unwrap();
        let x00 = op.eval_value_unary(&x00, 16, false, &mut cache);
        let x01 = op.eval_value_unary(&x01, 16, false, &mut cache);
        let x02 = op.eval_value_unary(&x02, 16, false, &mut cache);
        let x03 = op.eval_value_unary(&x03, 16, false, &mut cache);
        let x04 = op.eval_value_unary(&x04, 16, false, &mut cache);
        let x05 = op.eval_value_unary(&x05, 16, false, &mut cache);
        let x06 = op.eval_value_unary(&x06, 16, false, &mut cache);
        let x07 = op.eval_value_unary(&x07, 16, false, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x01), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x02), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x03), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x04), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x05), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x06), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x07), "16'b0000000000000001");

        let x00 = Value::from_str("68'h00000000000000000").unwrap();
        let x01 = Value::from_str("68'h11111111111111111").unwrap();
        let x02 = Value::from_str("68'hxxxxxxxxxxxxxxxxx").unwrap();
        let x03 = Value::from_str("68'hzzzzzzzzzzzzzzzzz").unwrap();
        let x04 = Value::from_str("68'h0000000000000000x").unwrap();
        let x05 = Value::from_str("68'h0000000000000000z").unwrap();
        let x06 = Value::from_str("68'h1111111111111111x").unwrap();
        let x07 = Value::from_str("68'h1111111111111111z").unwrap();
        let x00 = op.eval_value_unary(&x00, 68, false, &mut cache);
        let x01 = op.eval_value_unary(&x01, 68, false, &mut cache);
        let x02 = op.eval_value_unary(&x02, 68, false, &mut cache);
        let x03 = op.eval_value_unary(&x03, 68, false, &mut cache);
        let x04 = op.eval_value_unary(&x04, 68, false, &mut cache);
        let x05 = op.eval_value_unary(&x05, 68, false, &mut cache);
        let x06 = op.eval_value_unary(&x06, 68, false, &mut cache);
        let x07 = op.eval_value_unary(&x07, 68, false, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x01), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x02), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x03), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x04), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x05), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x06), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x07), "68'h00000000000000001");
    }

    #[test]
    fn unary_bit_nor() {
        //x = ~|8'h00; $display("%b", x); // 0000000000000001
        //x = ~|8'h11; $display("%b", x); // 0000000000000000
        //x = ~|8'hxx; $display("%b", x); // 000000000000000x
        //x = ~|8'hzz; $display("%b", x); // 000000000000000x
        //x = ~|8'h0x; $display("%b", x); // 000000000000000x
        //x = ~|8'h0z; $display("%b", x); // 000000000000000x
        //x = ~|8'h1x; $display("%b", x); // 0000000000000000
        //x = ~|8'h1z; $display("%b", x); // 0000000000000000

        let op = Op::BitNor;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'h00").unwrap();
        let x01 = Value::from_str("8'h11").unwrap();
        let x02 = Value::from_str("8'hxx").unwrap();
        let x03 = Value::from_str("8'hzz").unwrap();
        let x04 = Value::from_str("8'h0x").unwrap();
        let x05 = Value::from_str("8'h0z").unwrap();
        let x06 = Value::from_str("8'h1x").unwrap();
        let x07 = Value::from_str("8'h1z").unwrap();
        let x00 = op.eval_value_unary(&x00, 16, false, &mut cache);
        let x01 = op.eval_value_unary(&x01, 16, false, &mut cache);
        let x02 = op.eval_value_unary(&x02, 16, false, &mut cache);
        let x03 = op.eval_value_unary(&x03, 16, false, &mut cache);
        let x04 = op.eval_value_unary(&x04, 16, false, &mut cache);
        let x05 = op.eval_value_unary(&x05, 16, false, &mut cache);
        let x06 = op.eval_value_unary(&x06, 16, false, &mut cache);
        let x07 = op.eval_value_unary(&x07, 16, false, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x01), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x02), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x03), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x04), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x05), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x06), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x07), "16'b0000000000000000");

        let x00 = Value::from_str("68'h00000000000000000").unwrap();
        let x01 = Value::from_str("68'h11111111111111111").unwrap();
        let x02 = Value::from_str("68'hxxxxxxxxxxxxxxxxx").unwrap();
        let x03 = Value::from_str("68'hzzzzzzzzzzzzzzzzz").unwrap();
        let x04 = Value::from_str("68'h0000000000000000x").unwrap();
        let x05 = Value::from_str("68'h0000000000000000z").unwrap();
        let x06 = Value::from_str("68'h1111111111111111x").unwrap();
        let x07 = Value::from_str("68'h1111111111111111z").unwrap();
        let x00 = op.eval_value_unary(&x00, 68, false, &mut cache);
        let x01 = op.eval_value_unary(&x01, 68, false, &mut cache);
        let x02 = op.eval_value_unary(&x02, 68, false, &mut cache);
        let x03 = op.eval_value_unary(&x03, 68, false, &mut cache);
        let x04 = op.eval_value_unary(&x04, 68, false, &mut cache);
        let x05 = op.eval_value_unary(&x05, 68, false, &mut cache);
        let x06 = op.eval_value_unary(&x06, 68, false, &mut cache);
        let x07 = op.eval_value_unary(&x07, 68, false, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x01), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x02), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x03), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x04), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x05), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x06), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x07), "68'h00000000000000000");
    }

    #[test]
    fn unary_bit_xor() {
        //x = ^8'h00; $display("%b", x); // 0000000000000000
        //x = ^8'h01; $display("%b", x); // 0000000000000001
        //x = ^8'hxx; $display("%b", x); // 000000000000000x
        //x = ^8'hzz; $display("%b", x); // 000000000000000x
        //x = ^8'h0x; $display("%b", x); // 000000000000000x
        //x = ^8'h0z; $display("%b", x); // 000000000000000x
        //x = ^8'h1x; $display("%b", x); // 000000000000000x
        //x = ^8'h1z; $display("%b", x); // 000000000000000x

        let op = Op::BitXor;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'h00").unwrap();
        let x01 = Value::from_str("8'h01").unwrap();
        let x02 = Value::from_str("8'hxx").unwrap();
        let x03 = Value::from_str("8'hzz").unwrap();
        let x04 = Value::from_str("8'h0x").unwrap();
        let x05 = Value::from_str("8'h0z").unwrap();
        let x06 = Value::from_str("8'h1x").unwrap();
        let x07 = Value::from_str("8'h1z").unwrap();
        let x00 = op.eval_value_unary(&x00, 16, false, &mut cache);
        let x01 = op.eval_value_unary(&x01, 16, false, &mut cache);
        let x02 = op.eval_value_unary(&x02, 16, false, &mut cache);
        let x03 = op.eval_value_unary(&x03, 16, false, &mut cache);
        let x04 = op.eval_value_unary(&x04, 16, false, &mut cache);
        let x05 = op.eval_value_unary(&x05, 16, false, &mut cache);
        let x06 = op.eval_value_unary(&x06, 16, false, &mut cache);
        let x07 = op.eval_value_unary(&x07, 16, false, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x01), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x02), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x03), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x04), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x05), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x06), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x07), "16'b000000000000000x");

        let x00 = Value::from_str("68'h00000000000000000").unwrap();
        let x01 = Value::from_str("68'h11111111111111111").unwrap();
        let x02 = Value::from_str("68'hxxxxxxxxxxxxxxxxx").unwrap();
        let x03 = Value::from_str("68'hzzzzzzzzzzzzzzzzz").unwrap();
        let x04 = Value::from_str("68'h0000000000000000x").unwrap();
        let x05 = Value::from_str("68'h0000000000000000z").unwrap();
        let x06 = Value::from_str("68'h1111111111111111x").unwrap();
        let x07 = Value::from_str("68'h1111111111111111z").unwrap();
        let x00 = op.eval_value_unary(&x00, 68, false, &mut cache);
        let x01 = op.eval_value_unary(&x01, 68, false, &mut cache);
        let x02 = op.eval_value_unary(&x02, 68, false, &mut cache);
        let x03 = op.eval_value_unary(&x03, 68, false, &mut cache);
        let x04 = op.eval_value_unary(&x04, 68, false, &mut cache);
        let x05 = op.eval_value_unary(&x05, 68, false, &mut cache);
        let x06 = op.eval_value_unary(&x06, 68, false, &mut cache);
        let x07 = op.eval_value_unary(&x07, 68, false, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x01), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x02), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x03), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x04), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x05), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x06), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x07), "68'h0000000000000000X");
    }

    #[test]
    fn unary_bit_xnor() {
        //x = ~^8'h00; $display("%b", x); // 0000000000000001
        //x = ~^8'h01; $display("%b", x); // 0000000000000000
        //x = ~^8'hxx; $display("%b", x); // 000000000000000x
        //x = ~^8'hzz; $display("%b", x); // 000000000000000x
        //x = ~^8'h0x; $display("%b", x); // 000000000000000x
        //x = ~^8'h0z; $display("%b", x); // 000000000000000x
        //x = ~^8'h1x; $display("%b", x); // 000000000000000x
        //x = ~^8'h1z; $display("%b", x); // 000000000000000x

        let op = Op::BitXnor;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'h00").unwrap();
        let x01 = Value::from_str("8'h01").unwrap();
        let x02 = Value::from_str("8'hxx").unwrap();
        let x03 = Value::from_str("8'hzz").unwrap();
        let x04 = Value::from_str("8'h0x").unwrap();
        let x05 = Value::from_str("8'h0z").unwrap();
        let x06 = Value::from_str("8'h1x").unwrap();
        let x07 = Value::from_str("8'h1z").unwrap();
        let x00 = op.eval_value_unary(&x00, 16, false, &mut cache);
        let x01 = op.eval_value_unary(&x01, 16, false, &mut cache);
        let x02 = op.eval_value_unary(&x02, 16, false, &mut cache);
        let x03 = op.eval_value_unary(&x03, 16, false, &mut cache);
        let x04 = op.eval_value_unary(&x04, 16, false, &mut cache);
        let x05 = op.eval_value_unary(&x05, 16, false, &mut cache);
        let x06 = op.eval_value_unary(&x06, 16, false, &mut cache);
        let x07 = op.eval_value_unary(&x07, 16, false, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x01), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x02), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x03), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x04), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x05), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x06), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x07), "16'b000000000000000x");

        let x00 = Value::from_str("68'h00000000000000000").unwrap();
        let x01 = Value::from_str("68'h11111111111111111").unwrap();
        let x02 = Value::from_str("68'hxxxxxxxxxxxxxxxxx").unwrap();
        let x03 = Value::from_str("68'hzzzzzzzzzzzzzzzzz").unwrap();
        let x04 = Value::from_str("68'h0000000000000000x").unwrap();
        let x05 = Value::from_str("68'h0000000000000000z").unwrap();
        let x06 = Value::from_str("68'h1111111111111111x").unwrap();
        let x07 = Value::from_str("68'h1111111111111111z").unwrap();
        let x00 = op.eval_value_unary(&x00, 68, false, &mut cache);
        let x01 = op.eval_value_unary(&x01, 68, false, &mut cache);
        let x02 = op.eval_value_unary(&x02, 68, false, &mut cache);
        let x03 = op.eval_value_unary(&x03, 68, false, &mut cache);
        let x04 = op.eval_value_unary(&x04, 68, false, &mut cache);
        let x05 = op.eval_value_unary(&x05, 68, false, &mut cache);
        let x06 = op.eval_value_unary(&x06, 68, false, &mut cache);
        let x07 = op.eval_value_unary(&x07, 68, false, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x01), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x02), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x03), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x04), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x05), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x06), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x07), "68'h0000000000000000X");
    }

    #[test]
    fn unary_logical_not() {
        //x = !8'h00; $display("%b", x); // 0000000000000001
        //x = !8'h01; $display("%b", x); // 0000000000000000
        //x = !8'hxx; $display("%b", x); // 000000000000000x
        //x = !8'hzz; $display("%b", x); // 000000000000000x
        //x = !8'h0x; $display("%b", x); // 000000000000000x
        //x = !8'h0z; $display("%b", x); // 000000000000000x
        //x = !8'h1x; $display("%b", x); // 0000000000000000
        //x = !8'h1z; $display("%b", x); // 0000000000000000

        let op = Op::LogicNot;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'h00").unwrap();
        let x01 = Value::from_str("8'h01").unwrap();
        let x02 = Value::from_str("8'hxx").unwrap();
        let x03 = Value::from_str("8'hzz").unwrap();
        let x04 = Value::from_str("8'h0x").unwrap();
        let x05 = Value::from_str("8'h0z").unwrap();
        let x06 = Value::from_str("8'h1x").unwrap();
        let x07 = Value::from_str("8'h1z").unwrap();
        let x00 = op.eval_value_unary(&x00, 16, false, &mut cache);
        let x01 = op.eval_value_unary(&x01, 16, false, &mut cache);
        let x02 = op.eval_value_unary(&x02, 16, false, &mut cache);
        let x03 = op.eval_value_unary(&x03, 16, false, &mut cache);
        let x04 = op.eval_value_unary(&x04, 16, false, &mut cache);
        let x05 = op.eval_value_unary(&x05, 16, false, &mut cache);
        let x06 = op.eval_value_unary(&x06, 16, false, &mut cache);
        let x07 = op.eval_value_unary(&x07, 16, false, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x01), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x02), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x03), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x04), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x05), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x06), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x07), "16'b0000000000000000");

        let x00 = Value::from_str("68'h00000000000000000").unwrap();
        let x01 = Value::from_str("68'h11111111111111111").unwrap();
        let x02 = Value::from_str("68'hxxxxxxxxxxxxxxxxx").unwrap();
        let x03 = Value::from_str("68'hzzzzzzzzzzzzzzzzz").unwrap();
        let x04 = Value::from_str("68'h0000000000000000x").unwrap();
        let x05 = Value::from_str("68'h0000000000000000z").unwrap();
        let x06 = Value::from_str("68'h1111111111111111x").unwrap();
        let x07 = Value::from_str("68'h1111111111111111z").unwrap();
        let x00 = op.eval_value_unary(&x00, 68, false, &mut cache);
        let x01 = op.eval_value_unary(&x01, 68, false, &mut cache);
        let x02 = op.eval_value_unary(&x02, 68, false, &mut cache);
        let x03 = op.eval_value_unary(&x03, 68, false, &mut cache);
        let x04 = op.eval_value_unary(&x04, 68, false, &mut cache);
        let x05 = op.eval_value_unary(&x05, 68, false, &mut cache);
        let x06 = op.eval_value_unary(&x06, 68, false, &mut cache);
        let x07 = op.eval_value_unary(&x07, 68, false, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x01), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x02), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x03), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x04), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x05), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x06), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x07), "68'h00000000000000000");
    }

    #[test]
    fn binary_add() {
        //x = 8'h01  + 8'h01 ; $display("%b", x); // 0000000000000010
        //x = 8'hf2  + 8'hf2 ; $display("%b", x); // 0000000111100100
        //x = 8'hx3  + 8'hx3 ; $display("%b", x); // xxxxxxxxxxxxxxxx
        //x = 8'hz4  + 8'hz4 ; $display("%b", x); // xxxxxxxxxxxxxxxx
        //x = 8'sh01 + 8'sh01; $display("%b", x); // 0000000000000010
        //x = 8'shf2 + 8'shf2; $display("%b", x); // 1111111111100100
        //x = 8'shx3 + 8'shx3; $display("%b", x); // xxxxxxxxxxxxxxxx
        //x = 8'shz4 + 8'shz4; $display("%b", x); // xxxxxxxxxxxxxxxx

        let op = Op::Add;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'h01").unwrap();
        let x01 = Value::from_str("8'hf2").unwrap();
        let x02 = Value::from_str("8'hx3").unwrap();
        let x03 = Value::from_str("8'hz4").unwrap();
        let x04 = Value::from_str("8'sh01").unwrap();
        let x05 = Value::from_str("8'shf2").unwrap();
        let x06 = Value::from_str("8'shx3").unwrap();
        let x07 = Value::from_str("8'shz4").unwrap();
        let x10 = Value::from_str("8'h01").unwrap();
        let x11 = Value::from_str("8'hf2").unwrap();
        let x12 = Value::from_str("8'hx3").unwrap();
        let x13 = Value::from_str("8'hz4").unwrap();
        let x14 = Value::from_str("8'sh01").unwrap();
        let x15 = Value::from_str("8'shf2").unwrap();
        let x16 = Value::from_str("8'shx3").unwrap();
        let x17 = Value::from_str("8'shz4").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 16, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 16, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 16, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 16, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 16, true, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 16, true, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 16, true, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 16, true, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b0000000000000010");
        assert_eq!(format!("{:b}", x01), "16'b0000000111100100");
        assert_eq!(format!("{:b}", x02), "16'bxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:b}", x03), "16'bxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:b}", x04), "16'sb0000000000000010");
        assert_eq!(format!("{:b}", x05), "16'sb1111111111100100");
        assert_eq!(format!("{:b}", x06), "16'sbxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:b}", x07), "16'sbxxxxxxxxxxxxxxxx");

        let x00 = Value::from_str("8'h01").unwrap();
        let x01 = Value::from_str("8'hf2").unwrap();
        let x02 = Value::from_str("8'hx3").unwrap();
        let x03 = Value::from_str("8'hz4").unwrap();
        let x04 = Value::from_str("8'sh01").unwrap();
        let x05 = Value::from_str("8'shf2").unwrap();
        let x06 = Value::from_str("8'shx3").unwrap();
        let x07 = Value::from_str("8'shz4").unwrap();
        let x10 = Value::from_str("8'h01").unwrap();
        let x11 = Value::from_str("8'hf2").unwrap();
        let x12 = Value::from_str("8'hx3").unwrap();
        let x13 = Value::from_str("8'hz4").unwrap();
        let x14 = Value::from_str("8'sh01").unwrap();
        let x15 = Value::from_str("8'shf2").unwrap();
        let x16 = Value::from_str("8'shx3").unwrap();
        let x17 = Value::from_str("8'shz4").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 68, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 68, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 68, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 68, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 68, true, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 68, true, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 68, true, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 68, true, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'h00000000000000002");
        assert_eq!(format!("{:x}", x01), "68'h000000000000001e4");
        assert_eq!(format!("{:x}", x02), "68'hxxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:x}", x03), "68'hxxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:x}", x04), "68'sh00000000000000002");
        assert_eq!(format!("{:x}", x05), "68'shfffffffffffffffe4");
        assert_eq!(format!("{:x}", x06), "68'shxxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:x}", x07), "68'shxxxxxxxxxxxxxxxxx");
    }

    #[test]
    fn binary_sub() {
        //x = 8'h01  - 8'hf2 ; $display("%b", x); // 1111111100001111
        //x = 8'hf2  - 8'h03 ; $display("%b", x); // 0000000011101111
        //x = 8'hx3  - 8'hx4 ; $display("%b", x); // xxxxxxxxxxxxxxxx
        //x = 8'hz4  - 8'hz5 ; $display("%b", x); // xxxxxxxxxxxxxxxx
        //x = 8'sh01 - 8'shf2; $display("%b", x); // 0000000000001111
        //x = 8'shf2 - 8'sh03; $display("%b", x); // 1111111111101111
        //x = 8'shx3 - 8'shx4; $display("%b", x); // xxxxxxxxxxxxxxxx
        //x = 8'shz4 - 8'shz5; $display("%b", x); // xxxxxxxxxxxxxxxx

        let op = Op::Sub;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'h01").unwrap();
        let x01 = Value::from_str("8'hf2").unwrap();
        let x02 = Value::from_str("8'hx3").unwrap();
        let x03 = Value::from_str("8'hz4").unwrap();
        let x04 = Value::from_str("8'sh01").unwrap();
        let x05 = Value::from_str("8'shf2").unwrap();
        let x06 = Value::from_str("8'shx3").unwrap();
        let x07 = Value::from_str("8'shz4").unwrap();
        let x10 = Value::from_str("8'hf2").unwrap();
        let x11 = Value::from_str("8'h03").unwrap();
        let x12 = Value::from_str("8'hx4").unwrap();
        let x13 = Value::from_str("8'hz5").unwrap();
        let x14 = Value::from_str("8'shf2").unwrap();
        let x15 = Value::from_str("8'sh03").unwrap();
        let x16 = Value::from_str("8'shx4").unwrap();
        let x17 = Value::from_str("8'shz5").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 16, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 16, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 16, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 16, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 16, true, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 16, true, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 16, true, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 16, true, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b1111111100001111");
        assert_eq!(format!("{:b}", x01), "16'b0000000011101111");
        assert_eq!(format!("{:b}", x02), "16'bxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:b}", x03), "16'bxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:b}", x04), "16'sb0000000000001111");
        assert_eq!(format!("{:b}", x05), "16'sb1111111111101111");
        assert_eq!(format!("{:b}", x06), "16'sbxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:b}", x07), "16'sbxxxxxxxxxxxxxxxx");

        let x00 = Value::from_str("8'h01").unwrap();
        let x01 = Value::from_str("8'hf2").unwrap();
        let x02 = Value::from_str("8'hx3").unwrap();
        let x03 = Value::from_str("8'hz4").unwrap();
        let x04 = Value::from_str("8'sh01").unwrap();
        let x05 = Value::from_str("8'shf2").unwrap();
        let x06 = Value::from_str("8'shx3").unwrap();
        let x07 = Value::from_str("8'shz4").unwrap();
        let x10 = Value::from_str("8'hf2").unwrap();
        let x11 = Value::from_str("8'h03").unwrap();
        let x12 = Value::from_str("8'hx4").unwrap();
        let x13 = Value::from_str("8'hz5").unwrap();
        let x14 = Value::from_str("8'shf2").unwrap();
        let x15 = Value::from_str("8'sh03").unwrap();
        let x16 = Value::from_str("8'shx4").unwrap();
        let x17 = Value::from_str("8'shz5").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 68, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 68, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 68, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 68, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 68, true, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 68, true, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 68, true, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 68, true, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'hfffffffffffffff0f");
        assert_eq!(format!("{:x}", x01), "68'h000000000000000ef");
        assert_eq!(format!("{:x}", x02), "68'hxxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:x}", x03), "68'hxxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:x}", x04), "68'sh0000000000000000f");
        assert_eq!(format!("{:x}", x05), "68'shfffffffffffffffef");
        assert_eq!(format!("{:x}", x06), "68'shxxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:x}", x07), "68'shxxxxxxxxxxxxxxxxx");
    }

    #[test]
    fn binary_mul() {
        //x = 8'h01  * 8'h01 ; $display("%b", x); // 0000000000000001
        //x = 8'hf2  * 8'hf2 ; $display("%b", x); // 1110010011000100
        //x = 8'hx3  * 8'hx3 ; $display("%b", x); // xxxxxxxxxxxxxxxx
        //x = 8'hz4  * 8'hz4 ; $display("%b", x); // xxxxxxxxxxxxxxxx
        //x = 8'sh01 * 8'sh01; $display("%b", x); // 0000000000000001
        //x = 8'shf2 * 8'shf2; $display("%b", x); // 0000000011000100
        //x = 8'shf3 * 8'sh03; $display("%b", x); // 1111111111011001
        //x = 8'shz4 * 8'shz4; $display("%b", x); // xxxxxxxxxxxxxxxx

        let op = Op::Mul;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'h01").unwrap();
        let x01 = Value::from_str("8'hf2").unwrap();
        let x02 = Value::from_str("8'hx3").unwrap();
        let x03 = Value::from_str("8'hz4").unwrap();
        let x04 = Value::from_str("8'sh01").unwrap();
        let x05 = Value::from_str("8'shf2").unwrap();
        let x06 = Value::from_str("8'shf3").unwrap();
        let x07 = Value::from_str("8'shz4").unwrap();
        let x10 = Value::from_str("8'h01").unwrap();
        let x11 = Value::from_str("8'hf2").unwrap();
        let x12 = Value::from_str("8'hx3").unwrap();
        let x13 = Value::from_str("8'hz4").unwrap();
        let x14 = Value::from_str("8'sh01").unwrap();
        let x15 = Value::from_str("8'shf2").unwrap();
        let x16 = Value::from_str("8'sh03").unwrap();
        let x17 = Value::from_str("8'shz4").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 16, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 16, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 16, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 16, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 16, true, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 16, true, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 16, true, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 16, true, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x01), "16'b1110010011000100");
        assert_eq!(format!("{:b}", x02), "16'bxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:b}", x03), "16'bxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:b}", x04), "16'sb0000000000000001");
        assert_eq!(format!("{:b}", x05), "16'sb0000000011000100");
        assert_eq!(format!("{:b}", x06), "16'sb1111111111011001");
        assert_eq!(format!("{:b}", x07), "16'sbxxxxxxxxxxxxxxxx");

        let x00 = Value::from_str("8'h01").unwrap();
        let x01 = Value::from_str("8'hf2").unwrap();
        let x02 = Value::from_str("8'hx3").unwrap();
        let x03 = Value::from_str("8'hz4").unwrap();
        let x04 = Value::from_str("8'sh01").unwrap();
        let x05 = Value::from_str("8'shf2").unwrap();
        let x06 = Value::from_str("8'shf3").unwrap();
        let x07 = Value::from_str("8'shz4").unwrap();
        let x10 = Value::from_str("8'h01").unwrap();
        let x11 = Value::from_str("8'hf2").unwrap();
        let x12 = Value::from_str("8'hx3").unwrap();
        let x13 = Value::from_str("8'hz4").unwrap();
        let x14 = Value::from_str("8'sh01").unwrap();
        let x15 = Value::from_str("8'shf2").unwrap();
        let x16 = Value::from_str("8'sh03").unwrap();
        let x17 = Value::from_str("8'shz4").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 68, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 68, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 68, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 68, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 68, true, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 68, true, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 68, true, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 68, true, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x01), "68'h0000000000000e4c4");
        assert_eq!(format!("{:x}", x02), "68'hxxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:x}", x03), "68'hxxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:x}", x04), "68'sh00000000000000001");
        assert_eq!(format!("{:x}", x05), "68'sh000000000000000c4");
        assert_eq!(format!("{:x}", x06), "68'shfffffffffffffffd9");
        assert_eq!(format!("{:x}", x07), "68'shxxxxxxxxxxxxxxxxx");
    }

    #[test]
    fn binary_div() {
        //x = 8'h02  / 8'h01 ; $display("%b", x); // 0000000000000010
        //x = 8'hf0  / 8'h02 ; $display("%b", x); // 0000000001111000
        //x = 8'hx3  / 8'hx3 ; $display("%b", x); // xxxxxxxxxxxxxxxx
        //x = 8'hz4  / 8'hz4 ; $display("%b", x); // xxxxxxxxxxxxxxxx
        //x = 8'sh02 / 8'sh01; $display("%b", x); // 0000000000000010
        //x = 8'shf0 / 8'sh02; $display("%b", x); // 1111111111111000
        //x = 8'shf3 / 8'shf3; $display("%b", x); // 0000000000000001
        //x = 8'sh01 / 8'sh00; $display("%b", x); // xxxxxxxxxxxxxxxx

        let op = Op::Div;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'h02").unwrap();
        let x01 = Value::from_str("8'hf0").unwrap();
        let x02 = Value::from_str("8'hx3").unwrap();
        let x03 = Value::from_str("8'hz4").unwrap();
        let x04 = Value::from_str("8'sh02").unwrap();
        let x05 = Value::from_str("8'shf0").unwrap();
        let x06 = Value::from_str("8'shf3").unwrap();
        let x07 = Value::from_str("8'sh01").unwrap();
        let x10 = Value::from_str("8'h01").unwrap();
        let x11 = Value::from_str("8'h02").unwrap();
        let x12 = Value::from_str("8'hx3").unwrap();
        let x13 = Value::from_str("8'hz4").unwrap();
        let x14 = Value::from_str("8'sh01").unwrap();
        let x15 = Value::from_str("8'sh02").unwrap();
        let x16 = Value::from_str("8'shf3").unwrap();
        let x17 = Value::from_str("8'sh00").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 16, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 16, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 16, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 16, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 16, true, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 16, true, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 16, true, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 16, true, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b0000000000000010");
        assert_eq!(format!("{:b}", x01), "16'b0000000001111000");
        assert_eq!(format!("{:b}", x02), "16'bxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:b}", x03), "16'bxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:b}", x04), "16'sb0000000000000010");
        assert_eq!(format!("{:b}", x05), "16'sb1111111111111000");
        assert_eq!(format!("{:b}", x06), "16'sb0000000000000001");
        assert_eq!(format!("{:b}", x07), "16'sbxxxxxxxxxxxxxxxx");

        let x00 = Value::from_str("8'h02").unwrap();
        let x01 = Value::from_str("8'hf0").unwrap();
        let x02 = Value::from_str("8'hx3").unwrap();
        let x03 = Value::from_str("8'hz4").unwrap();
        let x04 = Value::from_str("8'sh02").unwrap();
        let x05 = Value::from_str("8'shf0").unwrap();
        let x06 = Value::from_str("8'shf3").unwrap();
        let x07 = Value::from_str("8'sh01").unwrap();
        let x10 = Value::from_str("8'h01").unwrap();
        let x11 = Value::from_str("8'h02").unwrap();
        let x12 = Value::from_str("8'hx3").unwrap();
        let x13 = Value::from_str("8'hz4").unwrap();
        let x14 = Value::from_str("8'sh01").unwrap();
        let x15 = Value::from_str("8'sh02").unwrap();
        let x16 = Value::from_str("8'shf3").unwrap();
        let x17 = Value::from_str("8'sh00").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 68, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 68, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 68, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 68, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 68, true, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 68, true, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 68, true, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 68, true, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'h00000000000000002");
        assert_eq!(format!("{:x}", x01), "68'h00000000000000078");
        assert_eq!(format!("{:x}", x02), "68'hxxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:x}", x03), "68'hxxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:x}", x04), "68'sh00000000000000002");
        assert_eq!(format!("{:x}", x05), "68'shffffffffffffffff8");
        assert_eq!(format!("{:x}", x06), "68'sh00000000000000001");
        assert_eq!(format!("{:x}", x07), "68'shxxxxxxxxxxxxxxxxx");
    }

    #[test]
    fn binary_rem() {
        //x = 8'h03  % 8'h01 ; $display("%b", x); // 0000000000000000
        //x = 8'hf1  % 8'h02 ; $display("%b", x); // 0000000000000001
        //x = 8'hx3  % 8'hx3 ; $display("%b", x); // xxxxxxxxxxxxxxxx
        //x = 8'hz4  % 8'hz4 ; $display("%b", x); // xxxxxxxxxxxxxxxx
        //x = 8'sh03 % 8'sh02; $display("%b", x); // 0000000000000001
        //x = 8'shf1 % 8'sh02; $display("%b", x); // 1111111111111111
        //x = 8'shf1 % 8'shfc; $display("%b", x); // 1111111111111101
        //x = 8'sh03 % 8'shfc; $display("%b", x); // 0000000000000011

        let op = Op::Rem;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'h03").unwrap();
        let x01 = Value::from_str("8'hf1").unwrap();
        let x02 = Value::from_str("8'hx3").unwrap();
        let x03 = Value::from_str("8'hz4").unwrap();
        let x04 = Value::from_str("8'sh03").unwrap();
        let x05 = Value::from_str("8'shf1").unwrap();
        let x06 = Value::from_str("8'shf1").unwrap();
        let x07 = Value::from_str("8'sh03").unwrap();
        let x10 = Value::from_str("8'h01").unwrap();
        let x11 = Value::from_str("8'h02").unwrap();
        let x12 = Value::from_str("8'hx3").unwrap();
        let x13 = Value::from_str("8'hz4").unwrap();
        let x14 = Value::from_str("8'sh02").unwrap();
        let x15 = Value::from_str("8'sh02").unwrap();
        let x16 = Value::from_str("8'shfc").unwrap();
        let x17 = Value::from_str("8'shfc").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 16, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 16, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 16, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 16, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 16, true, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 16, true, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 16, true, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 16, true, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x01), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x02), "16'bxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:b}", x03), "16'bxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:b}", x04), "16'sb0000000000000001");
        assert_eq!(format!("{:b}", x05), "16'sb1111111111111111");
        assert_eq!(format!("{:b}", x06), "16'sb1111111111111101");
        assert_eq!(format!("{:b}", x07), "16'sb0000000000000011");

        let x00 = Value::from_str("8'h03").unwrap();
        let x01 = Value::from_str("8'hf1").unwrap();
        let x02 = Value::from_str("8'hx3").unwrap();
        let x03 = Value::from_str("8'hz4").unwrap();
        let x04 = Value::from_str("8'sh03").unwrap();
        let x05 = Value::from_str("8'shf1").unwrap();
        let x06 = Value::from_str("8'shf1").unwrap();
        let x07 = Value::from_str("8'sh03").unwrap();
        let x10 = Value::from_str("8'h01").unwrap();
        let x11 = Value::from_str("8'h02").unwrap();
        let x12 = Value::from_str("8'hx3").unwrap();
        let x13 = Value::from_str("8'hz4").unwrap();
        let x14 = Value::from_str("8'sh02").unwrap();
        let x15 = Value::from_str("8'sh02").unwrap();
        let x16 = Value::from_str("8'shfc").unwrap();
        let x17 = Value::from_str("8'shfc").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 68, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 68, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 68, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 68, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 68, true, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 68, true, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 68, true, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 68, true, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x01), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x02), "68'hxxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:x}", x03), "68'hxxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:x}", x04), "68'sh00000000000000001");
        assert_eq!(format!("{:x}", x05), "68'shfffffffffffffffff");
        assert_eq!(format!("{:x}", x06), "68'shffffffffffffffffd");
        assert_eq!(format!("{:x}", x07), "68'sh00000000000000003");
    }

    #[test]
    fn binary_bit_and() {
        //x = 8'hf3 & 8'hc1; $display("%b", x); // 0000000011000001
        //x = 8'hf1 & 8'he2; $display("%b", x); // 0000000011100000
        //x = 8'hx1 & 8'hx2; $display("%b", x); // 00000000xxxx0000
        //x = 8'hz3 & 8'hz7; $display("%b", x); // 00000000xxxx0011
        //x = 8'h13 & 8'hx1; $display("%b", x); // 00000000000x0001
        //x = 8'h11 & 8'hz2; $display("%b", x); // 00000000000x0000
        //x = 8'hx1 & 8'hzd; $display("%b", x); // 00000000xxxx0001
        //x = 8'h1z & 8'hfx; $display("%b", x); // 000000000001xxxx

        let op = Op::BitAnd;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'hf3").unwrap();
        let x01 = Value::from_str("8'hf1").unwrap();
        let x02 = Value::from_str("8'hx1").unwrap();
        let x03 = Value::from_str("8'hz3").unwrap();
        let x04 = Value::from_str("8'h13").unwrap();
        let x05 = Value::from_str("8'h11").unwrap();
        let x06 = Value::from_str("8'hx1").unwrap();
        let x07 = Value::from_str("8'h1z").unwrap();
        let x10 = Value::from_str("8'hc1").unwrap();
        let x11 = Value::from_str("8'he2").unwrap();
        let x12 = Value::from_str("8'hx2").unwrap();
        let x13 = Value::from_str("8'hz7").unwrap();
        let x14 = Value::from_str("8'hx1").unwrap();
        let x15 = Value::from_str("8'hz2").unwrap();
        let x16 = Value::from_str("8'hzd").unwrap();
        let x17 = Value::from_str("8'hfx").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 16, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 16, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 16, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 16, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 16, false, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 16, false, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 16, false, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 16, false, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b0000000011000001");
        assert_eq!(format!("{:b}", x01), "16'b0000000011100000");
        assert_eq!(format!("{:b}", x02), "16'b00000000xxxx0000");
        assert_eq!(format!("{:b}", x03), "16'b00000000xxxx0011");
        assert_eq!(format!("{:b}", x04), "16'b00000000000x0001");
        assert_eq!(format!("{:b}", x05), "16'b00000000000x0000");
        assert_eq!(format!("{:b}", x06), "16'b00000000xxxx0001");
        assert_eq!(format!("{:b}", x07), "16'b000000000001xxxx");

        let x00 = Value::from_str("68'hffffffffffffffff3").unwrap();
        let x01 = Value::from_str("68'hffffffffffffffff1").unwrap();
        let x02 = Value::from_str("68'hxxxxxxxxxxxxxxxx1").unwrap();
        let x03 = Value::from_str("68'hzzzzzzzzzzzzzzzz3").unwrap();
        let x04 = Value::from_str("68'h11111111111111113").unwrap();
        let x05 = Value::from_str("68'h11111111111111111").unwrap();
        let x06 = Value::from_str("68'hxxxxxxxxxxxxxxxx1").unwrap();
        let x07 = Value::from_str("68'h1111111111111111z").unwrap();
        let x10 = Value::from_str("68'hcccccccccccccccc1").unwrap();
        let x11 = Value::from_str("68'heeeeeeeeeeeeeeee2").unwrap();
        let x12 = Value::from_str("68'hxxxxxxxxxxxxxxxx2").unwrap();
        let x13 = Value::from_str("68'hzzzzzzzzzzzzzzzz7").unwrap();
        let x14 = Value::from_str("68'hxxxxxxxxxxxxxxxx1").unwrap();
        let x15 = Value::from_str("68'hzzzzzzzzzzzzzzzz2").unwrap();
        let x16 = Value::from_str("68'hzzzzzzzzzzzzzzzzd").unwrap();
        let x17 = Value::from_str("68'hffffffffffffffffx").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 68, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 68, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 68, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 68, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 68, false, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 68, false, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 68, false, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 68, false, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'hcccccccccccccccc1");
        assert_eq!(format!("{:x}", x01), "68'heeeeeeeeeeeeeeee0");
        assert_eq!(format!("{:x}", x02), "68'hxxxxxxxxxxxxxxxx0");
        assert_eq!(format!("{:x}", x03), "68'hxxxxxxxxxxxxxxxx3");
        assert_eq!(format!("{:x}", x04), "68'hXXXXXXXXXXXXXXXX1");
        assert_eq!(format!("{:x}", x05), "68'hXXXXXXXXXXXXXXXX0");
        assert_eq!(format!("{:x}", x06), "68'hxxxxxxxxxxxxxxxx1");
        assert_eq!(format!("{:x}", x07), "68'h1111111111111111x");
    }

    #[test]
    fn binary_bit_or() {
        //x = 8'hf3 | 8'hc1; $display("%b", x); // 0000000011110011
        //x = 8'hf1 | 8'he2; $display("%b", x); // 0000000011110011
        //x = 8'hx1 | 8'hx2; $display("%b", x); // 00000000xxxx0011
        //x = 8'hz3 | 8'hz7; $display("%b", x); // 00000000xxxx0111
        //x = 8'h13 | 8'hx1; $display("%b", x); // 00000000xxx10011
        //x = 8'h11 | 8'hz2; $display("%b", x); // 00000000xxx10011
        //x = 8'hx1 | 8'hzd; $display("%b", x); // 00000000xxxx1101
        //x = 8'h1z | 8'hfx; $display("%b", x); // 000000001111xxxx

        let op = Op::BitOr;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'hf3").unwrap();
        let x01 = Value::from_str("8'hf1").unwrap();
        let x02 = Value::from_str("8'hx1").unwrap();
        let x03 = Value::from_str("8'hz3").unwrap();
        let x04 = Value::from_str("8'h13").unwrap();
        let x05 = Value::from_str("8'h11").unwrap();
        let x06 = Value::from_str("8'hx1").unwrap();
        let x07 = Value::from_str("8'h1z").unwrap();
        let x10 = Value::from_str("8'hc1").unwrap();
        let x11 = Value::from_str("8'he2").unwrap();
        let x12 = Value::from_str("8'hx2").unwrap();
        let x13 = Value::from_str("8'hz7").unwrap();
        let x14 = Value::from_str("8'hx1").unwrap();
        let x15 = Value::from_str("8'hz2").unwrap();
        let x16 = Value::from_str("8'hzd").unwrap();
        let x17 = Value::from_str("8'hfx").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 16, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 16, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 16, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 16, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 16, false, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 16, false, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 16, false, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 16, false, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b0000000011110011");
        assert_eq!(format!("{:b}", x01), "16'b0000000011110011");
        assert_eq!(format!("{:b}", x02), "16'b00000000xxxx0011");
        assert_eq!(format!("{:b}", x03), "16'b00000000xxxx0111");
        assert_eq!(format!("{:b}", x04), "16'b00000000xxx10011");
        assert_eq!(format!("{:b}", x05), "16'b00000000xxx10011");
        assert_eq!(format!("{:b}", x06), "16'b00000000xxxx1101");
        assert_eq!(format!("{:b}", x07), "16'b000000001111xxxx");

        let x00 = Value::from_str("68'hffffffffffffffff3").unwrap();
        let x01 = Value::from_str("68'hffffffffffffffff1").unwrap();
        let x02 = Value::from_str("68'hxxxxxxxxxxxxxxxx1").unwrap();
        let x03 = Value::from_str("68'hzzzzzzzzzzzzzzzz3").unwrap();
        let x04 = Value::from_str("68'h11111111111111113").unwrap();
        let x05 = Value::from_str("68'h11111111111111111").unwrap();
        let x06 = Value::from_str("68'hxxxxxxxxxxxxxxxx1").unwrap();
        let x07 = Value::from_str("68'h1111111111111111z").unwrap();
        let x10 = Value::from_str("68'hcccccccccccccccc1").unwrap();
        let x11 = Value::from_str("68'heeeeeeeeeeeeeeee2").unwrap();
        let x12 = Value::from_str("68'hxxxxxxxxxxxxxxxx2").unwrap();
        let x13 = Value::from_str("68'hzzzzzzzzzzzzzzzz7").unwrap();
        let x14 = Value::from_str("68'hxxxxxxxxxxxxxxxx1").unwrap();
        let x15 = Value::from_str("68'hzzzzzzzzzzzzzzzz2").unwrap();
        let x16 = Value::from_str("68'hzzzzzzzzzzzzzzzzd").unwrap();
        let x17 = Value::from_str("68'hffffffffffffffffx").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 68, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 68, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 68, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 68, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 68, false, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 68, false, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 68, false, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 68, false, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'hffffffffffffffff3");
        assert_eq!(format!("{:x}", x01), "68'hffffffffffffffff3");
        assert_eq!(format!("{:x}", x02), "68'hxxxxxxxxxxxxxxxx3");
        assert_eq!(format!("{:x}", x03), "68'hxxxxxxxxxxxxxxxx7");
        assert_eq!(format!("{:x}", x04), "68'hXXXXXXXXXXXXXXXX3");
        assert_eq!(format!("{:x}", x05), "68'hXXXXXXXXXXXXXXXX3");
        assert_eq!(format!("{:x}", x06), "68'hxxxxxxxxxxxxxxxxd");
        assert_eq!(format!("{:x}", x07), "68'hffffffffffffffffx");
    }

    #[test]
    fn binary_bit_xor() {
        //x = 8'hf3 ^ 8'hc1; $display("%b", x); // 0000000000110010
        //x = 8'hf1 ^ 8'he2; $display("%b", x); // 0000000000010011
        //x = 8'hx1 ^ 8'hx2; $display("%b", x); // 00000000xxxx0011
        //x = 8'hz3 ^ 8'hz7; $display("%b", x); // 00000000xxxx0100
        //x = 8'h13 ^ 8'hx1; $display("%b", x); // 00000000xxxx0010
        //x = 8'h11 ^ 8'hz2; $display("%b", x); // 00000000xxxx0011
        //x = 8'hx1 ^ 8'hzd; $display("%b", x); // 00000000xxxx1100
        //x = 8'h1z ^ 8'hfx; $display("%b", x); // 000000001110xxxx

        let op = Op::BitXor;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'hf3").unwrap();
        let x01 = Value::from_str("8'hf1").unwrap();
        let x02 = Value::from_str("8'hx1").unwrap();
        let x03 = Value::from_str("8'hz3").unwrap();
        let x04 = Value::from_str("8'h13").unwrap();
        let x05 = Value::from_str("8'h11").unwrap();
        let x06 = Value::from_str("8'hx1").unwrap();
        let x07 = Value::from_str("8'h1z").unwrap();
        let x10 = Value::from_str("8'hc1").unwrap();
        let x11 = Value::from_str("8'he2").unwrap();
        let x12 = Value::from_str("8'hx2").unwrap();
        let x13 = Value::from_str("8'hz7").unwrap();
        let x14 = Value::from_str("8'hx1").unwrap();
        let x15 = Value::from_str("8'hz2").unwrap();
        let x16 = Value::from_str("8'hzd").unwrap();
        let x17 = Value::from_str("8'hfx").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 16, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 16, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 16, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 16, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 16, false, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 16, false, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 16, false, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 16, false, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b0000000000110010");
        assert_eq!(format!("{:b}", x01), "16'b0000000000010011");
        assert_eq!(format!("{:b}", x02), "16'b00000000xxxx0011");
        assert_eq!(format!("{:b}", x03), "16'b00000000xxxx0100");
        assert_eq!(format!("{:b}", x04), "16'b00000000xxxx0010");
        assert_eq!(format!("{:b}", x05), "16'b00000000xxxx0011");
        assert_eq!(format!("{:b}", x06), "16'b00000000xxxx1100");
        assert_eq!(format!("{:b}", x07), "16'b000000001110xxxx");

        let x00 = Value::from_str("68'hffffffffffffffff3").unwrap();
        let x01 = Value::from_str("68'hffffffffffffffff1").unwrap();
        let x02 = Value::from_str("68'hxxxxxxxxxxxxxxxx1").unwrap();
        let x03 = Value::from_str("68'hzzzzzzzzzzzzzzzz3").unwrap();
        let x04 = Value::from_str("68'h11111111111111113").unwrap();
        let x05 = Value::from_str("68'h11111111111111111").unwrap();
        let x06 = Value::from_str("68'hxxxxxxxxxxxxxxxx1").unwrap();
        let x07 = Value::from_str("68'h1111111111111111z").unwrap();
        let x10 = Value::from_str("68'hcccccccccccccccc1").unwrap();
        let x11 = Value::from_str("68'heeeeeeeeeeeeeeee2").unwrap();
        let x12 = Value::from_str("68'hxxxxxxxxxxxxxxxx2").unwrap();
        let x13 = Value::from_str("68'hzzzzzzzzzzzzzzzz7").unwrap();
        let x14 = Value::from_str("68'hxxxxxxxxxxxxxxxx1").unwrap();
        let x15 = Value::from_str("68'hzzzzzzzzzzzzzzzz2").unwrap();
        let x16 = Value::from_str("68'hzzzzzzzzzzzzzzzzd").unwrap();
        let x17 = Value::from_str("68'hffffffffffffffffx").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 68, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 68, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 68, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 68, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 68, false, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 68, false, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 68, false, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 68, false, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'h33333333333333332");
        assert_eq!(format!("{:x}", x01), "68'h11111111111111113");
        assert_eq!(format!("{:x}", x02), "68'hxxxxxxxxxxxxxxxx3");
        assert_eq!(format!("{:x}", x03), "68'hxxxxxxxxxxxxxxxx4");
        assert_eq!(format!("{:x}", x04), "68'hxxxxxxxxxxxxxxxx2");
        assert_eq!(format!("{:x}", x05), "68'hxxxxxxxxxxxxxxxx3");
        assert_eq!(format!("{:x}", x06), "68'hxxxxxxxxxxxxxxxxc");
        assert_eq!(format!("{:x}", x07), "68'heeeeeeeeeeeeeeeex");
    }

    #[test]
    fn binary_bit_xnor() {
        //x = 8'hf3 ~^ 8'hc1; $display("%b", x); // 1111111111001101
        //x = 8'hf1 ~^ 8'he2; $display("%b", x); // 1111111111101100
        //x = 8'hx1 ~^ 8'hx2; $display("%b", x); // 11111111xxxx1100
        //x = 8'hz3 ~^ 8'hz7; $display("%b", x); // 11111111xxxx1011
        //x = 8'h13 ~^ 8'hx1; $display("%b", x); // 11111111xxxx1101
        //x = 8'h11 ~^ 8'hz2; $display("%b", x); // 11111111xxxx1100
        //x = 8'hx1 ~^ 8'hzd; $display("%b", x); // 11111111xxxx0011
        //x = 8'h1z ~^ 8'hfx; $display("%b", x); // 111111110001xxxx

        let op = Op::BitXnor;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'hf3").unwrap();
        let x01 = Value::from_str("8'hf1").unwrap();
        let x02 = Value::from_str("8'hx1").unwrap();
        let x03 = Value::from_str("8'hz3").unwrap();
        let x04 = Value::from_str("8'h13").unwrap();
        let x05 = Value::from_str("8'h11").unwrap();
        let x06 = Value::from_str("8'hx1").unwrap();
        let x07 = Value::from_str("8'h1z").unwrap();
        let x10 = Value::from_str("8'hc1").unwrap();
        let x11 = Value::from_str("8'he2").unwrap();
        let x12 = Value::from_str("8'hx2").unwrap();
        let x13 = Value::from_str("8'hz7").unwrap();
        let x14 = Value::from_str("8'hx1").unwrap();
        let x15 = Value::from_str("8'hz2").unwrap();
        let x16 = Value::from_str("8'hzd").unwrap();
        let x17 = Value::from_str("8'hfx").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 16, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 16, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 16, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 16, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 16, false, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 16, false, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 16, false, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 16, false, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b1111111111001101");
        assert_eq!(format!("{:b}", x01), "16'b1111111111101100");
        assert_eq!(format!("{:b}", x02), "16'b11111111xxxx1100");
        assert_eq!(format!("{:b}", x03), "16'b11111111xxxx1011");
        assert_eq!(format!("{:b}", x04), "16'b11111111xxxx1101");
        assert_eq!(format!("{:b}", x05), "16'b11111111xxxx1100");
        assert_eq!(format!("{:b}", x06), "16'b11111111xxxx0011");
        assert_eq!(format!("{:b}", x07), "16'b111111110001xxxx");

        let x00 = Value::from_str("68'hffffffffffffffff3").unwrap();
        let x01 = Value::from_str("68'hffffffffffffffff1").unwrap();
        let x02 = Value::from_str("68'hxxxxxxxxxxxxxxxx1").unwrap();
        let x03 = Value::from_str("68'hzzzzzzzzzzzzzzzz3").unwrap();
        let x04 = Value::from_str("68'h11111111111111113").unwrap();
        let x05 = Value::from_str("68'h11111111111111111").unwrap();
        let x06 = Value::from_str("68'hxxxxxxxxxxxxxxxx1").unwrap();
        let x07 = Value::from_str("68'h1111111111111111z").unwrap();
        let x10 = Value::from_str("68'hcccccccccccccccc1").unwrap();
        let x11 = Value::from_str("68'heeeeeeeeeeeeeeee2").unwrap();
        let x12 = Value::from_str("68'hxxxxxxxxxxxxxxxx2").unwrap();
        let x13 = Value::from_str("68'hzzzzzzzzzzzzzzzz7").unwrap();
        let x14 = Value::from_str("68'hxxxxxxxxxxxxxxxx1").unwrap();
        let x15 = Value::from_str("68'hzzzzzzzzzzzzzzzz2").unwrap();
        let x16 = Value::from_str("68'hzzzzzzzzzzzzzzzzd").unwrap();
        let x17 = Value::from_str("68'hffffffffffffffffx").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 68, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 68, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 68, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 68, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 68, false, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 68, false, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 68, false, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 68, false, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'hccccccccccccccccd");
        assert_eq!(format!("{:x}", x01), "68'heeeeeeeeeeeeeeeec");
        assert_eq!(format!("{:x}", x02), "68'hxxxxxxxxxxxxxxxxc");
        assert_eq!(format!("{:x}", x03), "68'hxxxxxxxxxxxxxxxxb");
        assert_eq!(format!("{:x}", x04), "68'hxxxxxxxxxxxxxxxxd");
        assert_eq!(format!("{:x}", x05), "68'hxxxxxxxxxxxxxxxxc");
        assert_eq!(format!("{:x}", x06), "68'hxxxxxxxxxxxxxxxx3");
        assert_eq!(format!("{:x}", x07), "68'h1111111111111111x");
    }

    #[test]
    fn binary_eq() {
        //x = 8'h00 == 8'h00; $display("%b", x); // 0000000000000001
        //x = 8'hf1 == 8'he2; $display("%b", x); // 0000000000000000
        //x = 8'hx0 == 8'hx0; $display("%b", x); // 000000000000000x
        //x = 8'hx3 == 8'hx7; $display("%b", x); // 0000000000000000
        //x = 8'hz0 == 8'hz0; $display("%b", x); // 000000000000000x
        //x = 8'hz1 == 8'hz2; $display("%b", x); // 0000000000000000
        //x = 8'hxz == 8'hxz; $display("%b", x); // 000000000000000x
        //x = 8'hzx == 8'hxz; $display("%b", x); // 000000000000000x

        let op = Op::Eq;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'h00").unwrap();
        let x01 = Value::from_str("8'hf1").unwrap();
        let x02 = Value::from_str("8'hx0").unwrap();
        let x03 = Value::from_str("8'hx3").unwrap();
        let x04 = Value::from_str("8'hz0").unwrap();
        let x05 = Value::from_str("8'hz1").unwrap();
        let x06 = Value::from_str("8'hxz").unwrap();
        let x07 = Value::from_str("8'hzx").unwrap();
        let x10 = Value::from_str("8'h00").unwrap();
        let x11 = Value::from_str("8'he2").unwrap();
        let x12 = Value::from_str("8'hx0").unwrap();
        let x13 = Value::from_str("8'hx7").unwrap();
        let x14 = Value::from_str("8'hz0").unwrap();
        let x15 = Value::from_str("8'hz2").unwrap();
        let x16 = Value::from_str("8'hxz").unwrap();
        let x17 = Value::from_str("8'hxz").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 16, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 16, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 16, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 16, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 16, false, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 16, false, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 16, false, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 16, false, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x01), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x02), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x03), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x04), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x05), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x06), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x07), "16'b000000000000000x");

        let x00 = Value::from_str("68'h00000000000000000").unwrap();
        let x01 = Value::from_str("68'hffffffffffffffff1").unwrap();
        let x02 = Value::from_str("68'hxxxxxxxxxxxxxxxx0").unwrap();
        let x03 = Value::from_str("68'hxxxxxxxxxxxxxxxx3").unwrap();
        let x04 = Value::from_str("68'hzzzzzzzzzzzzzzzz0").unwrap();
        let x05 = Value::from_str("68'hzzzzzzzzzzzzzzzz1").unwrap();
        let x06 = Value::from_str("68'hxxxxxxxxxxxxxxxxz").unwrap();
        let x07 = Value::from_str("68'hzzzzzzzzzzzzzzzzx").unwrap();
        let x10 = Value::from_str("68'h00000000000000000").unwrap();
        let x11 = Value::from_str("68'heeeeeeeeeeeeeeee2").unwrap();
        let x12 = Value::from_str("68'hxxxxxxxxxxxxxxxx0").unwrap();
        let x13 = Value::from_str("68'hxxxxxxxxxxxxxxxx7").unwrap();
        let x14 = Value::from_str("68'hzzzzzzzzzzzzzzzz0").unwrap();
        let x15 = Value::from_str("68'hzzzzzzzzzzzzzzzz2").unwrap();
        let x16 = Value::from_str("68'hxxxxxxxxxxxxxxxxz").unwrap();
        let x17 = Value::from_str("68'hxxxxxxxxxxxxxxxxz").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 68, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 68, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 68, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 68, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 68, false, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 68, false, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 68, false, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 68, false, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x01), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x02), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x03), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x04), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x05), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x06), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x07), "68'h0000000000000000X");
    }

    #[test]
    fn binary_ne() {
        //x = 8'h00 != 8'h00; $display("%b", x); // 0000000000000000
        //x = 8'hf1 != 8'he2; $display("%b", x); // 0000000000000001
        //x = 8'hx0 != 8'hx0; $display("%b", x); // 000000000000000x
        //x = 8'hx3 != 8'hx7; $display("%b", x); // 0000000000000001
        //x = 8'hz0 != 8'hz0; $display("%b", x); // 000000000000000x
        //x = 8'hz1 != 8'hz2; $display("%b", x); // 0000000000000001
        //x = 8'hxz != 8'hxz; $display("%b", x); // 000000000000000x
        //x = 8'hzx != 8'hxz; $display("%b", x); // 000000000000000x

        let op = Op::Ne;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'h00").unwrap();
        let x01 = Value::from_str("8'hf1").unwrap();
        let x02 = Value::from_str("8'hx0").unwrap();
        let x03 = Value::from_str("8'hx3").unwrap();
        let x04 = Value::from_str("8'hz0").unwrap();
        let x05 = Value::from_str("8'hz1").unwrap();
        let x06 = Value::from_str("8'hxz").unwrap();
        let x07 = Value::from_str("8'hzx").unwrap();
        let x10 = Value::from_str("8'h00").unwrap();
        let x11 = Value::from_str("8'he2").unwrap();
        let x12 = Value::from_str("8'hx0").unwrap();
        let x13 = Value::from_str("8'hx7").unwrap();
        let x14 = Value::from_str("8'hz0").unwrap();
        let x15 = Value::from_str("8'hz2").unwrap();
        let x16 = Value::from_str("8'hxz").unwrap();
        let x17 = Value::from_str("8'hxz").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 16, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 16, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 16, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 16, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 16, false, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 16, false, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 16, false, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 16, false, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x01), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x02), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x03), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x04), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x05), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x06), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x07), "16'b000000000000000x");

        let x00 = Value::from_str("68'h00000000000000000").unwrap();
        let x01 = Value::from_str("68'hffffffffffffffff1").unwrap();
        let x02 = Value::from_str("68'hxxxxxxxxxxxxxxxx0").unwrap();
        let x03 = Value::from_str("68'hxxxxxxxxxxxxxxxx3").unwrap();
        let x04 = Value::from_str("68'hzzzzzzzzzzzzzzzz0").unwrap();
        let x05 = Value::from_str("68'hzzzzzzzzzzzzzzzz1").unwrap();
        let x06 = Value::from_str("68'hxxxxxxxxxxxxxxxxz").unwrap();
        let x07 = Value::from_str("68'hzzzzzzzzzzzzzzzzx").unwrap();
        let x10 = Value::from_str("68'h00000000000000000").unwrap();
        let x11 = Value::from_str("68'heeeeeeeeeeeeeeee2").unwrap();
        let x12 = Value::from_str("68'hxxxxxxxxxxxxxxxx0").unwrap();
        let x13 = Value::from_str("68'hxxxxxxxxxxxxxxxx7").unwrap();
        let x14 = Value::from_str("68'hzzzzzzzzzzzzzzzz0").unwrap();
        let x15 = Value::from_str("68'hzzzzzzzzzzzzzzzz2").unwrap();
        let x16 = Value::from_str("68'hxxxxxxxxxxxxxxxxz").unwrap();
        let x17 = Value::from_str("68'hxxxxxxxxxxxxxxxxz").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 68, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 68, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 68, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 68, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 68, false, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 68, false, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 68, false, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 68, false, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x01), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x02), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x03), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x04), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x05), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x06), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x07), "68'h0000000000000000X");
    }

    #[test]
    fn binary_eq_wildcard() {
        //x = 8'h00 ==? 8'h00; $display("%b", x); // 0000000000000001
        //x = 8'hf1 ==? 8'he2; $display("%b", x); // 0000000000000000
        //x = 8'hx0 ==? 8'h30; $display("%b", x); // 000000000000000x
        //x = 8'h43 ==? 8'h4x; $display("%b", x); // 0000000000000001
        //x = 8'hz0 ==? 8'h30; $display("%b", x); // 000000000000000x
        //x = 8'h11 ==? 8'h1z; $display("%b", x); // 0000000000000001
        //x = 8'hxz ==? 8'hxz; $display("%b", x); // 0000000000000001
        //x = 8'hzx ==? 8'hxz; $display("%b", x); // 0000000000000001
        //x = 8'hx3 ==? 8'h30; $display("%b", x); // 0000000000000000
        //x = 8'hx5 ==? 8'h36; $display("%b", x); // 0000000000000000

        let op = Op::EqWildcard;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'h00").unwrap();
        let x01 = Value::from_str("8'hf1").unwrap();
        let x02 = Value::from_str("8'hx0").unwrap();
        let x03 = Value::from_str("8'h43").unwrap();
        let x04 = Value::from_str("8'hz0").unwrap();
        let x05 = Value::from_str("8'h11").unwrap();
        let x06 = Value::from_str("8'hxz").unwrap();
        let x07 = Value::from_str("8'hzx").unwrap();
        let x08 = Value::from_str("8'hx3").unwrap();
        let x09 = Value::from_str("8'hx5").unwrap();
        let x10 = Value::from_str("8'h00").unwrap();
        let x11 = Value::from_str("8'he2").unwrap();
        let x12 = Value::from_str("8'h30").unwrap();
        let x13 = Value::from_str("8'h4x").unwrap();
        let x14 = Value::from_str("8'h30").unwrap();
        let x15 = Value::from_str("8'h1z").unwrap();
        let x16 = Value::from_str("8'hxz").unwrap();
        let x17 = Value::from_str("8'hxz").unwrap();
        let x18 = Value::from_str("8'h30").unwrap();
        let x19 = Value::from_str("8'h36").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 16, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 16, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 16, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 16, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 16, false, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 16, false, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 16, false, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 16, false, &mut cache);
        let x08 = op.eval_value_binary(&x08, &x18, 16, false, &mut cache);
        let x09 = op.eval_value_binary(&x09, &x19, 16, false, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x01), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x02), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x03), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x04), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x05), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x06), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x07), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x08), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x09), "16'b0000000000000000");

        let x00 = Value::from_str("68'h00000000000000000").unwrap();
        let x01 = Value::from_str("68'hffffffffffffffff1").unwrap();
        let x02 = Value::from_str("68'hxxxxxxxxxxxxxxxx0").unwrap();
        let x03 = Value::from_str("68'h44444444444444443").unwrap();
        let x04 = Value::from_str("68'hzzzzzzzzzzzzzzzz0").unwrap();
        let x05 = Value::from_str("68'h11111111111111111").unwrap();
        let x06 = Value::from_str("68'hxxxxxxxxxxxxxxxxz").unwrap();
        let x07 = Value::from_str("68'hzzzzzzzzzzzzzzzzx").unwrap();
        let x08 = Value::from_str("68'hxxxxxxxxxxxxxxxx3").unwrap();
        let x10 = Value::from_str("68'h00000000000000000").unwrap();
        let x11 = Value::from_str("68'heeeeeeeeeeeeeeee2").unwrap();
        let x12 = Value::from_str("68'h33333333333333330").unwrap();
        let x13 = Value::from_str("68'h4444444444444444x").unwrap();
        let x14 = Value::from_str("68'h33333333333333330").unwrap();
        let x15 = Value::from_str("68'h1111111111111111z").unwrap();
        let x16 = Value::from_str("68'hxxxxxxxxxxxxxxxxz").unwrap();
        let x17 = Value::from_str("68'hxxxxxxxxxxxxxxxxz").unwrap();
        let x18 = Value::from_str("68'h33333333333333330").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 68, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 68, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 68, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 68, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 68, false, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 68, false, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 68, false, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 68, false, &mut cache);
        let x08 = op.eval_value_binary(&x08, &x18, 68, false, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x01), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x02), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x03), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x04), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x05), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x06), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x07), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x08), "68'h00000000000000000");
    }

    #[test]
    fn binary_ne_wildcard() {
        //x = 8'h00 !=? 8'h00; $display("%b", x); // 0000000000000000
        //x = 8'hf1 !=? 8'he2; $display("%b", x); // 0000000000000001
        //x = 8'hx0 !=? 8'h30; $display("%b", x); // 000000000000000x
        //x = 8'h43 !=? 8'h4x; $display("%b", x); // 0000000000000000
        //x = 8'hz0 !=? 8'h30; $display("%b", x); // 000000000000000x
        //x = 8'h11 !=? 8'h1z; $display("%b", x); // 0000000000000000
        //x = 8'hxz !=? 8'hxz; $display("%b", x); // 0000000000000000
        //x = 8'hzx !=? 8'hxz; $display("%b", x); // 0000000000000000
        //x = 8'hx3 !=? 8'h30; $display("%b", x); // 0000000000000001
        //x = 8'hx5 !=? 8'h36; $display("%b", x); // 0000000000000001

        let op = Op::NeWildcard;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'h00").unwrap();
        let x01 = Value::from_str("8'hf1").unwrap();
        let x02 = Value::from_str("8'hx0").unwrap();
        let x03 = Value::from_str("8'h43").unwrap();
        let x04 = Value::from_str("8'hz0").unwrap();
        let x05 = Value::from_str("8'h11").unwrap();
        let x06 = Value::from_str("8'hxz").unwrap();
        let x07 = Value::from_str("8'hzx").unwrap();
        let x08 = Value::from_str("8'hx3").unwrap();
        let x09 = Value::from_str("8'hx5").unwrap();
        let x10 = Value::from_str("8'h00").unwrap();
        let x11 = Value::from_str("8'he2").unwrap();
        let x12 = Value::from_str("8'h30").unwrap();
        let x13 = Value::from_str("8'h4x").unwrap();
        let x14 = Value::from_str("8'h30").unwrap();
        let x15 = Value::from_str("8'h1z").unwrap();
        let x16 = Value::from_str("8'hxz").unwrap();
        let x17 = Value::from_str("8'hxz").unwrap();
        let x18 = Value::from_str("8'h30").unwrap();
        let x19 = Value::from_str("8'h36").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 16, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 16, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 16, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 16, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 16, false, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 16, false, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 16, false, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 16, false, &mut cache);
        let x08 = op.eval_value_binary(&x08, &x18, 16, false, &mut cache);
        let x09 = op.eval_value_binary(&x09, &x19, 16, false, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x01), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x02), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x03), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x04), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x05), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x06), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x07), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x08), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x09), "16'b0000000000000001");

        let x00 = Value::from_str("68'h00000000000000000").unwrap();
        let x01 = Value::from_str("68'hffffffffffffffff1").unwrap();
        let x02 = Value::from_str("68'hxxxxxxxxxxxxxxxx0").unwrap();
        let x03 = Value::from_str("68'h44444444444444443").unwrap();
        let x04 = Value::from_str("68'hzzzzzzzzzzzzzzzz0").unwrap();
        let x05 = Value::from_str("68'h11111111111111111").unwrap();
        let x06 = Value::from_str("68'hxxxxxxxxxxxxxxxxz").unwrap();
        let x07 = Value::from_str("68'hzzzzzzzzzzzzzzzzx").unwrap();
        let x08 = Value::from_str("68'hxxxxxxxxxxxxxxxx3").unwrap();
        let x09 = Value::from_str("68'hxxxxxxxxxxxxxxxx5").unwrap();
        let x10 = Value::from_str("68'h00000000000000000").unwrap();
        let x11 = Value::from_str("68'heeeeeeeeeeeeeeee2").unwrap();
        let x12 = Value::from_str("68'h33333333333333330").unwrap();
        let x13 = Value::from_str("68'h4444444444444444x").unwrap();
        let x14 = Value::from_str("68'h33333333333333330").unwrap();
        let x15 = Value::from_str("68'h1111111111111111z").unwrap();
        let x16 = Value::from_str("68'hxxxxxxxxxxxxxxxxz").unwrap();
        let x17 = Value::from_str("68'hxxxxxxxxxxxxxxxxz").unwrap();
        let x18 = Value::from_str("68'h33333333333333330").unwrap();
        let x19 = Value::from_str("68'h33333333333333336").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 68, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 68, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 68, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 68, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 68, false, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 68, false, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 68, false, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 68, false, &mut cache);
        let x08 = op.eval_value_binary(&x08, &x18, 68, false, &mut cache);
        let x09 = op.eval_value_binary(&x09, &x19, 68, false, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x01), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x02), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x03), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x04), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x05), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x06), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x07), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x08), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x09), "68'h00000000000000001");
    }

    #[test]
    fn binary_greater() {
        //x = 8'h03  > 8'h01 ; $display("%b", x); // 0000000000000001
        //x = 8'hf1  > 8'h02 ; $display("%b", x); // 0000000000000001
        //x = 8'hx3  > 8'hx3 ; $display("%b", x); // 000000000000000x
        //x = 8'hz4  > 8'hz4 ; $display("%b", x); // 000000000000000x
        //x = 8'sh03 > 8'sh01; $display("%b", x); // 0000000000000001
        //x = 8'shf1 > 8'sh02; $display("%b", x); // 0000000000000000
        //x = 8'shx3 > 8'shx3; $display("%b", x); // 000000000000000x
        //x = 8'shz4 > 8'shz4; $display("%b", x); // 000000000000000x

        let op = Op::Greater;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'h03").unwrap();
        let x01 = Value::from_str("8'hf1").unwrap();
        let x02 = Value::from_str("8'hx3").unwrap();
        let x03 = Value::from_str("8'hz4").unwrap();
        let x04 = Value::from_str("8'sh03").unwrap();
        let x05 = Value::from_str("8'shf1").unwrap();
        let x06 = Value::from_str("8'shx3").unwrap();
        let x07 = Value::from_str("8'shz4").unwrap();
        let x10 = Value::from_str("8'h01").unwrap();
        let x11 = Value::from_str("8'h02").unwrap();
        let x12 = Value::from_str("8'hx3").unwrap();
        let x13 = Value::from_str("8'hz4").unwrap();
        let x14 = Value::from_str("8'sh01").unwrap();
        let x15 = Value::from_str("8'sh02").unwrap();
        let x16 = Value::from_str("8'shx3").unwrap();
        let x17 = Value::from_str("8'shz4").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 16, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 16, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 16, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 16, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 16, true, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 16, true, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 16, true, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 16, true, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x01), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x02), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x03), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x04), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x05), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x06), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x07), "16'b000000000000000x");

        let x00 = Value::from_str("68'h00000000000000003").unwrap();
        let x01 = Value::from_str("68'hffffffffffffffff1").unwrap();
        let x02 = Value::from_str("68'hxxxxxxxxxxxxxxxx3").unwrap();
        let x03 = Value::from_str("68'hzzzzzzzzzzzzzzzz4").unwrap();
        let x04 = Value::from_str("68'sh00000000000000003").unwrap();
        let x05 = Value::from_str("68'shffffffffffffffff1").unwrap();
        let x06 = Value::from_str("68'shxxxxxxxxxxxxxxxx3").unwrap();
        let x07 = Value::from_str("68'shzzzzzzzzzzzzzzzz4").unwrap();
        let x10 = Value::from_str("68'h00000000000000001").unwrap();
        let x11 = Value::from_str("68'h00000000000000002").unwrap();
        let x12 = Value::from_str("68'hxxxxxxxxxxxxxxxx3").unwrap();
        let x13 = Value::from_str("68'hzzzzzzzzzzzzzzzz4").unwrap();
        let x14 = Value::from_str("68'sh00000000000000001").unwrap();
        let x15 = Value::from_str("68'sh00000000000000002").unwrap();
        let x16 = Value::from_str("68'shxxxxxxxxxxxxxxxx3").unwrap();
        let x17 = Value::from_str("68'shzzzzzzzzzzzzzzzz4").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 68, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 68, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 68, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 68, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 68, true, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 68, true, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 68, true, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 68, true, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x01), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x02), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x03), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x04), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x05), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x06), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x07), "68'h0000000000000000X");
    }

    #[test]
    fn binary_greater_eq() {
        //x = 8'h03  >= 8'h01 ; $display("%b", x); // 0000000000000001
        //x = 8'hf1  >= 8'h02 ; $display("%b", x); // 0000000000000001
        //x = 8'hx3  >= 8'hx3 ; $display("%b", x); // 000000000000000x
        //x = 8'hz4  >= 8'hz4 ; $display("%b", x); // 000000000000000x
        //x = 8'sh03 >= 8'sh01; $display("%b", x); // 0000000000000001
        //x = 8'shf1 >= 8'sh02; $display("%b", x); // 0000000000000000
        //x = 8'shx3 >= 8'shx3; $display("%b", x); // 000000000000000x
        //x = 8'shz4 >= 8'shz4; $display("%b", x); // 000000000000000x

        let op = Op::GreaterEq;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'h03").unwrap();
        let x01 = Value::from_str("8'hf1").unwrap();
        let x02 = Value::from_str("8'hx3").unwrap();
        let x03 = Value::from_str("8'hz4").unwrap();
        let x04 = Value::from_str("8'sh03").unwrap();
        let x05 = Value::from_str("8'shf1").unwrap();
        let x06 = Value::from_str("8'shx3").unwrap();
        let x07 = Value::from_str("8'shz4").unwrap();
        let x10 = Value::from_str("8'h01").unwrap();
        let x11 = Value::from_str("8'h02").unwrap();
        let x12 = Value::from_str("8'hx3").unwrap();
        let x13 = Value::from_str("8'hz4").unwrap();
        let x14 = Value::from_str("8'sh01").unwrap();
        let x15 = Value::from_str("8'sh02").unwrap();
        let x16 = Value::from_str("8'shx3").unwrap();
        let x17 = Value::from_str("8'shz4").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 16, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 16, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 16, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 16, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 16, true, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 16, true, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 16, true, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 16, true, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x01), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x02), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x03), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x04), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x05), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x06), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x07), "16'b000000000000000x");

        let x00 = Value::from_str("68'h00000000000000003").unwrap();
        let x01 = Value::from_str("68'hffffffffffffffff1").unwrap();
        let x02 = Value::from_str("68'hxxxxxxxxxxxxxxxx3").unwrap();
        let x03 = Value::from_str("68'hzzzzzzzzzzzzzzzz4").unwrap();
        let x04 = Value::from_str("68'sh00000000000000003").unwrap();
        let x05 = Value::from_str("68'shffffffffffffffff1").unwrap();
        let x06 = Value::from_str("68'shxxxxxxxxxxxxxxxx3").unwrap();
        let x07 = Value::from_str("68'shzzzzzzzzzzzzzzzz4").unwrap();
        let x10 = Value::from_str("68'h00000000000000001").unwrap();
        let x11 = Value::from_str("68'h00000000000000002").unwrap();
        let x12 = Value::from_str("68'hxxxxxxxxxxxxxxxx3").unwrap();
        let x13 = Value::from_str("68'hzzzzzzzzzzzzzzzz4").unwrap();
        let x14 = Value::from_str("68'sh00000000000000001").unwrap();
        let x15 = Value::from_str("68'sh00000000000000002").unwrap();
        let x16 = Value::from_str("68'shxxxxxxxxxxxxxxxx3").unwrap();
        let x17 = Value::from_str("68'shzzzzzzzzzzzzzzzz4").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 68, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 68, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 68, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 68, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 68, true, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 68, true, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 68, true, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 68, true, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x01), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x02), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x03), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x04), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x05), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x06), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x07), "68'h0000000000000000X");
    }

    #[test]
    fn binary_less() {
        //x = 8'h03  < 8'h01 ; $display("%b", x); // 0000000000000000
        //x = 8'hf1  < 8'h02 ; $display("%b", x); // 0000000000000000
        //x = 8'hx3  < 8'hx3 ; $display("%b", x); // 000000000000000x
        //x = 8'hz4  < 8'hz4 ; $display("%b", x); // 000000000000000x
        //x = 8'sh03 < 8'sh01; $display("%b", x); // 0000000000000000
        //x = 8'shf1 < 8'sh02; $display("%b", x); // 0000000000000001
        //x = 8'shx3 < 8'shx3; $display("%b", x); // 000000000000000x
        //x = 8'shz4 < 8'shz4; $display("%b", x); // 000000000000000x

        let op = Op::Less;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'h03").unwrap();
        let x01 = Value::from_str("8'hf1").unwrap();
        let x02 = Value::from_str("8'hx3").unwrap();
        let x03 = Value::from_str("8'hz4").unwrap();
        let x04 = Value::from_str("8'sh03").unwrap();
        let x05 = Value::from_str("8'shf1").unwrap();
        let x06 = Value::from_str("8'shx3").unwrap();
        let x07 = Value::from_str("8'shz4").unwrap();
        let x10 = Value::from_str("8'h01").unwrap();
        let x11 = Value::from_str("8'h02").unwrap();
        let x12 = Value::from_str("8'hx3").unwrap();
        let x13 = Value::from_str("8'hz4").unwrap();
        let x14 = Value::from_str("8'sh01").unwrap();
        let x15 = Value::from_str("8'sh02").unwrap();
        let x16 = Value::from_str("8'shx3").unwrap();
        let x17 = Value::from_str("8'shz4").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 16, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 16, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 16, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 16, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 16, true, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 16, true, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 16, true, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 16, true, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x01), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x02), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x03), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x04), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x05), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x06), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x07), "16'b000000000000000x");

        let x00 = Value::from_str("68'h00000000000000003").unwrap();
        let x01 = Value::from_str("68'hffffffffffffffff1").unwrap();
        let x02 = Value::from_str("68'hxxxxxxxxxxxxxxxx3").unwrap();
        let x03 = Value::from_str("68'hzzzzzzzzzzzzzzzz4").unwrap();
        let x04 = Value::from_str("68'sh00000000000000003").unwrap();
        let x05 = Value::from_str("68'shffffffffffffffff1").unwrap();
        let x06 = Value::from_str("68'shxxxxxxxxxxxxxxxx3").unwrap();
        let x07 = Value::from_str("68'shzzzzzzzzzzzzzzzz4").unwrap();
        let x10 = Value::from_str("68'h00000000000000001").unwrap();
        let x11 = Value::from_str("68'h00000000000000002").unwrap();
        let x12 = Value::from_str("68'hxxxxxxxxxxxxxxxx3").unwrap();
        let x13 = Value::from_str("68'hzzzzzzzzzzzzzzzz4").unwrap();
        let x14 = Value::from_str("68'sh00000000000000001").unwrap();
        let x15 = Value::from_str("68'sh00000000000000002").unwrap();
        let x16 = Value::from_str("68'shxxxxxxxxxxxxxxxx3").unwrap();
        let x17 = Value::from_str("68'shzzzzzzzzzzzzzzzz4").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 68, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 68, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 68, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 68, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 68, true, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 68, true, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 68, true, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 68, true, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x01), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x02), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x03), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x04), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x05), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x06), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x07), "68'h0000000000000000X");
    }

    #[test]
    fn binary_less_eq() {
        //x = 8'h03  <= 8'h01 ; $display("%b", x); // 0000000000000000
        //x = 8'hf1  <= 8'h02 ; $display("%b", x); // 0000000000000000
        //x = 8'hx3  <= 8'hx3 ; $display("%b", x); // 000000000000000x
        //x = 8'hz4  <= 8'hz4 ; $display("%b", x); // 000000000000000x
        //x = 8'sh03 <= 8'sh01; $display("%b", x); // 0000000000000000
        //x = 8'shf1 <= 8'sh02; $display("%b", x); // 0000000000000001
        //x = 8'shx3 <= 8'shx3; $display("%b", x); // 000000000000000x
        //x = 8'shz4 <= 8'shz4; $display("%b", x); // 000000000000000x

        let op = Op::LessEq;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'h03").unwrap();
        let x01 = Value::from_str("8'hf1").unwrap();
        let x02 = Value::from_str("8'hx3").unwrap();
        let x03 = Value::from_str("8'hz4").unwrap();
        let x04 = Value::from_str("8'sh03").unwrap();
        let x05 = Value::from_str("8'shf1").unwrap();
        let x06 = Value::from_str("8'shx3").unwrap();
        let x07 = Value::from_str("8'shz4").unwrap();
        let x10 = Value::from_str("8'h01").unwrap();
        let x11 = Value::from_str("8'h02").unwrap();
        let x12 = Value::from_str("8'hx3").unwrap();
        let x13 = Value::from_str("8'hz4").unwrap();
        let x14 = Value::from_str("8'sh01").unwrap();
        let x15 = Value::from_str("8'sh02").unwrap();
        let x16 = Value::from_str("8'shx3").unwrap();
        let x17 = Value::from_str("8'shz4").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 16, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 16, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 16, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 16, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 16, true, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 16, true, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 16, true, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 16, true, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x01), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x02), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x03), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x04), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x05), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x06), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x07), "16'b000000000000000x");

        let x00 = Value::from_str("68'h00000000000000003").unwrap();
        let x01 = Value::from_str("68'hffffffffffffffff1").unwrap();
        let x02 = Value::from_str("68'hxxxxxxxxxxxxxxxx3").unwrap();
        let x03 = Value::from_str("68'hzzzzzzzzzzzzzzzz4").unwrap();
        let x04 = Value::from_str("68'sh00000000000000003").unwrap();
        let x05 = Value::from_str("68'shffffffffffffffff1").unwrap();
        let x06 = Value::from_str("68'shxxxxxxxxxxxxxxxx3").unwrap();
        let x07 = Value::from_str("68'shzzzzzzzzzzzzzzzz4").unwrap();
        let x10 = Value::from_str("68'h00000000000000001").unwrap();
        let x11 = Value::from_str("68'h00000000000000002").unwrap();
        let x12 = Value::from_str("68'hxxxxxxxxxxxxxxxx3").unwrap();
        let x13 = Value::from_str("68'hzzzzzzzzzzzzzzzz4").unwrap();
        let x14 = Value::from_str("68'sh00000000000000001").unwrap();
        let x15 = Value::from_str("68'sh00000000000000002").unwrap();
        let x16 = Value::from_str("68'shxxxxxxxxxxxxxxxx3").unwrap();
        let x17 = Value::from_str("68'shzzzzzzzzzzzzzzzz4").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 68, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 68, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 68, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 68, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 68, true, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 68, true, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 68, true, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 68, true, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x01), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x02), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x03), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x04), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x05), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x06), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x07), "68'h0000000000000000X");
    }

    #[test]
    fn binary_logic_and() {
        //x = 8'h03 && 8'h01; $display("%b", x); // 0000000000000001
        //x = 8'hf1 && 8'h00; $display("%b", x); // 0000000000000000
        //x = 8'hx3 && 8'hx3; $display("%b", x); // 0000000000000001
        //x = 8'hz4 && 8'hz4; $display("%b", x); // 0000000000000001
        //x = 8'h0x && 8'h01; $display("%b", x); // 000000000000000x
        //x = 8'hf1 && 8'h0z; $display("%b", x); // 000000000000000x
        //x = 8'hxx && 8'hx3; $display("%b", x); // 000000000000000x
        //x = 8'hz4 && 8'hzz; $display("%b", x); // 000000000000000x

        let op = Op::LogicAnd;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'h03").unwrap();
        let x01 = Value::from_str("8'hf1").unwrap();
        let x02 = Value::from_str("8'hx3").unwrap();
        let x03 = Value::from_str("8'hz4").unwrap();
        let x04 = Value::from_str("8'h0x").unwrap();
        let x05 = Value::from_str("8'hf1").unwrap();
        let x06 = Value::from_str("8'hxx").unwrap();
        let x07 = Value::from_str("8'hz4").unwrap();
        let x10 = Value::from_str("8'h01").unwrap();
        let x11 = Value::from_str("8'h00").unwrap();
        let x12 = Value::from_str("8'hx3").unwrap();
        let x13 = Value::from_str("8'hz4").unwrap();
        let x14 = Value::from_str("8'h01").unwrap();
        let x15 = Value::from_str("8'h0z").unwrap();
        let x16 = Value::from_str("8'hx3").unwrap();
        let x17 = Value::from_str("8'hzz").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 16, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 16, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 16, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 16, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 16, false, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 16, false, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 16, false, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 16, false, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x01), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x02), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x03), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x04), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x05), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x06), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x07), "16'b000000000000000x");

        let x00 = Value::from_str("68'h00000000000000003").unwrap();
        let x01 = Value::from_str("68'hffffffffffffffff1").unwrap();
        let x02 = Value::from_str("68'hxxxxxxxxxxxxxxxx3").unwrap();
        let x03 = Value::from_str("68'hzzzzzzzzzzzzzzzz4").unwrap();
        let x04 = Value::from_str("68'h0000000000000000x").unwrap();
        let x05 = Value::from_str("68'hffffffffffffffff1").unwrap();
        let x06 = Value::from_str("68'hxxxxxxxxxxxxxxxxx").unwrap();
        let x07 = Value::from_str("68'hzzzzzzzzzzzzzzzz4").unwrap();
        let x10 = Value::from_str("68'h00000000000000001").unwrap();
        let x11 = Value::from_str("68'h00000000000000000").unwrap();
        let x12 = Value::from_str("68'hxxxxxxxxxxxxxxxx3").unwrap();
        let x13 = Value::from_str("68'hzzzzzzzzzzzzzzzz4").unwrap();
        let x14 = Value::from_str("68'h00000000000000001").unwrap();
        let x15 = Value::from_str("68'h0000000000000000z").unwrap();
        let x16 = Value::from_str("68'hxxxxxxxxxxxxxxxx3").unwrap();
        let x17 = Value::from_str("68'hzzzzzzzzzzzzzzzzz").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 68, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 68, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 68, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 68, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 68, false, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 68, false, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 68, false, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 68, false, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x01), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x02), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x03), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x04), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x05), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x06), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x07), "68'h0000000000000000X");
    }

    #[test]
    fn binary_logic_or() {
        //x = 8'h03 || 8'h01; $display("%b", x); // 0000000000000001
        //x = 8'h00 || 8'h00; $display("%b", x); // 0000000000000000
        //x = 8'hx0 || 8'hx0; $display("%b", x); // 000000000000000x
        //x = 8'hz0 || 8'hz0; $display("%b", x); // 000000000000000x
        //x = 8'h0x || 8'h0z; $display("%b", x); // 000000000000000x
        //x = 8'hf1 || 8'h0z; $display("%b", x); // 0000000000000001
        //x = 8'hxx || 8'hx3; $display("%b", x); // 0000000000000001
        //x = 8'hz4 || 8'hzz; $display("%b", x); // 0000000000000001

        let op = Op::LogicOr;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'h03").unwrap();
        let x01 = Value::from_str("8'h00").unwrap();
        let x02 = Value::from_str("8'hx0").unwrap();
        let x03 = Value::from_str("8'hz0").unwrap();
        let x04 = Value::from_str("8'h0x").unwrap();
        let x05 = Value::from_str("8'hf1").unwrap();
        let x06 = Value::from_str("8'hxx").unwrap();
        let x07 = Value::from_str("8'hz4").unwrap();
        let x10 = Value::from_str("8'h01").unwrap();
        let x11 = Value::from_str("8'h00").unwrap();
        let x12 = Value::from_str("8'hx0").unwrap();
        let x13 = Value::from_str("8'hz0").unwrap();
        let x14 = Value::from_str("8'h0z").unwrap();
        let x15 = Value::from_str("8'h0z").unwrap();
        let x16 = Value::from_str("8'hx3").unwrap();
        let x17 = Value::from_str("8'hzz").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 16, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 16, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 16, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 16, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 16, false, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 16, false, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 16, false, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 16, false, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x01), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x02), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x03), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x04), "16'b000000000000000x");
        assert_eq!(format!("{:b}", x05), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x06), "16'b0000000000000001");
        assert_eq!(format!("{:b}", x07), "16'b0000000000000001");

        let x00 = Value::from_str("68'h00000000000000003").unwrap();
        let x01 = Value::from_str("68'h00000000000000000").unwrap();
        let x02 = Value::from_str("68'hxxxxxxxxxxxxxxxx0").unwrap();
        let x03 = Value::from_str("68'hzzzzzzzzzzzzzzzz0").unwrap();
        let x04 = Value::from_str("68'h0000000000000000x").unwrap();
        let x05 = Value::from_str("68'hffffffffffffffff1").unwrap();
        let x06 = Value::from_str("68'hxxxxxxxxxxxxxxxxx").unwrap();
        let x07 = Value::from_str("68'hzzzzzzzzzzzzzzzz4").unwrap();
        let x10 = Value::from_str("68'h00000000000000001").unwrap();
        let x11 = Value::from_str("68'h00000000000000000").unwrap();
        let x12 = Value::from_str("68'hxxxxxxxxxxxxxxxx0").unwrap();
        let x13 = Value::from_str("68'hzzzzzzzzzzzzzzzz0").unwrap();
        let x14 = Value::from_str("68'h0000000000000000z").unwrap();
        let x15 = Value::from_str("68'h0000000000000000z").unwrap();
        let x16 = Value::from_str("68'hxxxxxxxxxxxxxxxx3").unwrap();
        let x17 = Value::from_str("68'hzzzzzzzzzzzzzzzzz").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 68, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 68, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 68, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 68, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 68, false, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 68, false, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 68, false, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 68, false, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x01), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x02), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x03), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x04), "68'h0000000000000000X");
        assert_eq!(format!("{:x}", x05), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x06), "68'h00000000000000001");
        assert_eq!(format!("{:x}", x07), "68'h00000000000000001");
    }

    #[test]
    fn binary_logic_shift_r() {
        //x = 8'h03  >> 2; $display("%b", x); // 0000000000000000
        //x = 8'hf1  >> 2; $display("%b", x); // 0000000000111100
        //x = 8'hx3  >> 2; $display("%b", x); // 0000000000xxxx00
        //x = 8'hz4  >> 2; $display("%b", x); // 0000000000zzzz01
        //x = 8'sh03 >> 2; $display("%b", x); // 0000000000000000
        //x = 8'shf1 >> 2; $display("%b", x); // 0011111111111100
        //x = 8'shx3 >> 2; $display("%b", x); // 00xxxxxxxxxxxx00
        //x = 8'shz4 >> 2; $display("%b", x); // 00zzzzzzzzzzzz01

        let op = Op::LogicShiftR;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'h03").unwrap();
        let x01 = Value::from_str("8'hf1").unwrap();
        let x02 = Value::from_str("8'hx3").unwrap();
        let x03 = Value::from_str("8'hz4").unwrap();
        let x04 = Value::from_str("8'sh03").unwrap();
        let x05 = Value::from_str("8'shf1").unwrap();
        let x06 = Value::from_str("8'shx3").unwrap();
        let x07 = Value::from_str("8'shz4").unwrap();
        let x10 = Value::from_str("2").unwrap();
        let x11 = Value::from_str("2").unwrap();
        let x12 = Value::from_str("2").unwrap();
        let x13 = Value::from_str("2").unwrap();
        let x14 = Value::from_str("2").unwrap();
        let x15 = Value::from_str("2").unwrap();
        let x16 = Value::from_str("2").unwrap();
        let x17 = Value::from_str("2").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 16, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 16, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 16, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 16, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 16, true, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 16, true, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 16, true, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 16, true, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x01), "16'b0000000000111100");
        assert_eq!(format!("{:b}", x02), "16'b0000000000xxxx00");
        assert_eq!(format!("{:b}", x03), "16'b0000000000zzzz01");
        assert_eq!(format!("{:b}", x04), "16'sb0000000000000000");
        assert_eq!(format!("{:b}", x05), "16'sb0011111111111100");
        assert_eq!(format!("{:b}", x06), "16'sb00xxxxxxxxxxxx00");
        assert_eq!(format!("{:b}", x07), "16'sb00zzzzzzzzzzzz01");

        let x00 = Value::from_str("68'h00000000000000003").unwrap();
        let x01 = Value::from_str("68'hffffffffffffffff1").unwrap();
        let x02 = Value::from_str("68'hxxxxxxxxxxxxxxxx3").unwrap();
        let x03 = Value::from_str("68'hzzzzzzzzzzzzzzzz4").unwrap();
        let x04 = Value::from_str("68'sh00000000000000003").unwrap();
        let x05 = Value::from_str("68'shffffffffffffffff1").unwrap();
        let x06 = Value::from_str("68'shxxxxxxxxxxxxxxxx3").unwrap();
        let x07 = Value::from_str("68'shzzzzzzzzzzzzzzzz4").unwrap();
        let x10 = Value::from_str("2").unwrap();
        let x11 = Value::from_str("2").unwrap();
        let x12 = Value::from_str("2").unwrap();
        let x13 = Value::from_str("2").unwrap();
        let x14 = Value::from_str("2").unwrap();
        let x15 = Value::from_str("2").unwrap();
        let x16 = Value::from_str("2").unwrap();
        let x17 = Value::from_str("2").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 68, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 68, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 68, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 68, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 68, true, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 68, true, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 68, true, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 68, true, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x01), "68'h3fffffffffffffffc");
        assert_eq!(format!("{:x}", x02), "68'hXxxxxxxxxxxxxxxxX");
        assert_eq!(format!("{:x}", x03), "68'hZzzzzzzzzzzzzzzzZ");
        assert_eq!(format!("{:x}", x04), "68'sh00000000000000000");
        assert_eq!(format!("{:x}", x05), "68'sh3fffffffffffffffc");
        assert_eq!(format!("{:x}", x06), "68'shXxxxxxxxxxxxxxxxX");
        assert_eq!(format!("{:x}", x07), "68'shZzzzzzzzzzzzzzzzZ");
    }

    #[test]
    fn binary_logic_shift_l() {
        //x = 8'h03  << 2; $display("%b", x); // 0000000000001100
        //x = 8'hf1  << 2; $display("%b", x); // 0000001111000100
        //x = 8'hx3  << 2; $display("%b", x); // 000000xxxx001100
        //x = 8'hz4  << 2; $display("%b", x); // 000000zzzz010000
        //x = 8'sh03 << 2; $display("%b", x); // 0000000000001100
        //x = 8'shf1 << 2; $display("%b", x); // 1111111111000100
        //x = 8'shx3 << 2; $display("%b", x); // xxxxxxxxxx001100
        //x = 8'shz4 << 2; $display("%b", x); // zzzzzzzzzz010000

        let op = Op::LogicShiftL;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'h03").unwrap();
        let x01 = Value::from_str("8'hf1").unwrap();
        let x02 = Value::from_str("8'hx3").unwrap();
        let x03 = Value::from_str("8'hz4").unwrap();
        let x04 = Value::from_str("8'sh03").unwrap();
        let x05 = Value::from_str("8'shf1").unwrap();
        let x06 = Value::from_str("8'shx3").unwrap();
        let x07 = Value::from_str("8'shz4").unwrap();
        let x10 = Value::from_str("2").unwrap();
        let x11 = Value::from_str("2").unwrap();
        let x12 = Value::from_str("2").unwrap();
        let x13 = Value::from_str("2").unwrap();
        let x14 = Value::from_str("2").unwrap();
        let x15 = Value::from_str("2").unwrap();
        let x16 = Value::from_str("2").unwrap();
        let x17 = Value::from_str("2").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 16, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 16, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 16, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 16, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 16, true, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 16, true, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 16, true, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 16, true, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b0000000000001100");
        assert_eq!(format!("{:b}", x01), "16'b0000001111000100");
        assert_eq!(format!("{:b}", x02), "16'b000000xxxx001100");
        assert_eq!(format!("{:b}", x03), "16'b000000zzzz010000");
        assert_eq!(format!("{:b}", x04), "16'sb0000000000001100");
        assert_eq!(format!("{:b}", x05), "16'sb1111111111000100");
        assert_eq!(format!("{:b}", x06), "16'sbxxxxxxxxxx001100");
        assert_eq!(format!("{:b}", x07), "16'sbzzzzzzzzzz010000");

        let x00 = Value::from_str("68'h00000000000000003").unwrap();
        let x01 = Value::from_str("68'hffffffffffffffff1").unwrap();
        let x02 = Value::from_str("68'hxxxxxxxxxxxxxxxx3").unwrap();
        let x03 = Value::from_str("68'hzzzzzzzzzzzzzzzz4").unwrap();
        let x04 = Value::from_str("68'sh00000000000000003").unwrap();
        let x05 = Value::from_str("68'shffffffffffffffff1").unwrap();
        let x06 = Value::from_str("68'shxxxxxxxxxxxxxxxx3").unwrap();
        let x07 = Value::from_str("68'shzzzzzzzzzzzzzzzz4").unwrap();
        let x10 = Value::from_str("2").unwrap();
        let x11 = Value::from_str("2").unwrap();
        let x12 = Value::from_str("2").unwrap();
        let x13 = Value::from_str("2").unwrap();
        let x14 = Value::from_str("2").unwrap();
        let x15 = Value::from_str("2").unwrap();
        let x16 = Value::from_str("2").unwrap();
        let x17 = Value::from_str("2").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 68, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 68, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 68, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 68, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 68, true, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 68, true, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 68, true, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 68, true, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'h0000000000000000c");
        assert_eq!(format!("{:x}", x01), "68'hfffffffffffffffc4");
        assert_eq!(format!("{:x}", x02), "68'hxxxxxxxxxxxxxxxXc");
        assert_eq!(format!("{:x}", x03), "68'hzzzzzzzzzzzzzzzZ0");
        assert_eq!(format!("{:x}", x04), "68'sh0000000000000000c");
        assert_eq!(format!("{:x}", x05), "68'shfffffffffffffffc4");
        assert_eq!(format!("{:x}", x06), "68'shxxxxxxxxxxxxxxxXc");
        assert_eq!(format!("{:x}", x07), "68'shzzzzzzzzzzzzzzzZ0");
    }

    #[test]
    fn binary_arith_shift_r() {
        //x = 8'h03  >>> 2; $display("%b", x); // 0000000000000000
        //x = 8'hf1  >>> 2; $display("%b", x); // 0000000000111100
        //x = 8'hx3  >>> 2; $display("%b", x); // 0000000000xxxx00
        //x = 8'hz4  >>> 2; $display("%b", x); // 0000000000zzzz01
        //x = 8'sh03 >>> 2; $display("%b", x); // 0000000000000000
        //x = 8'shf1 >>> 2; $display("%b", x); // 1111111111111100
        //x = 8'shx3 >>> 2; $display("%b", x); // xxxxxxxxxxxxxx00
        //x = 8'shz4 >>> 2; $display("%b", x); // zzzzzzzzzzzzzz01

        let op = Op::ArithShiftR;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'h03").unwrap();
        let x01 = Value::from_str("8'hf1").unwrap();
        let x02 = Value::from_str("8'hx3").unwrap();
        let x03 = Value::from_str("8'hz4").unwrap();
        let x04 = Value::from_str("8'sh03").unwrap();
        let x05 = Value::from_str("8'shf1").unwrap();
        let x06 = Value::from_str("8'shx3").unwrap();
        let x07 = Value::from_str("8'shz4").unwrap();
        let x10 = Value::from_str("2").unwrap();
        let x11 = Value::from_str("2").unwrap();
        let x12 = Value::from_str("2").unwrap();
        let x13 = Value::from_str("2").unwrap();
        let x14 = Value::from_str("2").unwrap();
        let x15 = Value::from_str("2").unwrap();
        let x16 = Value::from_str("2").unwrap();
        let x17 = Value::from_str("2").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 16, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 16, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 16, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 16, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 16, true, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 16, true, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 16, true, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 16, true, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b0000000000000000");
        assert_eq!(format!("{:b}", x01), "16'b0000000000111100");
        assert_eq!(format!("{:b}", x02), "16'b0000000000xxxx00");
        assert_eq!(format!("{:b}", x03), "16'b0000000000zzzz01");
        assert_eq!(format!("{:b}", x04), "16'sb0000000000000000");
        assert_eq!(format!("{:b}", x05), "16'sb1111111111111100");
        assert_eq!(format!("{:b}", x06), "16'sbxxxxxxxxxxxxxx00");
        assert_eq!(format!("{:b}", x07), "16'sbzzzzzzzzzzzzzz01");

        let x00 = Value::from_str("68'h00000000000000003").unwrap();
        let x01 = Value::from_str("68'hffffffffffffffff1").unwrap();
        let x02 = Value::from_str("68'hxxxxxxxxxxxxxxxx3").unwrap();
        let x03 = Value::from_str("68'hzzzzzzzzzzzzzzzz4").unwrap();
        let x04 = Value::from_str("68'sh00000000000000003").unwrap();
        let x05 = Value::from_str("68'shffffffffffffffff1").unwrap();
        let x06 = Value::from_str("68'shxxxxxxxxxxxxxxxx3").unwrap();
        let x07 = Value::from_str("68'shzzzzzzzzzzzzzzzz4").unwrap();
        let x10 = Value::from_str("2").unwrap();
        let x11 = Value::from_str("2").unwrap();
        let x12 = Value::from_str("2").unwrap();
        let x13 = Value::from_str("2").unwrap();
        let x14 = Value::from_str("2").unwrap();
        let x15 = Value::from_str("2").unwrap();
        let x16 = Value::from_str("2").unwrap();
        let x17 = Value::from_str("2").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 68, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 68, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 68, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 68, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 68, true, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 68, true, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 68, true, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 68, true, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'h00000000000000000");
        assert_eq!(format!("{:x}", x01), "68'h3fffffffffffffffc");
        assert_eq!(format!("{:x}", x02), "68'hXxxxxxxxxxxxxxxxX");
        assert_eq!(format!("{:x}", x03), "68'hZzzzzzzzzzzzzzzzZ");
        assert_eq!(format!("{:x}", x04), "68'sh00000000000000000");
        assert_eq!(format!("{:x}", x05), "68'shffffffffffffffffc");
        assert_eq!(format!("{:x}", x06), "68'shxxxxxxxxxxxxxxxxX");
        assert_eq!(format!("{:x}", x07), "68'shzzzzzzzzzzzzzzzzZ");
    }

    #[test]
    fn binary_arith_shift_l() {
        //x = 8'h03  <<< 2; $display("%b", x); // 0000000000001100
        //x = 8'hf1  <<< 2; $display("%b", x); // 0000001111000100
        //x = 8'hx3  <<< 2; $display("%b", x); // 000000xxxx001100
        //x = 8'hz4  <<< 2; $display("%b", x); // 000000zzzz010000
        //x = 8'sh03 <<< 2; $display("%b", x); // 0000000000001100
        //x = 8'shf1 <<< 2; $display("%b", x); // 1111111111000100
        //x = 8'shx3 <<< 2; $display("%b", x); // xxxxxxxxxx001100
        //x = 8'shz4 <<< 2; $display("%b", x); // zzzzzzzzzz010000

        let op = Op::ArithShiftL;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'h03").unwrap();
        let x01 = Value::from_str("8'hf1").unwrap();
        let x02 = Value::from_str("8'hx3").unwrap();
        let x03 = Value::from_str("8'hz4").unwrap();
        let x04 = Value::from_str("8'sh03").unwrap();
        let x05 = Value::from_str("8'shf1").unwrap();
        let x06 = Value::from_str("8'shx3").unwrap();
        let x07 = Value::from_str("8'shz4").unwrap();
        let x10 = Value::from_str("2").unwrap();
        let x11 = Value::from_str("2").unwrap();
        let x12 = Value::from_str("2").unwrap();
        let x13 = Value::from_str("2").unwrap();
        let x14 = Value::from_str("2").unwrap();
        let x15 = Value::from_str("2").unwrap();
        let x16 = Value::from_str("2").unwrap();
        let x17 = Value::from_str("2").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 16, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 16, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 16, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 16, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 16, true, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 16, true, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 16, true, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 16, true, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b0000000000001100");
        assert_eq!(format!("{:b}", x01), "16'b0000001111000100");
        assert_eq!(format!("{:b}", x02), "16'b000000xxxx001100");
        assert_eq!(format!("{:b}", x03), "16'b000000zzzz010000");
        assert_eq!(format!("{:b}", x04), "16'sb0000000000001100");
        assert_eq!(format!("{:b}", x05), "16'sb1111111111000100");
        assert_eq!(format!("{:b}", x06), "16'sbxxxxxxxxxx001100");
        assert_eq!(format!("{:b}", x07), "16'sbzzzzzzzzzz010000");

        let x00 = Value::from_str("68'h00000000000000003").unwrap();
        let x01 = Value::from_str("68'hffffffffffffffff1").unwrap();
        let x02 = Value::from_str("68'hxxxxxxxxxxxxxxxx3").unwrap();
        let x03 = Value::from_str("68'hzzzzzzzzzzzzzzzz4").unwrap();
        let x04 = Value::from_str("68'sh00000000000000003").unwrap();
        let x05 = Value::from_str("68'shffffffffffffffff1").unwrap();
        let x06 = Value::from_str("68'shxxxxxxxxxxxxxxxx3").unwrap();
        let x07 = Value::from_str("68'shzzzzzzzzzzzzzzzz4").unwrap();
        let x10 = Value::from_str("2").unwrap();
        let x11 = Value::from_str("2").unwrap();
        let x12 = Value::from_str("2").unwrap();
        let x13 = Value::from_str("2").unwrap();
        let x14 = Value::from_str("2").unwrap();
        let x15 = Value::from_str("2").unwrap();
        let x16 = Value::from_str("2").unwrap();
        let x17 = Value::from_str("2").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 68, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 68, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 68, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 68, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 68, true, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 68, true, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 68, true, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 68, true, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'h0000000000000000c");
        assert_eq!(format!("{:x}", x01), "68'hfffffffffffffffc4");
        assert_eq!(format!("{:x}", x02), "68'hxxxxxxxxxxxxxxxXc");
        assert_eq!(format!("{:x}", x03), "68'hzzzzzzzzzzzzzzzZ0");
        assert_eq!(format!("{:x}", x04), "68'sh0000000000000000c");
        assert_eq!(format!("{:x}", x05), "68'shfffffffffffffffc4");
        assert_eq!(format!("{:x}", x06), "68'shxxxxxxxxxxxxxxxXc");
        assert_eq!(format!("{:x}", x07), "68'shzzzzzzzzzzzzzzzZ0");
    }

    #[test]
    fn binary_pow() {
        //x = 8'h03  ** 2; $display("%b", x); // 0000000000001001
        //x = 8'hf1  ** 2; $display("%b", x); // 1110001011100001
        //x = 8'hx3  ** 2; $display("%b", x); // xxxxxxxxxxxxxxxx
        //x = 8'hz4  ** 2; $display("%b", x); // xxxxxxxxxxxxxxxx
        //x = 8'sh03 ** 2; $display("%b", x); // 0000000000001001
        //x = 8'shf1 ** 2; $display("%b", x); // 0000000011100001
        //x = 8'shx3 ** 2; $display("%b", x); // xxxxxxxxxxxxxxxx
        //x = 8'shz4 ** 2; $display("%b", x); // xxxxxxxxxxxxxxxx

        let op = Op::Pow;
        let mut cache = MaskCache::default();

        let x00 = Value::from_str("8'h03").unwrap();
        let x01 = Value::from_str("8'hf1").unwrap();
        let x02 = Value::from_str("8'hx3").unwrap();
        let x03 = Value::from_str("8'hz4").unwrap();
        let x04 = Value::from_str("8'sh03").unwrap();
        let x05 = Value::from_str("8'shf1").unwrap();
        let x06 = Value::from_str("8'shx3").unwrap();
        let x07 = Value::from_str("8'shz4").unwrap();
        let x10 = Value::from_str("2").unwrap();
        let x11 = Value::from_str("2").unwrap();
        let x12 = Value::from_str("2").unwrap();
        let x13 = Value::from_str("2").unwrap();
        let x14 = Value::from_str("2").unwrap();
        let x15 = Value::from_str("2").unwrap();
        let x16 = Value::from_str("2").unwrap();
        let x17 = Value::from_str("2").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 16, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 16, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 16, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 16, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 16, true, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 16, true, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 16, true, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 16, true, &mut cache);
        assert_eq!(format!("{:b}", x00), "16'b0000000000001001");
        assert_eq!(format!("{:b}", x01), "16'b1110001011100001");
        assert_eq!(format!("{:b}", x02), "16'bxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:b}", x03), "16'bxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:b}", x04), "16'sb0000000000001001");
        assert_eq!(format!("{:b}", x05), "16'sb0000000011100001");
        assert_eq!(format!("{:b}", x06), "16'sbxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:b}", x07), "16'sbxxxxxxxxxxxxxxxx");

        let x00 = Value::from_str("68'h00000000000000003").unwrap();
        let x01 = Value::from_str("68'hffffffffffffffff1").unwrap();
        let x02 = Value::from_str("68'hxxxxxxxxxxxxxxxx3").unwrap();
        let x03 = Value::from_str("68'hzzzzzzzzzzzzzzzz4").unwrap();
        let x04 = Value::from_str("68'sh00000000000000003").unwrap();
        let x05 = Value::from_str("68'shffffffffffffffff1").unwrap();
        let x06 = Value::from_str("68'shxxxxxxxxxxxxxxxx3").unwrap();
        let x07 = Value::from_str("68'shzzzzzzzzzzzzzzzz4").unwrap();
        let x10 = Value::from_str("2").unwrap();
        let x11 = Value::from_str("2").unwrap();
        let x12 = Value::from_str("2").unwrap();
        let x13 = Value::from_str("2").unwrap();
        let x14 = Value::from_str("2").unwrap();
        let x15 = Value::from_str("2").unwrap();
        let x16 = Value::from_str("2").unwrap();
        let x17 = Value::from_str("2").unwrap();
        let x00 = op.eval_value_binary(&x00, &x10, 68, false, &mut cache);
        let x01 = op.eval_value_binary(&x01, &x11, 68, false, &mut cache);
        let x02 = op.eval_value_binary(&x02, &x12, 68, false, &mut cache);
        let x03 = op.eval_value_binary(&x03, &x13, 68, false, &mut cache);
        let x04 = op.eval_value_binary(&x04, &x14, 68, true, &mut cache);
        let x05 = op.eval_value_binary(&x05, &x15, 68, true, &mut cache);
        let x06 = op.eval_value_binary(&x06, &x16, 68, true, &mut cache);
        let x07 = op.eval_value_binary(&x07, &x17, 68, true, &mut cache);
        assert_eq!(format!("{:x}", x00), "68'h00000000000000009");
        // (2**68 - 15)**2 mod 2**68 = 225 = 0xe1. The previous expectation
        // (`f00000000000000e1`) encoded the old unmasked-pow bug.
        assert_eq!(format!("{:x}", x01), "68'h000000000000000e1");
        assert_eq!(format!("{:x}", x02), "68'hxxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:x}", x03), "68'hxxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:x}", x04), "68'sh00000000000000009");
        assert_eq!(format!("{:x}", x05), "68'sh000000000000000e1");
        assert_eq!(format!("{:x}", x06), "68'shxxxxxxxxxxxxxxxxx");
        assert_eq!(format!("{:x}", x07), "68'shxxxxxxxxxxxxxxxxx");
    }

    #[test]
    fn binary_pow_huge_and_signed_exponent() {
        // Regression: the exponent was cast to u32 in the U64 and signed-BigUint
        // pow paths, silently truncating exponents > u32::MAX. modpow now folds
        // the width mask in and uses the full exponent.
        let op = Op::Pow;
        let mut cache = MaskCache::default();

        // 2 ** (2**32 + 1) in 64 bits = 0 (exponent exceeds the width). The old
        // `exp as u32` truncated the exponent to 1, giving 2.
        let r = op.eval_value_binary(
            &Value::from_str("64'd2").unwrap(),
            &Value::from_str("4294967297").unwrap(),
            64,
            false,
            &mut cache,
        );
        assert_eq!(format!("{:x}", r), "64'h0000000000000000");

        // (-3) ** 51 in 8 bits signed = (-3)^51 mod 256 = 0xa5.
        let r = op.eval_value_binary(
            &Value::from_str("8'shfd").unwrap(),
            &Value::from_str("51").unwrap(),
            8,
            true,
            &mut cache,
        );
        assert_eq!(format!("{:x}", r), "8'sha5");

        // BigUint unsigned path: 2 ** (2**32 + 1) in 70 bits = 0.
        let r = op.eval_value_binary(
            &Value::from_str("70'd2").unwrap(),
            &Value::from_str("4294967297").unwrap(),
            70,
            false,
            &mut cache,
        );
        assert_eq!(format!("{:x}", r), "70'h000000000000000000");
    }

    #[test]
    fn test_string_to_byte_value_basic() {
        let v = string_to_byte_value("\"abc\"");
        assert_eq!(v.width(), 24);
        assert_eq!(v.payload_u64(), 0x616263);
        assert!(!v.signed());
    }

    #[test]
    fn test_string_to_byte_value_empty() {
        let v = string_to_byte_value("\"\"");
        assert_eq!(v.width(), 0);
        assert_eq!(v.payload_u64(), 0);
    }

    #[test]
    fn test_string_to_byte_value_single_char() {
        let v = string_to_byte_value("\"A\"");
        assert_eq!(v.width(), 8);
        assert_eq!(v.payload_u64(), 0x41);
    }

    #[test]
    fn test_string_to_byte_value_escape_sequences() {
        let v = string_to_byte_value("\"\\n\"");
        assert_eq!(v.width(), 8);
        assert_eq!(v.payload_u64(), 0x0a);

        let v = string_to_byte_value("\"\\t\"");
        assert_eq!(v.width(), 8);
        assert_eq!(v.payload_u64(), 0x09);

        let v = string_to_byte_value("\"a\\nb\"");
        assert_eq!(v.width(), 24);
        assert_eq!(v.payload_u64(), 0x610a62);
    }

    #[test]
    fn test_string_to_byte_value_8_chars() {
        let v = string_to_byte_value("\"abcdefgh\"");
        assert_eq!(v.width(), 64);
        assert_eq!(v.payload_u64(), 0x6162636465666768);
    }

    #[test]
    fn test_string_to_byte_value_over_8_chars() {
        let v = string_to_byte_value("\"abcdefghi\"");
        assert_eq!(v.width(), 72);
        let expected = BigUint::from(0x6162636465666768u64) << 8 | BigUint::from(0x69u64);
        assert_eq!(*v.payload(), expected);
    }

    #[test]
    fn test_byte_value_to_string_basic() {
        let v = string_to_byte_value("\"abc\"");
        assert_eq!(byte_value_to_string(&v), Some("abc".to_string()));
    }

    #[test]
    fn test_byte_value_to_string_empty() {
        let v = string_to_byte_value("\"\"");
        assert_eq!(byte_value_to_string(&v), Some("".to_string()));
    }

    #[test]
    fn test_byte_value_to_string_roundtrip_escape() {
        let v = string_to_byte_value("\"a\\nb\"");
        assert_eq!(byte_value_to_string(&v), Some("a\nb".to_string()));
    }

    #[test]
    fn test_byte_value_to_string_roundtrip_long() {
        let v = string_to_byte_value("\"abcdefghi\"");
        assert_eq!(byte_value_to_string(&v), Some("abcdefghi".to_string()));
    }

    #[test]
    fn test_byte_value_to_string_non_byte_aligned() {
        let v = Value::new(0x41, 7, false);
        assert_eq!(byte_value_to_string(&v), None);
    }

    fn f64_val(f: f64) -> Value {
        Value::new(f.to_bits(), 64, false)
    }

    fn val_to_f64(v: &Value) -> f64 {
        f64::from_bits(v.to_u64().unwrap())
    }

    #[test]
    fn float_binary_arithmetic() {
        let a = f64_val(440.0);
        let b = f64_val(281474976710656.0); // 2^48
        let c = f64_val(50_000_000.0);

        let r = Op::Mul.eval_float_binary(&a, &b, &TypeKind::F64).unwrap();
        assert_eq!(val_to_f64(&r), 440.0 * 281474976710656.0);

        let r = Op::Div.eval_float_binary(&r, &c, &TypeKind::F64).unwrap();
        assert_eq!(val_to_f64(&r), (440.0 * 281474976710656.0) / 50_000_000.0);
        assert_eq!(val_to_f64(&r) as i64, 2476979795);

        let r = Op::Add
            .eval_float_binary(&f64_val(1.5), &f64_val(2.25), &TypeKind::F64)
            .unwrap();
        assert_eq!(val_to_f64(&r), 3.75);

        let r = Op::Sub
            .eval_float_binary(&f64_val(10.0), &f64_val(3.5), &TypeKind::F64)
            .unwrap();
        assert_eq!(val_to_f64(&r), 6.5);

        let r = Op::Rem
            .eval_float_binary(&f64_val(10.0), &f64_val(3.0), &TypeKind::F64)
            .unwrap();
        assert_eq!(val_to_f64(&r), 1.0);

        let r = Op::Pow
            .eval_float_binary(&f64_val(2.0), &f64_val(10.0), &TypeKind::F64)
            .unwrap();
        assert_eq!(val_to_f64(&r), 1024.0);
    }

    #[test]
    fn float_binary_comparison() {
        let a = f64_val(1.0);
        let b = f64_val(2.0);

        assert_eq!(
            Op::Less.eval_float_binary(&a, &b, &TypeKind::F64).unwrap(),
            Value::new(1, 1, false)
        );
        assert_eq!(
            Op::Greater
                .eval_float_binary(&a, &b, &TypeKind::F64)
                .unwrap(),
            Value::new(0, 1, false)
        );
        assert_eq!(
            Op::Eq.eval_float_binary(&a, &a, &TypeKind::F64).unwrap(),
            Value::new(1, 1, false)
        );
        assert_eq!(
            Op::Ne.eval_float_binary(&a, &b, &TypeKind::F64).unwrap(),
            Value::new(1, 1, false)
        );
        assert_eq!(
            Op::LessEq
                .eval_float_binary(&a, &a, &TypeKind::F64)
                .unwrap(),
            Value::new(1, 1, false)
        );
        assert_eq!(
            Op::GreaterEq
                .eval_float_binary(&b, &a, &TypeKind::F64)
                .unwrap(),
            Value::new(1, 1, false)
        );
    }

    #[test]
    fn float_unary() {
        let a = f64_val(42.0);

        let r = Op::Add.eval_float_unary(&a, &TypeKind::F64).unwrap();
        assert_eq!(val_to_f64(&r), 42.0);

        let r = Op::Sub.eval_float_unary(&a, &TypeKind::F64).unwrap();
        assert_eq!(val_to_f64(&r), -42.0);
    }

    #[test]
    fn float_div_by_zero() {
        let a = f64_val(1.0);
        let zero = f64_val(0.0);
        assert!(
            Op::Div
                .eval_float_binary(&a, &zero, &TypeKind::F64)
                .is_none()
        );
        assert!(
            Op::Rem
                .eval_float_binary(&a, &zero, &TypeKind::F64)
                .is_none()
        );
    }

    #[test]
    fn float_unsupported_op() {
        let a = f64_val(1.0);
        assert!(
            Op::BitAnd
                .eval_float_binary(&a, &a, &TypeKind::F64)
                .is_none()
        );
        assert!(Op::BitNot.eval_float_unary(&a, &TypeKind::F64).is_none());
    }

    #[test]
    fn widthless_based_literal_width() {
        // Width-less literals follow the emitter: a leading zero raises the
        // width, a bare decimal zero is 1 bit.
        for (s, expect) in [
            ("'h0F", 5),
            ("'hF0", 8),
            ("'h00F", 9),
            ("'b0010", 4),
            ("'d09", 5),
            ("'d0", 1),
            ("'d00", 1),
            ("'h0", 1),
        ] {
            assert_eq!(from_based_str(s).width(), expect, "{s}");
        }
    }
}
