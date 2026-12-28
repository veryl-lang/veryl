//! Typed values and variables: the conversion between Veryl's packed bits
//! and Rust types ([`Packed`]), variables read and driven as such types
//! ([`InputVariable`], [`OutputVariable`]), and modports declared as structs of
//! them ([`Modport`], implemented by `#[modport]` and `import!`).
//!
//! Values are two-state: X and Z read as 0, as SystemVerilog converts
//! four-state values to two-state types, and nothing drives X or Z.

use crate::value::words_for;
use crate::{
    ClockPort, Error, InputPort, ModportRef, OutputPort, ResetPort, Result, SimCtx, Value, bail,
};
use num_bigint::{BigInt, BigUint, Sign};
use smallvec::SmallVec;
use std::fmt;

/// The bits `[offset, offset + width)` of `words` (least significant word
/// first); `width` is 64 at most. Bits beyond `words` read as 0.
#[inline]
pub fn get_bits(words: &[u64], offset: u32, width: u32) -> u64 {
    debug_assert!(width <= 64);
    if width == 0 {
        return 0;
    }
    let (index, shift) = ((offset / 64) as usize, offset % 64);
    let mut ret = words.get(index).copied().unwrap_or(0) >> shift;
    if shift != 0 && shift + width > 64 {
        ret |= words.get(index + 1).copied().unwrap_or(0) << (64 - shift);
    }
    ret & mask(width)
}

/// Sets the bits `[offset, offset + width)` of `words` to `value`, truncated
/// to `width` bits (64 at most). Bits beyond `words` are dropped.
#[inline]
pub fn set_bits(words: &mut [u64], offset: u32, width: u32, value: u64) {
    debug_assert!(width <= 64);
    if width == 0 {
        return;
    }
    let mask = mask(width);
    let value = value & mask;
    let (index, shift) = ((offset / 64) as usize, offset % 64);
    if let Some(word) = words.get_mut(index) {
        *word = (*word & !(mask << shift)) | (value << shift);
    }
    if shift != 0
        && shift + width > 64
        && let Some(word) = words.get_mut(index + 1)
    {
        let rest = 64 - shift;
        *word = (*word & !(mask >> rest)) | (value >> rest);
    }
}

#[inline]
fn mask(width: u32) -> u64 {
    if width >= 64 {
        u64::MAX
    } else {
        (1 << width) - 1
    }
}

/// A Rust type a Veryl value of a packed type converts to and from: a
/// component method's argument, a variable's value, a field of a struct of an
/// exported package.
///
/// Implemented for `bool`, the integers up to 128 bits, `bnum`'s integers
/// (up to their width), `BigUint` and `BigInt` (any width), [`Value`],
/// arrays of them, and the types `import!` generates. A value is truncated
/// to the width it is packed into.
pub trait Packed: Sized {
    /// Whether a value of `width` bits converts to this type.
    fn fits(width: u32) -> bool;

    /// The value of the bits `[offset, offset + width)` of `words` (least
    /// significant word first). It fails when the bits are no value of the
    /// type (an enum's).
    fn unpack(words: &[u64], offset: u32, width: u32) -> Result<Self>;

    /// Writes the value into the bits `[offset, offset + width)` of `words`.
    fn pack(&self, words: &mut [u64], offset: u32, width: u32);

    /// The value of a [`Value`], whose X and Z bits read as 0. Its width must
    /// be one the type takes; `TryFrom<&Value>` goes by the value instead.
    fn from_value(value: &Value) -> Result<Self> {
        let Value::Bits {
            words,
            mask_xz,
            width,
        } = value
        else {
            bail!(
                "a value that is not bits cannot be converted to `{}`",
                type_name::<Self>()
            );
        };
        check_width::<Self>("a value", *width)?;
        Self::unpack(&two_state(words, mask_xz), 0, *width)
    }

    /// The value as a [`Value`] of `width` bits.
    fn to_value(&self, width: u32) -> Value {
        let mut words: SmallVec<[u64; 2]> = SmallVec::from_elem(0, words_for(width));
        self.pack(&mut words, 0, width);
        Value::from_bits(words, SmallVec::new(), width)
    }

    /// The value of the input `port` before the current edge.
    fn read(ctx: &mut SimCtx, port: InputPort) -> Result<Self> {
        let mut words: SmallVec<[u64; 4]> = SmallVec::from_elem(0, port.words());
        ctx.read_two_state(port, &mut words);
        Self::unpack(&words, 0, port.width())
    }

    /// Drives the output `port`; the value reaches the design at the edge.
    fn write(&self, ctx: &mut SimCtx, port: OutputPort) {
        let mut words: SmallVec<[u64; 4]> = SmallVec::from_elem(0, port.words());
        self.pack(&mut words, 0, port.width());
        if port.width() <= 64 {
            ctx.write_u64(port, words[0]);
        } else {
            ctx.write_words(port, &words);
        }
    }
}

/// A [`Packed`] type of a fixed width: an enum or a struct of an exported
/// package.
pub trait FixedWidth: Packed {
    const WIDTH: u32;
}

/// An enum of an exported package, whose variants are listed with their
/// values: converting between them is a lookup, without `pack` / `unpack`.
pub trait Enum: FixedWidth + Copy + 'static {
    /// The variants with their values, in declaration order.
    const VARIANTS: &'static [(Self, u128)];
}

fn type_name<T>() -> &'static str {
    std::any::type_name::<T>()
}

/// `words` with the X and Z bits of `mask_xz` read as 0.
fn two_state(words: &[u64], mask_xz: &[u64]) -> SmallVec<[u64; 4]> {
    words
        .iter()
        .enumerate()
        .map(|(i, w)| w & !mask_xz.get(i).copied().unwrap_or(0))
        .collect()
}

fn check_width<T: Packed>(what: &str, width: u32) -> Result<()> {
    if T::fits(width) {
        Ok(())
    } else {
        bail!("{what} of {width} bits does not fit `{}`", type_name::<T>())
    }
}

// The primitives read and drive a variable straight through its port, the
// width fixed by the type: no buffer, no bit extraction. The other types go
// through `unpack` / `pack`.

impl Packed for bool {
    #[inline]
    fn fits(width: u32) -> bool {
        width == 1
    }
    #[inline]
    fn unpack(words: &[u64], offset: u32, _width: u32) -> Result<Self> {
        Ok(get_bits(words, offset, 1) != 0)
    }
    #[inline]
    fn pack(&self, words: &mut [u64], offset: u32, _width: u32) {
        set_bits(words, offset, 1, u64::from(*self));
    }
    #[inline]
    fn read(ctx: &mut SimCtx, port: InputPort) -> Result<Self> {
        Ok(ctx.read_two_state_u64(port) & 1 != 0)
    }
    #[inline]
    fn write(&self, ctx: &mut SimCtx, port: OutputPort) {
        ctx.write_u64(port, u64::from(*self));
    }
}

macro_rules! packed_unsigned {
    ($($ty:ty),*) => {$(
        impl Packed for $ty {
            #[inline]
            fn fits(width: u32) -> bool {
                (1..=<$ty>::BITS).contains(&width)
            }
            #[inline]
            fn unpack(words: &[u64], offset: u32, width: u32) -> Result<Self> {
                Ok(get_bits(words, offset, width) as $ty)
            }
            #[inline]
            fn pack(&self, words: &mut [u64], offset: u32, width: u32) {
                set_bits(words, offset, width, *self as u64);
            }
            #[inline]
            fn read(ctx: &mut SimCtx, port: InputPort) -> Result<Self> {
                // The bits above the port's width read as 0.
                Ok(ctx.read_two_state_u64(port) as $ty)
            }
            #[inline]
            fn write(&self, ctx: &mut SimCtx, port: OutputPort) {
                ctx.write_u64(port, *self as u64);
            }
        }
    )*};
}

packed_unsigned!(u8, u16, u32, u64);

macro_rules! packed_signed {
    ($($ty:ty),*) => {$(
        impl Packed for $ty {
            #[inline]
            fn fits(width: u32) -> bool {
                (1..=<$ty>::BITS).contains(&width)
            }
            #[inline]
            fn unpack(words: &[u64], offset: u32, width: u32) -> Result<Self> {
                let shift = 64 - width;
                Ok((((get_bits(words, offset, width) << shift) as i64) >> shift) as $ty)
            }
            #[inline]
            fn pack(&self, words: &mut [u64], offset: u32, width: u32) {
                set_bits(words, offset, width, *self as i64 as u64);
            }
            #[inline]
            fn read(ctx: &mut SimCtx, port: InputPort) -> Result<Self> {
                let shift = 64 - port.width();
                Ok((((ctx.read_two_state_u64(port) << shift) as i64) >> shift) as $ty)
            }
            #[inline]
            fn write(&self, ctx: &mut SimCtx, port: OutputPort) {
                // Truncated to the port's width by the write.
                ctx.write_u64(port, *self as i64 as u64);
            }
        }
    )*};
}

packed_signed!(i8, i16, i32, i64);

impl Packed for u128 {
    #[inline]
    fn fits(width: u32) -> bool {
        (1..=128).contains(&width)
    }
    #[inline]
    fn unpack(words: &[u64], offset: u32, width: u32) -> Result<Self> {
        let lo = get_bits(words, offset, width.min(64));
        let hi = get_bits(words, offset + 64, width.saturating_sub(64));
        Ok(u128::from(lo) | (u128::from(hi) << 64))
    }
    #[inline]
    fn pack(&self, words: &mut [u64], offset: u32, width: u32) {
        set_bits(words, offset, width.min(64), *self as u64);
        set_bits(
            words,
            offset + 64,
            width.saturating_sub(64),
            (*self >> 64) as u64,
        );
    }
    #[inline]
    fn read(ctx: &mut SimCtx, port: InputPort) -> Result<Self> {
        let mut words = [0u64; 2];
        ctx.read_two_state(port, &mut words);
        Ok(u128::from(words[0]) | (u128::from(words[1]) << 64))
    }
    #[inline]
    fn write(&self, ctx: &mut SimCtx, port: OutputPort) {
        let words = [*self as u64, (*self >> 64) as u64];
        if port.width() <= 64 {
            ctx.write_u64(port, words[0]);
        } else {
            ctx.write_words(port, &words);
        }
    }
}

impl Packed for i128 {
    #[inline]
    fn fits(width: u32) -> bool {
        (1..=128).contains(&width)
    }
    #[inline]
    fn unpack(words: &[u64], offset: u32, width: u32) -> Result<Self> {
        let shift = 128 - width;
        Ok(((u128::unpack(words, offset, width)? << shift) as i128) >> shift)
    }
    #[inline]
    fn pack(&self, words: &mut [u64], offset: u32, width: u32) {
        (*self as u128).pack(words, offset, width);
    }
    #[inline]
    fn read(ctx: &mut SimCtx, port: InputPort) -> Result<Self> {
        let shift = 128 - port.width();
        Ok(((u128::read(ctx, port)? << shift) as i128) >> shift)
    }
    #[inline]
    fn write(&self, ctx: &mut SimCtx, port: OutputPort) {
        // Truncated to the port's width by the write.
        (*self as u128).write(ctx, port);
    }
}

impl Packed for BigUint {
    fn fits(width: u32) -> bool {
        width >= 1
    }
    fn unpack(words: &[u64], offset: u32, width: u32) -> Result<Self> {
        let mut digits: SmallVec<[u32; 8]> = SmallVec::new();
        let mut pos = 0;
        while pos < width {
            let word = get_bits(words, offset + pos, (width - pos).min(64));
            digits.push(word as u32);
            digits.push((word >> 32) as u32);
            pos += 64;
        }
        Ok(BigUint::from_slice(&digits))
    }
    fn pack(&self, words: &mut [u64], offset: u32, width: u32) {
        let mut digits = self.iter_u64_digits();
        let mut pos = 0;
        while pos < width {
            let word = digits.next().unwrap_or(0);
            set_bits(words, offset + pos, (width - pos).min(64), word);
            pos += 64;
        }
    }
}

impl Packed for BigInt {
    fn fits(width: u32) -> bool {
        width >= 1
    }
    fn unpack(words: &[u64], offset: u32, width: u32) -> Result<Self> {
        let raw = BigInt::from(BigUint::unpack(words, offset, width)?);
        if get_bits(words, offset + width - 1, 1) != 0 {
            Ok(raw - (BigInt::from(1) << width))
        } else {
            Ok(raw)
        }
    }
    fn pack(&self, words: &mut [u64], offset: u32, width: u32) {
        let raw = if self.sign() == Sign::Minus {
            self + (BigInt::from(1) << width)
        } else {
            self.clone()
        };
        raw.magnitude().pack(words, offset, width);
    }
}

/// The width of the `index`-th 64-bit chunk of a value of `width` bits: 64
/// below the top, 0 above it.
#[inline]
fn chunk_width(width: u32, index: usize) -> u32 {
    width.saturating_sub(index as u32 * 64).min(64)
}

/// A `bnum` integer of the value of `width` bits whose `index`-th 64-bit
/// chunk is `word(index)`, extended by its top bit when it is signed.
#[inline]
fn bnum_from_words<const S: bool, const N: usize, const B: usize, const OM: u8>(
    width: u32,
    word: impl Fn(usize) -> u64,
) -> bnum::Integer<S, N, B, OM> {
    let negative = S && (word(((width - 1) / 64) as usize) >> ((width - 1) % 64)) & 1 != 0;
    let mut bytes = [0u8; N];
    for (i, chunk) in bytes.chunks_mut(8).enumerate() {
        let chunk_width = chunk_width(width, i);
        let mut word = word(i) & mask(chunk_width);
        if negative {
            word |= !mask(chunk_width);
        }
        chunk.copy_from_slice(&word.to_le_bytes()[..chunk.len()]);
    }
    bnum::Integer::from_bytes(bytes)
}

/// The `index`-th 64-bit chunk of a `bnum` integer.
#[inline]
fn bnum_word<const S: bool, const N: usize, const B: usize, const OM: u8>(
    value: &bnum::Integer<S, N, B, OM>,
    index: usize,
) -> u64 {
    let mut word = [0u8; 8];
    if let Some(chunk) = value.as_bytes().chunks(8).nth(index) {
        word[..chunk.len()].copy_from_slice(chunk);
    }
    u64::from_le_bytes(word)
}

/// `bnum`'s integers of any width, unsigned (`Uint`, such as `U256`) and
/// signed (`Int`, such as `I256`). A variable is read and driven straight
/// through its port, without a buffer.
impl<const S: bool, const N: usize, const B: usize, const OM: u8> Packed
    for bnum::Integer<S, N, B, OM>
{
    #[inline]
    fn fits(width: u32) -> bool {
        (1..=Self::BITS).contains(&width)
    }
    #[inline]
    fn unpack(words: &[u64], offset: u32, width: u32) -> Result<Self> {
        Ok(bnum_from_words(width, |i| {
            get_bits(words, offset + i as u32 * 64, chunk_width(width, i))
        }))
    }
    #[inline]
    fn pack(&self, words: &mut [u64], offset: u32, width: u32) {
        for i in 0..words_for(width) {
            set_bits(
                words,
                offset + i as u32 * 64,
                chunk_width(width, i),
                bnum_word(self, i),
            );
        }
    }
    #[inline]
    fn read(ctx: &mut SimCtx, port: InputPort) -> Result<Self> {
        let width = port.width();
        Ok(ctx.read_two_state_with(port, |words| {
            bnum_from_words(width, |i| words.get(i).copied().unwrap_or(0))
        }))
    }
    #[inline]
    fn write(&self, ctx: &mut SimCtx, port: OutputPort) {
        ctx.write_words_with(port, |words| {
            for (i, word) in words.iter_mut().enumerate() {
                *word = bnum_word(self, i);
            }
        });
    }
}

impl Packed for Value {
    fn fits(width: u32) -> bool {
        width >= 1
    }
    fn unpack(words: &[u64], offset: u32, width: u32) -> Result<Self> {
        let n = words_for(width);
        let mut ret: SmallVec<[u64; 2]> = SmallVec::from_elem(0, n);
        for (i, word) in ret.iter_mut().enumerate() {
            let pos = i as u32 * 64;
            *word = get_bits(words, offset + pos, (width - pos).min(64));
        }
        Ok(Value::from_bits(ret, SmallVec::new(), width))
    }
    fn pack(&self, words: &mut [u64], offset: u32, width: u32) {
        let src = self.as_slice();
        let mut pos = 0;
        while pos < width {
            let word = src.get((pos / 64) as usize).copied().unwrap_or(0);
            set_bits(words, offset + pos, (width - pos).min(64), word);
            pos += 64;
        }
    }
}

/// An array packs its elements evenly over the width, the first element
/// the least significant: index `i` is index `i` of a packed array of Veryl.
impl<T: Packed, const N: usize> Packed for [T; N] {
    fn fits(width: u32) -> bool {
        N != 0 && width.is_multiple_of(N as u32) && T::fits(width / N as u32)
    }
    fn unpack(words: &[u64], offset: u32, width: u32) -> Result<Self> {
        let elem = width / N as u32;
        let mut ret = Vec::with_capacity(N);
        for i in 0..N {
            ret.push(T::unpack(words, offset + i as u32 * elem, elem)?);
        }
        Ok(ret.try_into().unwrap_or_else(|_| unreachable!()))
    }
    fn pack(&self, words: &mut [u64], offset: u32, width: u32) {
        let elem = width / N as u32;
        for (i, x) in self.iter().enumerate() {
            x.pack(words, offset + i as u32 * elem, elem);
        }
    }
}

/// The value of `value` as a `T`, by the value rather than its width: bits
/// wider than `T` takes are narrowed if the bits dropped only extend the
/// value kept, by zeros or, when `T` is `signed`, by its sign bit. The shared
/// body of the `TryFrom<&Value>` impls.
#[doc(hidden)]
pub fn try_from_value<T: Packed>(value: &Value, signed: bool) -> Result<T> {
    let Value::Bits {
        words,
        mask_xz,
        width,
    } = value
    else {
        return T::from_value(value); // reports that it is not bits
    };
    let width = *width;
    if T::fits(width) {
        return T::from_value(value);
    }
    // The widest width `T` takes, below the value's.
    let Some(narrow) = (1..width).rev().find(|x| T::fits(*x)) else {
        bail!(
            "a value of {width} bits cannot be converted to `{}`",
            type_name::<T>()
        );
    };
    let words = two_state(words, mask_xz);
    let extension = if signed && get_bits(&words, narrow - 1, 1) != 0 {
        u64::MAX
    } else {
        0
    };
    let mut pos = narrow;
    while pos < width {
        let chunk = (width - pos).min(64);
        if get_bits(&words, pos, chunk) != extension & mask(chunk) {
            bail!(
                "the value of {width} bits does not fit `{}`",
                type_name::<T>()
            );
        }
        pos += chunk;
    }
    T::unpack(&words, 0, narrow)
}

// `TryFrom<&Value>` is implemented type by type: the coherence rules allow no
// blanket impl over `T: Packed`. Unlike `Packed::from_value`, it goes by the
// value: the 32 bits of an unsized literal `7` convert to a `u8`. A `Value`
// does not know its signedness: the top bit of one no wider than a signed
// type is its sign, so 8 bits of 200 are -56 as an `i32`.

macro_rules! try_from_value {
    ($signed:literal: $($ty:ty),*) => {$(
        impl TryFrom<&Value> for $ty {
            type Error = Error;

            fn try_from(value: &Value) -> Result<Self> {
                try_from_value(value, $signed)
            }
        }
    )*};
}

try_from_value!(false: bool, u8, u16, u32, u64, u128, BigUint);
try_from_value!(true: i8, i16, i32, i64, i128, BigInt);

impl<const S: bool, const N: usize, const B: usize, const OM: u8> TryFrom<&Value>
    for bnum::Integer<S, N, B, OM>
{
    type Error = Error;

    fn try_from(value: &Value) -> Result<Self> {
        try_from_value(value, S)
    }
}

/// The width must be one the array takes: it decides the elements' width, so
/// a value is not narrowed.
impl<T: Packed, const N: usize> TryFrom<&Value> for [T; N] {
    type Error = Error;

    fn try_from(value: &Value) -> Result<Self> {
        Self::from_value(value)
    }
}

/// A clone, whatever the value is: X and Z are kept.
impl TryFrom<&Value> for Value {
    type Error = Error;

    fn try_from(value: &Value) -> Result<Self> {
        Ok(value.clone())
    }
}

impl TryFrom<&Value> for String {
    type Error = Error;

    fn try_from(value: &Value) -> Result<Self> {
        value.as_str().map(|x| x.to_string())
    }
}

/// What supplies a modport's members: a [`ModportRef`] a test module
/// passed to a method, or anything else naming ports by member.
pub trait MemberSource {
    /// The path naming the source in messages.
    fn path(&self) -> &str;
    fn input(&self, name: &str) -> Result<InputPort>;
    fn output(&self, name: &str) -> Result<OutputPort>;
    fn clock(&self, name: &str) -> Result<ClockPort>;
    fn reset(&self, name: &str) -> Result<ResetPort>;
}

impl MemberSource for ModportRef {
    fn path(&self) -> &str {
        ModportRef::path(self)
    }
    fn input(&self, name: &str) -> Result<InputPort> {
        ModportRef::input(self, name)
    }
    fn output(&self, name: &str) -> Result<OutputPort> {
        ModportRef::output(self, name)
    }
    fn clock(&self, name: &str) -> Result<ClockPort> {
        ModportRef::clock(self, name)
    }
    fn reset(&self, name: &str) -> Result<ResetPort> {
        ModportRef::reset(self, name)
    }
}

/// A variable the component reads as `T`, through an input port; its
/// width is checked against `T` when bound.
pub struct InputVariable<T> {
    port: InputPort,
    value: std::marker::PhantomData<fn() -> T>,
}

impl<T> fmt::Debug for InputVariable<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("InputVariable")
            .field("port", &self.port)
            .finish()
    }
}

impl<T: Packed> InputVariable<T> {
    /// Binds the input `port`; `what` names it in an error.
    pub fn bind(port: InputPort, what: &str) -> Result<Self> {
        check_width::<T>(&format!("`{what}`"), port.width())?;
        Ok(Self {
            port,
            value: std::marker::PhantomData,
        })
    }

    /// Binds the input member `name` of `source`.
    pub fn member<M: MemberSource + ?Sized>(source: &M, name: &str) -> Result<Self> {
        Self::bind(source.input(name)?, &format!("{}.{name}", source.path()))
    }

    pub fn port(&self) -> InputPort {
        self.port
    }

    /// The value before the current edge.
    #[inline]
    pub fn read(&self, ctx: &mut SimCtx) -> Result<T> {
        T::read(ctx, self.port)
    }
}

/// A variable the component drives from `T`, through an output port; its
/// width is checked against `T` when bound. It remembers the value last
/// driven, so that [`Self::store`] drives only a change: an output never
/// assigned is never driven, and the design's value stands.
pub struct OutputVariable<T> {
    port: OutputPort,
    last: T,
}

impl<T> fmt::Debug for OutputVariable<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OutputVariable")
            .field("port", &self.port)
            .finish()
    }
}

impl<T: Packed + Clone + PartialEq + Default> OutputVariable<T> {
    /// Binds the output `port`; `what` names it in an error. The value last
    /// driven is taken as `T::default()`.
    pub fn bind(port: OutputPort, what: &str) -> Result<Self> {
        check_width::<T>(&format!("`{what}`"), port.width())?;
        Ok(Self {
            port,
            last: T::default(),
        })
    }

    /// Binds the output member `name` of `source`.
    pub fn member<M: MemberSource + ?Sized>(source: &M, name: &str) -> Result<Self> {
        Self::bind(source.output(name)?, &format!("{}.{name}", source.path()))
    }

    pub fn port(&self) -> OutputPort {
        self.port
    }

    /// Drives `value` if it differs from the value last driven.
    #[inline]
    pub fn store(&mut self, ctx: &mut SimCtx, value: &T) {
        if *value != self.last {
            self.force(ctx, value);
        }
    }

    /// Drives `value` whatever was last driven.
    #[inline]
    pub fn force(&mut self, ctx: &mut SimCtx, value: &T) {
        value.write(ctx, self.port);
        self.last = value.clone();
    }

    /// Takes `value` as the value last driven, without driving it.
    #[inline]
    pub fn assume(&mut self, value: &T) {
        self.last = value.clone();
    }
}

/// A modport of an interface declared as a struct whose fields are its
/// members' values: inputs read by [`Self::load`], outputs driven by
/// [`Self::store`]. Implemented by `#[modport]`, and by `import!` for each
/// modport of an exported interface.
///
/// For each field `x`, the struct also has methods handling that member
/// alone: `load_x(ctx)` for an input, and `force_x(ctx)` and `assume_x()`
/// for an output (see [`OutputVariable::force`] and [`OutputVariable::assume`]).
pub trait Modport: Sized {
    /// Binds every member by its name in `source`, checking its width. The
    /// fields start at their default values.
    fn bind<M: MemberSource + ?Sized>(source: &M) -> Result<Self>;

    /// Reads every input into its field.
    fn load(&mut self, ctx: &mut SimCtx) -> Result<()>;

    /// Drives every output whose field changed since it was last driven.
    fn store(&mut self, ctx: &mut SimCtx);
}

/// Implemented for a [`Modport`] with no output: it only reads.
pub trait InputOnly: Modport {}

#[cfg(test)]
mod tests {
    use super::*;

    const WIDE: u128 = (1 << 99) | 0x1234_5678_9abc_def0_1122;

    fn roundtrip<T: Packed + PartialEq + fmt::Debug>(value: T, offset: u32, width: u32) {
        let mut words = [u64::MAX; 4];
        value.pack(&mut words, offset, width);
        assert_eq!(T::unpack(&words, offset, width).unwrap(), value);
        // The bits around are left alone.
        if offset > 0 {
            assert_eq!(get_bits(&words, 0, offset.min(64)), mask(offset.min(64)));
        }
    }

    #[test]
    fn bits_across_words() {
        let mut words = [0u64; 2];
        set_bits(&mut words, 60, 8, 0xab);
        assert_eq!(words, [0xb << 60, 0xa]);
        assert_eq!(get_bits(&words, 60, 8), 0xab);
        set_bits(&mut words, 60, 8, 0x1ff);
        assert_eq!(get_bits(&words, 60, 8), 0xff);
    }

    #[test]
    fn primitives_roundtrip() {
        roundtrip(true, 3, 1);
        roundtrip(0x5u8, 61, 4);
        roundtrip(0xbeefu16, 10, 16);
        roundtrip(-3i8, 5, 4);
        roundtrip(-1234i32, 40, 20);
        roundtrip(0x1234_5678_9abc_def0_1122_3344u128, 7, 100);
        roundtrip(-5i128, 7, 100);
        roundtrip(
            BigUint::from(0x1234_5678_9abc_def0_1122_3344u128) << 40,
            3,
            180,
        );
        roundtrip(BigInt::from(-77), 3, 180);
        roundtrip([1u8, 2, 3], 5, 12);
    }

    #[test]
    fn bnum_roundtrip() {
        use bnum::types::{I256, U256};
        let hex = |x: &str| U256::from_str_radix(x, 16).unwrap();
        roundtrip(
            hex("123456789abcdef0112233445566778899aabbccddeeff00"),
            3,
            200,
        );
        roundtrip(hex("5"), 70, 3);
        roundtrip(I256::try_from(-77i128).unwrap(), 3, 200);
        roundtrip(I256::try_from(-3i128).unwrap(), 61, 4);
        // Bytes not filling a word.
        roundtrip(
            bnum::Uint::<3>::from_str_radix("abcde", 16).unwrap(),
            60,
            20,
        );
        roundtrip(bnum::Int::<3>::try_from(-5i128).unwrap(), 60, 20);
        // Bits not filling a byte.
        roundtrip(bnum::Uint::<13, 100>::try_from(WIDE).unwrap(), 7, 100);
        roundtrip(bnum::Int::<13, 100>::try_from(-5i128).unwrap(), 7, 100);
        roundtrip(bnum::Int::<13, 100>::try_from(-5i128).unwrap(), 7, 90);

        // A signed value extends the top bit of its width.
        let words = [0b1110u64, 0, 0, 0];
        assert_eq!(
            I256::unpack(&words, 0, 4).unwrap(),
            I256::try_from(-2i128).unwrap()
        );
        assert_eq!(U256::unpack(&words, 0, 4).unwrap(), hex("e"));
        // A value is truncated to its width.
        let mut words = [0u64; 4];
        hex("1ff").pack(&mut words, 0, 8);
        assert_eq!(words, [0xff, 0, 0, 0]);

        assert!(U256::fits(1));
        assert!(U256::fits(256));
        assert!(!U256::fits(257));
        assert!(bnum::Int::<13, 100>::fits(100));
        assert!(!bnum::Int::<13, 100>::fits(101));
    }

    #[test]
    fn signed_extends_the_top_bit() {
        let words = [0b1110u64];
        assert_eq!(i8::unpack(&words, 0, 4).unwrap(), -2);
        assert_eq!(u8::unpack(&words, 0, 4).unwrap(), 14);
    }

    #[test]
    fn array_puts_the_first_element_at_the_bottom() {
        let mut words = [0u64];
        [0x1u8, 0x2, 0x3].pack(&mut words, 0, 12);
        assert_eq!(words[0], 0x321);
        assert_eq!(<[u8; 3]>::unpack(&words, 0, 12).unwrap(), [0x1, 0x2, 0x3]);
        assert!(<[u8; 3]>::fits(12));
        assert!(!<[u8; 3]>::fits(13));
    }

    #[test]
    fn value_conversion_reads_xz_as_zero() {
        let value = Value::from_bits(
            SmallVec::from_slice(&[0b1111]),
            SmallVec::from_slice(&[0b0101]),
            4,
        );
        assert_eq!(u8::from_value(&value).unwrap(), 0b1010);
        assert!(bool::from_value(&value).is_err());
        assert_eq!(0xau8.to_value(4), Value::from_u64(0xa, 4));
    }

    fn bits(words: &[u64], width: u32) -> Value {
        Value::from_bits(SmallVec::from_slice(words), SmallVec::new(), width)
    }

    /// The integer `-1` of `width` bits.
    fn ones(width: u32) -> Value {
        bits(&[u64::MAX; 8], width)
    }

    #[test]
    fn try_from_value_goes_by_the_value() {
        for width in [4, 8, 32, 64, 65, 128, 200] {
            let value = Value::from_u64(7, width);
            assert_eq!(u8::try_from(&value).unwrap(), 7);
            assert_eq!(i8::try_from(&value).unwrap(), 7);
            assert_eq!(u64::try_from(&value).unwrap(), 7);
            assert_eq!(u128::try_from(&value).unwrap(), 7);
            assert_eq!(i128::try_from(&value).unwrap(), 7);
            assert_eq!(BigUint::try_from(&value).unwrap(), BigUint::from(7u8));

            let value = ones(width);
            assert_eq!(i8::try_from(&value).unwrap(), -1);
            assert_eq!(i64::try_from(&value).unwrap(), -1);
            assert_eq!(i128::try_from(&value).unwrap(), -1);
            assert_eq!(BigInt::try_from(&value).unwrap(), BigInt::from(-1));
        }

        assert!(bool::try_from(&Value::from_u64(1, 32)).unwrap());
        assert!(bool::try_from(&Value::from_u64(2, 32)).is_err());

        assert_eq!(u8::try_from(&Value::from_u64(255, 32)).unwrap(), 255);
        let err = u8::try_from(&Value::from_u64(256, 32)).unwrap_err();
        assert_eq!(err.to_string(), "the value of 32 bits does not fit `u8`");
        assert!(u8::try_from(&ones(32)).is_err());
        // Only the top bit is lost.
        assert!(u8::try_from(&bits(&[7, 0, 1], 129)).is_err());
        assert!(u128::try_from(&bits(&[7, 0, 1], 129)).is_err());

        let int = |x: i32| i8::try_from(&Value::from(x));
        assert_eq!(int(127).unwrap(), 127);
        assert_eq!(int(-128).unwrap(), -128);
        assert!(int(128).is_err());
        assert!(int(200).is_err());
        assert!(int(-129).is_err());

        assert!(u8::try_from(&Value::from_u64(0, 0)).is_err());
    }

    #[test]
    fn try_from_value_bnum() {
        use bnum::types::{I256, U256};
        let seven = Value::from_u64(7, 512);
        assert_eq!(
            U256::try_from(&seven).unwrap(),
            U256::try_from(7u64).unwrap()
        );
        assert_eq!(
            I256::try_from(&ones(512)).unwrap(),
            I256::try_from(-1i64).unwrap()
        );
        assert!(U256::try_from(&ones(257)).is_err());
        assert_eq!(
            bnum::Int::<3>::try_from(&ones(32)).unwrap(),
            bnum::Int::<3>::try_from(-1i64).unwrap()
        );
        assert!(bnum::Int::<3>::try_from(&Value::from_u64(1 << 23, 32)).is_err());
    }

    #[test]
    fn try_from_value_array_needs_its_width() {
        let array = |width| <[u8; 2]>::try_from(&Value::from_u64(0x102, width));
        assert_eq!(array(16).unwrap(), [2, 1]);
        assert!(array(32).is_err());
    }

    #[test]
    fn try_from_value_reads_xz_as_zero() {
        // X and Z in the bits kept and in those dropped.
        let value = Value::from_bits(
            SmallVec::from_slice(&[0xf00f]),
            SmallVec::from_slice(&[0xf005]),
            32,
        );
        assert_eq!(u8::try_from(&value).unwrap(), 0b1010);
        assert_eq!(Value::try_from(&value).unwrap(), value);
    }

    #[test]
    fn try_from_value_string() {
        fn get<T: for<'a> TryFrom<&'a Value, Error = Error>>(value: &Value) -> Result<T> {
            value.try_into()
        }
        let text = Value::from("7");
        assert_eq!(get::<String>(&text).unwrap(), "7");
        // Text is not parsed.
        assert!(get::<u8>(&text).is_err());
        assert!(get::<String>(&Value::from(7u8)).is_err());
        assert!(get::<u8>(&Value::Unit).is_err());
    }
}
