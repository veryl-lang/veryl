//! Runtime shifts, window reads and window writes of variables wider than a
//! word, against a big-integer model.

use super::*;
use num_bigint::BigUint;
use num_traits::{One, Zero};

fn ones(w: usize) -> BigUint {
    (BigUint::one() << w) - 1u32
}

fn random(rng: &mut Rng, w: usize) -> BigUint {
    let words: Vec<u8> = (0..w.div_ceil(64))
        .flat_map(|_| {
            match rng.below(4) {
                0 => 0,
                1 => !0,
                _ => rng.next(),
            }
            .to_le_bytes()
        })
        .collect();
    BigUint::from_bytes_le(&words) & ones(w)
}

fn value(x: &BigUint, w: usize) -> Value {
    if w <= 64 {
        Value::new(x.iter_u64_digits().next().unwrap_or(0), w, false)
    } else {
        Value::new_biguint(x.clone(), w, false)
    }
}

/// Bits `lo..lo + n` of `x`, or zero from a start past `w`.
fn window(x: &BigUint, w: usize, lo: usize, n: usize) -> BigUint {
    if lo >= w {
        return BigUint::zero();
    }
    (x >> lo) & ones(n)
}

fn replace(x: &BigUint, w: usize, lo: usize, n: usize, v: &BigUint) -> BigUint {
    if lo >= w {
        return x.clone();
    }
    let m = (ones(n) << lo) & ones(w);
    let kept = x ^ (x & &m);
    kept | ((v << lo) & m)
}

/// `n` elements of `e` bits, with a `p`-bit part select.
fn check(n: usize, e: usize, p: usize) {
    let w = n * e;
    let code = format!(
        r#"
    module Top (
        x : input  logic<{w}>,
        v : input  logic<{w}>,
        i : input  logic<12>,
        c : input  logic,
        sl: output logic<{w}>,
        sr: output logic<{w}>,
        sa: output logic<{w}>,
        el: output logic<{e}>,
        ps: output logic<{p}>,
        we: output logic<{w}>,
        wp: output logic<{w}>,
        rw: output logic<{e}>,
        rb: output logic<{p}>,
    ) {{
        var a: logic<{n}, {e}>;
        var f: logic<{w}>;
        var s: signed logic<{w}>;
        var b: logic<{n}, {e}>;
        var d: logic<{n}, {e}>;
        assign a  = x;
        assign s  = x;
        assign sl = x << i;
        assign sr = x >> i;
        assign sa = s >>> i;
        assign el = a[i];
        assign ps = x[i+:{p}];
        assign we = b;
        always_comb {{
            b = x;
            if c {{
                b[i] = v[{e}-1:0];
            }}
        }}
        always_comb {{
            wp = x;
            wp[i+:{p}] = v[{p}-1:0];
        }}
        always_comb {{
            d = x;
            if c {{
                d = v;
            }}
            rw = d[i];
        }}
        always_comb {{
            f  = x;
            rb = 0;
            if c {{
                f[63:0] = v[63:0];
                rb      = f[i+:{p}];
            }}
        }}
    }}
    "#
    );
    for config in Config::all().iter().filter(|c| !c.use_4state) {
        let ir = analyze(&code, config);
        let mut sim = Simulator::new(ir, None);
        let mut rng = Rng((w * 64 + p) as u64 | 1);
        for round in 0..160 {
            let x = random(&mut rng, w);
            let v = random(&mut rng, w);
            let i = match round % 5 {
                0 => rng.below(n + 1),
                1 => rng.below(w + 2),
                2 => 64 * rng.below(w / 64 + 2),
                3 => (w - p + 1).saturating_sub(rng.below(3)),
                _ => rng.below(4096),
            };
            let c = rng.below(2);
            sim.set("x", value(&x, w));
            sim.set("v", value(&v, w));
            sim.set("i", Value::new(i as u64, 12, false));
            sim.set("c", Value::new(c as u64, 1, false));
            sim.step(&Event::clock(VarId::SYNTHETIC));

            let sign = x.bit(w as u64 - 1);
            let k = i.min(w);
            let mut sa = &x >> k;
            if sign {
                sa |= ones(w) ^ ones(w - k);
            }
            let low = |n: usize| &v & ones(n);
            let we = if c == 1 {
                replace(&x, w, i * e, e, &low(e))
            } else {
                x.clone()
            };
            let rb = if c == 1 {
                window(&replace(&x, w, 0, 64, &low(64)), w, i, p)
            } else {
                BigUint::zero()
            };
            let want = [
                ("sl", (&x << i) & ones(w), w),
                ("sr", &x >> i, w),
                ("sa", sa, w),
                ("el", window(&x, w, i * e, e), e),
                ("ps", window(&x, w, i, p), p),
                ("we", we, w),
                ("wp", replace(&x, w, i, p, &low(p)), w),
                ("rb", rb, p),
                ("rw", window(if c == 1 { &v } else { &x }, w, i * e, e), e),
            ];
            for (name, exp, ew) in want {
                assert_eq!(
                    sim.get(name).unwrap(),
                    value(&exp, ew),
                    "{name}: {n}x{e} part {p} i={i} c={c} x={x:x} v={v:x} {config:?}"
                );
            }
        }
    }
}

macro_rules! shapes {
    ($($name:ident: $n:expr, $e:expr, $p:expr;)*) => {
        $(
            #[test]
            fn $name() {
                check($n, $e, $p);
            }
        )*
    };
}

shapes! {
    bits_of_two_words: 128, 1, 33;
    bits_just_past_a_word: 65, 1, 64;
    nibbles_past_two_words: 35, 4, 5;
    bytes: 16, 8, 65;
    odd_elements: 11, 7, 40;
    elements_across_words: 4, 57, 70;
    words: 5, 64, 64;
    wide_elements: 3, 76, 129;
    two_word_elements: 4, 128, 128;
    past_the_value_shifts: 9, 70, 100;
}
