//! Pure mathematical specifications and proofs for dyadic peaks, `cover`, and `peaks(n)` (§1, §3.2).
use crate::block::Peak;
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_multiples_basic};
use vstd::prelude::*;

verus! {

/// Mathematical `2^h` as a `nat`.
pub open spec fn pow2(h: nat) -> nat
    decreases h,
{
    if h == 0 { 1 } else { 2 * pow2((h - 1) as nat) }
}

pub proof fn pow2_pos(h: nat)
    ensures pow2(h) >= 1,
    decreases h,
{
    if h > 0 { pow2_pos((h - 1) as nat); }
}

pub proof fn pow2_mono(a: nat, b: nat)
    requires a <= b,
    ensures pow2(a) <= pow2(b),
    decreases b - a,
{
    if a < b {
        pow2_mono(a, (b - 1) as nat);
    }
}

pub proof fn pow2_strict_mono(a: nat, b: nat)
    requires a < b,
    ensures pow2(a) < pow2(b),
{
    pow2_mono(a, (b - 1) as nat);
    pow2_pos((b - 1) as nat);
}

pub proof fn pow2_64_eq()
    ensures pow2(64) == 0x1_0000_0000_0000_0000nat,
{
    assert_by_compute(pow2(64) == 0x1_0000_0000_0000_0000nat);
}

pub proof fn pow2_u64_shift(h: u8)
    requires h < 64,
    ensures
        pow2(h as nat) == (1u64 << h) as nat,
        (1u64 << h) >= 1,
    decreases h,
{
    if h == 0 {
        assert((1u64 << 0u8) == 1u64) by (bit_vector);
    } else {
        pow2_u64_shift((h - 1) as u8);
        let prev: u8 = (h - 1) as u8;
        assert(
            (1u64 << prev) <= 0x4000_0000_0000_0000u64
            && (1u64 << h) == add(1u64 << prev, 1u64 << prev)
        ) by (bit_vector)
            requires h > 0, h < 64, prev == sub(h, 1u8);
    }
}

pub proof fn aligned_mask_iff(pos: u64, h: u8)
    requires h < 64,
    ensures ((pos & sub(1u64 << h, 1u64)) == 0u64) == ((pos as nat) % pow2(h as nat) == 0),
{
    pow2_u64_shift(h);
    let p: u64 = 1u64 << h;
    let mask: u64 = sub(p, 1u64);
    assert((pos & mask) == pos % p) by (bit_vector)
        requires h < 64, p == (1u64 << h), mask == sub(p, 1u64);
}

/// Pure specification of `Peak::is_valid`: `h < 64`, `2^h ∣ start`, and `start + 2^h < 2^64`.
pub open spec fn peak_valid(pk: Peak) -> bool {
    &&& pk.height < 64
    &&& (pk.start as nat) % pow2(pk.height as nat) == 0
    &&& (pk.start as nat) + pow2(pk.height as nat) < pow2(64)
}

pub open spec fn peak_size(pk: Peak) -> nat {
    pow2(pk.height as nat)
}

pub open spec fn peak_end_excl(pk: Peak) -> nat {
    (pk.start as nat) + peak_size(pk)
}

pub open spec fn peak_contains(pk: Peak, idx: nat) -> bool {
    (pk.start as nat) <= idx && idx < peak_end_excl(pk)
}

pub open spec fn peak_subset(sub: Peak, anc: Peak) -> bool {
    (anc.start as nat) <= (sub.start as nat) && peak_end_excl(sub) <= peak_end_excl(anc)
}

/// Largest `h < 64` such that `2^h ∣ pos` and `2^h <= rem` (for `rem >= 1`).
pub open spec fn spec_step_height(pos: nat, rem: nat) -> nat
    decreases rem,
{
    if rem < 2 {
        0
    } else if pos % 2 == 0 {
        1 + spec_step_height(pos / 2, rem / 2)
    } else {
        0
    }
}

pub proof fn spec_step_height_props(pos: nat, rem: nat)
    requires rem >= 1,
    ensures
        pow2(spec_step_height(pos, rem)) <= rem,
        pos % pow2(spec_step_height(pos, rem)) == 0,
    decreases rem,
{
    if rem < 2 {
    } else if pos % 2 == 0 {
        spec_step_height_props(pos / 2, rem / 2);
        let h1 = spec_step_height(pos / 2, rem / 2);
        let p = pow2(h1);
        pow2_pos(h1);
        assert(pos == 2 * (pos / 2));
        let q = (pos / 2) / p;
        lemma_fundamental_div_mod((pos / 2) as int, p as int);
        assert(pos == q * (2 * p)) by (nonlinear_arith)
            requires pos == 2 * (pos / 2), (pos / 2) as int == p as int * (q as int);
        lemma_mod_multiples_basic(q as int, (2 * p) as int);
    }
}

pub proof fn spec_step_height_maximal(pos: nat, rem: nat, k: nat)
    requires
        rem >= 1,
        pos % pow2(k) == 0,
        pow2(k) <= rem,
    ensures
        k <= spec_step_height(pos, rem),
    decreases k,
{
    if k > 0 {
        let k1 = (k - 1) as nat;
        let p = pow2(k1);
        pow2_pos(k1);
        assert(pow2(k) == 2 * p);
        let q = pos / (2 * p);
        lemma_fundamental_div_mod(pos as int, (2 * p) as int);
        assert(pos == (q * p) * 2) by (nonlinear_arith)
            requires pos as int == (2 * p) as int * (q as int);
        lemma_mod_multiples_basic((q * p) as int, 2);
        assert(pos / 2 == q * p);
        lemma_mod_multiples_basic(q as int, p as int);
        assert(p <= rem / 2) by (nonlinear_arith)
            requires 2 * p <= rem;
        spec_step_height_maximal(pos / 2, rem / 2, k1);
    }
}

pub proof fn spec_step_height_lt_64(pos: u64, rem: u64)
    requires rem >= 1,
    ensures spec_step_height(pos as nat, rem as nat) < 64,
{
    spec_step_height_props(pos as nat, rem as nat);
    pow2_64_eq();
    if spec_step_height(pos as nat, rem as nat) >= 64 {
        pow2_mono(64, spec_step_height(pos as nat, rem as nat));
        assert(false);
    }
}

/// Minimal aligned dyadic cover of `[pos, pos + rem)` (§3.2).
pub open spec fn spec_cover(pos: nat, rem: nat) -> Seq<Peak>
    decreases rem,
{
    if rem == 0 {
        Seq::empty()
    } else {
        let h = spec_step_height(pos, rem);
        let step = pow2(h);
        if step == 0 || step > rem {
            Seq::empty()
        } else {
            seq![Peak { height: h as u8, start: pos as u64 }]
                + spec_cover(pos + step, (rem - step) as nat)
        }
    }
}

/// Active peaks after `n` leaves: `peaks(n) = cover(0, n)` (§1, §3.4).
pub open spec fn spec_peaks(n: nat) -> Seq<Peak> {
    spec_cover(0, n)
}

/// Valid left-to-right aligned dyadic tiling of `[pos, pos + rem)`.
pub open spec fn valid_tiling(pos: nat, rem: nat, bs: Seq<Peak>) -> bool
    decreases bs.len(),
{
    if bs.len() == 0 {
        rem == 0
    } else {
        let b = bs[0];
        &&& peak_valid(b)
        &&& b.start as nat == pos
        &&& peak_size(b) <= rem
        &&& valid_tiling(pos + peak_size(b), (rem - peak_size(b)) as nat, bs.skip(1))
    }
}

pub proof fn spec_cover_valid_tiling(pos: u64, rem: u64)
    requires (pos as nat) + (rem as nat) < pow2(64),
    ensures valid_tiling(pos as nat, rem as nat, spec_cover(pos as nat, rem as nat)),
    decreases rem,
{
    if rem == 0 {
    } else {
        spec_step_height_props(pos as nat, rem as nat);
        spec_step_height_lt_64(pos, rem);
        let h = spec_step_height(pos as nat, rem as nat);
        let step = pow2(h);
        pow2_pos(h);
        pow2_64_eq();
        let next_pos = (pos as nat + step) as u64;
        let next_rem = (rem as nat - step) as u64;
        spec_cover_valid_tiling(next_pos, next_rem);
        let res = spec_cover(pos as nat, rem as nat);
        assert(res.skip(1) =~= spec_cover(next_pos as nat, next_rem as nat));
    }
}

pub proof fn spec_peaks_len_bound(n: u64)
    ensures spec_peaks(n as nat).len() <= 64,
{
    pow2_64_eq();
    assert forall|k: nat| k <= 64 implies 0nat % pow2(k) == 0 by {
        pow2_pos(k);
    };
    spec_cover_zero_len_bound(0, n as nat, 64);
}

proof fn spec_cover_zero_len_bound(pos: nat, rem: nat, max_h: nat)
    requires
        rem < pow2(max_h),
        forall|k: nat| k <= max_h ==> pos % pow2(k) == 0,
    ensures
        spec_cover(pos, rem).len() <= max_h,
    decreases max_h,
{
    if rem == 0 {
    } else {
        spec_step_height_props(pos, rem);
        let h = spec_step_height(pos, rem);
        let step = pow2(h);
        pow2_pos(h);
        if h >= max_h {
            pow2_mono(max_h, h);
            assert(false);
        }
        assert(h < max_h);
        if rem >= 2 * step {
            assert(pow2(h + 1) == 2 * step);
            assert(pos % pow2(h + 1) == 0);
            spec_step_height_maximal(pos, rem, h + 1);
            assert(false);
        }
        assert(rem - step < pow2(h));
        assert forall|k: nat| k <= h implies (pos + step) % pow2(k) == 0 by {
            assert(pos % pow2(k) == 0);
            pow2_divides(k, h);
            let p = pow2(k);
            pow2_pos(k);
            let q1 = pos / p;
            let q2 = step / p;
            lemma_fundamental_div_mod(pos as int, p as int);
            lemma_fundamental_div_mod(step as int, p as int);
            assert(pos + step == (q1 + q2) * p) by (nonlinear_arith)
                requires pos as int == p as int * (q1 as int), step as int == p as int * (q2 as int);
            lemma_mod_multiples_basic((q1 + q2) as int, p as int);
        };
        spec_cover_zero_len_bound(pos + step, (rem - step) as nat, h);
    }
}

pub proof fn pow2_divides(a: nat, b: nat)
    requires a <= b,
    ensures pow2(b) % pow2(a) == 0,
    decreases b - a,
{
    pow2_pos(a);
    if a == b {
        assert(pow2(a) % pow2(a) == 0) by (nonlinear_arith) requires pow2(a) >= 1;
    } else {
        pow2_divides(a, (b - 1) as nat);
        let p = pow2(a);
        let prev = pow2((b - 1) as nat);
        let q = prev / p;
        lemma_fundamental_div_mod(prev as int, p as int);
        assert(pow2(b) == (2 * q) * p) by (nonlinear_arith)
            requires pow2(b) == 2 * prev, prev as int == p as int * (q as int);
        lemma_mod_multiples_basic((2 * q) as int, p as int);
    }
}

/// Smallest `h` such that `n <= 2^h` (for `n >= 1`; `0` for `n <= 1`).
pub open spec fn spec_tree_height(n: nat) -> nat
    decreases n,
{
    if n <= 1 {
        0
    } else {
        1 + spec_tree_height(((n + 1) / 2) as nat)
    }
}

pub proof fn spec_tree_height_props(n: nat)
    requires n >= 1,
    ensures
        n <= pow2(spec_tree_height(n)),
        spec_tree_height(n) > 0 ==> pow2((spec_tree_height(n) - 1) as nat) < n,
    decreases n,
{
    if n <= 1 {
    } else {
        let half = ((n + 1) / 2) as nat;
        spec_tree_height_props(half);
        let h1 = spec_tree_height(half);
        assert(pow2(1 + h1) == 2 * pow2(h1));
        assert(n <= 2 * half) by (nonlinear_arith) requires half == (n + 1) / 2;
        if h1 == 0 {
            assert(pow2(0) == 1);
            assert(1 < n);
        } else {
            let p_prev = pow2((h1 - 1) as nat);
            assert(pow2(h1) == 2 * p_prev);
            assert(p_prev < half);
            assert(2 * p_prev < n) by (nonlinear_arith)
                requires p_prev < half, half == (n + 1) / 2;
        }
    }
}

pub proof fn spec_tree_height_unique(n: nat, h: nat)
    requires
        n >= 1,
        n <= pow2(h),
        h > 0 ==> pow2((h - 1) as nat) < n,
    ensures
        h == spec_tree_height(n),
{
    spec_tree_height_props(n);
    let sh = spec_tree_height(n);
    if h < sh {
        pow2_mono(h, (sh - 1) as nat);
        assert(false);
    } else if sh < h {
        pow2_mono(sh, (h - 1) as nat);
        assert(false);
    }
}

pub proof fn spec_tree_height_le_63(n: u64)
    requires
        n >= 1,
        n <= (1u64 << 63),
    ensures
        spec_tree_height(n as nat) < 64,
{
    pow2_u64_shift(63);
    spec_tree_height_props(n as nat);
    let sh = spec_tree_height(n as nat);
    if sh >= 64 {
        pow2_mono(63, (sh - 1) as nat);
        assert(false);
    }
}

/// Newly completed aligned dyadic block ending at `n` (`(ctz(n), n - 2^ctz(n))`, for `n >= 1`).
pub open spec fn spec_step_block(n: nat) -> Peak {
    let h = spec_step_height(n, n);
    Peak { height: h as u8, start: (n - pow2(h)) as u64 }
}

pub proof fn spec_step_block_valid(n: u64)
    requires
        n >= 1,
        n <= (1u64 << 63),
    ensures
        peak_valid(spec_step_block(n as nat)),
        peak_end_excl(spec_step_block(n as nat)) == n as nat,
        peak_subset(Peak { height: 0, start: (n - 1) as u64 }, spec_step_block(n as nat)),
{
    pow2_u64_shift(63);
    pow2_64_eq();
    spec_step_height_props(n as nat, n as nat);
    spec_step_height_lt_64(n, n);
    let h = spec_step_height(n as nat, n as nat);
    let sz = pow2(h);
    pow2_pos(h);
    let start = (n as nat - sz) as nat;
    let q = (n as nat) / sz;
    lemma_fundamental_div_mod(n as int, sz as int);
    assert(q >= 1) by (nonlinear_arith)
        requires (n as int) == (sz as int) * (q as int), (n as nat) >= sz, sz >= 1;
    assert(start == (q - 1) * sz) by (nonlinear_arith)
        requires (n as int) == (sz as int) * (q as int), start == (n as nat) - sz, q >= 1;
    lemma_mod_multiples_basic((q - 1) as int, sz as int);
    assert(start % sz == 0);
    assert(start + sz == n as nat);
    assert((n as nat) < pow2(64));
}

} // verus!
