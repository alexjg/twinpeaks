//! Pure mathematical specifications and proofs for aligned dyadic blocks, `cover`, and `peaks(n)` (§1, §3.2).
use crate::block::Block;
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

/// Pure specification of `Block::is_valid`: `h < 64`, `2^h ∣ start`, and `start + 2^h < 2^64`.
pub open spec fn block_valid(blk: Block) -> bool {
    &&& blk.height < 64
    &&& (blk.start as nat) % pow2(blk.height as nat) == 0
    &&& (blk.start as nat) + pow2(blk.height as nat) < pow2(64)
}

pub open spec fn block_size(blk: Block) -> nat {
    pow2(blk.height as nat)
}

pub open spec fn block_end_excl(blk: Block) -> nat {
    (blk.start as nat) + block_size(blk)
}

pub open spec fn block_subset(sub: Block, anc: Block) -> bool {
    (anc.start as nat) <= (sub.start as nat) && block_end_excl(sub) <= block_end_excl(anc)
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
pub open spec fn spec_cover(pos: nat, rem: nat) -> Seq<Block>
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
            seq![Block { height: h as u8, start: pos as u64 }]
                + spec_cover(pos + step, (rem - step) as nat)
        }
    }
}

/// Prefix blocks after `n` leaves: `peaks(n) = cover(0, n)` (§1, §3.4).
pub open spec fn spec_peaks(n: nat) -> Seq<Block> {
    spec_cover(0, n)
}

/// Valid left-to-right aligned dyadic tiling of `[pos, pos + rem)`.
pub open spec fn valid_tiling(pos: nat, rem: nat, bs: Seq<Block>) -> bool
    decreases bs.len(),
{
    if bs.len() == 0 {
        rem == 0
    } else {
        let b = bs[0];
        &&& block_valid(b)
        &&& b.start as nat == pos
        &&& block_size(b) <= rem
        &&& valid_tiling(pos + block_size(b), (rem - block_size(b)) as nat, bs.skip(1))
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

/// A multiple of `2^b` is a multiple of `2^c` for every `c <= b`.
pub proof fn pow2_mod_weaken(a: nat, b: nat, c: nat)
    requires
        c <= b,
        a % pow2(b) == 0,
    ensures
        a % pow2(c) == 0,
{
    pow2_divides(c, b);
    pow2_pos(b);
    pow2_pos(c);
    let pb = pow2(b);
    let pc = pow2(c);
    let q = a / pb;
    let r = pb / pc;
    lemma_fundamental_div_mod(a as int, pb as int);
    lemma_fundamental_div_mod(pb as int, pc as int);
    assert(a == (q * r) * pc) by (nonlinear_arith)
        requires a as int == (pb as int) * (q as int), (pb as int) == (pc as int) * (r as int);
    lemma_mod_multiples_basic((q * r) as int, pc as int);
}

/// The sum of two multiples of `2^k` is a multiple of `2^k`.
pub proof fn pow2_mod_add(a: nat, b: nat, k: nat)
    requires
        a % pow2(k) == 0,
        b % pow2(k) == 0,
    ensures
        (a + b) % pow2(k) == 0,
{
    pow2_pos(k);
    let p = pow2(k);
    let qa = a / p;
    let qb = b / p;
    lemma_fundamental_div_mod(a as int, p as int);
    lemma_fundamental_div_mod(b as int, p as int);
    assert(a + b == (qa + qb) * p) by (nonlinear_arith)
        requires a as int == (p as int) * (qa as int), b as int == (p as int) * (qb as int);
    lemma_mod_multiples_basic((qa + qb) as int, p as int);
}

/// A multiple of `2^(k + 1)` plus `2^k` is not a multiple of `2^(k + 1)`.
pub proof fn pow2_mod_odd_multiple(a: nat, k: nat)
    requires
        a % pow2(k + 1) == 0,
    ensures
        (a + pow2(k)) % pow2(k + 1) != 0,
{
    pow2_pos(k);
    let p = pow2(k);
    assert(pow2(k + 1) == 2 * p);
    let q = a / (2 * p);
    lemma_fundamental_div_mod(a as int, (2 * p) as int);
    if (a + p) % (2 * p) == 0 {
        let r = (a + p) / (2 * p);
        lemma_fundamental_div_mod((a + p) as int, (2 * p) as int);
        assert(false) by (nonlinear_arith)
            requires
                p >= 1,
                a as int == (2 * p) as int * (q as int),
                (a + p) as int == (2 * p) as int * (r as int);
    }
}

/// The blocks of a valid tiling of `[pos, pos + rem)` are valid, lie inside it, and are in
/// strictly increasing, non-overlapping order.
pub proof fn valid_tiling_sorted(pos: nat, rem: nat, bs: Seq<Block>)
    requires valid_tiling(pos, rem, bs),
    ensures
        forall|i: int| 0 <= i < bs.len() ==> {
            &&& block_valid(#[trigger] bs[i])
            &&& pos <= bs[i].start as nat
            &&& block_end_excl(bs[i]) <= pos + rem
        },
        forall|i: int, j: int| 0 <= i < j < bs.len() ==> block_end_excl(#[trigger] bs[i]) <= (#[trigger] bs[j]).start as nat,
    decreases bs.len(),
{
    if bs.len() > 0 {
        let b0 = bs[0];
        let sz0 = block_size(b0);
        let tail = bs.skip(1);
        valid_tiling_sorted(pos + sz0, (rem - sz0) as nat, tail);
        assert forall|i: int| 0 <= i < bs.len() implies {
            &&& block_valid(#[trigger] bs[i])
            &&& pos <= bs[i].start as nat
            &&& block_end_excl(bs[i]) <= pos + rem
        } by {
            if i > 0 {
                assert(bs[i] == tail[i - 1]);
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < bs.len() implies block_end_excl(#[trigger] bs[i]) <= (#[trigger] bs[j]).start as nat by {
            assert(bs[j] == tail[j - 1]);
            if i > 0 {
                assert(bs[i] == tail[i - 1]);
            }
        }
    }
}

/// Concatenating tilings of `[pos, pos + m)` and `[pos + m, pos + m + k)` tiles `[pos, pos + m + k)`.
pub proof fn valid_tiling_concat(pos: nat, m: nat, k: nat, a: Seq<Block>, b: Seq<Block>)
    requires
        valid_tiling(pos, m, a),
        valid_tiling(pos + m, k, b),
    ensures valid_tiling(pos, m + k, a + b),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
    } else {
        let sz0 = block_size(a[0]);
        assert((a + b)[0] == a[0]);
        assert((a + b).skip(1) =~= a.skip(1) + b);
        valid_tiling_concat(pos + sz0, (m - sz0) as nat, k, a.skip(1), b);
        assert(pos + sz0 + (m - sz0) as nat == pos + m);
        assert((m + k - sz0) as nat == (m - sz0) as nat + k);
    }
}

/// Aligned dyadic blocks that share a leaf are nested: the lower one lies inside the higher one.
pub proof fn aligned_blocks_nested(a: Block, b: Block)
    requires
        block_valid(a),
        block_valid(b),
        a.height <= b.height,
        (a.start as nat) < block_end_excl(b),
        (b.start as nat) < block_end_excl(a),
    ensures block_subset(a, b),
{
    let pa = pow2(a.height as nat);
    let pb = pow2(b.height as nat);
    pow2_pos(a.height as nat);
    pow2_pos(b.height as nat);
    pow2_divides(a.height as nat, b.height as nat);
    let qa = (a.start as nat) / pa;
    let qb = (b.start as nat) / pa;
    let r = pb / pa;
    lemma_fundamental_div_mod(a.start as int, pa as int);
    lemma_fundamental_div_mod(pb as int, pa as int);
    lemma_fundamental_div_mod(b.start as int, pb as int);
    let qq = (b.start as nat) / pb;
    assert((b.start as nat) == (qq * r) * pa) by (nonlinear_arith)
        requires (b.start as int) == (pb as int) * (qq as int), (pb as int) == (pa as int) * (r as int);
    lemma_mod_multiples_basic((qq * r) as int, pa as int);
    lemma_fundamental_div_mod(b.start as int, pa as int);
    // a.start = qa * pa, b.start = qb * pa, b.end = (qb + r) * pa.
    assert((b.start as nat) == qb * pa) by (nonlinear_arith)
        requires (b.start as int) == (pa as int) * (qb as int);
    assert((a.start as nat) == qa * pa) by (nonlinear_arith)
        requires (a.start as int) == (pa as int) * (qa as int);
    assert(pb == r * pa) by (nonlinear_arith) requires (pb as int) == (pa as int) * (r as int);
    assert(qb < qa + 1) by (nonlinear_arith)
        requires (b.start as nat) < (a.start as nat) + pa, (b.start as nat) == qb * pa,
            (a.start as nat) == qa * pa, pa >= 1;
    assert(qa < qb + r) by (nonlinear_arith)
        requires (a.start as nat) < (b.start as nat) + pb, (b.start as nat) == qb * pa,
            (a.start as nat) == qa * pa, pb == r * pa, pa >= 1;
    assert((a.start as nat) + pa <= (b.start as nat) + pb) by (nonlinear_arith)
        requires qa + 1 <= qb + r, (b.start as nat) == qb * pa,
            (a.start as nat) == qa * pa, pb == r * pa, pa >= 1;
    assert((b.start as nat) <= (a.start as nat)) by (nonlinear_arith)
        requires qb <= qa, (b.start as nat) == qb * pa, (a.start as nat) == qa * pa, pa >= 1;
}

/// How `p = peaks(m)` extends `q = peaks(n)` for `n < m`, split at index `i`: the first `i`
/// blocks of `p` are the first `i` blocks of `q` and end at or before `p[i].start <= n`; the
/// blocks `p[i..]` all end after `n`; and the blocks `q[i..]` all start at or after `p[i].start`
/// (`q[i]` exactly there, or `p[i].start == n` when `q` has only `i` blocks) and end after it.
///
/// So `p` is the blocks of `q` that end at or before `p[i].start`, followed by the blocks of `p`
/// that end after `n`.
pub open spec fn peaks_extension(q: Seq<Block>, p: Seq<Block>, n: nat, i: int) -> bool {
    &&& 0 <= i < p.len()
    &&& i <= q.len()
    &&& (p[i].start as nat) <= n
    &&& forall|j: int| 0 <= j < i ==> q[j] == #[trigger] p[j] && block_end_excl(p[j]) <= p[i].start as nat
    &&& forall|j: int| i <= j < p.len() ==> block_end_excl(#[trigger] p[j]) > n
    &&& forall|j: int| i <= j < q.len() ==> block_end_excl(#[trigger] q[j]) > p[i].start as nat
    &&& forall|j: int| i <= j < q.len() ==> (#[trigger] q[j]).start >= p[i].start
    &&& (i < q.len() ==> q[i].start == p[i].start)
    &&& (i == q.len() ==> p[i].start as nat == n)
}

/// The first block of `cover(pos, b)` is also the first block of `cover(pos, a)` when it fits in
/// `a <= b` leaves.
proof fn spec_step_height_shrink(pos: nat, a: nat, b: nat)
    requires
        1 <= a <= b,
        pow2(spec_step_height(pos, b)) <= a,
    ensures
        spec_step_height(pos, a) == spec_step_height(pos, b),
{
    spec_step_height_props(pos, a);
    spec_step_height_props(pos, b);
    spec_step_height_maximal(pos, a, spec_step_height(pos, b));
    spec_step_height_maximal(pos, b, spec_step_height(pos, a));
}

/// [`peaks_extension`] for covers starting at `pos`: `cover(pos, b)` extends `cover(pos, a)` for
/// `a < b`, with the split block starting at or after `pos`.
proof fn spec_cover_extension(pos: u64, a: u64, b: u64) -> (i: int)
    requires
        a < b,
        (pos as nat) + (b as nat) < pow2(64),
    ensures
        peaks_extension(spec_cover(pos as nat, a as nat), spec_cover(pos as nat, b as nat), (pos + a) as nat, i),
        (pos as nat) <= spec_cover(pos as nat, b as nat)[i].start as nat,
    decreases a,
{
    let p = spec_cover(pos as nat, b as nat);
    let q = spec_cover(pos as nat, a as nat);
    let n = (pos + a) as nat;
    spec_step_height_props(pos as nat, b as nat);
    spec_step_height_lt_64(pos, b);
    pow2_64_eq();
    let hb = spec_step_height(pos as nat, b as nat);
    let sb = pow2(hb);
    pow2_pos(hb);
    let blk = Block { height: hb as u8, start: pos };
    assert(p[0] == blk);
    assert(block_end_excl(blk) == pos as nat + sb);
    spec_cover_valid_tiling(pos, b);
    spec_cover_valid_tiling(pos, a);
    valid_tiling_sorted(pos as nat, b as nat, p);
    valid_tiling_sorted(pos as nat, a as nat, q);
    if sb <= a {
        spec_step_height_shrink(pos as nat, a as nat, b as nat);
        assert(q[0] == blk);
        let pos2 = (pos as nat + sb) as u64;
        let a2 = (a as nat - sb) as u64;
        let b2 = (b as nat - sb) as u64;
        let i2 = spec_cover_extension(pos2, a2, b2);
        let p2 = spec_cover(pos2 as nat, b2 as nat);
        let q2 = spec_cover(pos2 as nat, a2 as nat);
        assert(p.skip(1) =~= p2);
        assert(q.skip(1) =~= q2);
        let i = i2 + 1;
        assert(p[i] == p2[i2]);
        assert forall|j: int| 0 <= j < i implies q[j] == #[trigger] p[j] && block_end_excl(p[j]) <= p[i].start as nat by {
            if j > 0 {
                assert(p[j] == p2[j - 1]);
                assert(q[j] == q2[j - 1]);
            }
        }
        assert forall|j: int| i <= j < p.len() implies block_end_excl(#[trigger] p[j]) > n by {
            assert(p[j] == p2[j - 1]);
        }
        assert forall|j: int| i <= j < q.len() implies block_end_excl(#[trigger] q[j]) > p[i].start as nat by {
            assert(q[j] == q2[j - 1]);
        }
        assert forall|j: int| i <= j < q.len() implies (#[trigger] q[j]).start >= p[i].start by {
            assert(q[j] == q2[j - 1]);
        }
        if i < q.len() {
            assert(q[i] == q2[i2]);
        }
        i
    } else {
        assert forall|j: int| 0 <= j < p.len() implies block_end_excl(#[trigger] p[j]) > n by {
            if j > 0 {
                assert(block_end_excl(p[0]) <= p[j].start as nat);
                pow2_pos(p[j].height as nat);
            }
        }
        assert forall|j: int| 0 <= j < q.len() implies block_end_excl(#[trigger] q[j]) > p[0].start as nat by {
            pow2_pos(q[j].height as nat);
        }
        if q.len() == 0 {
            assert(a == 0);
        }
        0
    }
}

/// When the count grows from `n` to `m > n`, `peaks(m)` is the blocks of `peaks(n)` that end at or
/// before the start of the first block of `peaks(m)` ending after `n`, followed by the blocks of
/// `peaks(m)` that end after `n` (see [`peaks_extension`]; returns the split index).
pub proof fn spec_peaks_extension(n: u64, m: u64) -> (i: int)
    requires n < m,
    ensures peaks_extension(spec_peaks(n as nat), spec_peaks(m as nat), n as nat, i),
{
    pow2_64_eq();
    spec_cover_extension(0, n, m)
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
pub open spec fn spec_step_block(n: nat) -> Block {
    let h = spec_step_height(n, n);
    Block { height: h as u8, start: (n - pow2(h)) as u64 }
}

pub proof fn spec_step_block_valid(n: u64)
    requires
        n >= 1,
        n <= (1u64 << 63),
    ensures
        block_valid(spec_step_block(n as nat)),
        block_end_excl(spec_step_block(n as nat)) == n as nat,
        block_subset(Block { height: 0, start: (n - 1) as u64 }, spec_step_block(n as nat)),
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
