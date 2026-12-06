//! Pure specifications and proofs for GGM seed derivation, spine caching, and DFS salt streaming (§3.2, §5).
use crate::block::{
    Block, block_end_excl, block_size, block_subset, block_valid, pow2, pow2_64_eq, pow2_divides,
    pow2_mono, pow2_pos, pow2_u64_shift,
};
use crate::domain::{spec_ggm_left, spec_ggm_right};
use crate::types::{Seed, SequenceId};
use vstd::prelude::*;

verus! {

/// Top-down `O(h_anc - h_sub)` GGM sub-block seed derivation (§3.2 `derive_subseed`).
/// Supports `h_anc == 64` (with `p_anc == 0`) for deriving from `RootSeed`, as well as any valid block.
pub open spec fn spec_derive_subseed(
    seq_id: SequenceId,
    h_anc: nat,
    p_anc: nat,
    s_anc: Seed,
    h_sub: nat,
    p_sub: nat,
) -> Seed
    decreases h_anc,
{
    if h_anc <= h_sub {
        s_anc
    } else {
        let c = (h_anc - 1) as nat;
        let mid = p_anc + pow2(c);
        if p_sub < mid {
            spec_derive_subseed(seq_id, c, p_anc, spec_ggm_left(s_anc, seq_id, c as u8, p_anc as u64), h_sub, p_sub)
        } else {
            spec_derive_subseed(seq_id, c, mid, spec_ggm_right(s_anc, seq_id, c as u8, mid as u64), h_sub, p_sub)
        }
    }
}

/// Stream all `2^h` leaf salts of block `(h, p)` left-to-right (§3.2, §5).
pub open spec fn spec_stream_block_salts(seq_id: SequenceId, h: nat, p: nat, s: Seed) -> Seq<Seed>
    decreases h,
{
    if h == 0 {
        seq![s]
    } else {
        let c = (h - 1) as nat;
        let mid = p + pow2(c);
        spec_stream_block_salts(seq_id, c, p, spec_ggm_left(s, seq_id, c as u8, p as u64))
            + spec_stream_block_salts(seq_id, c, mid, spec_ggm_right(s, seq_id, c as u8, mid as u64))
    }
}

pub proof fn spec_stream_block_salts_len(seq_id: SequenceId, h: nat, p: nat, s: Seed)
    ensures spec_stream_block_salts(seq_id, h, p, s).len() == pow2(h),
    decreases h,
{
    if h > 0 {
        let c = (h - 1) as nat;
        let mid = p + pow2(c);
        spec_stream_block_salts_len(seq_id, c, p, spec_ggm_left(s, seq_id, c as u8, p as u64));
        spec_stream_block_salts_len(seq_id, c, mid, spec_ggm_right(s, seq_id, c as u8, mid as u64));
    }
}

/// The `i`-th streamed salt of `(h, p)` equals `spec_derive_subseed(seq_id, h, p, s, 0, p + i)`.
pub proof fn spec_stream_block_salts_index(seq_id: SequenceId, h: nat, p: nat, s: Seed, i: nat)
    requires i < pow2(h),
    ensures
        spec_stream_block_salts(seq_id, h, p, s).len() == pow2(h),
        spec_stream_block_salts(seq_id, h, p, s)[i as int] == spec_derive_subseed(seq_id, h, p, s, 0, p + i),
    decreases h,
{
    spec_stream_block_salts_len(seq_id, h, p, s);
    if h == 0 {
        assert(i == 0);
    } else {
        let c = (h - 1) as nat;
        let half = pow2(c);
        let mid = p + half;
        let sl = spec_ggm_left(s, seq_id, c as u8, p as u64);
        let sr = spec_ggm_right(s, seq_id, c as u8, mid as u64);
        spec_stream_block_salts_len(seq_id, c, p, sl);
        spec_stream_block_salts_len(seq_id, c, mid, sr);
        if i < half {
            spec_stream_block_salts_index(seq_id, c, p, sl, i);
        } else {
            spec_stream_block_salts_index(seq_id, c, mid, sr, (i - half) as nat);
            assert(mid + (i - half) == p + i);
        }
    }
}

/// Concatenated remaining salts represented by a DFS stack of `(height, start, seed)` frames
/// (top of stack at the end of the sequence, i.e., `frames.last()` is yielded next).
pub open spec fn stack_salts(seq_id: SequenceId, frames: Seq<(u8, u64, Seed)>) -> Seq<Seed>
    decreases frames.len(),
{
    if frames.len() == 0 {
        Seq::empty()
    } else {
        let top = frames.last();
        spec_stream_block_salts(seq_id, top.0 as nat, top.1 as nat, top.2)
            + stack_salts(seq_id, frames.drop_last())
    }
}

/// Strict increasing heights from top of stack down, with every frame valid and below `max_h`.
pub open spec fn valid_dfs_stack(frames: Seq<(u8, u64, Seed)>) -> bool {
    &&& forall|i: int| 0 <= i < frames.len() ==> block_valid(Block { height: frames[i].0, start: frames[i].1 })
    &&& forall|i: int| 0 <= i < frames.len() - 1 ==> (#[trigger] frames[i]).0 > frames[i + 1].0
}

pub proof fn valid_dfs_stack_len_bound(frames: Seq<(u8, u64, Seed)>)
    requires valid_dfs_stack(frames),
    ensures
        frames.len() <= 64,
        frames.len() > 0 ==> frames.len() <= (64 - frames.last().0) as nat,
    decreases frames.len(),
{
    if frames.len() == 0 {
    } else if frames.len() == 1 {
        assert(block_valid(Block { height: frames[0].0, start: frames[0].1 }));
    } else {
        let prefix = frames.drop_last();
        valid_dfs_stack_len_bound(prefix);
        assert(prefix.last() == frames[frames.len() - 2]);
        assert(frames[frames.len() - 2].0 > frames[frames.len() - 1].0);
    }
}

/// For a `block_valid` block with `h >= 1` (and `h < 64`), both children are `block_valid`.
pub proof fn split_valid_block_children(blk: Block)
    requires
        block_valid(blk),
        blk.height >= 1,
    ensures ({
        let c = (blk.height - 1) as u8;
        let mid = (blk.start as nat + pow2(c as nat)) as u64;
        &&& (blk.start as nat) + pow2(c as nat) < pow2(64)
        &&& block_valid(Block { height: c, start: blk.start })
        &&& block_valid(Block { height: c, start: mid })
    }),
{
    let c: u8 = (blk.height - 1) as u8;
    let half = pow2(c as nat);
    pow2_pos(c as nat);
    pow2_64_eq();
    pow2_divides(c as nat, blk.height as nat);
    let p_big = pow2(blk.height as nat);
    assert(p_big == 2 * half);
    let q = (blk.start as nat) / p_big;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(blk.start as int, p_big as int);
    assert((blk.start as nat) == (2 * q) * half) by (nonlinear_arith)
        requires (blk.start as int) == (p_big as int) * (q as int), p_big == 2 * half;
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic((2 * q) as int, half as int);
    assert((blk.start as nat) + half == (2 * q + 1) * half) by (nonlinear_arith)
        requires (blk.start as nat) == (2 * q) * half;
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic((2 * q + 1) as int, half as int);
}

/// Transitivity of `spec_derive_subseed` for aligned nested blocks `sub ⊆ mid ⊆ anc` (§3.2).
pub proof fn spec_derive_subseed_trans(
    seq_id: SequenceId,
    h_anc: nat, p_anc: nat, s_anc: Seed,
    mid: Block, sub: Block,
)
    requires
        h_anc <= 64,
        h_anc == 64 ==> p_anc == 0,
        h_anc < 64 ==> (p_anc % pow2(h_anc) == 0 && p_anc + pow2(h_anc) <= pow2(64)),
        block_valid(mid),
        block_valid(sub),
        sub.height <= mid.height,
        (mid.height as nat) <= h_anc,
        block_subset(sub, mid),
        p_anc <= mid.start as nat && block_end_excl(mid) <= p_anc + pow2(h_anc),
    ensures
        spec_derive_subseed(
            seq_id,
            mid.height as nat,
            mid.start as nat,
            spec_derive_subseed(seq_id, h_anc, p_anc, s_anc, mid.height as nat, mid.start as nat),
            sub.height as nat,
            sub.start as nat,
        ) == spec_derive_subseed(seq_id, h_anc, p_anc, s_anc, sub.height as nat, sub.start as nat),
    decreases h_anc - (mid.height as nat),
{
    if h_anc == mid.height as nat {
        assert(mid.start as nat == p_anc);
    } else {
        let c = (h_anc - 1) as nat;
        let half = pow2(c);
        let mid_pt = p_anc + half;
        pow2_pos(c);
        pow2_pos(mid.height as nat);
        pow2_pos(sub.height as nat);
        assert(pow2(h_anc) == 2 * half);
        // `mid` is aligned with height `<= c`, so it lies wholly in the left half or the right half.
        let m_sz = pow2(mid.height as nat);
        pow2_divides(mid.height as nat, c);
        // Show `mid_pt % m_sz == 0`:
        if h_anc == 64 {
            assert(p_anc == 0);
            assert(mid_pt == half);
        } else {
            pow2_divides(mid.height as nat, h_anc);
            let q1 = p_anc / m_sz;
            let q2 = half / m_sz;
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(p_anc as int, pow2(h_anc) as int);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(pow2(h_anc) as int, m_sz as int);
            let qa = p_anc / pow2(h_anc);
            let qb = pow2(h_anc) / m_sz;
            assert(p_anc == (qa * qb) * m_sz) by (nonlinear_arith)
                requires p_anc as int == (pow2(h_anc) as int) * (qa as int),
                    pow2(h_anc) as int == (m_sz as int) * (qb as int);
            vstd::arithmetic::div_mod::lemma_mod_multiples_basic((qa * qb) as int, m_sz as int);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(p_anc as int, m_sz as int);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(half as int, m_sz as int);
            assert(mid_pt == (q1 + q2) * m_sz) by (nonlinear_arith)
                requires p_anc as int == (m_sz as int) * (q1 as int),
                    half as int == (m_sz as int) * (q2 as int),
                    mid_pt == p_anc + half;
            vstd::arithmetic::div_mod::lemma_mod_multiples_basic((q1 + q2) as int, m_sz as int);
        }
        // Also `p_anc % half == 0` and `mid_pt % half == 0`
        if h_anc < 64 {
            let qa = p_anc / pow2(h_anc);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(p_anc as int, pow2(h_anc) as int);
            assert(p_anc == (2 * qa) * half) by (nonlinear_arith)
                requires p_anc as int == (pow2(h_anc) as int) * (qa as int),
                    pow2(h_anc) == 2 * half;
            vstd::arithmetic::div_mod::lemma_mod_multiples_basic((2 * qa) as int, half as int);
            assert(mid_pt == (2 * qa + 1) * half) by (nonlinear_arith)
                requires p_anc == (2 * qa) * half, mid_pt == p_anc + half;
            vstd::arithmetic::div_mod::lemma_mod_multiples_basic((2 * qa + 1) as int, half as int);
        } else {
            assert(p_anc == 0);
            assert(0nat % half == 0) by (nonlinear_arith) requires half >= 1;
            vstd::arithmetic::div_mod::lemma_mod_multiples_basic(1, half as int);
        }
        if (mid.start as nat) < mid_pt {
            // `mid.start` and `mid_pt` are both multiples of `m_sz`, so `mid.start + m_sz <= mid_pt`.
            let qm = (mid.start as nat) / m_sz;
            let qp = mid_pt / m_sz;
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(mid.start as int, m_sz as int);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(mid_pt as int, m_sz as int);
            assert(qm < qp) by (nonlinear_arith)
                requires (mid.start as nat) < mid_pt,
                    mid.start as int == (m_sz as int) * (qm as int),
                    mid_pt as int == (m_sz as int) * (qp as int),
                    m_sz >= 1;
            assert((mid.start as nat) + m_sz <= mid_pt) by (nonlinear_arith)
                requires qm + 1 <= qp,
                    mid.start as int == (m_sz as int) * (qm as int),
                    mid_pt as int == (m_sz as int) * (qp as int),
                    m_sz >= 1;
            assert((sub.start as nat) < mid_pt);
            spec_derive_subseed_trans(
                seq_id, c, p_anc, spec_ggm_left(s_anc, seq_id, c as u8, p_anc as u64), mid, sub,
            );
        } else {
            assert((sub.start as nat) >= mid_pt);
            spec_derive_subseed_trans(
                seq_id, c, mid_pt, spec_ggm_right(s_anc, seq_id, c as u8, mid_pt as u64), mid, sub,
            );
        }
    }
}

} // verus!
