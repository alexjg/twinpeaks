//! Companion Verus lemmas linking `verify_proof` / `ProofVerifier` to `spec::spec_verify_proof`.
use crate::block::{
    Peak, peak_size, peak_valid, pow2, pow2_pos, spec_cover, spec_cover_valid_tiling, valid_tiling,
};
use crate::domain::spec_hash_leaf;
use crate::ggm::{spec_derive_subseed, spec_stream_block_salts, spec_stream_block_salts_len};
use crate::merkle::{spec_feed_blocks, spec_feed_blocks_append, spec_push_and_merge};
use crate::spec::{
    spec_block_salts_for_cover, spec_hidden_blocks, spec_leaf_blocks, spec_parse_runs,
};
use crate::types::{Digest, NodeHash, Seed};
use vstd::prelude::*;

verus! {

/// Unfold `spec_feed_blocks` by one leading block.
pub proof fn spec_feed_blocks_step(
    stack: Seq<(u8, NodeHash)>,
    b: (u8, NodeHash),
    rest: Seq<(u8, NodeHash)>,
)
    ensures
        spec_feed_blocks(stack, seq![b] + rest)
            == spec_feed_blocks(spec_push_and_merge(stack, b.0, b.1), rest),
{
    let all = seq![b] + rest;
    assert(all[0] == b);
    assert(all.skip(1) =~= rest);
}

/// Feeding `spec_leaf_blocks(digests, salts)` one leaf at a time equals feeding the concatenation.
pub proof fn spec_leaf_blocks_split(
    digests: Seq<Digest>,
    salts: Seq<Seed>,
    k: nat,
)
    requires
        digests.len() == salts.len(),
        k <= digests.len(),
    ensures
        spec_leaf_blocks(digests, salts)
            =~= spec_leaf_blocks(digests.take(k as int), salts.take(k as int))
                + spec_leaf_blocks(digests.skip(k as int), salts.skip(k as int)),
{
}

/// Feeding `spec_hidden_blocks(bs, hs)` one block at a time splits cleanly.
pub proof fn spec_hidden_blocks_step(bs: Seq<Peak>, hs: Seq<NodeHash>)
    requires
        bs.len() == hs.len(),
        bs.len() > 0,
    ensures
        spec_hidden_blocks(bs, hs)
            =~= seq![(bs[0].height, hs[0])] + spec_hidden_blocks(bs.skip(1), hs.skip(1)),
{
}

/// Sum of leaf counts of all blocks in a valid tiling `[pos, pos + rem)` equals `rem`, so
/// `spec_block_salts_for_cover` always returns a salt sequence of length `rem` when it succeeds.
pub proof fn spec_block_salts_for_cover_len(
    m_height: nat,
    m_start: nat,
    wide_root: Option<Seed>,
    pos: nat,
    rem: nat,
    bs: Seq<Peak>,
    seeds: Seq<Seed>,
)
    requires valid_tiling(pos, rem, bs),
    ensures
        match spec_block_salts_for_cover(m_height, m_start, wide_root, bs, seeds) {
            Some((salts, rem_seeds)) => {
                &&& salts.len() == rem
                &&& match wide_root {
                    Some(_) => rem_seeds == seeds,
                    None => seeds.len() >= bs.len() && rem_seeds == seeds.skip(bs.len() as int),
                }
            }
            None => wide_root is None && seeds.len() < bs.len(),
        },
    decreases bs.len(),
{
    if bs.len() == 0 {
    } else {
        let b = bs[0];
        let b_sz = peak_size(b);
        match wide_root {
            Some(s_root) => {
                let s_b = spec_derive_subseed(m_height, m_start, s_root, b.height as nat, b.start as nat);
                spec_stream_block_salts_len(b.height as nat, b.start as nat, s_b);
                spec_block_salts_for_cover_len(
                    m_height, m_start, wide_root, pos + b_sz, (rem - b_sz) as nat, bs.skip(1), seeds,
                );
            }
            None => {
                if seeds.len() == 0 {
                } else {
                    let s_b = seeds[0];
                    spec_stream_block_salts_len(b.height as nat, b.start as nat, s_b);
                    spec_block_salts_for_cover_len(
                        m_height, m_start, wide_root, pos + b_sz, (rem - b_sz) as nat,
                        bs.skip(1), seeds.skip(1),
                    );
                    if seeds.len() >= bs.len() {
                        assert(seeds.skip(1).skip((bs.len() - 1) as int) =~= seeds.skip(bs.len() as int));
                    }
                }
            }
        }
    }
}

/// Every block of `valid_tiling(pos, rem, bs)` lies inside `[pos, pos + rem)`.
pub proof fn valid_tiling_bounds(pos: nat, rem: nat, bs: Seq<Peak>, i: int)
    requires
        valid_tiling(pos, rem, bs),
        0 <= i < bs.len(),
    ensures
        peak_valid(bs[i]),
        pos <= bs[i].start as nat,
        (bs[i].start as nat) + peak_size(bs[i]) <= pos + rem,
    decreases bs.len(),
{
    if i == 0 {
    } else {
        let b0 = bs[0];
        let sz0 = peak_size(b0);
        valid_tiling_bounds(pos + sz0, (rem - sz0) as nat, bs.skip(1), i - 1);
        assert(bs.skip(1)[i - 1] == bs[i]);
    }
}

} // verus!
