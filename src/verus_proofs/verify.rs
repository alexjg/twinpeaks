//! Companion Verus lemmas linking `verify_proof` to `spec::spec_verify_proof`.
use crate::block::{
    Peak, peak_end_excl, peak_size, peak_subset, peak_valid, pow2, pow2_pos, spec_cover,
    spec_cover_valid_tiling, valid_tiling,
};
use crate::domain::spec_hash_leaf;
use crate::ggm::{spec_derive_subseed, spec_stream_block_salts, spec_stream_block_salts_len};
use crate::merkle::{spec_feed_blocks, spec_feed_blocks_append, spec_push_and_merge};
use crate::spec::{
    spec_block_salts_for_cover, spec_derive_from_cover, spec_hidden_blocks, spec_leaf_blocks,
    spec_parse_runs, spec_unwritten_blocks,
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

/// Skipping prefix blocks whose `end_excl <= target.start` leaves `spec_derive_from_cover` unchanged.
pub proof fn spec_derive_from_cover_skip(
    cov_blocks: Seq<Peak>,
    cov_seeds: Seq<Seed>,
    target: Peak,
    idx: int,
)
    requires
        0 <= idx <= cov_blocks.len(),
        cov_blocks.len() == cov_seeds.len(),
        peak_valid(target),
        forall|j: int| 0 <= j < idx ==> peak_end_excl(cov_blocks[j]) <= target.start as nat,
    ensures
        spec_derive_from_cover(cov_blocks, cov_seeds, target)
            == spec_derive_from_cover(cov_blocks.skip(idx), cov_seeds.skip(idx), target),
    decreases idx,
{
    if idx == 0 {
        assert(cov_blocks.skip(0) =~= cov_blocks);
        assert(cov_seeds.skip(0) =~= cov_seeds);
    } else {
        let anc = cov_blocks[0];
        pow2_pos(target.height as nat);
        assert(peak_end_excl(anc) <= target.start as nat);
        assert(!peak_subset(target, anc));
        assert forall|j: int| 0 <= j < idx - 1 implies
            peak_end_excl(cov_blocks.skip(1)[j]) <= target.start as nat by {
            assert(cov_blocks.skip(1)[j] == cov_blocks[j + 1]);
        };
        spec_derive_from_cover_skip(cov_blocks.skip(1), cov_seeds.skip(1), target, idx - 1);
        assert(cov_blocks.skip(1).skip(idx - 1) =~= cov_blocks.skip(idx));
        assert(cov_seeds.skip(1).skip(idx - 1) =~= cov_seeds.skip(idx));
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
