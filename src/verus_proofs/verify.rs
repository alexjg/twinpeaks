//! Companion Verus lemmas linking `verify_proof` to `spec::spec_verify_proof`.
use crate::block::{
    Block, block_end_excl, block_size, block_subset, block_valid, pow2, pow2_64_eq, pow2_mono,
    pow2_pos, spec_cover, spec_cover_valid_tiling, spec_step_block, valid_tiling,
};
use crate::domain::spec_hash_leaf;
use crate::domain::{Domain, spec_hash_sign};
use crate::ggm::{spec_derive_subseed, spec_stream_block_salts, spec_stream_block_salts_len};
use crate::merkle::{spec_feed_blocks, spec_feed_blocks_append, spec_push_and_merge};
use crate::proof::{SeedMode, spec_leaf_span};
use crate::spec::{
    AbstractPeakProof, spec_block_salts_for_cover, spec_covering_seeds, spec_derive_from_cover,
    spec_header_valid, spec_hidden_blocks, spec_leaf_blocks, spec_parse_runs,
    spec_unwritten_blocks, spec_verify_proof,
};
use crate::trusted::ed25519_boundary::valid_signature;
use crate::types::{Digest, NodeHash, Seed, SequenceId};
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
    seq_id: SequenceId,
    digests: Seq<Digest>,
    salts: Seq<Seed>,
    k: nat,
)
    requires
        digests.len() == salts.len(),
        k <= digests.len(),
    ensures
        spec_leaf_blocks(seq_id, digests, salts)
            =~= spec_leaf_blocks(seq_id, digests.take(k as int), salts.take(k as int))
                + spec_leaf_blocks(seq_id, digests.skip(k as int), salts.skip(k as int)),
{
}

/// Feeding `spec_hidden_blocks(bs, hs)` one block at a time splits cleanly.
pub proof fn spec_hidden_blocks_step(bs: Seq<Block>, hs: Seq<NodeHash>)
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
    seq_id: SequenceId,
    cov_blocks: Seq<Block>,
    cov_seeds: Seq<Seed>,
    target: Block,
    idx: int,
)
    requires
        0 <= idx <= cov_blocks.len(),
        cov_blocks.len() == cov_seeds.len(),
        block_valid(target),
        forall|j: int| 0 <= j < idx ==> block_end_excl(cov_blocks[j]) <= target.start as nat,
    ensures
        spec_derive_from_cover(seq_id, cov_blocks, cov_seeds, target)
            == spec_derive_from_cover(seq_id, cov_blocks.skip(idx), cov_seeds.skip(idx), target),
    decreases idx,
{
    if idx == 0 {
        assert(cov_blocks.skip(0) =~= cov_blocks);
        assert(cov_seeds.skip(0) =~= cov_seeds);
    } else {
        let anc = cov_blocks[0];
        pow2_pos(target.height as nat);
        assert(block_end_excl(anc) <= target.start as nat);
        assert(!block_subset(target, anc));
        assert forall|j: int| 0 <= j < idx - 1 implies
            block_end_excl(cov_blocks.skip(1)[j]) <= target.start as nat by {
            assert(cov_blocks.skip(1)[j] == cov_blocks[j + 1]);
        };
        spec_derive_from_cover_skip(seq_id, cov_blocks.skip(1), cov_seeds.skip(1), target, idx - 1);
        assert(cov_blocks.skip(1).skip(idx - 1) =~= cov_blocks.skip(idx));
        assert(cov_seeds.skip(1).skip(idx - 1) =~= cov_seeds.skip(idx));
    }
}

/// Every block of `valid_tiling(pos, rem, bs)` lies inside `[pos, pos + rem)`.
pub proof fn valid_tiling_bounds(pos: nat, rem: nat, bs: Seq<Block>, i: int)
    requires
        valid_tiling(pos, rem, bs),
        0 <= i < bs.len(),
    ensures
        block_valid(bs[i]),
        pos <= bs[i].start as nat,
        (bs[i].start as nat) + block_size(bs[i]) <= pos + rem,
    decreases bs.len(),
{
    if i == 0 {
    } else {
        let b0 = bs[0];
        let sz0 = block_size(b0);
        valid_tiling_bounds(pos + sz0, (rem - sz0) as nat, bs.skip(1), i - 1);
        assert(bs.skip(1)[i - 1] == bs[i]);
    }
}


/// The specification accepts `proof` under `domain` (opaque, to keep the verifier's loop small).
#[verifier::opaque]
pub open spec fn spec_accepts(domain: Domain, proof: AbstractPeakProof) -> bool {
    spec_verify_proof(domain, proof) is Some
}

/// The parse of an accepted proof (§5 step 5 over its runs from `0`).
pub open spec fn spec_accepted_parse(proof: AbstractPeakProof) -> Option<(Seq<(u8, NodeHash)>, Seq<Seed>, Seq<NodeHash>, Seq<Digest>)> {
    let init_seeds: Seq<Seed> = match proof.seed_mode {
        SeedMode::Revealed => proof.seeds,
        SeedMode::Prefix | SeedMode::LooseStep => Seq::empty(),
    };
    spec_parse_runs(proof.seq_id, spec_covering_seeds(proof), 0, proof.first_hidden, proof.run_lengths,
        init_seeds, proof.hashes, proof.digests)
}

/// What the specification's acceptance of `proof` consists of: a valid header, a parse that
/// consumes every seed, hash and digest, a fold to one frame at the proof's height, and a valid
/// signature over that frame's root.
pub proof fn lemma_accepted_parts(domain: Domain, proof: AbstractPeakProof)
    requires
        spec_verify_proof(domain, proof) is Some,
    ensures
        spec_header_valid(proof),
        match spec_accepted_parse(proof) {
            Some((blocks, rs, rh, rd)) => {
                let n = spec_leaf_span(proof.height, proof.unwritten);
                let fs = spec_feed_blocks(Seq::empty(), blocks
                    + spec_unwritten_blocks(proof.pad, spec_cover(n, proof.unwritten as nat)));
                &&& rs.len() == 0
                &&& rh.len() == 0
                &&& rd.len() == 0
                &&& fs.len() == 1
                &&& fs[0].0 == proof.height
                &&& valid_signature(proof.author.0, spec_hash_sign(domain, fs[0].1, proof.seq_id, proof.height)@,
                    proof.signature.0)
            },
            None => false,
        },
{
}

/// One step of §5 step 5: a parse that succeeds has the hashes for a leading hidden run, and for
/// a leading revealed run its block salts and its digests.
pub proof fn lemma_parse_head(
    seq_id: SequenceId,
    cov: Option<(Seq<Block>, Seq<Seed>)>,
    pos: nat,
    is_hidden: bool,
    runs: Seq<u64>,
    seeds: Seq<Seed>,
    hashes: Seq<NodeHash>,
    digests: Seq<Digest>,
)
    requires
        runs.len() > 0,
        spec_parse_runs(seq_id, cov, pos, is_hidden, runs, seeds, hashes, digests) is Some,
    ensures
        is_hidden ==> hashes.len() >= spec_cover(pos, runs[0] as nat).len(),
        !is_hidden ==> spec_block_salts_for_cover(seq_id, cov, spec_cover(pos, runs[0] as nat), seeds) is Some
            && digests.len() >= runs[0] as nat,
{
}


/// One run of §5 step 5: the blocks it feeds and what it leaves of the seeds, hashes and digests.
pub open spec fn spec_run_step(
    seq_id: SequenceId,
    cov: Option<(Seq<Block>, Seq<Seed>)>,
    pos: nat,
    c: nat,
    is_hidden: bool,
    seeds: Seq<Seed>,
    hashes: Seq<NodeHash>,
    digests: Seq<Digest>,
) -> Option<(Seq<(u8, NodeHash)>, Seq<Seed>, Seq<NodeHash>, Seq<Digest>)> {
    let bs = spec_cover(pos, c);
    if is_hidden {
        if hashes.len() < bs.len() {
            None
        } else {
            Some((spec_hidden_blocks(bs, hashes.take(bs.len() as int)), seeds, hashes.skip(bs.len() as int), digests))
        }
    } else {
        match spec_block_salts_for_cover(seq_id, cov, bs, seeds) {
            None => None,
            Some((salts, rem)) => {
                if digests.len() < c || salts.len() != c {
                    None
                } else {
                    Some((spec_leaf_blocks(seq_id, digests.take(c as int), salts), rem, hashes, digests.skip(c as int)))
                }
            },
        }
    }
}

/// §5 step 5 is its first run followed by the rest.
pub proof fn lemma_parse_step(
    seq_id: SequenceId,
    cov: Option<(Seq<Block>, Seq<Seed>)>,
    pos: nat,
    is_hidden: bool,
    runs: Seq<u64>,
    seeds: Seq<Seed>,
    hashes: Seq<NodeHash>,
    digests: Seq<Digest>,
)
    requires
        runs.len() > 0,
    ensures
        spec_parse_runs(seq_id, cov, pos, is_hidden, runs, seeds, hashes, digests)
            == match spec_run_step(seq_id, cov, pos, runs[0] as nat, is_hidden, seeds, hashes, digests) {
                None => None,
                Some((cur, s1, h1, d1)) => match spec_parse_runs(seq_id, cov, pos + runs[0] as nat, !is_hidden, runs.skip(1), s1, h1, d1) {
                    None => None,
                    Some((t, rs, rh, rd)) => Some((cur + t, rs, rh, rd)),
                },
            },
{
}


/// The one-leaf revealed run `[q, q + 1)` of §5 step 5, parsed with the covering seed `s0` of the
/// block `step` and no sequential seeds (a loose proof), or with no covering seeds and the one
/// sequential seed `salt`, the salt of leaf `q` derived from `s0` (its fallback form): when the
/// first succeeds, so does the second, feeding the same block, leaving the same hashes and digests,
/// and leaving no seed.
proof fn lemma_fallback_leaf_run(
    seq_id: SequenceId,
    step: Block,
    s0: Seed,
    q: nat,
    hashes: Seq<NodeHash>,
    digests: Seq<Digest>,
)
    requires
        q < pow2(64),
        spec_run_step(seq_id, Some((seq![step], seq![s0])), q, 1, false, Seq::empty(), hashes, digests) is Some,
    ensures ({
        let salt = spec_derive_subseed(seq_id, step.height as nat, step.start as nat, s0, 0, q);
        let a = spec_run_step(seq_id, Some((seq![step], seq![s0])), q, 1, false, Seq::empty(), hashes, digests)->Some_0;
        let b = spec_run_step(seq_id, None, q, 1, false, seq![salt], hashes, digests);
        &&& b is Some
        &&& b->Some_0.0 == a.0
        &&& a.1.len() == 0
        &&& b->Some_0.1.len() == 0
        &&& b->Some_0.2 == a.2
        &&& b->Some_0.3 == a.3
    }),
{
    let salt = spec_derive_subseed(seq_id, step.height as nat, step.start as nat, s0, 0, q);
    let bs = spec_cover(q, 1);
    pow2_64_eq();
    let leaf = Block { height: 0, start: q as u64 };
    assert(leaf.start as nat == q);
    assert(spec_cover(q + 1, 0) =~= Seq::<Block>::empty());
    assert(bs =~= seq![leaf]);
    assert(bs.skip(1) =~= Seq::<Block>::empty());
    let cov = Some((seq![step], seq![s0]));
    // The loose parse derives the leaf's block seed from `step`, which must contain the leaf.
    assert(spec_derive_from_cover(seq_id, seq![step], seq![s0], leaf) is Some);
    assert(seq![step].skip(1) =~= Seq::<Block>::empty());
    assert(seq![step][0] == step && seq![s0][0] == s0);
    assert(spec_derive_from_cover(seq_id, seq![step].skip(1), seq![s0].skip(1), leaf) is None);
    assert(leaf.height <= step.height && block_subset(leaf, step));
    assert(spec_derive_from_cover(seq_id, seq![step], seq![s0], leaf) == Some(salt));
    assert(spec_block_salts_for_cover(seq_id, cov, bs.skip(1), Seq::empty())
        == Some((Seq::<Seed>::empty(), Seq::<Seed>::empty())));
    assert(spec_block_salts_for_cover(seq_id, None, bs.skip(1), seq![salt].skip(1))
        == Some((Seq::<Seed>::empty(), seq![salt].skip(1))));
}

/// A loose proof and its fallback form (`convert_loose_to_fallback`: the same proof in
/// `SeedMode::Revealed` with the one seed `salt[s - 1]`, derived from the step seed) feed the same
/// blocks to the fold, so the specification accepts the fallback whenever it accepts the loose
/// proof, with the same root.
pub proof fn lemma_fallback_accepted(domain: Domain, p: AbstractPeakProof, f: AbstractPeakProof)
    requires
        spec_verify_proof(domain, p) is Some,
        p.seed_mode == SeedMode::LooseStep,
        f.author == p.author,
        f.seq_id == p.seq_id,
        f.height == p.height,
        f.unwritten == p.unwritten,
        f.pad == p.pad,
        f.first_hidden == p.first_hidden,
        f.run_lengths == p.run_lengths,
        f.seed_mode == SeedMode::Revealed,
        f.seeds == seq![({
            let n = spec_leaf_span(p.height, p.unwritten);
            let sb = spec_step_block(n);
            spec_derive_subseed(p.seq_id, sb.height as nat, sb.start as nat, p.seeds[0], 0, (n - 1) as nat)
        })],
        f.hashes == p.hashes,
        f.digests == p.digests,
        f.signature == p.signature,
    ensures
        spec_verify_proof(domain, f) == spec_verify_proof(domain, p),
{
    lemma_accepted_parts(domain, p);
    let n = spec_leaf_span(p.height, p.unwritten);
    let sb = spec_step_block(n);
    let s0 = p.seeds[0];
    let id = p.seq_id;
    let runs = p.run_lengths;
    let cov = Some((seq![sb], seq![s0]));
    assert(p.seeds =~= seq![s0]);
    assert(spec_covering_seeds(p) == cov);
    let none: Seq<Seed> = Seq::empty();
    pow2_mono(p.height as nat, 64);
    lemma_parse_step(id, cov, 0, p.first_hidden, runs, none, p.hashes, p.digests);
    lemma_parse_step(id, None, 0, f.first_hidden, runs, f.seeds, f.hashes, f.digests);
    if n == 1 {
        lemma_fallback_leaf_run(id, sb, s0, 0, p.hashes, p.digests);
        assert(runs.skip(1).len() == 0);
    } else {
        let h1 = p.hashes.skip(spec_cover(0, (n - 1) as nat).len() as int);
        let r1 = runs.skip(1);
        assert(r1[0] == 1u64);
        lemma_parse_step(id, cov, (n - 1) as nat, false, r1, none, h1, p.digests);
        lemma_parse_step(id, None, (n - 1) as nat, false, r1, f.seeds, h1, p.digests);
        lemma_fallback_leaf_run(id, sb, s0, (n - 1) as nat, h1, p.digests);
        assert(r1.skip(1).len() == 0);
    }
    assert(spec_header_valid(f));
}

/// The specification accepts a proof with a valid header, a parse that consumes everything, a
/// fold to one frame at its height with root `root`, and a valid signature over `root`.
pub proof fn lemma_accept_from_parts(domain: Domain, proof: AbstractPeakProof, blocks: Seq<(u8, NodeHash)>, root: NodeHash)
    requires
        spec_header_valid(proof),
        spec_accepted_parse(proof) == Some((blocks, Seq::<Seed>::empty(), Seq::<NodeHash>::empty(), Seq::<Digest>::empty())),
        spec_feed_blocks(Seq::empty(), blocks + spec_unwritten_blocks(proof.pad,
            spec_cover(spec_leaf_span(proof.height, proof.unwritten), proof.unwritten as nat)))
            == seq![(proof.height, root)],
        valid_signature(proof.author.0, spec_hash_sign(domain, root, proof.seq_id, proof.height)@, proof.signature.0),
    ensures
        spec_verify_proof(domain, proof) == Some(root),
{
}

} // verus!
