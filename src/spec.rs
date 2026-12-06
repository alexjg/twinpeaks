//! Pure Verus mathematical specification of Twin Peaks (§5 Stateless Verification)
//! exported for downstream verified crates such as `stockfoil`.
use crate::block::{
    Block, block_subset, pow2, spec_cover, spec_peaks, spec_step_block, spec_tree_height,
};
use crate::domain::{Domain, spec_hash_leaf, spec_hash_sign, spec_hash_unwritten};
use crate::ggm::{spec_derive_subseed, spec_stream_block_salts};
use crate::merkle::spec_feed_blocks;
use crate::proof::{PeakProof, SeedMode, spec_leaf_span, spec_tree_bounds};
use crate::trusted::ed25519_boundary::{valid_public_key, valid_signature};
use crate::types::{Digest, NodeHash, PublicKey, Seed, SequenceId, Signature};
use vstd::prelude::*;

verus! {

/// Implementation-independent mathematical representation of a `PeakProof` with resolved digests.
///
/// Every entry of the concrete proof must have resolved to a digest to form this value: a proof
/// with an unresolved entry has no `AbstractPeakProof` and is never accepted (see
/// [`spec_verify_resolved`]).
pub struct AbstractPeakProof {
    pub author: PublicKey,
    pub seq_id: SequenceId,
    pub height: u8,
    pub unwritten: u64,
    pub pad: Option<Seed>,
    pub first_hidden: bool,
    pub run_lengths: Seq<u64>,
    pub seed_mode: SeedMode,
    pub seeds: Seq<Seed>,
    pub hashes: Seq<NodeHash>,
    pub digests: Seq<Digest>,
    pub signature: Signature,
}

/// Project a concrete `PeakProof<R>` and its resolved `digests` into an `AbstractPeakProof`.
pub open spec fn abstract_peak_proof<R>(
    proof: &PeakProof<R>,
    digests: Seq<Digest>,
) -> AbstractPeakProof {
    AbstractPeakProof {
        author: proof.author,
        seq_id: proof.seq_id,
        height: proof.height,
        unwritten: proof.unwritten,
        pad: proof.pad,
        first_hidden: proof.first_hidden,
        run_lengths: proof.run_lengths@,
        seed_mode: proof.seed_mode,
        seeds: proof.seeds@,
        hashes: proof.hashes@,
        digests,
        signature: proof.signature,
    }
}

pub open spec fn spec_sum_runs(run_lengths: Seq<u64>) -> nat
    decreases run_lengths.len(),
{
    if run_lengths.len() == 0 {
        0
    } else {
        (run_lengths[0] as nat) + spec_sum_runs(run_lengths.skip(1))
    }
}

pub open spec fn spec_revealed_total(is_hidden: bool, run_lengths: Seq<u64>) -> nat
    decreases run_lengths.len(),
{
    if run_lengths.len() == 0 {
        0
    } else {
        let cur: nat = if is_hidden { 0 } else { run_lengths[0] as nat };
        cur + spec_revealed_total(!is_hidden, run_lengths.skip(1))
    }
}

/// The revealed `(leaf_index, entry)` pairs of the runs `run_lengths` laid out from leaf `pos`,
/// in ascending leaf order.
///
/// The first run is hidden iff `is_hidden` and kinds alternate. The leaves of each revealed run
/// are paired in order with the next unconsumed elements of `entries` (§5 step 5).
pub open spec fn spec_revealed_pairs<R>(
    pos: nat,
    is_hidden: bool,
    run_lengths: Seq<u64>,
    entries: Seq<R>,
) -> Seq<(u64, R)>
    decreases run_lengths.len(),
{
    if run_lengths.len() == 0 {
        Seq::empty()
    } else {
        let c = run_lengths[0] as nat;
        if is_hidden {
            spec_revealed_pairs(pos + c, !is_hidden, run_lengths.skip(1), entries)
        } else {
            Seq::new(c, |i: int| ((pos + i) as u64, entries[i]))
                + spec_revealed_pairs(pos + c, !is_hidden, run_lengths.skip(1), entries.skip(c as int))
        }
    }
}

/// The revealed `(leaf_index, entry)` pairs of `proof`, in ascending leaf order.
pub open spec fn spec_proof_revealed_pairs<R>(proof: &PeakProof<R>) -> Seq<(u64, R)> {
    spec_revealed_pairs(0, proof.first_hidden, proof.run_lengths@, proof.entries@)
}

/// The blocks of `cover(x, c)` of every revealed run `[x, x + c)` of the runs `run_lengths` laid
/// out from leaf `pos` (first run hidden iff `is_hidden`), in order: the blocks that consume one
/// seed each under `SeedMode::Revealed` (§5 step 4).
pub open spec fn spec_revealed_blocks(pos: nat, is_hidden: bool, run_lengths: Seq<u64>) -> Seq<Block>
    decreases run_lengths.len(),
{
    if run_lengths.len() == 0 {
        Seq::empty()
    } else {
        let c = run_lengths[0] as nat;
        let cur: Seq<Block> = if is_hidden { Seq::empty() } else { spec_cover(pos, c) };
        cur + spec_revealed_blocks(pos + c, !is_hidden, run_lengths.skip(1))
    }
}

/// Steps 1–4 of §5 Stateless Verification (public key, tree bounds, minimal height and padding
/// pad, run lengths, seed mode).
pub open spec fn spec_header_valid(proof: AbstractPeakProof) -> bool {
    &&& valid_public_key(proof.author.0)
    &&& spec_tree_bounds(proof.height, proof.unwritten)
    &&& proof.height as nat == spec_tree_height(spec_leaf_span(proof.height, proof.unwritten))
    &&& (proof.pad is Some <==> proof.unwritten > 0)
    &&& ({
        let n = spec_leaf_span(proof.height, proof.unwritten);
        &&& proof.run_lengths.len() >= 1
        &&& (forall|i: int| 0 <= i < proof.run_lengths.len() ==> proof.run_lengths[i] >= 1)
        &&& spec_sum_runs(proof.run_lengths) == n
        &&& proof.digests.len() >= 1
        &&& proof.digests.len() == spec_revealed_total(proof.first_hidden, proof.run_lengths)
        &&& match proof.seed_mode {
            SeedMode::Revealed => true,
            SeedMode::Prefix => proof.seeds.len() == spec_peaks(n).len(),
            SeedMode::LooseStep => {
                &&& proof.seeds.len() == 1
                &&& proof.digests.len() == 1
                &&& if n == 1 {
                    !proof.first_hidden
                        && proof.run_lengths.len() == 1
                        && proof.run_lengths[0] == 1u64
                        && proof.hashes.len() == 0
                } else {
                    proof.first_hidden
                        && proof.run_lengths.len() == 2
                        && proof.run_lengths[0] as nat == n - 1
                        && proof.run_lengths[1] == 1u64
                }
            }
        }
    })
}

/// Derive `seed(target)` from a sequence of disjoint covering `(block, seed)` pairs.
pub open spec fn spec_derive_from_cover(
    seq_id: SequenceId,
    cover_blocks: Seq<Block>,
    cover_seeds: Seq<Seed>,
    target: Block,
) -> Option<Seed>
    decreases cover_blocks.len(),
{
    if cover_blocks.len() == 0 || cover_seeds.len() == 0 {
        None
    } else {
        let anc = cover_blocks[0];
        if target.height <= anc.height && block_subset(target, anc) {
            Some(spec_derive_subseed(
                seq_id,
                anc.height as nat,
                anc.start as nat,
                cover_seeds[0],
                target.height as nat,
                target.start as nat,
            ))
        } else {
            spec_derive_from_cover(seq_id, cover_blocks.skip(1), cover_seeds.skip(1), target)
        }
    }
}

/// The covering `(blocks, seeds)` pair used when deriving revealed salts under `Prefix` or `LooseStep`.
pub open spec fn spec_covering_seeds(proof: AbstractPeakProof) -> Option<(Seq<Block>, Seq<Seed>)> {
    let n = spec_leaf_span(proof.height, proof.unwritten);
    match proof.seed_mode {
        SeedMode::Revealed => None,
        SeedMode::Prefix => Some((spec_peaks(n), proof.seeds)),
        SeedMode::LooseStep => Some((seq![spec_step_block(n)], proof.seeds)),
    }
}

/// Stream leaf salts across a sequence of aligned cover blocks (either derived from `covering_seeds`
/// or consumed sequentially from `seeds`).
pub open spec fn spec_block_salts_for_cover(
    seq_id: SequenceId,
    covering_seeds: Option<(Seq<Block>, Seq<Seed>)>,
    blocks: Seq<Block>,
    seeds: Seq<Seed>,
) -> Option<(Seq<Seed>, Seq<Seed>)>
    decreases blocks.len(),
{
    if blocks.len() == 0 {
        Some((Seq::empty(), seeds))
    } else {
        let b = blocks[0];
        match covering_seeds {
            Some((cov_blocks, cov_seeds)) => {
                match spec_derive_from_cover(seq_id, cov_blocks, cov_seeds, b) {
                    None => None,
                    Some(s_b) => match spec_block_salts_for_cover(seq_id, covering_seeds, blocks.skip(1), seeds) {
                        None => None,
                        Some((tail_salts, rem_seeds)) => Some((
                            spec_stream_block_salts(seq_id, b.height as nat, b.start as nat, s_b) + tail_salts,
                            rem_seeds,
                        )),
                    },
                }
            }
            None => {
                if seeds.len() == 0 {
                    None
                } else {
                    let s_b = seeds[0];
                    match spec_block_salts_for_cover(seq_id, covering_seeds, blocks.skip(1), seeds.skip(1)) {
                        None => None,
                        Some((tail_salts, rem_seeds)) => Some((
                            spec_stream_block_salts(seq_id, b.height as nat, b.start as nat, s_b) + tail_salts,
                            rem_seeds,
                        )),
                    }
                }
            }
        }
    }
}

/// Pair `digests` with `salts` into height-0 leaf `(0, H(0, i))` blocks of the sequence `seq_id`.
pub open spec fn spec_leaf_blocks(
    seq_id: SequenceId,
    digests: Seq<Digest>,
    salts: Seq<Seed>,
) -> Seq<(u8, NodeHash)>
    recommends digests.len() == salts.len(),
{
    Seq::new(digests.len(), |i: int| (0u8, spec_hash_leaf(digests[i], salts[i], seq_id)))
}

/// Pair hidden cover `blocks` with consumed `hashes` into `(h, x)` blocks.
pub open spec fn spec_hidden_blocks(blocks: Seq<Block>, hashes: Seq<NodeHash>) -> Seq<(u8, NodeHash)>
    recommends blocks.len() == hashes.len(),
{
    Seq::new(blocks.len(), |i: int| (blocks[i].height, hashes[i]))
}

/// Pair unwritten cover `blocks` with their blinded padding hashes `U(pad, h, p)` (empty when
/// `pad` is `None`).
pub open spec fn spec_unwritten_blocks(pad: Option<Seed>, blocks: Seq<Block>) -> Seq<(u8, NodeHash)> {
    match pad {
        Some(p) => Seq::new(
            blocks.len(),
            |i: int| (blocks[i].height, spec_hash_unwritten(p, blocks[i].height, blocks[i].start)),
        ),
        None => Seq::empty(),
    }
}

/// §5 Step 5 left-to-right run parsing over `[0, n)`, returning `(blocks, rem_seeds, rem_hashes, rem_digests)`.
pub open spec fn spec_parse_runs(
    seq_id: SequenceId,
    covering_seeds: Option<(Seq<Block>, Seq<Seed>)>,
    pos: nat,
    is_hidden: bool,
    run_lengths: Seq<u64>,
    seeds: Seq<Seed>,
    hashes: Seq<NodeHash>,
    digests: Seq<Digest>,
) -> Option<(Seq<(u8, NodeHash)>, Seq<Seed>, Seq<NodeHash>, Seq<Digest>)>
    decreases run_lengths.len(),
{
    if run_lengths.len() == 0 {
        Some((Seq::empty(), seeds, hashes, digests))
    } else {
        let c = run_lengths[0] as nat;
        let bs = spec_cover(pos, c);
        if is_hidden {
            if hashes.len() < bs.len() {
                None
            } else {
                let cur_blocks = spec_hidden_blocks(bs, hashes.take(bs.len() as int));
                match spec_parse_runs(
                    seq_id, covering_seeds, pos + c, !is_hidden,
                    run_lengths.skip(1), seeds, hashes.skip(bs.len() as int), digests,
                ) {
                    None => None,
                    Some((tail_blocks, rs, rh, rd)) => Some((cur_blocks + tail_blocks, rs, rh, rd)),
                }
            }
        } else {
            match spec_block_salts_for_cover(seq_id, covering_seeds, bs, seeds) {
                None => None,
                Some((salts, rem_seeds)) => {
                    if digests.len() < c || salts.len() != c {
                        None
                    } else {
                        let cur_blocks = spec_leaf_blocks(seq_id, digests.take(c as int), salts);
                        match spec_parse_runs(
                            seq_id, covering_seeds, pos + c, !is_hidden,
                            run_lengths.skip(1), rem_seeds, hashes, digests.skip(c as int),
                        ) {
                            None => None,
                            Some((tail_blocks, rs, rh, rd)) => Some((cur_blocks + tail_blocks, rs, rh, rd)),
                        }
                    }
                }
            }
        }
    }
}

/// Exact §5 Stateless Verification returning `Some(root)` iff the proof is valid under `domain`.
pub open spec fn spec_verify_proof(domain: Domain, proof: AbstractPeakProof) -> Option<NodeHash> {
    if !spec_header_valid(proof) {
        None
    } else {
        let n = spec_leaf_span(proof.height, proof.unwritten);
        let covering_seeds = spec_covering_seeds(proof);
        let init_seeds: Seq<Seed> = match proof.seed_mode {
            SeedMode::Revealed => proof.seeds,
            SeedMode::Prefix | SeedMode::LooseStep => Seq::empty(),
        };
        match spec_parse_runs(
            proof.seq_id,
            covering_seeds,
            0,
            proof.first_hidden,
            proof.run_lengths,
            init_seeds,
            proof.hashes,
            proof.digests,
        ) {
            None => None,
            Some((blocks, rs, rh, rd)) => {
                if rs.len() != 0 || rh.len() != 0 || rd.len() != 0 {
                    None
                } else {
                    let uw_blocks = spec_unwritten_blocks(proof.pad, spec_cover(n, proof.unwritten as nat));
                    let final_stack = spec_feed_blocks(Seq::empty(), blocks + uw_blocks);
                    if final_stack.len() == 1 && final_stack[0].0 == proof.height {
                        let root = final_stack[0].1;
                        let msg = spec_hash_sign(domain, root, proof.seq_id, proof.height);
                        if valid_signature(proof.author.0, msg@, proof.signature.0) {
                            Some(root)
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                }
            }
        }
    }
}

/// §5 acceptance of a concrete `proof` given the result of resolving its entries
/// (`crate::verify::resolved_digests`): `None`, meaning some entry did not resolve to a digest, is
/// never accepted; otherwise this is [`spec_verify_proof`] over the resolved digests.
pub open spec fn spec_verify_resolved<R>(
    domain: Domain,
    proof: &PeakProof<R>,
    digests: Option<Seq<Digest>>,
) -> Option<NodeHash> {
    match digests {
        Some(ds) => spec_verify_proof(domain, abstract_peak_proof(proof, ds)),
        None => None,
    }
}

/// Boolean §5 acceptance predicate exported for downstream specifications (e.g. `stockfoil`).
pub open spec fn peak_proof_accepted(domain: Domain, proof: AbstractPeakProof) -> bool {
    spec_verify_proof(domain, proof) is Some
}

} // verus!
