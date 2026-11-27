//! Standalone mathematical specification of Twin Peaks stateless verification (§2–§5).
//!
//! Exported via `twinpeaks.vir` so downstream crates (such as `stockfoil`) can state
//! implementation-independent authentication contracts against `twinpeaks::spec::*`.
use crate::block::{Peak, peak_valid, pow2, spec_cover};
use crate::domain::{Domain, spec_hash_leaf, spec_hash_sign};
use crate::ggm::{spec_derive_subseed, spec_stream_block_salts};
use crate::merkle::spec_feed_blocks;
use crate::proof::PeakProof;
use crate::trusted::ed25519_boundary::{valid_public_key, valid_signature};
use crate::types::{Digest, NodeHash, PublicKey, Seed, SequenceId, Signature};
use vstd::prelude::*;

verus! {

/// Implementation-independent mathematical representation of a `PeakProof` with resolved digests.
pub struct AbstractPeakProof {
    pub author: PublicKey,
    pub seq_id: SequenceId,
    pub height: u8,
    pub start: u64,
    pub first_hidden: bool,
    pub run_lengths: Seq<u64>,
    pub wide_seeds: bool,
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
        start: proof.start,
        first_hidden: proof.first_hidden,
        run_lengths: proof.run_lengths@,
        wide_seeds: proof.wide_seeds,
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

/// Steps 1–4 of §5 Stateless Verification (public key, peak bounds, run lengths, wide_seeds).
pub open spec fn spec_header_valid(proof: AbstractPeakProof) -> bool {
    &&& valid_public_key(proof.author.0)
    &&& peak_valid(Peak { height: proof.height, start: proof.start })
    &&& proof.run_lengths.len() >= 1
    &&& (forall|i: int| 0 <= i < proof.run_lengths.len() ==> proof.run_lengths[i] >= 1)
    &&& spec_sum_runs(proof.run_lengths) == pow2(proof.height as nat)
    &&& proof.digests.len() >= 1
    &&& proof.digests.len() == spec_revealed_total(proof.first_hidden, proof.run_lengths)
    &&& (proof.wide_seeds ==> proof.seeds.len() == 1)
}

/// Stream leaf salts across a sequence of aligned cover blocks (either derived from `wide_root`
/// or consumed from `seeds`).
pub open spec fn spec_block_salts_for_cover(
    m_height: nat,
    m_start: nat,
    wide_root: Option<Seed>,
    blocks: Seq<Peak>,
    seeds: Seq<Seed>,
) -> Option<(Seq<Seed>, Seq<Seed>)>
    decreases blocks.len(),
{
    if blocks.len() == 0 {
        Some((Seq::empty(), seeds))
    } else {
        let b = blocks[0];
        match wide_root {
            Some(s_root) => {
                let s_b = spec_derive_subseed(m_height, m_start, s_root, b.height as nat, b.start as nat);
                match spec_block_salts_for_cover(m_height, m_start, wide_root, blocks.skip(1), seeds) {
                    None => None,
                    Some((tail_salts, rem_seeds)) => Some((
                        spec_stream_block_salts(b.height as nat, b.start as nat, s_b) + tail_salts,
                        rem_seeds,
                    )),
                }
            }
            None => {
                if seeds.len() == 0 {
                    None
                } else {
                    let s_b = seeds[0];
                    match spec_block_salts_for_cover(m_height, m_start, wide_root, blocks.skip(1), seeds.skip(1)) {
                        None => None,
                        Some((tail_salts, rem_seeds)) => Some((
                            spec_stream_block_salts(b.height as nat, b.start as nat, s_b) + tail_salts,
                            rem_seeds,
                        )),
                    }
                }
            }
        }
    }
}

/// Pair `digests` with `salts` into height-0 leaf `(0, H(0, i))` blocks.
pub open spec fn spec_leaf_blocks(digests: Seq<Digest>, salts: Seq<Seed>) -> Seq<(u8, NodeHash)>
    recommends digests.len() == salts.len(),
{
    Seq::new(digests.len(), |i: int| (0u8, spec_hash_leaf(digests[i], salts[i])))
}

/// Pair hidden cover `blocks` with consumed `hashes` into `(h, x)` blocks.
pub open spec fn spec_hidden_blocks(blocks: Seq<Peak>, hashes: Seq<NodeHash>) -> Seq<(u8, NodeHash)>
    recommends blocks.len() == hashes.len(),
{
    Seq::new(blocks.len(), |i: int| (blocks[i].height, hashes[i]))
}

/// §5 Step 5 left-to-right run parsing, returning `(blocks, rem_seeds, rem_hashes, rem_digests)`.
pub open spec fn spec_parse_runs(
    m_height: nat,
    m_start: nat,
    wide_root: Option<Seed>,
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
                    m_height, m_start, wide_root, pos + c, !is_hidden,
                    run_lengths.skip(1), seeds, hashes.skip(bs.len() as int), digests,
                ) {
                    None => None,
                    Some((tail_blocks, rs, rh, rd)) => Some((cur_blocks + tail_blocks, rs, rh, rd)),
                }
            }
        } else {
            match spec_block_salts_for_cover(m_height, m_start, wide_root, bs, seeds) {
                None => None,
                Some((salts, rem_seeds)) => {
                    if digests.len() < c || salts.len() != c {
                        None
                    } else {
                        let cur_blocks = spec_leaf_blocks(digests.take(c as int), salts);
                        match spec_parse_runs(
                            m_height, m_start, wide_root, pos + c, !is_hidden,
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
        let wide_root: Option<Seed> = if proof.wide_seeds { Some(proof.seeds[0]) } else { None };
        let init_seeds: Seq<Seed> = if proof.wide_seeds { Seq::empty() } else { proof.seeds };
        match spec_parse_runs(
            proof.height as nat,
            proof.start as nat,
            wide_root,
            proof.start as nat,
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
                    let final_stack = spec_feed_blocks(Seq::empty(), blocks);
                    if final_stack.len() == 1 && final_stack[0].0 == proof.height {
                        let root = final_stack[0].1;
                        let msg = spec_hash_sign(domain, root, proof.seq_id, proof.height, proof.start);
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

/// Boolean §5 acceptance predicate exported for downstream specifications (e.g. `stockfoil`).
pub open spec fn peak_proof_accepted(domain: Domain, proof: AbstractPeakProof) -> bool {
    spec_verify_proof(domain, proof) is Some
}

} // verus!
