//! Mathematical specification of single-root log verification.
//!
//! Mirrors `verifyLogDetail` in `lean/TwinPeaks/Impl/Proof.lean`, with two
//! extra canonicality checks: every run is non-empty and every opening has at
//! least one run. Exported via `twinpeaks.vir` so downstream crates can state
//! contracts against it.
use crate::block::{Peak, peak_valid, pow2, spec_cover, spec_peaks};
use crate::domain::{Domain, spec_hash_bag, spec_hash_leaf, spec_hash_sign};
use crate::ggm::spec_stream_block_salts;
use crate::log::{LogProof, PeakOpening, Run};
use crate::merkle::spec_feed_blocks;
use crate::resolve::{DigestResolver, resolved_digests};
use crate::trusted::ed25519_boundary::{valid_public_key, valid_signature};
use crate::types::{Digest, NodeHash, PublicKey, Seed, Signature};
use vstd::prelude::*;

verus! {

/// A peak opening with its entries resolved to digests.
pub struct AbstractOpening {
    pub runs: Seq<Run>,
    pub seeds: Seq<Seed>,
    pub hashes: Seq<NodeHash>,
    pub digests: Seq<Digest>,
}

/// A log proof with every opening's entries resolved to digests.
pub struct AbstractLogProof {
    pub author: PublicKey,
    pub n: u64,
    pub left: Option<NodeHash>,
    pub openings: Seq<AbstractOpening>,
    pub signature: Signature,
}

pub open spec fn abstract_opening<R, Res: DigestResolver<R>>(
    o: PeakOpening<R>,
    resolver: &Res,
) -> AbstractOpening {
    AbstractOpening {
        runs: o.runs@,
        seeds: o.seeds@,
        hashes: o.hashes@,
        digests: resolved_digests(o.entries@, resolver),
    }
}

pub open spec fn abstract_log_proof<R, Res: DigestResolver<R>>(
    proof: &LogProof<R>,
    resolver: &Res,
) -> AbstractLogProof {
    AbstractLogProof {
        author: proof.author,
        n: proof.n,
        left: proof.left,
        openings: proof.openings@.map_values(|o: PeakOpening<R>| abstract_opening(o, resolver)),
        signature: proof.signature,
    }
}

/// Total number of leaves covered by `runs`.
pub open spec fn spec_runs_len(runs: Seq<Run>) -> nat
    decreases runs.len(),
{
    if runs.len() == 0 {
        0
    } else {
        (runs[0].len as nat) + spec_runs_len(runs.skip(1))
    }
}

/// Every run covers at least one leaf.
pub open spec fn spec_runs_nonempty(runs: Seq<Run>) -> bool {
    forall|i: int| 0 <= i < runs.len() ==> runs[i].len >= 1
}

/// Stream the leaf salts of consecutive cover blocks, one seed per block.
/// Returns the salts and the unconsumed seeds.
pub open spec fn spec_cover_salts(
    blocks: Seq<Peak>,
    seeds: Seq<Seed>,
) -> Option<(Seq<Seed>, Seq<Seed>)>
    decreases blocks.len(),
{
    if blocks.len() == 0 {
        Some((Seq::empty(), seeds))
    } else if seeds.len() == 0 {
        None
    } else {
        match spec_cover_salts(blocks.skip(1), seeds.skip(1)) {
            None => None,
            Some((tail, rem)) => Some((
                spec_stream_block_salts(blocks[0].height as nat, blocks[0].start as nat, seeds[0])
                    + tail,
                rem,
            )),
        }
    }
}

/// Height-0 leaf blocks `(0, H(digest ‖ salt))`.
pub open spec fn spec_leaf_blocks(digests: Seq<Digest>, salts: Seq<Seed>) -> Seq<(u8, NodeHash)>
    recommends digests.len() == salts.len(),
{
    Seq::new(digests.len(), |i: int| (0u8, spec_hash_leaf(digests[i], salts[i])))
}

/// Hidden cover blocks paired with their hashes.
pub open spec fn spec_hidden_blocks(blocks: Seq<Peak>, hashes: Seq<NodeHash>) -> Seq<(u8, NodeHash)>
    recommends blocks.len() == hashes.len(),
{
    Seq::new(blocks.len(), |i: int| (blocks[i].height, hashes[i]))
}

/// Parse runs left to right from leaf position `pos`, returning the blocks and
/// the unconsumed seeds, hashes and digests.
pub open spec fn spec_parse_runs(
    pos: nat,
    runs: Seq<Run>,
    seeds: Seq<Seed>,
    hashes: Seq<NodeHash>,
    digests: Seq<Digest>,
) -> Option<(Seq<(u8, NodeHash)>, Seq<Seed>, Seq<NodeHash>, Seq<Digest>)>
    decreases runs.len(),
{
    if runs.len() == 0 {
        Some((Seq::empty(), seeds, hashes, digests))
    } else {
        let c = runs[0].len as nat;
        let bs = spec_cover(pos, c);
        if runs[0].hidden {
            if hashes.len() < bs.len() {
                None
            } else {
                let cur = spec_hidden_blocks(bs, hashes.take(bs.len() as int));
                match spec_parse_runs(
                    pos + c, runs.skip(1), seeds, hashes.skip(bs.len() as int), digests,
                ) {
                    None => None,
                    Some((tail, rs, rh, rd)) => Some((cur + tail, rs, rh, rd)),
                }
            }
        } else {
            match spec_cover_salts(bs, seeds) {
                None => None,
                Some((salts, rem_seeds)) => {
                    if digests.len() < c || salts.len() != c {
                        None
                    } else {
                        let cur = spec_leaf_blocks(digests.take(c as int), salts);
                        match spec_parse_runs(
                            pos + c, runs.skip(1), rem_seeds, hashes, digests.skip(c as int),
                        ) {
                            None => None,
                            Some((tail, rs, rh, rd)) => Some((cur + tail, rs, rh, rd)),
                        }
                    }
                }
            }
        }
    }
}

/// Verify one opening against peak `pk`, returning the peak root.
pub open spec fn spec_verify_opening(pk: Peak, o: AbstractOpening) -> Option<NodeHash> {
    if !(peak_valid(pk) && o.runs.len() >= 1 && spec_runs_nonempty(o.runs)
        && spec_runs_len(o.runs) == pow2(pk.height as nat)) {
        None
    } else {
        match spec_parse_runs(pk.start as nat, o.runs, o.seeds, o.hashes, o.digests) {
            None => None,
            Some((blocks, rs, rh, rd)) => {
                if rs.len() != 0 || rh.len() != 0 || rd.len() != 0 {
                    None
                } else {
                    let st = spec_feed_blocks(Seq::empty(), blocks);
                    if st.len() == 1 && st[0].0 == pk.height {
                        Some(st[0].1)
                    } else {
                        None
                    }
                }
            }
        }
    }
}

/// Every opening verifies against the peak at the same index.
pub open spec fn spec_openings_verify(pks: Seq<Peak>, os: Seq<AbstractOpening>) -> bool {
    &&& pks.len() == os.len()
    &&& forall|i: int| 0 <= i < os.len() ==> (#[trigger] spec_verify_opening(pks[i], os[i])) is Some
}

/// The peak roots of openings that all verify.
pub open spec fn spec_opening_roots(pks: Seq<Peak>, os: Seq<AbstractOpening>) -> Seq<NodeHash> {
    Seq::new(os.len(), |i: int| spec_verify_opening(pks[i], os[i])->Some_0)
}

/// Bag roots oldest first onto `acc`: `H_bag(… H_bag(acc, r₀) …, r_last)`.
pub open spec fn spec_fold_bag(acc: NodeHash, roots: Seq<NodeHash>) -> NodeHash
    decreases roots.len(),
{
    if roots.len() == 0 {
        acc
    } else {
        spec_hash_bag(spec_fold_bag(acc, roots.drop_last()), roots.last())
    }
}

/// Bag peak roots after an optional left fold.
pub open spec fn spec_bag(left: Option<NodeHash>, roots: Seq<NodeHash>) -> Option<NodeHash> {
    match left {
        Some(l) => Some(spec_fold_bag(l, roots)),
        None => if roots.len() == 0 {
            None
        } else {
            Some(spec_fold_bag(roots[0], roots.skip(1)))
        },
    }
}

/// Everything verification checks except the signature: the shape of the
/// proof, every opening against its peak, and the bag. `Some(root)` is the
/// bagged root the signature must cover.
pub open spec fn spec_log_root(p: AbstractLogProof) -> Option<NodeHash> {
    let pks = spec_peaks(p.n as nat);
    if !valid_public_key(p.author.0) || p.openings.len() > pks.len() {
        None
    } else {
        let j = pks.len() - p.openings.len();
        let opened = pks.skip(j);
        if (p.left is Some) != (j > 0)
            || !(exists|i: int| 0 <= i < p.openings.len() && p.openings[i].digests.len() > 0)
            || !spec_openings_verify(opened, p.openings) {
            None
        } else {
            spec_bag(p.left, spec_opening_roots(opened, p.openings))
        }
    }
}

/// Stateless verification under `domain`: `Some(root)` iff the proof is valid.
pub open spec fn spec_verify_log(domain: Domain, p: AbstractLogProof) -> Option<NodeHash> {
    match spec_log_root(p) {
        None => None,
        Some(root) => {
            if valid_signature(p.author.0, spec_hash_sign(domain, root, p.n)@, p.signature.0) {
                Some(root)
            } else {
                None
            }
        }
    }
}

/// Acceptance predicate exported for downstream specifications.
pub open spec fn log_proof_accepted(domain: Domain, p: AbstractLogProof) -> bool {
    spec_verify_log(domain, p) is Some
}

} // verus!
