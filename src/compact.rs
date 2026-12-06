//! Reuniting boundary slices into a full-tree proof ([`reunite_proof`], specification §8.2).
//!
//! When an author's sequence is split across several bundles with boundary slices
//! ([`slice_proof`](crate::slice_proof)), each slice keeps [`SeedMode::Prefix`] (the prefix
//! seeds), the pad and the original root [`Signature`](crate::Signature). Once a third party
//! has collected all `n = 2^height - unwritten` leaf entries of that tree from the fragments,
//! [`reunite_proof`] rebuilds the full-tree proof (`hashes = []`) without the author's private
//! key or [`RootSeed`](crate::RootSeed), and verifies it with [`verify_proof`] before returning.
//!
//! # Examples
//!
//! ```
//! use ed25519_dalek::{Signer, SigningKey};
//! use twinpeaks::compact::reunite_proof;
//! use twinpeaks::{
//!     Digest, Domain, IdentityResolver, PublicKey, RootSeed, Signature, Writer, slice_proof_with,
//!     verify_proof,
//! };
//!
//! let sk = SigningKey::from_bytes(&[31u8; 32]);
//! let author = PublicKey(sk.verifying_key().to_bytes());
//! let domain = Domain::from_context(b"compact-demo");
//! let mut writer = Writer::new(domain, author, RootSeed::from_bytes([8u8; 16]));
//!
//! let leaves: Vec<Digest> = (0..6u8).map(|i| Digest([i; 32])).collect();
//! for &d in &leaves {
//!     writer.step(&[], d, |m| Signature(sk.sign(m).to_bytes())).unwrap();
//! }
//! // One full-tree proof over the writer's whole session.
//! let full = writer.full_proof().unwrap();
//! let root = verify_proof(&domain, &full, &IdentityResolver).unwrap().root();
//!
//! // Split into two boundary slices, [0, 3) and [3, 6).
//! let left_frag = slice_proof_with(&full, |d| Some(*d), |i, _| i < 3).unwrap();
//! let right_frag = slice_proof_with(&full, |d| Some(*d), |i, _| i >= 3).unwrap();
//! assert!(!left_frag.hashes.is_empty());
//!
//! // Reunite either slice, given all 6 entries, into one proof with no hashes.
//! let mut gathered = left_frag.entries.clone();
//! gathered.extend_from_slice(&right_frag.entries);
//! let (reunited, summary) =
//!     reunite_proof(&domain, &left_frag, gathered, &IdentityResolver).unwrap();
//! assert!(reunited.hashes.is_empty());
//! assert_eq!(summary.root, root);
//! ```
#[cfg(verus_keep_ghost)]
use crate::block::{Block, pow2_u64_shift, spec_peaks, spec_tree_height};
use crate::domain::Domain;
#[cfg(verus_keep_ghost)]
use crate::domain::spec_hash_sign;
#[cfg(verus_keep_ghost)]
use crate::frontier_tracker::verus_proofs::{lemma_tracked_full_verdict, spec_tracked_fold};
#[cfg(verus_keep_ghost)]
use crate::merkle::verus_proofs::spec_node_hash;
use crate::proof::{PeakProof, ProofSummary, SeedMode, tree_leaf_span};
#[cfg(verus_keep_ghost)]
use crate::proof::{spec_leaf_span, spec_tree_bounds};
#[cfg(verus_keep_ghost)]
use crate::spec::{AbstractPeakProof, abstract_peak_proof, spec_verify_proof};
#[cfg(verus_keep_ghost)]
use crate::trusted::ed25519_boundary::{valid_public_key, valid_signature};
#[cfg(verus_keep_ghost)]
use crate::types::{Digest, NodeHash};
use crate::types::{Error, Seed};
#[cfg(verus_keep_ghost)]
use crate::verify::verus_proofs::lemma_accepted_parts;
use crate::verify::{DigestResolver, verify_proof};
#[cfg(verus_keep_ghost)]
use crate::verify::{entries_resolve, resolved_digest_seq, resolved_digests};
use alloc::vec::Vec;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// The full-tree proof that [`reunite_proof`] assembles from `source` once the full entries have
/// resolved to `digests`: `source`'s header, pad, seeds and signature, one revealed run over the
/// span `2^height - unwritten`, [`SeedMode::Prefix`] and no hashes.
pub open spec fn spec_reunited<R>(source: &PeakProof<R>, digests: Seq<Digest>) -> AbstractPeakProof {
    AbstractPeakProof {
        author: source.author,
        seq_id: source.seq_id,
        height: source.height,
        unwritten: source.unwritten,
        pad: source.pad,
        first_hidden: false,
        run_lengths: seq![spec_leaf_span(source.height, source.unwritten) as u64],
        seed_mode: SeedMode::Prefix,
        seeds: source.seeds@,
        hashes: Seq::empty(),
        digests,
        signature: source.signature,
    }
}

/// What [`reunite_proof`] needs of `source` besides its signature: [`SeedMode::Prefix`], a public
/// key that decodes, valid tree bounds, the minimal height for its span, a pad exactly when the
/// tree has padding, and one seed per block of `peaks(span)`. Every `Prefix` proof the
/// specification accepts under some domain has it (see `reunite_proof`'s contract).
pub open spec fn spec_reunite_ready<R>(source: &PeakProof<R>) -> bool {
    let n = spec_leaf_span(source.height, source.unwritten);
    &&& source.seed_mode == SeedMode::Prefix
    &&& valid_public_key(source.author.0)
    &&& spec_tree_bounds(source.height, source.unwritten)
    &&& source.height as nat == spec_tree_height(n)
    &&& (source.pad is Some <==> source.unwritten > 0)
    &&& source.seeds@.len() == spec_peaks(n).len()
}

/// The Merkle root of the full tree over `digests` with `source`'s geometry: each digest salted
/// with the salt of its leaf derived from `source`'s prefix seeds, followed by the padding blinded
/// by `source`'s pad. [`reunite_proof`] returns `Ok` on a ready source exactly when the signature
/// is valid for this root.
pub open spec fn spec_reunited_root<R>(source: &PeakProof<R>, digests: Seq<Digest>) -> NodeHash {
    spec_node_hash(
        spec_tracked_fold(source.seq_id, source.seeds@, digests, source.pad, source.unwritten as nat),
        Block { height: source.height, start: 0 },
    )
}

/// Reunite a [`SeedMode::Prefix`] proof (typically a boundary slice) into a full-tree
/// [`PeakProof`] once all `n = 2^height - unwritten` leaf entries of the tree are available.
///
/// Runs [`verify_proof`] on the assembled proof before returning, so it never returns an invalid
/// proof, even if `full_entries` are misordered or corrupted. The result keeps the source
/// proof's `height`, `unwritten`, pad and signature.
///
/// Returns the [`ProofSummary`] rather than a [`Verified`](crate::Verified) token,
/// because a token borrows its proof and so cannot be returned beside it. Call [`verify_proof`]
/// on the returned proof if you need a token (for example, for
/// [`Tracker::resume`](crate::Tracker::resume) or
/// [`Tracker::advance_from_proof`](crate::Tracker::advance_from_proof)).
///
/// Verus proves that the result is the full-tree proof over `full_entries` (one revealed run,
/// no hashes) with the source's header, pad, prefix seeds and signature, and that it returns `Ok`
/// exactly when the source is a [`SeedMode::Prefix`] proof, `full_entries` has one entry per leaf
/// of its span, every entry resolves, and the specification accepts that full-tree proof, with
/// the root the specification gives. On a source the specification accepts this narrows to the
/// signature: then `Ok` exactly when the entries resolve and the signature is valid for the Merkle
/// root of the full tree they form, which is the returned root. So the boundary slice of a full
/// proof, reunited with that proof's entries, gives back the full proof with the same root (see
/// `VERIFICATION.md`). Agreeing with the slice's revealed entries is not enough: entries hidden by
/// the slice must be the signed tree's too, or the root differs and the signature fails.
///
/// # Errors
///
/// - [`Error::NotPrefixProof`] if `source_proof.seed_mode != SeedMode::Prefix`.
/// - [`Error::InvalidGeometry`] if `(source_proof.height, source_proof.unwritten)` violates tree
///   bounds, or (from [`verify_proof`]) `source_proof.height` is not the minimal height for the
///   span.
/// - [`Error::InvalidReunificationLength`] if `full_entries.len() as u64 != n`.
/// - The following, from re-running [`verify_proof`] on the reassembled proof:
///   [`Error::InvalidPublicKey`] if `source_proof.author` does not decode as an Ed25519 point;
///   [`Error::InvalidPad`] if `source_proof.pad` is absent while `unwritten > 0` or present while
///   `unwritten == 0`; [`Error::InvalidSeeds`] if `source_proof.seeds.len() != popcount(n)`;
///   [`Error::UnresolvedEntry`] if `resolver` returns `None` for an element of `full_entries`; and
///   [`Error::InvalidSignature`] if the signature does not verify under `domain` over the
///   reassembled tree (for example because `full_entries` are wrong or misordered).
///
/// The first three are proved to be returned exactly in their cases (in this order). A source the
/// specification accepts under some domain has a valid key, tree bounds, minimal height, pad and
/// seed count (proved), so with a `Prefix` source and the right number of entries only two
/// outcomes remain besides `Ok`: an entry that does not resolve, or a signature that is not valid
/// for the reassembled root. Verus proves that `Ok` fails exactly then, but not which of the two
/// variants `verify_proof` reports.
#[allow(clippy::vec_init_then_push)]
pub fn reunite_proof<R, Res: DigestResolver<R>>(
    domain: &Domain,
    source_proof: &PeakProof<R>,
    full_entries: Vec<R>,
    resolver: &Res,
) -> (out: Result<(PeakProof<R>, ProofSummary), Error>)
    ensures
        out is Ok ==> ({
            let (p, summary) = out->Ok_0;
            &&& p.author == source_proof.author
            &&& p.seq_id == source_proof.seq_id
            &&& p.height == source_proof.height
            &&& p.unwritten == source_proof.unwritten
            &&& p.pad == source_proof.pad
            &&& p.seed_mode == SeedMode::Prefix
            &&& p.hashes@.len() == 0
            &&& p.entries@ == full_entries@
            &&& match resolved_digests(p.entries@, resolver) {
                Some(digests) => spec_verify_proof(*domain, abstract_peak_proof(&p, digests))
                    == Some(summary.root),
                None => false,
            }
            &&& !p.first_hidden
            &&& p.run_lengths@ == seq![spec_leaf_span(source_proof.height, source_proof.unwritten) as u64]
            &&& p.seeds@ == source_proof.seeds@
            &&& p.signature == source_proof.signature
            &&& forall|digests: Seq<Digest>| #[trigger] abstract_peak_proof(&p, digests)
                == spec_reunited(source_proof, digests)
        }),
        // Exact characterization of success: a `Prefix` source, one entry per leaf of its span,
        // entries that resolve, and the specification's acceptance of the assembled full-tree proof.
        out is Ok <==> ({
            &&& source_proof.seed_mode == SeedMode::Prefix
            &&& full_entries@.len() == spec_leaf_span(source_proof.height, source_proof.unwritten)
            &&& match resolved_digests(full_entries@, resolver) {
                Some(digests) => spec_verify_proof(*domain, spec_reunited(source_proof, digests)) is Some,
                None => false,
            }
        }),
        source_proof.seed_mode != SeedMode::Prefix ==> (out is Err && out->Err_0 == Error::NotPrefixProof),
        source_proof.seed_mode == SeedMode::Prefix && !spec_tree_bounds(source_proof.height, source_proof.unwritten)
            ==> (out is Err && out->Err_0 == Error::InvalidGeometry),
        source_proof.seed_mode == SeedMode::Prefix && spec_tree_bounds(source_proof.height, source_proof.unwritten)
            && full_entries@.len() != spec_leaf_span(source_proof.height, source_proof.unwritten)
            ==> (out is Err && out->Err_0 == Error::InvalidReunificationLength),
        // On a ready source with one entry per leaf, the signature over the root of the full tree
        // the entries form is the only remaining condition.
        spec_reunite_ready(source_proof)
            && full_entries@.len() == spec_leaf_span(source_proof.height, source_proof.unwritten)
            ==> match resolved_digests(full_entries@, resolver) {
                Some(digests) => {
                    let root = spec_reunited_root(source_proof, digests);
                    &&& (out is Ok <==> valid_signature(source_proof.author.0,
                        spec_hash_sign(*domain, root, source_proof.seq_id, source_proof.height)@,
                        source_proof.signature.0))
                    &&& (out is Ok ==> out->Ok_0.1.root == root)
                },
                None => out is Err,
            },
        source_proof.seed_mode == SeedMode::Prefix
            && (exists|domain: Domain, digests: Seq<Digest>|
                #[trigger] spec_verify_proof(domain, abstract_peak_proof(source_proof, digests)) is Some)
            ==> spec_reunite_ready(source_proof),
{
    proof {
        if exists|domain: Domain, digests: Seq<Digest>|
            #[trigger] spec_verify_proof(domain, abstract_peak_proof(source_proof, digests)) is Some {
            let (domain, digests) = choose|domain: Domain, digests: Seq<Digest>|
                #[trigger] spec_verify_proof(domain, abstract_peak_proof(source_proof, digests)) is Some;
            lemma_accepted_parts(domain, abstract_peak_proof(source_proof, digests));
        }
    }
    if !matches!(source_proof.seed_mode, SeedMode::Prefix) {
        return Err(Error::NotPrefixProof);
    }
    let n = match tree_leaf_span(source_proof.height, source_proof.unwritten) {
        Some(n) => n,
        None => return Err(Error::InvalidGeometry),
    };
    if (full_entries.len() as u64) != n {
        return Err(Error::InvalidReunificationLength);
    }
    let mut run_lengths = Vec::with_capacity(1);
    run_lengths.push(n);
    let mut seeds: Vec<Seed> = Vec::with_capacity(source_proof.seeds.len());
    let mut si: usize = 0;
    while si < source_proof.seeds.len()
        invariant
            si <= source_proof.seeds.len(),
            seeds@ == source_proof.seeds@.take(si as int),
        decreases source_proof.seeds.len() - si,
    {
        seeds.push(source_proof.seeds[si]);
        proof { assert(seeds@ =~= source_proof.seeds@.take((si + 1) as int)); }
        si += 1;
    }
    proof { assert(seeds@ =~= source_proof.seeds@); }
    let reunited = PeakProof {
        author: source_proof.author,
        seq_id: source_proof.seq_id,
        height: source_proof.height,
        unwritten: source_proof.unwritten,
        pad: source_proof.pad,
        first_hidden: false,
        run_lengths,
        seed_mode: SeedMode::Prefix,
        seeds,
        hashes: Vec::new(),
        entries: full_entries,
        signature: source_proof.signature,
    };
    proof {
        assert(reunited.run_lengths@ =~= seq![n]);
        assert forall|digests: Seq<Digest>| #[trigger] abstract_peak_proof(&reunited, digests)
            == spec_reunited(source_proof, digests) by {
            assert(abstract_peak_proof(&reunited, digests) =~= spec_reunited(source_proof, digests));
        }
        if spec_reunite_ready(source_proof) && entries_resolve(reunited.entries@, resolver) {
            let digests = resolved_digest_seq(reunited.entries@, resolver);
            pow2_u64_shift(63);
            lemma_tracked_full_verdict(*domain, &reunited, reunited.seeds@, digests);
        }
    }
    let summary = verify_proof(domain, &reunited, resolver)?.summary();
    Ok((reunited, summary))
}

} // verus!
