//! Merging split fragment slices back into zero-hash proofs ([`reunite_peak`]) and cover selection.
//!
//! When an author sequence is split across multiple transport bundles using non-redacting boundary
//! slices (`redact = false` in [`slice_proof`](crate::slice_proof)), each slice retains
//! [`SeedMode::Prefix`] (`peaks(n)` seeds) and the original root [`Signature`](crate::Signature).
//! Once a third party collects all `n = 2^height - unwritten` leaf entries of that tree from
//! adjacent fragments, [`reunite_peak`] reconstructs the canonical **zero-hash** full-tree proof
//! (`hashes = []`) without needing the author's private key or [`RootSeed`](crate::RootSeed), and
//! immediately verifies it via [`verify_proof`].
//!
//! When compacting a bundle that may carry overlapping candidate proofs (full trees, slices, or
//! loose fallbacks), [`select_greedy_cover`] picks a small subset of [`CoverCandidate`] proofs
//! covering every required target digest while preferring zero-hash full-tree proofs.
//!
//! # Examples
//!
//! ```
//! use ed25519_dalek::{Signer, SigningKey};
//! use twinpeaks::compact::{CoverCandidate, reunite_peak, select_greedy_cover};
//! use twinpeaks::{
//!     Digest, Domain, IdentityResolver, PeakProof, PublicKey, RootSeed, SequenceTracker,
//!     Signature, Writer, slice_proof_with, verify_proof,
//! };
//!
//! let sk = SigningKey::from_bytes(&[31u8; 32]);
//! let author = PublicKey(sk.verifying_key().to_bytes());
//! let domain = Domain::from_context(b"compact-demo");
//! let mut writer = Writer::new(domain, author, RootSeed::from_bytes([8u8; 16]));
//! let mut tracker = SequenceTracker::new(domain, author, writer.sequence_id());
//!
//! let leaves: Vec<Digest> = (0..6u8).map(|i| Digest([i; 32])).collect();
//! for &d in &leaves {
//!     let out = writer.step(&[], d, |m| Signature(sk.sign(m).to_bytes())).unwrap();
//!     let vp = verify_proof(&domain, &out.own_proof, &IdentityResolver).unwrap();
//!     let _ = tracker.admit_step(d, &[], &out.extra_seeds, &out.own_proof, vp.root, true);
//! }
//! let snap = tracker.snapshot().unwrap();
//! let full = PeakProof::full_peak(
//!     author,
//!     writer.sequence_id(),
//!     snap.count,
//!     snap.seeds,
//!     snap.pad,
//!     leaves.clone(),
//!     snap.signature,
//! );
//!
//! // Split into two non-redacting boundary fragments [0..3) and [3..6):
//! let left_frag = slice_proof_with(&full, |d| *d, |i| i < 3, false).unwrap();
//! let right_frag = slice_proof_with(&full, |d| *d, |i| i >= 3, false).unwrap();
//! assert!(!left_frag.hashes.is_empty());
//!
//! // Reunite back into a single 0-hash proof from either fragment + all 6 entries:
//! let mut gathered = left_frag.entries.clone();
//! gathered.extend_from_slice(&right_frag.entries);
//! let (reunited, vp) = reunite_peak(&domain, &left_frag, gathered, &IdentityResolver).unwrap();
//! assert!(reunited.hashes.is_empty());
//! assert_eq!(vp.root, snap.root);
//!
//! // Greedy cover prefers the reunited full peak over the two partial fragments:
//! let cands = [
//!     CoverCandidate { is_full_peak: false, covered_targets: vec![0, 1, 2] },
//!     CoverCandidate { is_full_peak: false, covered_targets: vec![3, 4, 5] },
//!     CoverCandidate { is_full_peak: true, covered_targets: vec![0, 1, 2, 3, 4, 5] },
//! ];
//! assert_eq!(select_greedy_cover(6, &cands), Some(vec![2]));
//! ```
use crate::domain::Domain;
use crate::proof::{PeakProof, SeedMode, VerifiedPeak, tree_written_count};
#[cfg(verus_keep_ghost)]
use crate::spec::{abstract_peak_proof, spec_verify_proof};
use crate::types::{Error, Seed};
#[cfg(verus_keep_ghost)]
use crate::verify::resolved_digests;
use crate::verify::{DigestResolver, verify_proof};
use alloc::vec::Vec;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// Reunite a [`SeedMode::Prefix`] boundary-sliced proof into a canonical zero-hash full-tree
/// [`PeakProof`] once all `n = 2^height - unwritten` leaf entries of the tree are available.
///
/// Re-runs [`verify_proof`] on the assembled zero-hash proof before returning so callers never emit
/// an invalid proof even if `full_entries` were misordered or corrupted.
///
/// # Errors
///
/// - [`Error::MissingWideSeed`] if `source_proof.seed_mode != SeedMode::Prefix`.
/// - [`Error::InvalidPeak`] if `(source_proof.height, source_proof.unwritten)` violates tree
///   bounds.
/// - [`Error::InvalidReunificationLength`] if `full_entries.len() as u64 != n`.
/// - Any [`Error`] from [`verify_proof`] (such as [`Error::InvalidSeeds`] or
///   [`Error::InvalidSignature`]) if `source_proof` or `full_entries` fails cryptographic
///   verification under `domain`.
#[allow(clippy::vec_init_then_push)]
pub fn reunite_peak<R, Res: DigestResolver<R>>(
    domain: &Domain,
    source_proof: &PeakProof<R>,
    full_entries: Vec<R>,
    resolver: &Res,
) -> (out: Result<(PeakProof<R>, VerifiedPeak), Error>)
    ensures
        out is Ok ==> ({
            let (p, vp) = out->Ok_0;
            &&& p.author == source_proof.author
            &&& p.seq_id == source_proof.seq_id
            &&& p.height == source_proof.height
            &&& p.unwritten == source_proof.unwritten
            &&& p.pad == source_proof.pad
            &&& p.seed_mode == SeedMode::Prefix
            &&& p.hashes@.len() == 0
            &&& p.entries@ == full_entries@
            &&& spec_verify_proof(*domain, abstract_peak_proof(&p, resolved_digests(p.entries@, resolver)))
                == Some(vp.root)
        }),
{
    if !matches!(source_proof.seed_mode, SeedMode::Prefix) {
        return Err(Error::MissingWideSeed);
    }
    let n = match tree_written_count(source_proof.height, source_proof.unwritten) {
        Some(n) => n,
        None => return Err(Error::InvalidPeak),
    };
    if (full_entries.len() as u64) != n {
        return Err(Error::InvalidReunificationLength);
    }
    let mut run_lengths = Vec::with_capacity(1);
    run_lengths.push(n);
    let mut seeds: Vec<Seed> = Vec::with_capacity(source_proof.seeds.len());
    let mut si: usize = 0;
    while si < source_proof.seeds.len()
        invariant si <= source_proof.seeds.len(),
        decreases source_proof.seeds.len() - si,
    {
        seeds.push(source_proof.seeds[si]);
        si += 1;
    }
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
    let verified = verify_proof(domain, &reunited, resolver)?;
    Ok((reunited, verified))
}

} // verus!

/// Descriptor of one candidate proof passed to [`select_greedy_cover`].
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug)]
pub struct CoverCandidate {
    /// `true` when this candidate is a zero-hash full-tree proof (`hashes.is_empty()`), breaking
    /// ties—and taking priority—ahead of partial slices during greedy selection.
    pub is_full_peak: bool,
    /// Target digest indices in `0..target_count` authenticated by this candidate. Out-of-range
    /// indices (`>= target_count`) are ignored.
    pub covered_targets: Vec<usize>,
}

/// Select a subset of `candidates` (returned as indices into `candidates`) whose `covered_targets`
/// union covers every target in `0..target_count`.
///
/// At each iteration, picks an unused candidate with `gain >= 1` newly covered targets, strictly
/// preferring `is_full_peak == true` candidates first and largest `gain` second (earliest index
/// breaks ties). Returns `None` if the union of `candidates` leaves at least one target in
/// `0..target_count` uncovered.
#[cfg(not(verus_keep_ghost))]
pub fn select_greedy_cover(
    target_count: usize,
    candidates: &[CoverCandidate],
) -> Option<Vec<usize>> {
    let mut uncovered = alloc::vec![true; target_count];
    let mut remaining = target_count;
    let mut used = alloc::vec![false; candidates.len()];
    let mut chosen = Vec::new();

    while remaining > 0 {
        let mut best_idx: Option<usize> = None;
        let mut best_full = false;
        let mut best_gain: usize = 0;

        for (idx, cand) in candidates.iter().enumerate() {
            if used[idx] {
                continue;
            }
            let mut gain = 0usize;
            for &t in &cand.covered_targets {
                if t < target_count && uncovered[t] {
                    gain += 1;
                }
            }
            if gain == 0 {
                continue;
            }
            let better = match best_idx {
                None => true,
                Some(_) => {
                    (cand.is_full_peak && !best_full)
                        || (cand.is_full_peak == best_full && gain > best_gain)
                }
            };
            if better {
                best_idx = Some(idx);
                best_full = cand.is_full_peak;
                best_gain = gain;
            }
        }

        let pick = best_idx?;
        used[pick] = true;
        chosen.push(pick);
        for &t in &candidates[pick].covered_targets {
            if t < target_count && uncovered[t] {
                uncovered[t] = false;
                remaining -= 1;
            }
        }
    }

    Some(chosen)
}
