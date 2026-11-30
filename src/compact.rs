//! Keyless third-party compaction: §8.2 Step 1 boundary-slice reunification and greedy cover selection.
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

/// Keylessly reunite a `SeedMode::Prefix` boundary-sliced proof into a single zero-hash
/// full-tree proof once all `n = 2^height - unwritten` leaf digests of the signed tree are
/// known (§8.2 Step 1).
///
/// Verifies the resulting full proof statelessly before returning so callers never emit
/// an invalid reunited proof even if the gathered digests disagreed with the tree root.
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

/// Candidate covering proof descriptor for greedy cover selection (§8.2 Step 2).
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug)]
pub struct CoverCandidate {
    /// True if this candidate covers a complete full tree (zero-hash proof).
    pub is_full_peak: bool,
    /// Indices into the caller's target set `0..target_count` that this candidate reveals.
    pub covered_targets: Vec<usize>,
}

/// Greedy cover selector (§8.2 Step 2): selects a subset of candidate indices covering all
/// targets in `0..target_count`, preferring full-tree proofs and candidates covering the most
/// remaining uncovered targets.
///
/// Returns `None` if the candidates together do not cover all targets.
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
