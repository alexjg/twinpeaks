//! Keyless third-party compaction: §8.2 Step 1 boundary-slice reunification and greedy cover selection.
use crate::block::Peak;
#[cfg(verus_keep_ghost)]
use crate::block::{peak_valid, pow2};
use crate::domain::Domain;
use crate::proof::{PeakProof, VerifiedPeak};
#[cfg(verus_keep_ghost)]
use crate::spec::{abstract_peak_proof, spec_verify_proof};
use crate::types::Error;
#[cfg(verus_keep_ghost)]
use crate::verify::resolved_digests;
use crate::verify::{DigestResolver, verify_proof};
use alloc::vec::Vec;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// Keylessly reunite a `wide_seeds = true` boundary-sliced proof (or peak state) into a single
/// 80-octet full-peak proof once all `2^height` leaf digests of the peak are known (§8.2 Step 1).
///
/// Verifies the resulting full-peak proof statelessly before returning so callers never emit
/// an invalid reunited proof even if the gathered digests disagreed with the peak's root.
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
            &&& p.start == source_proof.start
            &&& p.wide_seeds
            &&& p.hashes@.len() == 0
            &&& p.entries@ == full_entries@
            &&& spec_verify_proof(*domain, abstract_peak_proof(&p, resolved_digests(p.entries@, resolver)))
                == Some(vp.root)
        }),
{
    if !source_proof.wide_seeds || source_proof.seeds.len() != 1 {
        return Err(Error::MissingWideSeed);
    }
    let pk = match Peak::new(source_proof.height, source_proof.start) {
        Some(pk) => pk,
        None => return Err(Error::InvalidPeak),
    };
    let expected = pk.size();
    if (full_entries.len() as u64) != expected {
        return Err(Error::InvalidReunificationLength);
    }
    let reunited = PeakProof::full_peak(
        source_proof.author,
        source_proof.seq_id,
        pk,
        source_proof.seeds[0],
        full_entries,
        source_proof.signature,
    );
    let verified = verify_proof(domain, &reunited, resolver)?;
    Ok((reunited, verified))
}

} // verus!

/// Candidate covering peak descriptor for greedy cover selection (§8.2 Step 2).
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug)]
pub struct CoverCandidate {
    /// True if this candidate covers a complete full peak (80-octet proof).
    pub is_full_peak: bool,
    /// Indices into the caller's target set `0..target_count` that this candidate reveals.
    pub covered_targets: Vec<usize>,
}

/// Greedy cover selector (§8.2 Step 2): selects a subset of candidate indices covering all
/// targets in `0..target_count`, preferring full peaks and candidates covering the most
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
