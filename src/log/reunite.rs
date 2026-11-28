//! Keyless reunification of storage slices.
//!
//! Two non-redacted slices of one proof share its signature, and between them
//! reveal every position, each revealed run with the seeds of its cover. Their
//! revealed runs, merged by position, open every peak with no hashes: the
//! compact proof. It is returned only when [`log_root`] gives it the first
//! slice's bagged root, so Verus proves it verifies exactly where the slices do.
use crate::block::{CoverIter, peaks};
#[cfg(verus_keep_ghost)]
use crate::block::{pow2, pow2_64_eq};
#[cfg(verus_keep_ghost)]
use crate::domain::Domain;
#[cfg(verus_keep_ghost)]
use crate::log::spec::{abstract_log_proof, spec_log_root, spec_verify_log};
use crate::log::verify::log_root;
use crate::log::{LogProof, PeakOpening, Run};
use crate::resolve::DigestResolver;
use crate::types::{Error, NodeHash, Seed};
use alloc::vec::Vec;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// A revealed run of one input proof, by reference into its opening.
#[derive(Clone, Copy)]
struct RunRef {
    peak: usize,
    pos: u64,
    len: u64,
    opening: usize,
    seed_start: usize,
    seed_count: usize,
    entry_start: usize,
}

/// Compare two hashes byte by byte.
fn same_hash(a: &NodeHash, b: &NodeHash) -> (out: bool)
    ensures out == (*a == *b),
{
    let mut i: usize = 0;
    while i < 32
        invariant
            i <= 32,
            forall|t: int| 0 <= t < i ==> a.0[t] == b.0[t],
        decreases 32 - i,
    {
        if a.0[i] != b.0[i] {
            return false;
        }
        i += 1;
    }
    assert(a.0 =~= b.0);
    true
}

/// The revealed runs of `proof`, in position order, tagged with their peak index.
fn revealed_runs<R>(proof: &LogProof<R>) -> (out: Result<Vec<RunRef>, Error>) {
    let pks = peaks(proof.n);
    let total = pks.len();
    let k = proof.openings.len();
    if k > total {
        return Err(Error::InvalidPeak);
    }
    let j = total - k;
    let mut refs: Vec<RunRef> = Vec::new();
    let mut i: usize = 0;
    while i < k
        invariant
            pks.valid(),
            total as nat == pks.view().len(),
            k == proof.openings.len(),
            j + k == total,
        decreases k - i,
    {
        let peak_index = j + i;
        let pk = pks.get(peak_index);
        let o = &proof.openings[i];
        let mut pos: u64 = pk.start;
        let mut seed_idx: usize = 0;
        let mut entry_idx: usize = 0;
        let mut r: usize = 0;
        while r < o.runs.len()
            decreases o.runs.len() - r,
        {
            let run = o.runs[r];
            if run.len == 0 || run.len >= u64::MAX - pos {
                return Err(Error::InvalidRuns);
            }
            proof { pow2_64_eq(); }
            let mut cover = CoverIter::new(pos, run.len);
            let mut blocks: usize = 0;
            while cover.rem > 0
                invariant (cover.pos as nat) + (cover.rem as nat) < pow2(64),
                decreases cover.rem,
            {
                if cover.next_peak().is_none() || blocks == usize::MAX {
                    return Err(Error::InvalidRuns);
                }
                blocks += 1;
            }
            if !run.hidden {
                if run.len > (usize::MAX as u64) || entry_idx > usize::MAX - (run.len as usize)
                    || seed_idx > usize::MAX - blocks {
                    return Err(Error::InvalidRuns);
                }
                refs.push(RunRef {
                    peak: peak_index,
                    pos,
                    len: run.len,
                    opening: i,
                    seed_start: seed_idx,
                    seed_count: blocks,
                    entry_start: entry_idx,
                });
                seed_idx += blocks;
                entry_idx += run.len as usize;
            }
            pos += run.len;
            r += 1;
        }
        i += 1;
    }
    Ok(refs)
}

/// Copy run `rr`'s seeds and entries out of `proof` into the output buffers.
fn copy_run<R: Copy>(
    proof: &LogProof<R>,
    rr: RunRef,
    seeds: &mut Vec<Seed>,
    entries: &mut Vec<R>,
) -> (out: Result<(), Error>) {
    if rr.opening >= proof.openings.len() {
        return Err(Error::InvalidRuns);
    }
    let o = &proof.openings[rr.opening];
    let mut s: usize = 0;
    while s < rr.seed_count
        decreases rr.seed_count - s,
    {
        if rr.seed_start > usize::MAX - s || rr.seed_start + s >= o.seeds.len() {
            return Err(Error::InvalidSeeds);
        }
        seeds.push(o.seeds[rr.seed_start + s]);
        s += 1;
    }
    let mut e: u64 = 0;
    while e < rr.len
        decreases rr.len - e,
    {
        if e > (usize::MAX as u64) || rr.entry_start > usize::MAX - (e as usize)
            || rr.entry_start + (e as usize) >= o.entries.len() {
            return Err(Error::InvalidEntries);
        }
        entries.push(o.entries[rr.entry_start + (e as usize)]);
        e += 1;
    }
    Ok(())
}

/// Reunite two non-redacted slices of one proof into its compact proof.
/// Fails when either is redacted, when they disagree on author, length or
/// signature, or when together they leave a position unrevealed.
pub fn reunite_log<R: Copy, Res: DigestResolver<R>>(
    a: &LogProof<R>,
    b: &LogProof<R>,
    resolver: &Res,
) -> (out: Result<LogProof<R>, Error>)
    ensures
        out is Ok ==> ({
            let u = out->Ok_0;
            &&& u.author == a.author
            &&& u.n == a.n
            &&& u.signature == a.signature
            &&& !u.redacted
            &&& u.left is None
            &&& forall|i: int| 0 <= i < u.openings@.len() ==> (#[trigger] u.openings@[i]).hashes@.len() == 0
            &&& spec_log_root(abstract_log_proof(&u, resolver)) is Some
            &&& spec_log_root(abstract_log_proof(&u, resolver))
                == spec_log_root(abstract_log_proof(a, resolver))
            &&& forall|d: Domain| #[trigger] spec_verify_log(d, abstract_log_proof(&u, resolver))
                == spec_verify_log(d, abstract_log_proof(a, resolver))
        }),
{
    if a.redacted || b.redacted {
        return Err(Error::Redacted);
    }
    if a.author != b.author || a.n != b.n || a.signature != b.signature {
        return Err(Error::InvalidSignature);
    }
    let root = log_root(a, resolver)?;
    let ra = revealed_runs(a)?;
    let rb = revealed_runs(b)?;
    let pks = peaks(a.n);
    let total = pks.len();
    let mut openings: Vec<PeakOpening<R>> = Vec::new();
    let mut ia: usize = 0;
    let mut ib: usize = 0;
    let mut t: usize = 0;
    while t < total
        invariant
            pks.valid(),
            total as nat == pks.view().len(),
            forall|x: int| 0 <= x < openings@.len() ==> (#[trigger] openings@[x]).hashes@.len() == 0,
        decreases total - t,
    {
        let pk = pks.get(t);
        proof { pow2_64_eq(); }
        if !pk.is_valid() {
            return Err(Error::InvalidPeak);
        }
        let end = pk.end_excl();
        let mut runs: Vec<Run> = Vec::new();
        let mut seeds: Vec<Seed> = Vec::new();
        let mut entries: Vec<R> = Vec::new();
        let mut cur: u64 = pk.start;
        while cur < end
            invariant
                forall|x: int| 0 <= x < openings@.len() ==> (#[trigger] openings@[x]).hashes@.len() == 0,
            decreases end - cur,
        {
            let from_a = ia < ra.len() && ra[ia].peak == t && ra[ia].pos == cur;
            let from_b = ib < rb.len() && rb[ib].peak == t && rb[ib].pos == cur;
            let rr = if from_a {
                ia += 1;
                ra[ia - 1]
            } else if from_b {
                ib += 1;
                rb[ib - 1]
            } else {
                return Err(Error::InvalidRuns);
            };
            if rr.len == 0 || rr.len > end - cur {
                return Err(Error::InvalidRuns);
            }
            runs.push(Run { hidden: false, len: rr.len });
            if from_a {
                copy_run(a, rr, &mut seeds, &mut entries)?;
            } else {
                copy_run(b, rr, &mut seeds, &mut entries)?;
            }
            cur += rr.len;
        }
        openings.push(PeakOpening { runs, seeds, hashes: Vec::new(), entries });
        t += 1;
    }
    let out = LogProof {
        author: a.author,
        n: a.n,
        left: None,
        openings,
        redacted: false,
        signature: a.signature,
    };
    let out_root = log_root(&out, resolver)?;
    if !same_hash(&out_root, &root) {
        return Err(Error::InvalidHashes);
    }
    proof {
        let x = abstract_log_proof(&out, resolver);
        let y = abstract_log_proof(a, resolver);
        assert(spec_log_root(x) == Some(root));
        assert(spec_log_root(y) == Some(root));
        assert forall|d: Domain| #[trigger] spec_verify_log(d, x) == spec_verify_log(d, y) by {}
    }
    Ok(out)
}

} // verus!
