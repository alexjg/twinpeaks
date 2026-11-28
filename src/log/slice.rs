//! Keyless slicing of log proofs.
//!
//! Slicing keeps the revealed leaves a [`KeepPredicate`] selects and hides the
//! rest, without any key:
//! - a hidden output run is the union of adjacent input hidden runs and
//!   excluded leaves; each block of its cover gets the hash of the input
//!   blocks inside it;
//! - a kept output run lies inside one input revealed run, so each block of
//!   its cover derives its seed from the input cover block containing it;
//! - leading peaks with nothing kept fold into `left`, and later ones shrink to
//!   one hash.
//!
//! The result is then checked with [`log_root`]: a slice is returned only when
//! it has exactly the input's bagged root, so Verus proves that every slice is
//! accepted under precisely the domains and signatures the input is.
use crate::block::{CoverIter, Peak, peaks};
#[cfg(verus_keep_ghost)]
use crate::block::{peak_valid, pow2, pow2_64_eq};
#[cfg(verus_keep_ghost)]
use crate::domain::Domain;
use crate::domain::{hash_bag, hash_leaf};
use crate::ggm::{BlockSaltCursor, derive_subseed};
#[cfg(verus_keep_ghost)]
use crate::log::spec::{abstract_log_proof, spec_log_root, spec_verify_log};
use crate::log::verify::{log_root, verify_opening};
use crate::log::{LogProof, PeakOpening, Run};
use crate::merkle::MerkleStack;
use crate::resolve::DigestResolver;
use crate::types::{Error, NodeHash, Seed};
use alloc::vec::Vec;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// Selects which revealed leaf positions a slice keeps.
pub trait KeepPredicate {
    spec fn spec_keep(&self, leaf_index: u64) -> bool;

    fn keep(&self, leaf_index: u64) -> (out: bool)
        ensures out == self.spec_keep(leaf_index);
}

/// An input block of an opening, in position order: a hidden cover block with
/// its hash, or one revealed leaf with its leaf hash.
#[derive(Clone, Copy)]
struct Block {
    peak: Peak,
    hash: NodeHash,
}

/// A seed block of an input revealed run.
#[derive(Clone, Copy)]
struct SeedBlock {
    peak: Peak,
    seed: Seed,
    run: usize,
}

/// One revealed input leaf.
struct Leaf<R> {
    entry: R,
    kept: bool,
}

/// A maximal output segment: hidden, or kept inside input revealed run `run`.
#[derive(Clone, Copy)]
struct Segment {
    start: u64,
    len: u64,
    hidden: bool,
    run: usize,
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

/// Append `len` positions of the given kind, extending the last segment when
/// it is the same kind (and, for kept leaves, the same input run).
fn push_segment(segs: &mut Vec<Segment>, start: u64, len: u64, hidden: bool, run: usize)
    -> (out: Result<(), Error>)
{
    let count = segs.len();
    if count > 0 {
        let last = segs[count - 1];
        if last.hidden == hidden && (hidden || last.run == run) && last.len <= u64::MAX - last.start
            && last.start + last.len == start {
            if len > u64::MAX - last.len {
                return Err(Error::InvalidRuns);
            }
            segs.pop();
            segs.push(Segment { start: last.start, len: last.len + len, hidden, run });
            return Ok(());
        }
    }
    segs.push(Segment { start, len, hidden, run });
    Ok(())
}

/// Slice one opening of peak `pk`. Returns the sliced opening and whether
/// anything in it was kept. The caller checks the result's root.
#[allow(clippy::type_complexity)]
fn slice_opening<R: Copy, Res: DigestResolver<R>, K: KeepPredicate>(
    pk: Peak,
    o: &PeakOpening<R>,
    resolver: &Res,
    keep: &K,
) -> (out: Result<(PeakOpening<R>, bool), Error>)
    requires peak_valid(pk),
{
    proof { pow2_64_eq(); }
    let end = pk.end_excl();
    let mut blocks: Vec<Block> = Vec::new();
    let mut seed_blocks: Vec<SeedBlock> = Vec::new();
    let mut leaves: Vec<Leaf<R>> = Vec::new();
    let mut segs: Vec<Segment> = Vec::new();
    let mut pos: u64 = pk.start;
    let mut seed_idx: usize = 0;
    let mut hash_idx: usize = 0;
    let mut entry_idx: usize = 0;
    let mut r: usize = 0;
    while r < o.runs.len()
        invariant
            pk.start <= pos,
            pos <= end,
            (end as nat) < pow2(64),
        decreases o.runs.len() - r,
    {
        let run = o.runs[r];
        if run.len == 0 || run.len > end - pos {
            return Err(Error::InvalidRuns);
        }
        let mut cover = CoverIter::new(pos, run.len);
        while cover.rem > 0
            invariant
                (cover.pos as nat) + (cover.rem as nat) < pow2(64),
            decreases cover.rem,
        {
            let b = match cover.next_peak() {
                Some(b) => b,
                None => return Err(Error::InvalidRuns),
            };
            if run.hidden {
                if hash_idx >= o.hashes.len() {
                    return Err(Error::InvalidHashes);
                }
                blocks.push(Block { peak: b, hash: o.hashes[hash_idx] });
                hash_idx += 1;
            } else {
                if seed_idx >= o.seeds.len() {
                    return Err(Error::InvalidSeeds);
                }
                let seed = o.seeds[seed_idx];
                seed_idx += 1;
                seed_blocks.push(SeedBlock { peak: b, seed, run: r });
                let mut cursor = BlockSaltCursor::new(b, seed);
                let mut leaf_pos: u64 = b.start;
                while !cursor.is_empty()
                    invariant cursor.inv(),
                    decreases cursor.remaining_salts().len(),
                {
                    let salt = match cursor.next_salt() {
                        Some(s) => s,
                        None => return Err(Error::InvalidSeeds),
                    };
                    if entry_idx >= o.entries.len() || leaf_pos == u64::MAX {
                        return Err(Error::InvalidEntries);
                    }
                    let entry = o.entries[entry_idx];
                    entry_idx += 1;
                    let kept = keep.keep(leaf_pos);
                    blocks.push(Block {
                        peak: Peak { height: 0, start: leaf_pos },
                        hash: hash_leaf(&resolver.resolve(&entry), &salt),
                    });
                    leaves.push(Leaf { entry, kept });
                    push_segment(&mut segs, leaf_pos, 1, !kept, r)?;
                    leaf_pos += 1;
                }
            }
        }
        if run.hidden {
            push_segment(&mut segs, pos, run.len, true, r)?;
        }
        pos += run.len;
        r += 1;
    }
    if pos != end || seed_idx != o.seeds.len() || hash_idx != o.hashes.len()
        || entry_idx != o.entries.len() {
        return Err(Error::InvalidRuns);
    }

    let mut runs: Vec<Run> = Vec::new();
    let mut seeds: Vec<Seed> = Vec::new();
    let mut hashes: Vec<NodeHash> = Vec::new();
    let mut entries: Vec<R> = Vec::new();
    let mut any_kept = false;
    let mut next_block: usize = 0;
    let mut next_seed: usize = 0;
    let mut s: usize = 0;
    while s < segs.len()
        decreases segs.len() - s,
    {
        let seg = segs[s];
        if seg.len > u64::MAX - seg.start || seg.start + seg.len == u64::MAX {
            return Err(Error::InvalidRuns);
        }
        proof { pow2_64_eq(); }
        runs.push(Run { hidden: seg.hidden, len: seg.len });
        let mut cover = CoverIter::new(seg.start, seg.len);
        while cover.rem > 0
            invariant
                (cover.pos as nat) + (cover.rem as nat) < pow2(64),
            decreases cover.rem,
        {
            let ob = match cover.next_peak() {
                Some(b) => b,
                None => return Err(Error::InvalidRuns),
            };
            let ob_end = ob.end_excl();
            if seg.hidden {
                // Hash the input blocks inside `ob`.
                while next_block < blocks.len() && blocks[next_block].peak.is_valid()
                    && blocks[next_block].peak.end_excl() <= ob.start
                    decreases blocks.len() - next_block,
                {
                    next_block += 1;
                }
                let mut stack = MerkleStack::new();
                while next_block < blocks.len() && blocks[next_block].peak.is_valid()
                    && blocks[next_block].peak.start < ob_end
                    invariant stack.valid(),
                    decreases blocks.len() - next_block,
                {
                    let ib = blocks[next_block];
                    if ib.peak.height >= 64 || ib.peak.start < ob.start || ib.peak.end_excl() > ob_end {
                        return Err(Error::InvalidHashes);
                    }
                    stack.push_and_merge(ib.peak.height, ib.hash)?;
                    next_block += 1;
                }
                match stack.finish(ob.height) {
                    Some(h) => hashes.push(h),
                    None => return Err(Error::InvalidHashes),
                }
            } else {
                // Derive `ob`'s seed from the input seed block containing it.
                while next_seed < seed_blocks.len() && seed_blocks[next_seed].peak.is_valid()
                    && (seed_blocks[next_seed].run != seg.run
                        || seed_blocks[next_seed].peak.end_excl() <= ob.start)
                    decreases seed_blocks.len() - next_seed,
                {
                    next_seed += 1;
                }
                if next_seed >= seed_blocks.len() {
                    return Err(Error::InvalidSeeds);
                }
                let sb = seed_blocks[next_seed];
                if !sb.peak.is_valid() || sb.peak.start > ob.start || sb.peak.end_excl() < ob_end || sb.peak.height < ob.height
                    || sb.peak.height > 63 || !sb.peak.is_valid() {
                    return Err(Error::InvalidSeeds);
                }
                seeds.push(derive_subseed(sb.peak.height, sb.peak.start, sb.seed, ob.height, ob.start));
            }
        }
        if !seg.hidden {
            any_kept = true;
        }
        s += 1;
    }
    let mut l: usize = 0;
    while l < leaves.len()
        decreases leaves.len() - l,
    {
        if leaves[l].kept {
            entries.push(leaves[l].entry);
        }
        l += 1;
    }
    Ok((PeakOpening { runs, seeds, hashes, entries }, any_kept))
}

/// Slice `proof` to the revealed leaves `keep` selects, without any key.
/// `redact` marks the result as never reunitable. Fails with
/// [`Error::EmptySlice`] when nothing is kept.
///
/// Any slice returned has the same author, length, signature and bagged root
/// as `proof`, so it verifies under exactly the domains `proof` does.
#[allow(clippy::vec_init_then_push)]
pub fn slice_log<R: Copy, Res: DigestResolver<R>, K: KeepPredicate>(
    proof: &LogProof<R>,
    resolver: &Res,
    keep: &K,
    redact: bool,
) -> (out: Result<LogProof<R>, Error>)
    ensures
        out is Ok ==> ({
            let s = out->Ok_0;
            &&& s.author == proof.author
            &&& s.n == proof.n
            &&& s.signature == proof.signature
            &&& s.redacted == (proof.redacted || redact)
            &&& spec_log_root(abstract_log_proof(&s, resolver)) is Some
            &&& spec_log_root(abstract_log_proof(&s, resolver))
                == spec_log_root(abstract_log_proof(proof, resolver))
            &&& forall|d: Domain| #[trigger] spec_verify_log(d, abstract_log_proof(&s, resolver))
                == spec_verify_log(d, abstract_log_proof(proof, resolver))
        }),
{
    let root = log_root(proof, resolver)?;
    let pks = peaks(proof.n);
    let total = pks.len();
    let k = proof.openings.len();
    if k > total {
        return Err(Error::InvalidPeak);
    }
    let j = total - k;
    let mut left = proof.left;
    let mut openings: Vec<PeakOpening<R>> = Vec::new();
    let mut leading = true;
    let mut any_kept = false;
    let mut i: usize = 0;
    while i < k
        invariant
            pks.valid(),
            k == proof.openings.len(),
            total as nat == pks.view().len(),
            k <= total,
            j + k == total,
            crate::block::valid_tiling(0, proof.n as nat, pks.view()),
        decreases k - i,
    {
        let pk = pks.get(j + i);
        proof {
            crate::block::valid_tiling_bounds(
                0, proof.n as nat, pks.view(), (j + i) as int,
            );
        }
        let peak_root = verify_opening(pk, &proof.openings[i], resolver)?;
        let (sliced, kept) = slice_opening(pk, &proof.openings[i], resolver, keep)?;
        if kept {
            any_kept = true;
            leading = false;
            openings.push(sliced);
        } else if leading {
            left = match left {
                None => Some(peak_root),
                Some(a) => Some(hash_bag(&a, &peak_root)),
            };
        } else {
            let mut runs = Vec::new();
            runs.push(Run { hidden: true, len: pk.size() });
            let mut hashes = Vec::new();
            hashes.push(peak_root);
            openings.push(PeakOpening { runs, seeds: Vec::new(), hashes, entries: Vec::new() });
        }
        i += 1;
    }
    if !any_kept {
        return Err(Error::EmptySlice);
    }
    let out = LogProof {
        author: proof.author,
        n: proof.n,
        left,
        openings,
        redacted: proof.redacted || redact,
        signature: proof.signature,
    };
    let out_root = log_root(&out, resolver)?;
    if !same_hash(&out_root, &root) {
        return Err(Error::InvalidHashes);
    }
    proof {
        let a = abstract_log_proof(&out, resolver);
        let b = abstract_log_proof(proof, resolver);
        assert(spec_log_root(a) == Some(root));
        assert(spec_log_root(b) == Some(root));
        assert(a.author == b.author && a.n == b.n && a.signature == b.signature);
        assert forall|d: Domain| #[trigger] spec_verify_log(d, a) == spec_verify_log(d, b) by {}
    }
    Ok(out)
}

} // verus!
