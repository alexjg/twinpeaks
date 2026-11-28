//! A holder's view of one author's log: the head, the latest signature, and
//! the salt material to open every position.
//!
//! Salt material is a list of disjoint aligned blocks with their GGM seeds,
//! tiling `[0, n)` in order. Each in-order commit adds its one-leaf salt; a
//! writer's [`CoverUpdate`] then replaces the blocks inside its block with one
//! seed, after checking that each of them derives from it. Commit digests are
//! not stored here: [`Tracker::compact`] takes them from the caller.
use crate::block::Peak;
#[cfg(verus_keep_ghost)]
use crate::block::{peak_valid, pow2_64_eq};
use crate::domain::{Domain, hash_leaf};
use crate::ggm::derive_subseed;
use crate::log::head::Head;
use crate::log::verify::verify_log;
use crate::log::writer::CoverUpdate;
use crate::log::{LogProof, PeakOpening, Run};
use crate::resolve::IdentityResolver;
use crate::types::{Digest, Error, PublicKey, Seed, Signature};
use alloc::vec::Vec;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// What happened to an ingested proof.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub enum Ingested {
    /// The proof extended the log by one commit and was folded in.
    Folded,
    /// The proof verified but does not extend this log in order (a gap, a
    /// duplicate, or another branch). Keep it as a standalone proof.
    Standalone,
}

/// A holder's state for one author's log in one domain.
pub struct Tracker {
    domain: Domain,
    author: PublicKey,
    head: Head,
    signature: Option<Signature>,
    blocks: Vec<(Peak, Seed)>,
}

impl Tracker {
    pub closed spec fn inv(&self) -> bool {
        &&& self.head.inv()
        &&& forall|i: int| 0 <= i < self.blocks@.len() ==> peak_valid(#[trigger] self.blocks@[i].0)
    }

    /// An empty log for `author` in `domain`.
    pub fn new(domain: Domain, author: PublicKey) -> (out: Self)
        ensures out.inv(),
    {
        Self { domain, author, head: Head::new(), signature: None, blocks: Vec::new() }
    }

    /// The log's head, to resume a writer session from.
    pub fn head(&self) -> (out: Head) {
        self.head
    }

    /// The latest signature, if any commit has been folded in.
    pub fn signature(&self) -> (out: Option<Signature>) {
        self.signature
    }

    /// Number of held salt blocks.
    pub fn block_count(&self) -> (out: usize) {
        self.blocks.len()
    }

    /// Verify `proof` and fold it in when it extends the log by exactly one
    /// commit. Errors only when the proof does not verify for this author.
    pub fn ingest(&mut self, proof: &LogProof<Digest>) -> (out: Result<Ingested, Error>)
        requires old(self).inv(),
        ensures final(self).inv(),
    {
        let v = verify_log(&self.domain, proof, &IdentityResolver)?;
        if v.author != self.author {
            return Err(Error::InvalidPublicKey);
        }
        let n = self.head.n();
        if n == u64::MAX || v.n != n + 1 || proof.openings.is_empty() {
            return Ok(Ingested::Standalone);
        }
        let last = &proof.openings[proof.openings.len() - 1];
        if last.entries.len() != 1 || last.seeds.is_empty() || last.runs.is_empty() {
            return Ok(Ingested::Standalone);
        }
        let run = last.runs[last.runs.len() - 1];
        if run.hidden || run.len != 1 {
            return Ok(Ingested::Standalone);
        }
        let digest = last.entries[0];
        let salt = last.seeds[last.seeds.len() - 1];
        let mut next = self.head;
        if next.push(hash_leaf(&digest, &salt)).is_err() {
            return Ok(Ingested::Standalone);
        }
        match next.root() {
            Some(root) => {
                if root != v.root {
                    return Ok(Ingested::Standalone);
                }
            }
            None => return Ok(Ingested::Standalone),
        }
        proof { pow2_64_eq(); }
        let unit = Peak { height: 0, start: n };
        assert(peak_valid(unit));
        self.head = next;
        self.signature = Some(proof.signature);
        let ghost before = self.blocks@;
        self.blocks.push((unit, salt));
        proof {
            assert forall|i: int| 0 <= i < self.blocks@.len() implies
                peak_valid(#[trigger] self.blocks@[i].0) by {
                if i < before.len() {
                    assert(self.blocks@[i] == before[i]);
                }
            }
        }
        Ok(Ingested::Folded)
    }

    /// Merge a writer's cover update: replace the held blocks inside
    /// `update.block` with its one seed, when the block lies within the log
    /// and every replaced block derives from that seed. Returns whether the
    /// update was applied.
    pub fn apply_cover(&mut self, update: CoverUpdate) -> (out: bool)
        requires old(self).inv(),
        ensures final(self).inv(),
    {
        let b = update.block;
        if !b.is_valid() || b.height > 63 || b.end_excl() > self.head.n() {
            return false;
        }
        let end = b.end_excl();
        let mut first: usize = self.blocks.len();
        let mut last: usize = 0;
        let mut i: usize = 0;
        while i < self.blocks.len()
            invariant
                self.inv(),
                i <= self.blocks.len(),
                peak_valid(b),
                forall|t: int| 0 <= t < self.blocks@.len() ==> peak_valid(#[trigger] self.blocks@[t].0),
            decreases self.blocks.len() - i,
        {
            let (held, seed) = self.blocks[i];
            if held.start >= b.start && held.end_excl() <= end {
                if held.height > b.height
                    || derive_subseed(b.height, b.start, update.seed, held.height, held.start) != seed {
                    return false;
                }
                if first == self.blocks.len() {
                    first = i;
                }
                last = i + 1;
            } else if held.start < end && held.end_excl() > b.start {
                return false;
            }
            i += 1;
        }
        if first == self.blocks.len() || last <= first {
            return false;
        }
        let mut merged: Vec<(Peak, Seed)> = Vec::new();
        let mut t: usize = 0;
        while t < self.blocks.len()
            invariant
                self.inv(),
                t <= self.blocks.len(),
                peak_valid(b),
                forall|x: int| 0 <= x < self.blocks@.len() ==> peak_valid(#[trigger] self.blocks@[x].0),
                forall|x: int| 0 <= x < merged@.len() ==> peak_valid(#[trigger] merged@[x].0),
            decreases self.blocks.len() - t,
        {
            if t == first {
                merged.push((b, update.seed));
            }
            if t < first || t >= last {
                merged.push(self.blocks[t]);
            }
            t += 1;
        }
        let ghost old_head = self.head;
        self.blocks = merged;
        assert(self.head == old_head);
        true
    }

    /// The compact proof of the whole log: every peak opened by one revealed
    /// run per held block, no hashes, no left fold. `entries` are the log's
    /// commits in order.
    #[allow(clippy::question_mark)]
    pub fn compact<R: Copy>(&self, entries: &[R]) -> (out: Option<LogProof<R>>)
        requires self.inv(),
    {
        let signature = match self.signature {
            Some(s) => s,
            None => return None,
        };
        let n = self.head.n();
        if entries.len() as u64 != n {
            return None;
        }
        let mut openings: Vec<PeakOpening<R>> = Vec::new();
        let mut next_block: usize = 0;
        let mut p: usize = 0;
        while p < self.head.peak_count()
            invariant
                self.inv(),
                p <= self.head.len_spec(),
                next_block <= self.blocks.len(),
                entries@.len() == n,
            decreases self.head.len_spec() - p,
        {
            let (peak, _) = self.head.peak(p);
            let end = peak.end_excl();
            let mut runs: Vec<Run> = Vec::new();
            let mut seeds: Vec<Seed> = Vec::new();
            let mut covered: u64 = peak.start;
            while next_block < self.blocks.len() && covered < end
                invariant
                    self.inv(),
                    next_block <= self.blocks.len(),
                decreases self.blocks.len() - next_block,
            {
                let (held, seed) = self.blocks[next_block];
                if held.start != covered || held.end_excl() > end {
                    return None;
                }
                runs.push(Run { hidden: false, len: held.size() });
                seeds.push(seed);
                covered = held.end_excl();
                next_block += 1;
            }
            if covered != end || end > n {
                return None;
            }
            let mut opened: Vec<R> = Vec::new();
            let mut i: u64 = peak.start;
            while i < end
                invariant
                    end <= n,
                    entries@.len() == n,
                decreases end - i,
            {
                opened.push(entries[i as usize]);
                i += 1;
            }
            openings.push(PeakOpening { runs, seeds, hashes: Vec::new(), entries: opened });
            p += 1;
        }
        Some(LogProof {
            author: self.author,
            n,
            left: None,
            openings,
            redacted: false,
            signature,
        })
    }
}

} // verus!
