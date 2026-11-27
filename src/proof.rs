//! Logical `PeakProof`, `AdoptionRecord`, `VerifiedPeak`, and canonical proof constructors (§4, §7.2).
use crate::block::Peak;
#[cfg(verus_keep_ghost)]
use crate::block::{peak_valid, pow2, pow2_64_eq, pow2_pos, pow2_u64_shift};
use crate::ggm::derive_subseed;
#[cfg(verus_keep_ghost)]
use crate::ggm::spec_derive_subseed;
use crate::types::{Digest, NodeHash, PublicKey, Seed, SequenceId, Signature};
use alloc::vec::Vec;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// Logical Twin Peaks proof authenticating a non-empty subset of the leaves of one signed peak (§4.1).
#[derive(PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug))]
pub struct PeakProof<R = Digest> {
    pub author: PublicKey,
    pub seq_id: SequenceId,
    pub height: u8,
    pub start: u64,
    pub first_hidden: bool,
    pub run_lengths: Vec<u64>,
    pub wide_seeds: bool,
    pub seeds: Vec<Seed>,
    pub hashes: Vec<NodeHash>,
    pub entries: Vec<R>,
    pub signature: Signature,
}

/// Output of stateless §5 verification of a `PeakProof`.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct VerifiedPeak {
    pub author: PublicKey,
    pub seq_id: SequenceId,
    pub peak: Peak,
    pub root: NodeHash,
    pub wide_seed: Option<Seed>,
}

/// One run of adopted digests in an `AdoptionRecord` (§4.3).
#[derive(PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug))]
pub enum AdoptedRun {
    /// Digests transmitted directly.
    Digests(Vec<Digest>),
    /// Leaves `start .. start + count` of another sequence of the same author.
    SeqRun {
        seq_id: SequenceId,
        start: u64,
        count: u64,
    },
}

/// Adoption metadata attached when a writer adopts `m >= 1` same-author digests (§4.3).
#[derive(PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug))]
pub struct AdoptionRecord {
    pub adopted: Vec<AdoptedRun>,
    pub extra: Vec<(Seed, Signature)>,
}

/// Pure predicate matching canonical loose-form proof shape (§4.2).
pub open spec fn spec_is_loose_form<R>(proof: &PeakProof<R>) -> bool {
    &&& peak_valid(Peak { height: proof.height, start: proof.start })
    &&& proof.wide_seeds
    &&& proof.seeds@.len() == 1
    &&& proof.entries@.len() == 1
    &&& if proof.height == 0 {
        !proof.first_hidden
            && proof.run_lengths@.len() == 1
            && proof.run_lengths@[0] == 1u64
            && proof.hashes@.len() == 0
    } else {
        proof.first_hidden
            && proof.run_lengths@.len() == 2
            && proof.run_lengths@[0] as nat == pow2(proof.height as nat) - 1
            && proof.run_lengths@[1] == 1u64
    }
}

impl<R> PeakProof<R> {
    /// The peak `(height, start)` claimed by this proof.
    pub fn peak(&self) -> (out: Peak)
        ensures out == (Peak { height: self.height, start: self.start }),
    {
        Peak { height: self.height, start: self.start }
    }

    /// Construct a canonical 80-octet Full-Peak proof (`wide_seeds = true`, `hashes = []`) (§4.2).
    #[allow(clippy::vec_init_then_push)]
    pub fn full_peak(
        author: PublicKey,
        seq_id: SequenceId,
        peak: Peak,
        peak_seed: Seed,
        entries: Vec<R>,
        signature: Signature,
    ) -> (out: Self)
        requires peak_valid(peak),
        ensures
            out.author == author,
            out.seq_id == seq_id,
            out.height == peak.height,
            out.start == peak.start,
            !out.first_hidden,
            out.run_lengths@ == seq![(1u64 << peak.height)],
            out.wide_seeds,
            out.seeds@ == seq![peak_seed],
            out.hashes@.len() == 0,
            out.entries@ == entries@,
            out.signature == signature,
    {
        let size = peak.size();
        proof { pow2_u64_shift(peak.height); }
        let mut run_lengths = Vec::with_capacity(1);
        run_lengths.push(size);
        let mut seeds = Vec::with_capacity(1);
        seeds.push(peak_seed);
        Self {
            author,
            seq_id,
            height: peak.height,
            start: peak.start,
            first_hidden: false,
            run_lengths,
            wide_seeds: true,
            seeds,
            hashes: Vec::new(),
            entries,
            signature,
        }
    }

    /// Whether this proof is in canonical loose form (§4.2).
    pub fn is_loose_form(&self) -> (out: bool)
        ensures out == spec_is_loose_form(self),
    {
        let pk = self.peak();
        if !pk.is_valid() || !self.wide_seeds || self.seeds.len() != 1 || self.entries.len() != 1 {
            return false;
        }
        if self.height == 0 {
            !self.first_hidden
                && self.run_lengths.len() == 1
                && self.run_lengths[0] == 1
                && self.hashes.is_empty()
        } else {
            let size = pk.size();
            proof { pow2_pos(self.height as nat); }
            self.first_hidden
                && self.run_lengths.len() == 2
                && self.run_lengths[0] == size - 1
                && self.run_lengths[1] == 1
        }
    }

    /// If this proof is in canonical loose form, return its leaf index `k = start + 2^height - 1`.
    pub fn loose_leaf_index(&self) -> (out: Option<u64>)
        ensures
            match out {
                Some(k) => spec_is_loose_form(self)
                    && k as nat == self.start as nat + pow2(self.height as nat) - 1,
                None => !spec_is_loose_form(self),
            },
    {
        if !self.is_loose_form() {
            return None;
        }
        Some(self.peak().end_incl())
    }
}

impl<R: Copy> PeakProof<R> {
    /// Convert a canonical loose-form proof from `wide_seeds = true` (`seeds = [s_root]`)
    /// into its §7.2 self-contained 1-leaf fallback proof (`wide_seeds = false`, `seeds = [salt[k]]`).
    #[allow(clippy::vec_init_then_push)]
    pub fn convert_loose_to_fallback(&self) -> (out: Self)
        requires spec_is_loose_form(self),
        ensures
            out.author == self.author,
            out.seq_id == self.seq_id,
            out.height == self.height,
            out.start == self.start,
            out.first_hidden == self.first_hidden,
            out.run_lengths@ == self.run_lengths@,
            !out.wide_seeds,
            out.seeds@ == seq![spec_derive_subseed(
                self.height as nat,
                self.start as nat,
                self.seeds@[0],
                0,
                (self.start as nat + pow2(self.height as nat) - 1) as nat,
            )],
            out.hashes@ == self.hashes@,
            out.entries@ == self.entries@,
            out.signature == self.signature,
    {
        let pk = self.peak();
        let k = pk.end_incl();
        proof {
            pow2_64_eq();
            pow2_u64_shift(self.height);
        }
        let salt_k = derive_subseed(self.height, self.start, self.seeds[0], 0, k);
        let mut seeds = Vec::with_capacity(1);
        seeds.push(salt_k);
        let mut run_lengths = Vec::with_capacity(self.run_lengths.len());
        let mut i: usize = 0;
        while i < self.run_lengths.len()
            invariant
                i <= self.run_lengths.len(),
                run_lengths@ == self.run_lengths@.take(i as int),
            decreases self.run_lengths.len() - i,
        {
            run_lengths.push(self.run_lengths[i]);
            assert(run_lengths@ =~= self.run_lengths@.take((i + 1) as int));
            i += 1;
        }
        assert(run_lengths@ =~= self.run_lengths@);
        let mut hashes = Vec::with_capacity(self.hashes.len());
        let mut j: usize = 0;
        while j < self.hashes.len()
            invariant
                j <= self.hashes.len(),
                hashes@ == self.hashes@.take(j as int),
            decreases self.hashes.len() - j,
        {
            hashes.push(self.hashes[j]);
            assert(hashes@ =~= self.hashes@.take((j + 1) as int));
            j += 1;
        }
        assert(hashes@ =~= self.hashes@);
        let mut entries = Vec::with_capacity(self.entries.len());
        let mut m: usize = 0;
        while m < self.entries.len()
            invariant
                m <= self.entries.len(),
                entries@ == self.entries@.take(m as int),
            decreases self.entries.len() - m,
        {
            entries.push(self.entries[m]);
            assert(entries@ =~= self.entries@.take((m + 1) as int));
            m += 1;
        }
        assert(entries@ =~= self.entries@);
        Self {
            author: self.author,
            seq_id: self.seq_id,
            height: self.height,
            start: self.start,
            first_hidden: self.first_hidden,
            run_lengths,
            wide_seeds: false,
            seeds,
            hashes,
            entries,
            signature: self.signature,
        }
    }
}

} // verus!

#[cfg(not(verus_keep_ghost))]
impl<R> PeakProof<R> {
    /// Map entry references (for example, converting between `Digest` and `u32` member indices).
    pub fn map_entries<U>(self, f: impl FnMut(R) -> U) -> PeakProof<U> {
        PeakProof {
            author: self.author,
            seq_id: self.seq_id,
            height: self.height,
            start: self.start,
            first_hidden: self.first_hidden,
            run_lengths: self.run_lengths,
            wide_seeds: self.wide_seeds,
            seeds: self.seeds,
            hashes: self.hashes,
            entries: self.entries.into_iter().map(f).collect(),
            signature: self.signature,
        }
    }
}
