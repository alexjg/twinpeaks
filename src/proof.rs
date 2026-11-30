//! Logical `PeakProof`, `SeedMode`, `AdoptionRecord`, `VerifiedPeak`, and canonical proof
//! constructors (§4, §7.2).
#[cfg(verus_keep_ghost)]
use crate::block::{
    MAX_LEAVES, peak_valid, pow2, pow2_64_eq, pow2_mono, pow2_pos, pow2_u64_shift, spec_step_block,
    spec_step_block_valid, spec_tree_height,
};
use crate::block::{step_block, tree_height};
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

/// How GGM blinding seeds are carried in a [`PeakProof`] (§4.1).
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub enum SeedMode {
    /// Redacted / per-revealed-block: one seed per aligned block in `cover(pos, c)` for each
    /// revealed run. Zero seeds cover any hidden or unwritten leaf.
    Revealed,
    /// Unredacted prefix-wide: `cover(0, n)` seeds (`popcount(n)` seeds, where
    /// `n = 2^height - unwritten`), covering all written leaves `[0, n)` and zero unwritten
    /// leaves `[n, 2^height)`. Enables keyless reunification of split fragments.
    Prefix,
    /// Unredacted canonical loose step: one 16-octet seed covering the single newly completed
    /// dyadic block `step_block(n) = (ctz(n), n - 2^ctz(n))` for single-entry leaf `k = n - 1`.
    LooseStep,
}

/// Logical Twin Peaks Merkle-tree proof authenticating a non-empty subset of the leaves of one
/// signed sequence tree of height `height` (`[0, 2^height)`) with `unwritten` trailing
/// unwritten leaves (`n = 2^height - unwritten`) (§4.1).
#[derive(PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug))]
pub struct PeakProof<R = Digest> {
    pub author: PublicKey,
    pub seq_id: SequenceId,
    pub height: u8,
    pub unwritten: u64,
    pub first_hidden: bool,
    pub run_lengths: Vec<u64>,
    pub seed_mode: SeedMode,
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
    pub height: u8,
    pub unwritten: u64,
    pub root: NodeHash,
    pub seed_mode: SeedMode,
}

impl VerifiedPeak {
    /// Number of written leaves `n = 2^height - unwritten` covered by the signed tree.
    pub fn written_count(&self) -> (out: Option<u64>)
        ensures
            match out {
                Some(n) => spec_tree_bounds(self.height, self.unwritten)
                    && n as nat == spec_written_count(self.height, self.unwritten)
                    && n >= 1 && n <= MAX_LEAVES,
                None => !spec_tree_bounds(self.height, self.unwritten),
            },
    {
        tree_written_count(self.height, self.unwritten)
    }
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
/// Because a plain Merkle tree requires only one signature per step, `extra_seeds` carries only
/// 16-octet GGM seeds for newly completed frontier blocks other than the own block.
#[derive(PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug))]
pub struct AdoptionRecord {
    pub adopted: Vec<AdoptedRun>,
    pub extra_seeds: Vec<Seed>,
}

/// Pure predicate checking valid tree bounds: `height < 64` and `unwritten < 2^height`.
pub open spec fn spec_tree_bounds(height: u8, unwritten: u64) -> bool {
    height < 64 && (unwritten as nat) < pow2(height as nat)
}

/// Written leaf count `n = 2^height - unwritten` (meaningful when `spec_tree_bounds`).
pub open spec fn spec_written_count(height: u8, unwritten: u64) -> nat {
    (pow2(height as nat) - (unwritten as nat)) as nat
}

/// Validate `(height, unwritten)` and return `n = 2^height - unwritten` (`1 <= n <= MAX_LEAVES`).
pub fn tree_written_count(height: u8, unwritten: u64) -> (out: Option<u64>)
    ensures
        match out {
            Some(n) => spec_tree_bounds(height, unwritten)
                && n as nat == spec_written_count(height, unwritten)
                && n >= 1 && n <= MAX_LEAVES,
            None => !spec_tree_bounds(height, unwritten),
        },
{
    if height >= 64 {
        return None;
    }
    proof {
        pow2_u64_shift(height);
        pow2_u64_shift(63);
        pow2_mono(height as nat, 63);
    }
    let cap: u64 = 1u64 << height;
    if unwritten >= cap {
        return None;
    }
    Some(cap - unwritten)
}

/// Pure predicate matching canonical loose-form proof shape (§4.2).
pub open spec fn spec_is_loose_form<R>(proof: &PeakProof<R>) -> bool {
    &&& spec_tree_bounds(proof.height, proof.unwritten)
    &&& ({
        let n = spec_written_count(proof.height, proof.unwritten);
        &&& proof.height as nat == spec_tree_height(n)
        &&& proof.seed_mode == SeedMode::LooseStep
        &&& proof.seeds@.len() == 1
        &&& proof.entries@.len() == 1
        &&& if n == 1 {
            !proof.first_hidden
                && proof.run_lengths@.len() == 1
                && proof.run_lengths@[0] == 1u64
                && proof.hashes@.len() == 0
        } else {
            proof.first_hidden
                && proof.run_lengths@.len() == 2
                && proof.run_lengths@[0] as nat == n - 1
                && proof.run_lengths@[1] == 1u64
        }
    })
}

impl<R> PeakProof<R> {
    /// Written leaf count `n = 2^height - unwritten` if `(height, unwritten)` is valid.
    pub fn written_count(&self) -> (out: Option<u64>)
        ensures
            match out {
                Some(n) => spec_tree_bounds(self.height, self.unwritten)
                    && n as nat == spec_written_count(self.height, self.unwritten)
                    && n >= 1 && n <= MAX_LEAVES,
                None => !spec_tree_bounds(self.height, self.unwritten),
            },
    {
        tree_written_count(self.height, self.unwritten)
    }

    /// Construct a canonical zero-hash full-tree proof (`SeedMode::Prefix`, `hashes = []`)
    /// covering all `n` leaves (`1 <= n <= MAX_LEAVES`) with `prefix_seeds = cover(0, n)` (§4.2).
    #[allow(clippy::vec_init_then_push)]
    pub fn full_peak(
        author: PublicKey,
        seq_id: SequenceId,
        n: u64,
        prefix_seeds: Vec<Seed>,
        entries: Vec<R>,
        signature: Signature,
    ) -> (out: Self)
        requires
            n >= 1,
            n <= MAX_LEAVES,
        ensures
            out.author == author,
            out.seq_id == seq_id,
            spec_tree_bounds(out.height, out.unwritten),
            out.height as nat == spec_tree_height(n as nat),
            spec_written_count(out.height, out.unwritten) == n as nat,
            !out.first_hidden,
            out.run_lengths@ == seq![n],
            out.seed_mode == SeedMode::Prefix,
            out.seeds@ == prefix_seeds@,
            out.hashes@.len() == 0,
            out.entries@ == entries@,
            out.signature == signature,
    {
        let h = tree_height(n);
        proof { pow2_u64_shift(h); }
        let cap: u64 = 1u64 << h;
        let unwritten = cap - n;
        let mut run_lengths = Vec::with_capacity(1);
        run_lengths.push(n);
        Self {
            author,
            seq_id,
            height: h,
            unwritten,
            first_hidden: false,
            run_lengths,
            seed_mode: SeedMode::Prefix,
            seeds: prefix_seeds,
            hashes: Vec::new(),
            entries,
            signature,
        }
    }

    /// Whether this proof carries unredacted prefix-wide seeds (`SeedMode::Prefix`).
    pub fn is_prefix_seeds(&self) -> (out: bool)
        ensures out == (self.seed_mode == SeedMode::Prefix),
    {
        matches!(self.seed_mode, SeedMode::Prefix)
    }

    /// Whether this proof is in canonical loose form (§4.2).
    pub fn is_loose_form(&self) -> (out: bool)
        ensures out == spec_is_loose_form(self),
    {
        let n = match self.written_count() {
            Some(n) => n,
            None => return false,
        };
        if self.height != tree_height(n)
            || !matches!(self.seed_mode, SeedMode::LooseStep)
            || self.seeds.len() != 1
            || self.entries.len() != 1
        {
            return false;
        }
        if n == 1 {
            !self.first_hidden
                && self.run_lengths.len() == 1
                && self.run_lengths[0] == 1
                && self.hashes.is_empty()
        } else {
            self.first_hidden
                && self.run_lengths.len() == 2
                && self.run_lengths[0] == n - 1
                && self.run_lengths[1] == 1
        }
    }

    /// If this proof is in canonical loose form, return its leaf index `k = n - 1`.
    #[allow(clippy::manual_map)]
    pub fn loose_leaf_index(&self) -> (out: Option<u64>)
        ensures
            match out {
                Some(k) => spec_is_loose_form(self)
                    && k as nat == spec_written_count(self.height, self.unwritten) - 1,
                None => !spec_is_loose_form(self),
            },
    {
        if !self.is_loose_form() {
            return None;
        }
        match self.written_count() {
            Some(n) => Some(n - 1),
            None => None,
        }
    }
}

impl<R: Copy> PeakProof<R> {
    /// Convert a canonical loose-form proof (`SeedMode::LooseStep`, `seeds = [step_seed]`)
    /// into its §7.2 self-contained 1-leaf fallback proof (`SeedMode::Revealed`, `seeds = [salt[k]]`).
    ///
    /// Keeps `hashes` and `unwritten` unchanged so fallback costs at most `ctz(n)` GGM hashes
    /// and exposes zero salts for `[0, k)` or `[n, 2^height)`.
    #[allow(clippy::vec_init_then_push)]
    pub fn convert_loose_to_fallback(&self) -> (out: Self)
        requires spec_is_loose_form(self),
        ensures
            out.author == self.author,
            out.seq_id == self.seq_id,
            out.height == self.height,
            out.unwritten == self.unwritten,
            out.first_hidden == self.first_hidden,
            out.run_lengths@ == self.run_lengths@,
            out.seed_mode == SeedMode::Revealed,
            out.seeds@ == seq![({
                let n = spec_written_count(self.height, self.unwritten);
                let sb = spec_step_block(n);
                spec_derive_subseed(
                    sb.height as nat,
                    sb.start as nat,
                    self.seeds@[0],
                    0,
                    (n - 1) as nat,
                )
            })],
            out.hashes@ == self.hashes@,
            out.entries@ == self.entries@,
            out.signature == self.signature,
    {
        let n = match self.written_count() {
            Some(n) => n,
            None => {
                assert(false);
                1u64
            }
        };
        let k = n - 1;
        let sb = step_block(n);
        proof {
            pow2_64_eq();
            spec_step_block_valid(n);
        }
        let salt_k = derive_subseed(sb.height, sb.start, self.seeds[0], 0, k);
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
            unwritten: self.unwritten,
            first_hidden: self.first_hidden,
            run_lengths,
            seed_mode: SeedMode::Revealed,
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
            unwritten: self.unwritten,
            first_hidden: self.first_hidden,
            run_lengths: self.run_lengths,
            seed_mode: self.seed_mode,
            seeds: self.seeds,
            hashes: self.hashes,
            entries: self.entries.into_iter().map(f).collect(),
            signature: self.signature,
        }
    }
}
