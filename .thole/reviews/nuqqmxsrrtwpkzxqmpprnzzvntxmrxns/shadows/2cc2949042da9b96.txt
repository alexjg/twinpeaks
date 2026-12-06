//! Universal commit-sequence proof ([`PeakProof`]), seed modes ([`SeedMode`]), and adoption records.
//!
//! Every Twin Peaks proof—whether freshly emitted for a single incremental commit, compacted over
//! an entire sequence prefix, sliced along a fragment boundary, or cryptographically redacted on a
//! history fork—has the same logical [`PeakProof`] representation:
//!
//! 1. **Tree geometry (`height`, `unwritten`):** The signed binary Merkle tree spans leaf indices
//!    `[0, 2^height)` with `height < 64` and `unwritten < 2^height`. The first
//!    `n = 2^height - unwritten` leaves (`1 <= n <= 2^63`) are *written* leaves, and the trailing
//!    `[n, 2^height)` leaves are unwritten padding. Each block `(h, p)` of `cover(n, unwritten)`
//!    hashes to `U(pad, h, p)`, blinded by a per-signature 16-octet `pad` carried in the proof
//!    while `unwritten > 0` and dropped (together with `unwritten`) by redaction.
//! 2. **Run partition (`first_hidden`, `run_lengths`):** `run_lengths` is a non-empty list of
//!    strictly positive `u64` lengths summing to `n`, partitioning `[0, n)` left-to-right into
//!    alternating hidden and revealed runs (`first_hidden` selects the kind of `run_lengths[0]`).
//! 3. **Material (`hashes`, `seeds`, `entries`, `signature`):**
//!    - Each hidden run `[pos, pos + c)` consumes `cover(pos, c).len()` subtree hashes from
//!      `hashes`.
//!    - Each revealed run `[pos, pos + c)` consumes `c` leaf entries from `entries`, blinded by
//!      leaf salts derived from `seeds` according to [`SeedMode`].
//!    - `signature` is a single strict Ed25519 signature by `author` over the resulting tree root,
//!      `seq_id`, `height`, and application [`Domain`](crate::Domain).
//!
//! # Generic Entry Reference `R`
//!
//! [`PeakProof<R>`] defaults to `R = Digest` for standalone proofs. Host formats that store a
//! shared digest table (for example, multi-author commit bundle headers) can instantiate
//! `PeakProof<u32>`, convert via [`PeakProof::map_entries`], and resolve entries during
//! verification or slicing with [`SliceResolver`](crate::SliceResolver) or a custom
//! [`DigestResolver`](crate::DigestResolver).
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

/// How GGM blinding seeds are carried in a [`PeakProof`].
///
/// `SeedMode` controls the trade-off between keyless reunification and cryptographic redaction:
///
/// - [`SeedMode::LooseStep`] is emitted by [`Writer`](crate::Writer) for incremental 1-leaf steps.
/// - [`SeedMode::Prefix`] covers all written leaves `[0, n)` so split boundary slices can be
///   reunited into a single zero-hash proof via [`reunite_peak`](crate::reunite_peak).
/// - [`SeedMode::Revealed`] restricts seeds strictly to revealed subtrees so hidden and excised
///   leaves retain 128-bit salt hiding.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub enum SeedMode {
    /// Redacted per-revealed-block mode: `seeds` holds one seed per aligned dyadic block in
    /// `cover(pos, c)` across all revealed runs. Zero seeds cover any hidden or unwritten leaf.
    Revealed,
    /// Unredacted prefix-wide mode: `seeds` holds `peaks(n) = cover(0, n)` (`popcount(n)` seeds,
    /// where `n = 2^height - unwritten`), covering all written leaves `[0, n)` and zero unwritten
    /// leaves `[n, 2^height)`. Enables keyless [`reunite_peak`](crate::reunite_peak) compaction.
    Prefix,
    /// Canonical incremental step mode: `seeds` holds one 16-octet seed covering the newly
    /// completed dyadic block `step_block(n) = (ctz(n), n - 2^ctz(n))` ending at leaf `k = n - 1`.
    LooseStep,
}

/// Logical Twin Peaks proof authenticating a non-empty subset of leaves of one signed sequence
/// tree.
///
/// This type intentionally defines the logical proof structure without prescribing a wire codec;
/// embeddings serialize fields in whatever framing suits their container format and pass the
/// reconstructed struct to [`verify_proof`](crate::verify_proof),
/// [`slice_proof`](crate::slice_proof), or [`reunite_peak`](crate::reunite_peak).
#[derive(PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug))]
pub struct PeakProof<R = Digest> {
    /// Ed25519 public key of the signing author.
    pub author: PublicKey,
    /// Public 16-octet identifier of the writer sequence.
    pub seq_id: SequenceId,
    /// Binary Merkle tree height (`height < 64`), spanning leaf capacity `2^height`.
    pub height: u8,
    /// Number of trailing unwritten padding leaves in `[n, 2^height)` (`unwritten < 2^height`).
    /// Always `0` on redacted fork proofs produced with `redact = true`.
    pub unwritten: u64,
    /// Per-signature 16-octet padding pad `pad_n` blinding the unwritten padding blocks of
    /// `cover(n, unwritten)`. Must be `Some` iff `unwritten > 0`; redaction drops it.
    pub pad: Option<Seed>,
    /// Whether `run_lengths[0]` is a hidden run (`true`) or a revealed run (`false`).
    pub first_hidden: bool,
    /// Non-empty alternating hidden/revealed run lengths partitioning `[0, 2^height - unwritten)`.
    /// Every element must be `>= 1`.
    pub run_lengths: Vec<u64>,
    /// How `seeds` maps onto the revealed leaves of `[0, 2^height - unwritten)`.
    pub seed_mode: SeedMode,
    /// 16-octet GGM subtree seeds ordered left-to-right according to `seed_mode`.
    pub seeds: Vec<Seed>,
    /// 32-octet Merkle subtree hashes for minimal dyadic covers of all hidden runs, left-to-right.
    pub hashes: Vec<NodeHash>,
    /// Revealed leaf entries (`Digest` values or table keys `R`), ordered left-to-right.
    pub entries: Vec<R>,
    /// Single 64-octet Ed25519 signature over `hash_sign(domain, root, seq_id, height)`.
    pub signature: Signature,
}

/// Authenticated tree summary returned after [`verify_proof`](crate::verify_proof) or
/// [`ProofVerifier`](crate::ProofVerifier) succeeds.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct VerifiedPeak {
    /// Verified Ed25519 public key of the author.
    pub author: PublicKey,
    /// Sequence identifier bound into the verified root signature.
    pub seq_id: SequenceId,
    /// Verified tree height (`height < 64`).
    pub height: u8,
    /// Trailing unwritten leaf count (`unwritten < 2^height`).
    pub unwritten: u64,
    /// Reconstructed 32-octet Merkle root authenticated by the signature.
    pub root: NodeHash,
    /// Seed coverage mode of the verified proof.
    pub seed_mode: SeedMode,
}

impl VerifiedPeak {
    /// Return the leaf span `2^height - unwritten` of this verified tree (`Some(s)` with
    /// `1 <= s <= 2^63` for every valid `VerifiedPeak`).
    ///
    /// For a proof that has not been redacted this is the writer's leaf count `n`. A redacted
    /// proof has `unwritten == 0`, so its span is `2^height`: an upper bound on `n`, not `n`.
    pub fn leaf_span(&self) -> (out: Option<u64>)
        ensures
            match out {
                Some(n) => spec_tree_bounds(self.height, self.unwritten)
                    && n as nat == spec_leaf_span(self.height, self.unwritten)
                    && n >= 1 && n <= MAX_LEAVES,
                None => !spec_tree_bounds(self.height, self.unwritten),
            },
    {
        tree_leaf_span(self.height, self.unwritten)
    }
}

/// One contiguous run of same-author digests adopted into a writer sequence step.
#[derive(PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug))]
pub enum AdoptedRun {
    /// Adopted digests carried inline.
    Digests(Vec<Digest>),
    /// Reference to leaves `start .. start + count` of another sequence by the same author.
    SeqRun {
        /// Source sequence identifier belonging to the same author.
        seq_id: SequenceId,
        /// Starting leaf index in `seq_id`.
        start: u64,
        /// Number of contiguous leaves adopted from `seq_id`.
        count: u64,
    },
}

/// Metadata emitted alongside [`StepOutput::own_proof`](crate::StepOutput::own_proof) when a
/// writer adopts one or more previously signed same-author digests in the same step.
///
/// Because Twin Peaks signs a single tree root per step regardless of how many digests are
/// adopted, no extra signatures are needed—only the 16-octet GGM seeds (`extra_seeds`) for any
/// newly completed frontier blocks prior to `step_block(next_n)` so receivers can advance their
/// [`SequenceTracker`](crate::SequenceTracker).
#[derive(PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug))]
pub struct AdoptionRecord {
    /// Ordered list of adopted digest runs appended immediately before the writer's own digest.
    pub adopted: Vec<AdoptedRun>,
    /// 16-octet GGM seeds for newly completed frontier blocks in `peaks(next_n)` other than the
    /// final `step_block(next_n)` (whose seed is already in `own_proof.seeds[0]`).
    pub extra_seeds: Vec<Seed>,
}

/// Pure predicate checking valid tree bounds: `height < 64` and `unwritten < 2^height`.
pub open spec fn spec_tree_bounds(height: u8, unwritten: u64) -> bool {
    height < 64 && (unwritten as nat) < pow2(height as nat)
}

/// Leaf span `2^height - unwritten` (meaningful when `spec_tree_bounds`).
pub open spec fn spec_leaf_span(height: u8, unwritten: u64) -> nat {
    (pow2(height as nat) - (unwritten as nat)) as nat
}

/// Validate tree geometry `(height, unwritten)` and return the leaf span
/// `s = 2^height - unwritten` (`1 <= s <= 2^63`): the leaves partitioned by `run_lengths`. It equals
/// the writer's leaf count `n` except on redacted proofs, where it is `2^height`.
///
/// Returns `None` if `height >= 64` or `unwritten >= 2^height`.
pub fn tree_leaf_span(height: u8, unwritten: u64) -> (out: Option<u64>)
    ensures
        match out {
            Some(n) => spec_tree_bounds(height, unwritten)
                && n as nat == spec_leaf_span(height, unwritten)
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
        let n = spec_leaf_span(proof.height, proof.unwritten);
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
    /// Return the leaf span `2^height - unwritten` partitioned by `run_lengths`, or `None` if
    /// `height >= 64` or `unwritten >= 2^height`.
    ///
    /// For a proof that has not been redacted this is the writer's leaf count `n`. A redacted
    /// proof has `unwritten == 0`, so its span is `2^height`: an upper bound on `n`, not `n`.
    pub fn leaf_span(&self) -> (out: Option<u64>)
        ensures
            match out {
                Some(n) => spec_tree_bounds(self.height, self.unwritten)
                    && n as nat == spec_leaf_span(self.height, self.unwritten)
                    && n >= 1 && n <= MAX_LEAVES,
                None => !spec_tree_bounds(self.height, self.unwritten),
            },
    {
        tree_leaf_span(self.height, self.unwritten)
    }

    /// Construct a canonical zero-hash full-tree proof (`SeedMode::Prefix`, `hashes = []`)
    /// authenticating all `n` written leaves `[0, n)` using `prefix_seeds` (`peaks(n)` seeds) and
    /// the padding `pad` of the signed tree (`Some` iff `n` is not a power of two), both typically
    /// obtained from [`SequenceTracker::snapshot`](crate::SequenceTracker::snapshot).
    ///
    /// Sets `height = ceil_log2(n)` and `unwritten = 2^height - n`. Does not verify `signature`;
    /// call [`verify_proof`](crate::verify_proof) if constructing from untrusted inputs.
    ///
    /// # Panics / Preconditions
    ///
    /// Callers must pass `1 <= n <= MAX_LEAVES` (`2^63`, [`MAX_LEAVES`](crate::block::MAX_LEAVES)).
    /// Passing `n == 0` or `n > MAX_LEAVES` violates the Verus precondition and may underflow or
    /// shift out of range.
    #[allow(clippy::vec_init_then_push)]
    pub fn full_peak(
        author: PublicKey,
        seq_id: SequenceId,
        n: u64,
        prefix_seeds: Vec<Seed>,
        pad: Option<Seed>,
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
            spec_leaf_span(out.height, out.unwritten) == n as nat,
            !out.first_hidden,
            out.run_lengths@ == seq![n],
            out.seed_mode == SeedMode::Prefix,
            out.seeds@ == prefix_seeds@,
            out.pad == pad,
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
            pad,
            first_hidden: false,
            run_lengths,
            seed_mode: SeedMode::Prefix,
            seeds: prefix_seeds,
            hashes: Vec::new(),
            entries,
            signature,
        }
    }

    /// Whether this proof carries unredacted prefix-wide seeds (`self.seed_mode == SeedMode::Prefix`).
    pub fn is_prefix_seeds(&self) -> (out: bool)
        ensures out == (self.seed_mode == SeedMode::Prefix),
    {
        matches!(self.seed_mode, SeedMode::Prefix)
    }

    /// Whether this proof has the canonical single-entry loose-step shape emitted by
    /// [`Writer`](crate::Writer) (`SeedMode::LooseStep`, minimal `height = ceil_log2(n)`, 1 seed,
    /// 1 entry at leaf `k = n - 1`, and hidden prefix `[0, k)` when `k > 0`).
    ///
    /// Note: checks structural shape only; run [`verify_proof`](crate::verify_proof) to validate
    /// hash counts and cryptographic authenticity.
    pub fn is_loose_form(&self) -> (out: bool)
        ensures out == spec_is_loose_form(self),
    {
        let n = match self.leaf_span() {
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
                    && k as nat == spec_leaf_span(self.height, self.unwritten) - 1,
                None => !spec_is_loose_form(self),
            },
    {
        if !self.is_loose_form() {
            return None;
        }
        match self.leaf_span() {
            Some(n) => Some(n - 1),
            None => None,
        }
    }
}

impl<R: Copy> PeakProof<R> {
    /// Convert a canonical loose-form proof (`SeedMode::LooseStep`, `seeds = [step_seed]`)
    /// into a self-contained 1-leaf redacted proof (`SeedMode::Revealed`, `seeds = [salt[k]]`).
    ///
    /// Used automatically by [`SequenceTracker::admit_step`](crate::SequenceTracker::admit_step)
    /// when a loose commit arrives out of order or fails frontier seed consistency: deriving the
    /// single leaf salt `salt[k]` takes at most `ctz(n)` GGM hashes, leaves `hashes`, `unwritten`,
    /// and `pad` unchanged, and discloses zero blinding salts for `[0, k)`.
    ///
    /// # Panics / Preconditions
    ///
    /// `self.is_loose_form()` **must** be `true` (checked statically for Verus callers). Calling
    /// this method on a proof that is not in canonical loose form may panic (for example, indexing
    /// `self.seeds[0]`) or derive a bogus seed.
    #[allow(clippy::vec_init_then_push)]
    pub fn convert_loose_to_fallback(&self) -> (out: Self)
        requires spec_is_loose_form(self),
        ensures
            out.author == self.author,
            out.seq_id == self.seq_id,
            out.height == self.height,
            out.unwritten == self.unwritten,
            out.pad == self.pad,
            out.first_hidden == self.first_hidden,
            out.run_lengths@ == self.run_lengths@,
            out.seed_mode == SeedMode::Revealed,
            out.seeds@ == seq![({
                let n = spec_leaf_span(self.height, self.unwritten);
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
        let n = match self.leaf_span() {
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
            pad: self.pad,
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
    /// Transform revealed entry values in order while leaving all cryptographic proof metadata
    /// untouched.
    ///
    /// Commonly used to translate between standalone `PeakProof<Digest>` proofs and deduplicated
    /// `PeakProof<u32>` proofs indexing an external digest table (paired with
    /// [`SliceResolver`](crate::SliceResolver)).
    pub fn map_entries<U>(self, f: impl FnMut(R) -> U) -> PeakProof<U> {
        PeakProof {
            author: self.author,
            seq_id: self.seq_id,
            height: self.height,
            unwritten: self.unwritten,
            pad: self.pad,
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
