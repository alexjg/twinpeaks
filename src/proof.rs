//! The proof type ([`PeakProof`]), its seed modes ([`SeedMode`]), and the verified summary
//! ([`ProofSummary`]).
//!
//! Every Twin Peaks proof, whether a loose proof for one new commit, a full-tree proof over a
//! whole sequence, a boundary slice, a redacted proof for a fork, or a fallback form, has the
//! same [`PeakProof`] representation (specification §4):
//!
//! 1. Tree geometry (`height`, `unwritten`): the signed binary Merkle tree spans leaf indices
//!    `[0, 2^height)` with `height < 64` and `unwritten < 2^height`. The first
//!    `s = 2^height - unwritten` leaves (`1 <= s <= 2^63`) are the proof's span, and the
//!    trailing `[s, 2^height)` leaves are unwritten padding. Each block `(h, p)` of
//!    `cover(s, unwritten)` hashes to `U(pad, h, p)`, blinded by a per-signature 16-octet `pad`
//!    that the proof carries while `unwritten > 0`. Redaction moves the padding into the hidden
//!    suffix and drops the pad, so a redacted proof has `unwritten == 0` and `s = 2^height`;
//!    on every other proof `s` is the writer's leaf count `n`.
//! 2. Run partition (`first_hidden`, `run_lengths`): `run_lengths` is a non-empty list of
//!    positive `u64` lengths summing to `s`, partitioning `[0, s)` left to right into
//!    alternating hidden and revealed runs (`first_hidden` selects the kind of `run_lengths[0]`).
//! 3. Material (`hashes`, `seeds`, `entries`, `signature`):
//!    - Each hidden run `[pos, pos + c)` consumes `cover(pos, c).len()` subtree hashes from
//!      `hashes`.
//!    - Each revealed run `[pos, pos + c)` consumes `c` leaf entries from `entries`, blinded by
//!      leaf salts derived from `seeds` according to [`SeedMode`].
//!    - `signature` is one Ed25519 signature by `author` over the resulting tree root,
//!      `seq_id`, `height`, and application [`Domain`](crate::Domain), checked strictly.
//!
//! # Generic entry type `R`
//!
//! [`PeakProof<R>`] defaults to `R = Digest` for standalone proofs. Host formats that store a
//! shared digest table (for example, multi-author commit bundle headers) can instantiate
//! `PeakProof<u32>`, convert via [`PeakProof::map_entries`], and resolve entries during
//! verification or slicing with [`TableResolver`](crate::TableResolver) or a custom
//! [`DigestResolver`](crate::DigestResolver).
use crate::block::{MAX_LEAVES, peaks, step_block, tree_height};
#[cfg(verus_keep_ghost)]
use crate::block::{
    block_valid, pow2, pow2_64_eq, pow2_mono, pow2_pos, pow2_u64_shift, spec_peaks,
    spec_step_block, spec_step_block_valid, spec_tree_height,
};
#[cfg(verus_keep_ghost)]
use crate::domain::Domain;
use crate::ggm::derive_subseed;
#[cfg(verus_keep_ghost)]
use crate::ggm::spec_derive_subseed;
#[cfg(verus_keep_ghost)]
use crate::spec::{abstract_peak_proof, spec_verify_proof};
use crate::types::{Digest, Error, NodeHash, PublicKey, Seed, SequenceId, Signature};
#[cfg(verus_keep_ghost)]
use crate::verify::verus_proofs::lemma_fallback_accepted;
use alloc::vec::Vec;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// How GGM blinding seeds are carried in a [`PeakProof`].
///
/// `SeedMode` selects between keyless reunification and redaction:
///
/// - [`SeedMode::LooseStep`] is emitted by a writer ([`Writer`](crate::Writer) or
///   [`FrontierWriter`](crate::FrontierWriter)) for the loose proof of each step.
/// - [`SeedMode::Prefix`] carries the prefix seeds covering all written leaves `[0, n)`, so
///   boundary slices can be reunited into one full-tree proof with
///   [`reunite_proof`](crate::reunite_proof).
/// - [`SeedMode::Revealed`] carries seeds only for blocks of revealed leaves, so hidden and
///   excised leaves stay blinded by 128-bit salts. Redacted proofs and fallback forms use it.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub enum SeedMode {
    /// Redacted mode: `seeds` holds one seed per block of `cover(pos, c)` for each revealed run
    /// `[pos, pos + c)`, in order. No seed covers a hidden or unwritten leaf.
    Revealed,
    /// Prefix mode: `seeds` holds the prefix seeds of `peaks(s) = cover(0, s)` (`popcount(s)`
    /// seeds, where `s = 2^height - unwritten` is the span), covering the written leaves `[0, s)`
    /// and no unwritten leaf. Enables keyless [`reunite_proof`](crate::reunite_proof).
    Prefix,
    /// Loose-step mode: `seeds` holds the step seed, the seed of the newly completed block
    /// `step_block(s) = (ctz(s), s - 2^ctz(s))` ending at leaf `k = s - 1`.
    LooseStep,
}

/// A Twin Peaks proof authenticating a non-empty subset of the leaves of one signed sequence
/// tree (specification §4.1).
///
/// This type defines the logical proof structure without prescribing a wire codec;
/// embeddings serialize fields in whatever framing suits their container format and pass the
/// reconstructed struct to [`verify_proof`](crate::verify_proof),
/// [`slice_proof`](crate::slice_proof), or [`reunite_proof`](crate::reunite_proof).
#[derive(PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug))]
pub struct PeakProof<R = Digest> {
    /// Ed25519 public key of the signing author.
    pub author: PublicKey,
    /// Public 16-octet identifier of the writer sequence.
    pub seq_id: SequenceId,
    /// Binary Merkle tree height (`height < 64`), spanning leaf capacity `2^height`.
    pub height: u8,
    /// Number of trailing unwritten padding leaves `[s, 2^height)` after the span `s`
    /// (`unwritten < 2^height`). Always `0` on proofs produced by
    /// [`redact_proof`](crate::redact_proof).
    pub unwritten: u64,
    /// The per-signature 16-octet pad `pad_n` blinding the padding blocks of
    /// `cover(s, unwritten)`. Must be `Some` iff `unwritten > 0`; redaction drops it.
    pub pad: Option<Seed>,
    /// Whether `run_lengths[0]` is a hidden run (`true`) or a revealed run (`false`).
    pub first_hidden: bool,
    /// Non-empty alternating hidden and revealed run lengths partitioning the span
    /// `[0, 2^height - unwritten)`. Every element must be `>= 1`.
    pub run_lengths: Vec<u64>,
    /// How `seeds` maps onto the revealed leaves of `[0, 2^height - unwritten)`.
    pub seed_mode: SeedMode,
    /// 16-octet GGM seeds, left to right, as `seed_mode` specifies.
    pub seeds: Vec<Seed>,
    /// 32-octet Merkle subtree hashes of the blocks of the cover of each hidden run, left to
    /// right.
    pub hashes: Vec<NodeHash>,
    /// Revealed leaf entries (`Digest` values or table keys `R`), left to right.
    pub entries: Vec<R>,
    /// The 64-octet Ed25519 signature over the root message
    /// `BLAKE3_KEYED(K_SIGN(domain), root || seq_id || BE1(height))` (specification §3.4).
    pub signature: Signature,
}

/// Authenticated tree summary carried by the [`Verified`](crate::Verified) token that
/// [`verify_proof`](crate::verify_proof) returns (see [`Verified::summary`](crate::Verified::summary)),
/// and returned by [`reunite_proof`](crate::reunite_proof).
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct ProofSummary {
    /// Verified Ed25519 public key of the author.
    pub author: PublicKey,
    /// Sequence identifier bound into the verified root signature.
    pub seq_id: SequenceId,
    /// Verified tree height (`height < 64`).
    pub height: u8,
    /// Trailing unwritten leaf count (`unwritten < 2^height`).
    pub unwritten: u64,
    /// Rebuilt 32-octet Merkle root authenticated by the signature.
    pub root: NodeHash,
    /// Seed coverage mode of the verified proof.
    pub seed_mode: SeedMode,
}

impl ProofSummary {
    /// Return the leaf span `2^height - unwritten` of this verified tree (`Some(s)` with
    /// `1 <= s <= 2^63` for every valid `ProofSummary`).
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
pub(crate) fn tree_leaf_span(height: u8, unwritten: u64) -> (out: Option<u64>)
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

/// Shape of the canonical zero-hash full-tree proof over `n` written leaves that
/// [`PeakProof::full_tree`] builds: minimal height, one revealed run of `n`, `SeedMode::Prefix`
/// with `popcount(n)` seeds, a pad exactly when the tree has padding, no hashes and `n` entries.
pub open spec fn spec_is_full_tree<R>(proof: &PeakProof<R>, n: u64) -> bool {
    &&& 1 <= n <= MAX_LEAVES
    &&& spec_tree_bounds(proof.height, proof.unwritten)
    &&& proof.height as nat == spec_tree_height(n as nat)
    &&& spec_leaf_span(proof.height, proof.unwritten) == n as nat
    &&& !proof.first_hidden
    &&& proof.run_lengths@ == seq![n]
    &&& proof.seed_mode == SeedMode::Prefix
    &&& proof.seeds@.len() == spec_peaks(n as nat).len()
    &&& (proof.pad is Some <==> proof.unwritten > 0)
    &&& proof.hashes@.len() == 0
    &&& proof.entries@.len() == n as nat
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

    /// Construct a full-tree proof (`SeedMode::Prefix`, `hashes = []`) authenticating all `n`
    /// written leaves `[0, n)` using `prefix_seeds` (one seed per block of `peaks(n)`,
    /// `popcount(n)` in all) and the `pad` of the signed tree (`Some` iff `n` is not a power of
    /// two), both typically obtained from
    /// [`FrontierTracker::snapshot`](crate::FrontierTracker::snapshot). Most callers need only
    /// [`Tracker::full_proof`](crate::Tracker::full_proof) or
    /// [`Writer::full_proof`](crate::Writer::full_proof), which build this proof from their own
    /// state and leaf log ([`FrontierTracker::full_proof`](crate::FrontierTracker::full_proof)
    /// and [`FrontierWriter::full_proof`](crate::FrontierWriter::full_proof) do the same with
    /// entries from the caller).
    ///
    /// Sets `height = ceil_log2(n)` and `unwritten = 2^height - n`. Checks only the shape of the
    /// inputs: it does not verify `signature`, the seeds or the entries; call
    /// [`verify_proof`](crate::verify_proof) if constructing from untrusted inputs.
    ///
    /// # Errors
    ///
    /// Checked in this order:
    ///
    /// - [`Error::InvalidGeometry`] if `n == 0` or `n > MAX_LEAVES` (`2^63`).
    /// - [`Error::InvalidEntries`] if `entries.len() != n`.
    /// - [`Error::InvalidSeeds`] if `prefix_seeds.len() != popcount(n)`.
    /// - [`Error::InvalidPad`] if `pad.is_some()` differs from `unwritten > 0`.
    #[allow(clippy::vec_init_then_push)]
    pub fn full_tree(
        author: PublicKey,
        seq_id: SequenceId,
        n: u64,
        prefix_seeds: Vec<Seed>,
        pad: Option<Seed>,
        entries: Vec<R>,
        signature: Signature,
    ) -> (out: Result<Self, Error>)
        ensures
            (out == Err::<Self, Error>(Error::InvalidGeometry)) <==> (n < 1 || n > MAX_LEAVES),
            (out == Err::<Self, Error>(Error::InvalidEntries)) <==> (1 <= n <= MAX_LEAVES
                && entries@.len() != n as nat),
            (out == Err::<Self, Error>(Error::InvalidSeeds)) <==> (1 <= n <= MAX_LEAVES
                && entries@.len() == n as nat
                && prefix_seeds@.len() != spec_peaks(n as nat).len()),
            (out == Err::<Self, Error>(Error::InvalidPad)) <==> (1 <= n <= MAX_LEAVES
                && entries@.len() == n as nat
                && prefix_seeds@.len() == spec_peaks(n as nat).len()
                && ((pad is Some) != ((n as nat) < pow2(spec_tree_height(n as nat))))),
            match out {
                Ok(out) => {
                    &&& 1 <= n <= MAX_LEAVES
                    &&& entries@.len() == n as nat
                    &&& prefix_seeds@.len() == spec_peaks(n as nat).len()
                    &&& (pad is Some <==> out.unwritten > 0)
                    &&& out.author == author
                    &&& out.seq_id == seq_id
                    &&& spec_tree_bounds(out.height, out.unwritten)
                    &&& out.height as nat == spec_tree_height(n as nat)
                    &&& spec_leaf_span(out.height, out.unwritten) == n as nat
                    &&& !out.first_hidden
                    &&& out.run_lengths@ == seq![n]
                    &&& out.seed_mode == SeedMode::Prefix
                    &&& out.seeds@ == prefix_seeds@
                    &&& out.pad == pad
                    &&& out.hashes@.len() == 0
                    &&& out.entries@ == entries@
                    &&& out.signature == signature
                }
                Err(e) => e == Error::InvalidGeometry || e == Error::InvalidEntries
                    || e == Error::InvalidSeeds || e == Error::InvalidPad,
            },
    {
        if n == 0 || n > MAX_LEAVES {
            return Err(Error::InvalidGeometry);
        }
        if entries.len() as u64 != n {
            return Err(Error::InvalidEntries);
        }
        if prefix_seeds.len() != peaks(n).len() {
            return Err(Error::InvalidSeeds);
        }
        let h = tree_height(n);
        proof { pow2_u64_shift(h); }
        let cap: u64 = 1u64 << h;
        let unwritten = cap - n;
        if pad.is_some() != (unwritten > 0) {
            return Err(Error::InvalidPad);
        }
        let mut run_lengths = Vec::with_capacity(1);
        run_lengths.push(n);
        Ok(Self {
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
        })
    }

    /// Whether this proof carries unredacted prefix seeds (`self.seed_mode == SeedMode::Prefix`).
    pub fn has_prefix_seeds(&self) -> (out: bool)
        ensures out == (self.seed_mode == SeedMode::Prefix),
    {
        matches!(self.seed_mode, SeedMode::Prefix)
    }

    /// Whether this proof has the loose-proof shape a writer emits:
    /// `SeedMode::LooseStep`, minimal `height = ceil_log2(s)` for its span `s`, one seed, one
    /// entry at leaf `k = s - 1`, and a hidden run `[0, k)` when `k > 0`.
    ///
    /// Checks the shape only; run [`verify_proof`](crate::verify_proof) to check hash counts
    /// and the signature.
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

    /// If this proof has the loose-proof shape, return its leaf index `k = s - 1`.
    #[allow(clippy::manual_map)]
    pub fn loose_leaf_index(&self) -> (out: Option<u64>)
        ensures
            match out {
                Some(k) => spec_is_loose_form(self)
                    && k as nat == spec_leaf_span(self.height, self.unwritten) - 1
                    && k < MAX_LEAVES,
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
    /// Convert a loose proof (`SeedMode::LooseStep`, `seeds = [step_seed]`) into its fallback
    /// form, a standalone one-leaf proof in `SeedMode::Revealed` with `seeds = [salt[k]]`
    /// (specification §7.2).
    ///
    /// A tracker's `admit_step` ([`Tracker::admit_step`](crate::Tracker::admit_step),
    /// [`FrontierTracker::admit_step`](crate::FrontierTracker::admit_step)) calls it when a loose
    /// commit arrives out of order or its seeds or root do not match the tracked frontier, and
    /// hosts call it directly when a commit fails their own causality checks. Deriving the leaf
    /// salt `salt[k]` takes at most `ctz(s)` GGM hashes; `hashes`, `unwritten` and `pad` are
    /// unchanged, and no salt of a leaf in `[0, k)` is disclosed.
    ///
    /// Returns `None` exactly when this proof does not have the loose-proof shape
    /// ([`PeakProof::is_loose_form`] is `false`). Like `is_loose_form`, it checks shape only; it
    /// does not verify the proof.
    ///
    /// The fallback verifies whenever the loose proof does (proved in Verus): if the
    /// specification accepts this proof under some [`Domain`](crate::Domain) over some resolved
    /// digests, it accepts the fallback under that domain over the same digests, with the same
    /// root. The two feed the same blocks to the Merkle fold; only the way the leaf's salt is
    /// supplied differs. So [`verify_proof`](crate::verify_proof) returns `Ok` on the fallback,
    /// with the same root and resolver, whenever it returns `Ok` on this proof.
    #[allow(clippy::vec_init_then_push)]
    pub fn convert_loose_to_fallback(&self) -> (out: Option<Self>)
        ensures
            out is None <==> !spec_is_loose_form(self),
            match out {
                Some(out) => {
                    &&& out.author == self.author
                    &&& out.seq_id == self.seq_id
                    &&& out.height == self.height
                    &&& out.unwritten == self.unwritten
                    &&& out.pad == self.pad
                    &&& out.first_hidden == self.first_hidden
                    &&& out.run_lengths@ == self.run_lengths@
                    &&& out.seed_mode == SeedMode::Revealed
                    &&& out.seeds@ == seq![({
                        let n = spec_leaf_span(self.height, self.unwritten);
                        let sb = spec_step_block(n);
                        spec_derive_subseed(
                            self.seq_id,
                            sb.height as nat,
                            sb.start as nat,
                            self.seeds@[0],
                            0,
                            (n - 1) as nat,
                        )
                    })]
                    &&& out.hashes@ == self.hashes@
                    &&& out.entries@ == self.entries@
                    &&& out.signature == self.signature
                    &&& forall|domain: Domain, digests: Seq<Digest>|
                        #[trigger] spec_verify_proof(domain, abstract_peak_proof(self, digests)) is Some
                        ==> spec_verify_proof(domain, abstract_peak_proof(&out, digests))
                            == spec_verify_proof(domain, abstract_peak_proof(self, digests))
                }
                None => true,
            },
    {
        let k = self.loose_leaf_index()?;
        let n = k + 1;
        let sb = step_block(n);
        proof {
            pow2_64_eq();
            spec_step_block_valid(n);
        }
        let salt_k = derive_subseed(&self.seq_id, sb.height, sb.start, self.seeds[0], 0, k);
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
        let out = Self {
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
        };
        proof {
            assert forall|domain: Domain, digests: Seq<Digest>|
                #[trigger] spec_verify_proof(domain, abstract_peak_proof(self, digests)) is Some
                implies spec_verify_proof(domain, abstract_peak_proof(&out, digests))
                    == spec_verify_proof(domain, abstract_peak_proof(self, digests)) by {
                lemma_fallback_accepted(domain, abstract_peak_proof(self, digests), abstract_peak_proof(&out, digests));
            }
        }
        Some(out)
    }
}

} // verus!

#[cfg(not(verus_keep_ghost))]
impl<R> PeakProof<R> {
    /// Map the revealed entries in order, leaving every other field unchanged.
    ///
    /// Used to translate between standalone `PeakProof<Digest>` proofs and deduplicated
    /// `PeakProof<u32>` proofs indexing an external digest table (paired with
    /// [`TableResolver`](crate::TableResolver)).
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
