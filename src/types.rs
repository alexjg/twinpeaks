//! Core commit, author, sequence, seed, and signature value types, plus [`Error`].
//!
//! Twin Peaks authenticates sequences of opaque 32-octet [`Digest`] leaves under an author's
//! 32-octet Ed25519 [`PublicKey`]. Each writer ([`Writer`](crate::Writer) or
//! [`FrontierWriter`](crate::FrontierWriter)) is created with a fresh, ephemeral 16-octet secret
//! [`RootSeed`] from which it derives:
//!
//! - a public 16-octet [`SequenceId`] (`BLAKE3_KEYED(K_SEQ, root_seed)[0..16]`), and
//! - a binary GGM tree of 16-octet [`Seed`] values whose height-0 leaves blind individual
//!   [`Digest`] entries before Merkle hashing into 32-octet [`NodeHash`] nodes.
//!
//! # Secret vs. Public Values
//!
//! - Secret (writer only): [`RootSeed`] is neither `Copy` nor `Clone`, is redacted in [`Debug`],
//!   and is overwritten with zeros on [`Drop`]. It must never be persisted, shared across
//!   processes, or derived deterministically from an Ed25519 signing key.
//! - Disclosed selectively: a [`Seed`] inside a [`PeakProof`](crate::PeakProof) reveals the
//!   blinding salts of the dyadic block it covers and nothing else.
//!   [`redact_proof`](crate::redact_proof) replaces wider ancestor seeds with seeds of revealed
//!   blocks, so excised leaves stay blinded by 128-bit salts, provided every unredacted copy is
//!   then destroyed. These seeds, and the pads in proofs, are ordinary data: this crate wipes
//!   only [`RootSeed`] from memory.
//! - Public: [`Digest`], [`NodeHash`], [`PublicKey`], [`Signature`], and [`SequenceId`].
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// An opaque 32-octet payload digest authenticated as a leaf of a Twin Peaks sequence.
///
/// Twin Peaks treats digests as uninterpreted 32-octet values (typically commit or object hashes
/// computed by the host application). Before entering the Merkle tree, each leaf digest at index
/// `i` is blinded with its 16-octet GGM leaf salt and the sequence ID:
/// `BLAKE3_KEYED(K_LEAF, digest || salt || seq_id)` (specification §2.2, §3.3).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct Digest(pub [u8; 32]);

/// A 32-octet Merkle subtree or tree-root hash.
///
/// A blinded leaf hash, the hash of two sibling nodes, or the blinded hash of an unwritten padding
/// block (specification §2.2, §3.3).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct NodeHash(pub [u8; 32]);

/// A 32-octet compressed Ed25519 public key identifying an author.
///
/// Verification enforces strict Ed25519 rules (canonical encoding and rejection of small-order
/// points, matching `ed25519_dalek::VerifyingKey::verify_strict`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct PublicKey(pub [u8; 32]);

/// A 64-octet Ed25519 signature over a Twin Peaks 32-octet root signing message.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct Signature(pub [u8; 64]);

/// A 16-octet public identifier of one writer's sequence.
///
/// Computed as the first 16 octets of `BLAKE3_KEYED(K_SEQ, root_seed)` (specification §2.2), so
/// distinct random root seeds give distinct IDs with overwhelming probability; a dishonest author
/// can choose one. Safe to transmit, index, and store publicly.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct SequenceId(pub [u8; 16]);

/// A 16-octet GGM subtree seed (for `height > 0`) or leaf blinding salt (for `height == 0`).
///
/// Possession of the `Seed` for an aligned dyadic block `[p, p + 2^h)` lets any party
/// deterministically derive the seeds and leaf salts of all `2^h` leaves inside that block by
/// walking down the GGM tree (specification §3.2), while revealing nothing about sibling blocks.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct Seed(pub [u8; 16]);

/// Ephemeral 16-octet secret root seed of one writer's sequence.
///
/// `RootSeed` sits at height 64 of the writer's GGM tree (`[0, 2^64)`) and also derives the
/// writer's per-signature pads. It deliberately omits `Copy` and `Clone`, formats as
/// `RootSeed([REDACTED])` in [`Debug`], and overwrites its bytes with zeros when dropped.
///
/// # Security
///
/// A `RootSeed` (and the [`Writer`](crate::Writer) or [`FrontierWriter`](crate::FrontierWriter)
/// that owns it) must stay in memory within a single process:
///
/// - Never persist a `RootSeed` to disk, local storage, or snapshots (a crash recovery or VM
///   fork would sign two different digests at the same leaf index, breaking salt hiding and
///   sequence integrity).
/// - Never share a `RootSeed` across threads/tabs/workers or derive it deterministically from the
///   author's Ed25519 signing key; spawn a fresh random `RootSeed` per writer instead.
#[derive(PartialEq, Eq)]
pub struct RootSeed(pub(crate) [u8; 16]);

impl RootSeed {
    pub closed spec fn bytes_spec(&self) -> [u8; 16] {
        self.0
    }

    /// Construct a `RootSeed` from 16 uniformly random octets.
    ///
    /// Prefer `RootSeed::random()` when the `rand` Cargo feature is enabled.
    ///
    /// # Security
    ///
    /// `bytes` must come from a cryptographically secure random source and must never be reused,
    /// persisted, or derived deterministically from long-term signing keys.
    pub fn from_bytes(bytes: [u8; 16]) -> (out: Self)
        ensures out.bytes_spec() == bytes,
    {
        Self(bytes)
    }

    pub(crate) fn as_seed(&self) -> (out: Seed)
        ensures out.0 == self.bytes_spec(),
    {
        Seed(self.0)
    }
}

/// Errors returned by Twin Peaks signing, verification, slicing, reunification and sequence
/// tracking.
///
/// The variants below name the [`FrontierWriter`](crate::FrontierWriter) and
/// [`FrontierTracker`](crate::FrontierTracker) methods that return them. The
/// [`Writer`](crate::Writer) and [`Tracker`](crate::Tracker) methods of the same name return the
/// same errors, except that `Writer::full_proof` and `Tracker::full_proof` can return only
/// [`Error::EmptySequence`]. [`Tracker::resume`](crate::Tracker::resume) and
/// [`Tracker::resume_with_leaves`](crate::Tracker::resume_with_leaves) return
/// [`Error::NotPrefixProof`] or [`Error::CannotAdvance`].
///
/// The enum is `#[non_exhaustive]`: later versions may add variants, so a `match` on it needs a
/// wildcard arm.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
#[non_exhaustive]
pub enum Error {
    /// Author [`PublicKey`] failed Ed25519 point decompression. A key that decodes but has small
    /// order is reported as [`Error::InvalidSignature`] instead.
    ///
    /// Returned by [`verify_proof`](crate::verify_proof), [`reunite_proof`](crate::reunite_proof)
    /// and [`FrontierWriter::complete_step`](crate::FrontierWriter::complete_step) /
    /// [`FrontierWriter::step`](crate::FrontierWriter::step).
    InvalidPublicKey,
    /// Malformed tree geometry: `height >= 64` or `unwritten >= 2^height`, a proof (in any seed
    /// mode) that [`verify_proof`](crate::verify_proof) finds with a height other than the minimal
    /// `ceil_log2(s)` for its span `s = 2^height - unwritten`, `n` outside `1..=MAX_LEAVES` in
    /// [`PeakProof::full_tree`](crate::PeakProof::full_tree), or a Merkle fold that does not
    /// produce a single root at the stated height.
    ///
    /// Returned by [`verify_proof`](crate::verify_proof), [`slice_proof`](crate::slice_proof),
    /// [`redact_proof`](crate::redact_proof), [`reunite_proof`](crate::reunite_proof) and
    /// [`PeakProof::full_tree`](crate::PeakProof::full_tree).
    InvalidGeometry,
    /// Appending `adopted.len() + 1` leaves would take the sequence past
    /// [`MAX_LEAVES`](crate::MAX_LEAVES) (`2^63`). Rotate to a fresh [`FrontierWriter`](crate::FrontierWriter) with
    /// a new random [`RootSeed`].
    ///
    /// Returned by [`FrontierWriter::prepare_step`](crate::FrontierWriter::prepare_step) and
    /// [`FrontierWriter::step`](crate::FrontierWriter::step).
    SequenceFull,
    /// The [`FrontierWriter`](crate::FrontierWriter) has committed another step since the
    /// [`PreparedStep`](crate::PreparedStep) was created, so the prepared step no longer extends
    /// it, or the prepared step was created by another writer (another sequence ID or domain).
    /// Prepare the step again on this writer.
    ///
    /// Returned by [`FrontierWriter::complete_step`](crate::FrontierWriter::complete_step).
    StalePreparedStep,
    /// `run_lengths` was empty, contained a zero-length run, overflowed `u64`, did not sum to the
    /// leaf span `2^height - unwritten`, or (for a `LooseStep` proof) was not the canonical
    /// loose-step run shape.
    ///
    /// Returned by [`verify_proof`](crate::verify_proof), [`slice_proof`](crate::slice_proof) and
    /// [`redact_proof`](crate::redact_proof).
    InvalidRuns,
    /// Proof revealed zero leaves, or `entries.len()` did not equal the sum of revealed runs (or,
    /// in [`PeakProof::full_tree`](crate::PeakProof::full_tree), `n`; in the `full_proof`
    /// methods, the sequence's leaf count).
    ///
    /// Returned by [`verify_proof`](crate::verify_proof), [`slice_proof`](crate::slice_proof),
    /// [`redact_proof`](crate::redact_proof),
    /// [`PeakProof::full_tree`](crate::PeakProof::full_tree),
    /// [`FrontierTracker::full_proof`](crate::FrontierTracker::full_proof) and
    /// [`FrontierWriter::full_proof`](crate::FrontierWriter::full_proof).
    InvalidEntries,
    /// A [`DigestResolver`](crate::DigestResolver) returned `None` for an entry the proof reveals:
    /// for example a [`TableResolver`](crate::TableResolver) index outside its table, or a store
    /// that does not hold the entry. The proof cannot be checked or sliced without that digest.
    ///
    /// Returned by [`verify_proof`](crate::verify_proof), [`slice_proof`](crate::slice_proof),
    /// [`redact_proof`](crate::redact_proof), [`reunite_proof`](crate::reunite_proof) and their
    /// `_with` closure forms.
    UnresolvedEntry,
    /// `seeds.len()` did not match the count required by [`SeedMode`](crate::SeedMode) (`1` for
    /// `LooseStep`, `popcount(s)` for `Prefix` with span `s`, or the total number of dyadic cover
    /// blocks of the revealed runs for `Revealed`), or a revealed leaf is not covered by any
    /// supplied seed (for example, a `LooseStep` proof revealing leaves outside its step block).
    ///
    /// Returned by [`verify_proof`](crate::verify_proof), [`slice_proof`](crate::slice_proof),
    /// [`redact_proof`](crate::redact_proof), [`reunite_proof`](crate::reunite_proof) and
    /// [`PeakProof::full_tree`](crate::PeakProof::full_tree).
    InvalidSeeds,
    /// `hashes.len()` did not match the total number of dyadic cover blocks across hidden runs.
    ///
    /// Returned by [`verify_proof`](crate::verify_proof), [`slice_proof`](crate::slice_proof) and
    /// [`redact_proof`](crate::redact_proof).
    InvalidHashes,
    /// Strict Ed25519 signature verification failed under the supplied [`Domain`](crate::Domain)
    /// and [`PublicKey`]. Also returned when the public key decodes but has small order.
    ///
    /// Returned by [`verify_proof`](crate::verify_proof), [`reunite_proof`](crate::reunite_proof)
    /// and [`FrontierWriter::complete_step`](crate::FrontierWriter::complete_step) /
    /// [`FrontierWriter::step`](crate::FrontierWriter::step).
    InvalidSignature,
    /// Slicing predicate retained zero revealed leaves (`PeakProof` must reveal at least one leaf).
    ///
    /// Returned by [`slice_proof`](crate::slice_proof) and [`redact_proof`](crate::redact_proof).
    EmptySlice,
    /// [`slice_proof`](crate::slice_proof) (a non-redacting boundary slice) was given a proof that
    /// does not carry prefix seeds: a [`SeedMode::Revealed`](crate::SeedMode::Revealed) proof, or a
    /// [`SeedMode::LooseStep`](crate::SeedMode::LooseStep) proof with span greater than 1.
    MissingPrefixSeeds,
    /// Digest count passed to [`reunite_proof`](crate::reunite_proof) did not equal the tree's
    /// leaf span `2^height - unwritten`.
    InvalidReunificationLength,
    /// [`PeakProof::pad`](crate::PeakProof::pad) was absent although `unwritten > 0`, or present
    /// although `unwritten == 0`.
    ///
    /// Returned by [`verify_proof`](crate::verify_proof), [`slice_proof`](crate::slice_proof),
    /// [`redact_proof`](crate::redact_proof), [`reunite_proof`](crate::reunite_proof) and
    /// [`PeakProof::full_tree`](crate::PeakProof::full_tree).
    InvalidPad,
    /// A [`Verified`](crate::Verified) token passed to a
    /// [`FrontierTracker`](crate::FrontierTracker) was verified under a different
    /// [`Domain`](crate::Domain), or its proof is for a different author or sequence ID than the
    /// tracker's.
    ///
    /// Returned by [`FrontierTracker::admit_step`](crate::FrontierTracker::admit_step) and
    /// [`FrontierTracker::advance_from_proof`](crate::FrontierTracker::advance_from_proof).
    WrongSequence,
    /// [`FrontierTracker::admit_step`](crate::FrontierTracker::admit_step) was given a proof that
    /// does not have the loose-proof shape
    /// ([`PeakProof::is_loose_form`](crate::PeakProof::is_loose_form) is `false`).
    NotLooseStep,
    /// An operation that needs the prefix seeds of a whole tree was given a proof whose
    /// `seed_mode` is not [`SeedMode::Prefix`](crate::SeedMode::Prefix).
    ///
    /// Returned by [`reunite_proof`](crate::reunite_proof) and
    /// [`FrontierTracker::advance_from_proof`](crate::FrontierTracker::advance_from_proof).
    NotPrefixProof,
    /// [`FrontierTracker::advance_from_proof`](crate::FrontierTracker::advance_from_proof) was
    /// given a proof whose span is not greater than the tracker's current count.
    StaleProof,
    /// [`FrontierTracker::advance_from_proof`](crate::FrontierTracker::advance_from_proof) could
    /// not extend the tracked prefix: `tail_digests` did not hold exactly the missing digests'
    /// count, the proof's seeds disagree with the tracked frontier, or the root rebuilt from the
    /// tracked frontier and `tail_digests` differs from the proof's verified root.
    CannotAdvance,
    /// A compact proof was requested for a sequence with no leaves yet: a
    /// [`FrontierTracker`](crate::FrontierTracker) that has admitted nothing, or a
    /// [`FrontierWriter`](crate::FrontierWriter) that has completed no step.
    ///
    /// Returned by [`FrontierTracker::full_proof`](crate::FrontierTracker::full_proof) and
    /// [`FrontierWriter::full_proof`](crate::FrontierWriter::full_proof).
    EmptySequence,
}

} // verus!

#[cfg(not(verus_keep_ghost))]
impl Drop for RootSeed {
    fn drop(&mut self) {
        crate::trusted::zeroize_boundary::zeroize_seed(&mut self.0);
    }
}

#[cfg(not(verus_keep_ghost))]
impl core::fmt::Debug for RootSeed {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("RootSeed([REDACTED])")
    }
}

#[cfg(all(not(verus_keep_ghost), feature = "rand"))]
impl RootSeed {
    /// Generate a fresh, uniformly random `RootSeed` from OS entropy (`getrandom`).
    ///
    /// Available when the `rand` Cargo feature (enabled by default) is active.
    ///
    /// # Errors
    ///
    /// Returns [`getrandom::Error`] if the operating system entropy source fails.
    pub fn random() -> Result<Self, getrandom::Error> {
        let mut bytes = [0u8; 16];
        getrandom::fill(&mut bytes)?;
        Ok(Self(bytes))
    }
}

#[cfg(not(verus_keep_ghost))]
impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let msg = match self {
            Self::InvalidPublicKey => "invalid Ed25519 public key",
            Self::InvalidGeometry => {
                "invalid tree geometry: height, unwritten count or Merkle fold"
            }
            Self::SequenceFull => "step would exceed the maximum sequence length (2^63 leaves)",
            Self::StalePreparedStep => {
                "prepared step does not extend this writer (stale or from another writer)"
            }
            Self::InvalidRuns => "invalid run lengths",
            Self::InvalidEntries => "invalid revealed entry count",
            Self::UnresolvedEntry => "a revealed entry could not be resolved to a digest",
            Self::InvalidSeeds => "invalid GGM seed count or seed coverage",
            Self::InvalidHashes => "invalid hidden subtree hash count",
            Self::InvalidSignature => "invalid Ed25519 signature",
            Self::EmptySlice => "cannot slice a proof to an empty subset",
            Self::MissingPrefixSeeds => "boundary slice requires a proof that carries prefix seeds",
            Self::InvalidReunificationLength => {
                "reunification requires all written digests of the tree"
            }
            Self::InvalidPad => "padding pad must be present iff unwritten > 0",
            Self::WrongSequence => {
                "verified proof is for a different domain, author or sequence than the tracker"
            }
            Self::NotLooseStep => "proof is not in canonical loose-step form",
            Self::NotPrefixProof => "operation requires a SeedMode::Prefix proof",
            Self::StaleProof => "proof does not extend beyond the tracked leaf count",
            Self::CannotAdvance => {
                "tail digests, seeds or root are inconsistent with the tracked prefix"
            }
            Self::EmptySequence => "sequence has no leaves to prove",
        };
        f.write_str(msg)
    }
}

#[cfg(all(not(verus_keep_ghost), feature = "std"))]
impl std::error::Error for Error {}

#[cfg(not(verus_keep_ghost))]
impl From<[u8; 32]> for Digest {
    fn from(b: [u8; 32]) -> Self {
        Self(b)
    }
}

#[cfg(not(verus_keep_ghost))]
impl From<[u8; 32]> for PublicKey {
    fn from(b: [u8; 32]) -> Self {
        Self(b)
    }
}

#[cfg(not(verus_keep_ghost))]
impl From<[u8; 64]> for Signature {
    fn from(b: [u8; 64]) -> Self {
        Self(b)
    }
}

#[cfg(not(verus_keep_ghost))]
impl From<[u8; 16]> for SequenceId {
    fn from(b: [u8; 16]) -> Self {
        Self(b)
    }
}

#[cfg(not(verus_keep_ghost))]
impl From<[u8; 16]> for Seed {
    fn from(b: [u8; 16]) -> Self {
        Self(b)
    }
}
