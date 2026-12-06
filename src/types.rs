//! Core commit, author, sequence, seed, and signature value types, plus [`Error`].
//!
//! Twin Peaks authenticates sequences of opaque 32-octet [`Digest`] leaves under an author's
//! 32-octet Ed25519 [`PublicKey`]. Each [`Writer`](crate::Writer) instance generates a fresh,
//! ephemeral 16-octet secret [`RootSeed`] from which it derives:
//!
//! - a public 16-octet [`SequenceId`] (`BLAKE3_KEYED(K_SEQ, root_seed)[0..16]`), and
//! - a binary GGM tree of 16-octet [`Seed`] values whose height-0 leaves blind individual
//!   [`Digest`] entries before Merkle hashing into 32-octet [`NodeHash`] nodes.
//!
//! # Secret vs. Public Values
//!
//! - **Secret (writer-only):** [`RootSeed`] is non-`Copy`, non-`Clone`, redacted in [`Debug`],
//!   and overwritten with zeros on [`Drop`]. It must never be persisted, shared across processes,
//!   or derived deterministically from an Ed25519 signing key.
//! - **Conditionally disclosed:** [`Seed`] values inside a [`PeakProof`](crate::PeakProof) reveal
//!   blinding salts *only* for the dyadic subtrees covered by those seeds; slicing with
//!   `redact = true` replaces wider ancestor seeds with narrower revealed-block seeds so excised
//!   leaves remain blinded by 128-bit salts, provided every unredacted copy is then destroyed.
//!   These seeds are ordinary data: only [`RootSeed`] is wiped from memory by this crate.
//! - **Public:** [`Digest`], [`NodeHash`], [`PublicKey`], [`Signature`], and [`SequenceId`].
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// An opaque 32-octet payload digest authenticated as a leaf of a Twin Peaks sequence.
///
/// Twin Peaks treats digests as uninterpreted 32-octet values (typically commit or object hashes
/// computed by the host application). Before entering the Merkle tree, each leaf digest at index
/// `i` is blinded with its 16-octet GGM leaf salt via [`hash_leaf`](crate::domain::hash_leaf).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct Digest(pub [u8; 32]);

/// A 32-octet Merkle subtree or tree-root hash.
///
/// Produced by [`hash_leaf`](crate::domain::hash_leaf), [`hash_node`](crate::domain::hash_node),
/// or [`hash_unwritten`](crate::domain::hash_unwritten).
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

/// A 16-octet public identifier uniquely naming one [`Writer`](crate::Writer) sequence.
///
/// Computed as the first 16 octets of `BLAKE3_KEYED(K_SEQ, root_seed)` via
/// [`hash_seq`](crate::domain::hash_seq). Safe to transmit, index, and store publicly.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct SequenceId(pub [u8; 16]);

/// A 16-octet GGM subtree seed (for `height > 0`) or leaf blinding salt (for `height == 0`).
///
/// Possession of the `Seed` for an aligned dyadic block `[p, p + 2^h)` lets any party
/// deterministically derive the seeds and leaf salts of all `2^h` leaves inside that block via
/// [`derive_subseed`](crate::ggm::derive_subseed) or
/// [`BlockSaltCursor`](crate::ggm::BlockSaltCursor), while revealing nothing about sibling blocks.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct Seed(pub [u8; 16]);

/// Ephemeral 16-octet secret root seed of a [`Writer`](crate::Writer) sequence.
///
/// `RootSeed` sits at height 64 of the writer's GGM tree (`[0, 2^64)`). It intentionally omits
/// `Copy` and `Clone`, formats as `RootSeed([REDACTED])` in [`Debug`], and overwrites its bytes
/// with zeros when dropped.
///
/// # Security
///
/// A `RootSeed` (and the [`Writer`](crate::Writer) that owns it) **must** stay in memory within a
/// single process:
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

/// Errors returned by Twin Peaks signing, verification, slicing, and reunification.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub enum Error {
    /// Author [`PublicKey`] failed Ed25519 point decompression. A key that decodes but has small
    /// order is reported as [`Error::InvalidSignature`] instead.
    InvalidPublicKey,
    /// Tree bounds (`height < 64` and `unwritten < 2^height`), dyadic peak alignment, sequence
    /// capacity (`MAX_LEAVES`), or `PreparedStep` sequence length check failed.
    InvalidPeak,
    /// `run_lengths` was empty, contained a zero-length run, overflowed `u64`, or did not sum to
    /// the leaf span `2^height - unwritten`.
    InvalidRuns,
    /// Proof revealed zero leaves, or `entries.len()` did not equal the sum of revealed runs.
    InvalidEntries,
    /// `seeds.len()` did not match the count required by [`SeedMode`](crate::SeedMode) (`1` for
    /// `LooseStep`, `popcount(n)` for `Prefix`, or total revealed dyadic cover blocks for
    /// `Revealed`), or cover derivation failed.
    InvalidSeeds,
    /// `hashes.len()` did not match the total number of dyadic cover blocks across hidden runs.
    InvalidHashes,
    /// Strict Ed25519 signature verification failed under the supplied [`Domain`](crate::Domain)
    /// and [`PublicKey`]. Also returned when the public key decodes but has small order.
    InvalidSignature,
    /// Slicing predicate retained zero revealed leaves (`PeakProof` must reveal at least one leaf).
    EmptySlice,
    /// Requested a non-redacting slice (`redact = false`) from a proof that does not carry
    /// prefix-wide seeds ([`SeedMode::Prefix`](crate::SeedMode::Prefix), or `LooseStep` at `n == 1`).
    CannotPreserveWideSeeds,
    /// Reserved error for signature count mismatch against prepared peaks.
    SignatureCountMismatch,
    /// Digest count passed to [`reunite_peak`](crate::reunite_peak) did not equal the tree's
    /// leaf span `2^height - unwritten`.
    InvalidReunificationLength,
    /// [`reunite_peak`](crate::reunite_peak) was called on a proof whose `seed_mode` is not
    /// [`SeedMode::Prefix`](crate::SeedMode::Prefix).
    MissingWideSeed,
    /// [`PeakProof::pad`](crate::PeakProof::pad) was absent although `unwritten > 0`, or present
    /// although `unwritten == 0`.
    InvalidPad,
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
            Self::InvalidPeak => "invalid dyadic peak height or alignment",
            Self::InvalidRuns => "invalid run lengths for peak",
            Self::InvalidEntries => "invalid revealed entry count",
            Self::InvalidSeeds => "invalid GGM seed count",
            Self::InvalidHashes => "invalid hidden subtree hash count",
            Self::InvalidSignature => "invalid Ed25519 signature",
            Self::EmptySlice => "cannot slice peak proof to an empty subset",
            Self::CannotPreserveWideSeeds => {
                "cannot preserve prefix seeds: proof does not carry them"
            }
            Self::SignatureCountMismatch => "signature count does not match prepared peaks",
            Self::InvalidReunificationLength => {
                "reunification requires all written digests of the tree"
            }
            Self::MissingWideSeed => "reunification requires a SeedMode::Prefix proof",
            Self::InvalidPad => "padding pad must be present iff unwritten > 0",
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
