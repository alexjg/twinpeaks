//! Core fixed-width cryptographic value types and error enum for Twin Peaks.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// An opaque 32-octet digest authenticated as a leaf of a Twin Peaks sequence.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct Digest(pub [u8; 32]);

/// A 32-octet Merkle node or root hash.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct NodeHash(pub [u8; 32]);

/// A 32-octet Ed25519 public key identifying an author.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct PublicKey(pub [u8; 32]);

/// A 64-octet Ed25519 signature.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct Signature(pub [u8; 64]);

/// A 16-octet public sequence identifier derived from a writer's secret `RootSeed`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct SequenceId(pub [u8; 16]);

/// A 16-octet GGM blinding salt or subtree seed.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct Seed(pub [u8; 16]);

/// Ephemeral 16-octet secret root seed of a `Writer` sequence (non-Copy, non-Clone, zeroized on drop).
#[derive(PartialEq, Eq)]
pub struct RootSeed(pub(crate) [u8; 16]);

impl RootSeed {
    pub closed spec fn bytes_spec(&self) -> [u8; 16] {
        self.0
    }

    /// Construct a `RootSeed` from 16 uniformly random octets.
    ///
    /// Callers MUST NOT persist, share, or reuse a `RootSeed` across processes (§6.4).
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

/// Errors returned by Twin Peaks verification, slicing, reunification, and signing.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub enum Error {
    /// Public key failed Ed25519 decoding or strict validation.
    InvalidPublicKey,
    /// Peak height/start alignment or `start + 2^height < 2^64` violated.
    InvalidPeak,
    /// Run lengths were empty, contained zero, overflowed, or did not sum to `2^height`.
    InvalidRuns,
    /// Proof revealed zero entries or `entries.len()` did not match total revealed length.
    InvalidEntries,
    /// Seed count did not match `wide_seeds` or revealed cover block count.
    InvalidSeeds,
    /// Hidden hash count did not match hidden cover block count.
    InvalidHashes,
    /// Strict Ed25519 signature verification failed.
    InvalidSignature,
    /// Requested slice subset retained zero revealed leaves.
    EmptySlice,
    /// Cannot emit a non-redacting (`wide_seeds = true`) slice from an already-redacted proof.
    CannotPreserveWideSeeds,
    /// Supplied signature count did not match the number of peaks in `PreparedStep`.
    SignatureCountMismatch,
    /// Supplied digest count did not match `2^height` for peak reunification.
    InvalidReunificationLength,
    /// Proof does not carry a peak-wide seed required for keyless reunification.
    MissingWideSeed,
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
    /// Generate a fresh uniformly random `RootSeed` from OS entropy.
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
                "cannot preserve wide_seeds on an already-redacted proof"
            }
            Self::SignatureCountMismatch => "signature count does not match prepared peaks",
            Self::InvalidReunificationLength => "reunification requires exactly 2^height digests",
            Self::MissingWideSeed => "reunification requires a wide_seeds = true proof",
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
