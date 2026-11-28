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

/// A 16-octet GGM blinding salt or subtree seed.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct Seed(pub [u8; 16]);

/// Ephemeral 16-octet root of one writer session's GGM salt tree.
///
/// Every session draws a fresh random seed. It salts only the positions that
/// session signs and is never persisted, shared, or derived from the signing
/// key, so a restarted, restored or second writer never reuses a salt.
/// Non-`Copy`, non-`Clone`, and zeroized on drop.
#[derive(PartialEq, Eq)]
pub struct SessionSeed(pub(crate) [u8; 16]);

impl SessionSeed {
    pub closed spec fn bytes_spec(&self) -> [u8; 16] {
        self.0
    }

    /// Construct a `SessionSeed` from 16 uniformly random octets.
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
    /// A peak, opening count or left fold did not match the log's length.
    InvalidPeak,
    /// Runs were empty, overflowed, or did not tile their peak.
    InvalidRuns,
    /// Revealed entries were missing, left over, or absent from the whole proof.
    InvalidEntries,
    /// Seeds were missing or left over for the revealed runs' covers.
    InvalidSeeds,
    /// Hashes were missing or left over for the hidden runs' covers.
    InvalidHashes,
    /// Strict Ed25519 signature verification failed.
    InvalidSignature,
    /// The slice would keep no revealed leaf.
    EmptySlice,
    /// A redacted proof cannot be reunited.
    Redacted,
    /// A prepared signing step no longer matches the writer's log.
    StalePrepared,
}

} // verus!

#[cfg(not(verus_keep_ghost))]
impl Drop for SessionSeed {
    fn drop(&mut self) {
        crate::trusted::zeroize_boundary::zeroize_seed(&mut self.0);
    }
}

#[cfg(not(verus_keep_ghost))]
impl core::fmt::Debug for SessionSeed {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("SessionSeed([REDACTED])")
    }
}

#[cfg(all(not(verus_keep_ghost), feature = "rand"))]
impl SessionSeed {
    /// Draw a fresh uniformly random session seed from OS entropy.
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
            Self::InvalidPeak => "proof does not match the peaks of its log",
            Self::InvalidRuns => "runs do not tile their peak",
            Self::InvalidEntries => "invalid revealed entries",
            Self::InvalidSeeds => "invalid GGM seed count",
            Self::InvalidHashes => "invalid hidden subtree hash count",
            Self::InvalidSignature => "invalid Ed25519 signature",
            Self::EmptySlice => "cannot slice a proof to an empty subset",
            Self::Redacted => "a redacted proof cannot be reunited",
            Self::StalePrepared => "prepared step no longer matches the writer's log",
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
impl From<[u8; 16]> for Seed {
    fn from(b: [u8; 16]) -> Self {
        Self(b)
    }
}
