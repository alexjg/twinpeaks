//! Single-root log proofs.
//!
//! An author keeps one append-only log per domain. Its leaves form an MMR whose
//! peaks are bagged oldest first, and one Ed25519 signature covers
//! `(domain, bagged root, n)`. Writer sessions take turns extending the log;
//! each salts the positions it signs from its own fresh GGM root, so a
//! revealed region spanning two sessions is opened by two adjacent revealed
//! runs and no seed ever spans a session boundary.
//!
//! A [`LogProof`] opens the last peaks of the log, in order. Peaks before the
//! first opening are summarised by one bagged digest, the left fold. Each
//! [`PeakOpening`] tiles its peak with explicit [`Run`]s: a hidden run carries
//! the hashes of its minimal aligned cover, a revealed run carries the GGM
//! seeds of its cover and its entries.
use crate::types::{Digest, NodeHash, PublicKey, Seed, Signature};
use alloc::vec::Vec;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Explicit paths: the Verus harness mounts this file with `#[path]`, which
// would otherwise resolve these modules relative to `src/`.
#[path = "log/head.rs"]
pub mod head;
#[path = "log/reunite.rs"]
pub mod reunite;
#[path = "log/slice.rs"]
pub mod slice;
#[cfg(verus_keep_ghost)]
#[path = "log/spec.rs"]
pub mod spec;
#[path = "log/tracker.rs"]
pub mod tracker;
#[path = "log/verify.rs"]
pub mod verify;
#[path = "log/writer.rs"]
pub mod writer;

verus! {

/// A run of consecutive leaves inside one peak opening.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct Run {
    /// Hidden behind the hashes of its cover, or revealed with its cover's seeds.
    pub hidden: bool,
    /// Number of leaves; at least one.
    pub len: u64,
}

/// The opening of one peak: explicit runs tiling it, the seeds of the revealed
/// runs' covers, the hashes of the hidden runs' covers, and the revealed entries.
#[derive(PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug))]
pub struct PeakOpening<R = Digest> {
    pub runs: Vec<Run>,
    pub seeds: Vec<Seed>,
    pub hashes: Vec<NodeHash>,
    pub entries: Vec<R>,
}

/// A proof for some commits of `author`'s log, against the signature over its
/// first `n` leaves.
#[derive(PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug))]
pub struct LogProof<R = Digest> {
    pub author: PublicKey,
    /// Number of leaves the signature covers.
    pub n: u64,
    /// Bag of the peaks before the first opening, when there are any.
    pub left: Option<NodeHash>,
    /// Openings of the remaining peaks, oldest first.
    pub openings: Vec<PeakOpening<R>>,
    /// A redacted proof may never be reunited with other slices.
    pub redacted: bool,
    pub signature: Signature,
}

/// Output of stateless verification of a [`LogProof`].
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct VerifiedLog {
    pub author: PublicKey,
    pub n: u64,
    /// Bagged root the signature covers.
    pub root: NodeHash,
}

} // verus!
