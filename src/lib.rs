#![cfg_attr(not(any(feature = "std", test, verus_keep_ghost)), no_std)]

extern crate alloc;

pub mod block;
pub mod compact;
pub mod domain;
pub mod ggm;
pub mod merkle;
pub mod proof;
pub mod slice;
#[cfg(verus_keep_ghost)]
pub mod spec;
pub mod tracker;
pub(crate) mod trusted;
pub mod types;
pub mod verify;
pub mod writer;

pub use block::{CoverIter, MAX_LEAVES, Peak, Peaks, peaks, step_block, step_height, tree_height};
pub use compact::reunite_peak;
#[cfg(not(verus_keep_ghost))]
pub use compact::{CoverCandidate, select_greedy_cover};
pub use domain::{
    Domain, ggm_left, ggm_right, hash_leaf, hash_node, hash_seq, hash_sign, hash_unwritten_leaf,
    unwritten_hash,
};
pub use ggm::{BlockSaltCursor, SpineCache, derive_subseed};
pub use merkle::{MerkleStack, TrackedMerkleStack};
pub use proof::{
    AdoptedRun, AdoptionRecord, PeakProof, SeedMode, VerifiedPeak, tree_written_count,
};
#[cfg(not(verus_keep_ghost))]
pub use slice::slice_proof_with;
pub use slice::{KeepPredicate, slice_proof};
pub use tracker::{FrontierBlock, SequenceTracker, StepOutcome, TreeSnapshot};
pub use types::{Digest, Error, NodeHash, PublicKey, RootSeed, Seed, SequenceId, Signature};
pub use verify::{DigestResolver, IdentityResolver, SliceResolver, verify_proof};
#[cfg(not(verus_keep_ghost))]
pub use verify::{ProofVerifier, VerifyProgress, verify_proof_with};
pub use writer::{PreparedStep, StepOutput, Writer};
