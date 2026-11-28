#![cfg_attr(not(any(feature = "std", test, verus_keep_ghost)), no_std)]

extern crate alloc;

pub mod block;
pub mod domain;
pub mod ggm;
pub mod log;
pub mod merkle;
pub mod resolve;
pub(crate) mod trusted;
pub mod types;

pub use block::{CoverIter, Peak, Peaks, peaks, step_height};
pub use domain::{Domain, ggm_left, ggm_right, hash_bag, hash_leaf, hash_node, hash_sign};
pub use ggm::{BlockSaltCursor, derive_subseed};
pub use log::head::Head;
pub use log::reunite::reunite_log;
pub use log::slice::{KeepPredicate, slice_log};
pub use log::tracker::{Ingested, Tracker};
pub use log::verify::{log_root, verify_log, verify_opening};
pub use log::writer::{CoverUpdate, Prepared, Step, Writer};
pub use log::{LogProof, PeakOpening, Run, VerifiedLog};
pub use merkle::MerkleStack;
pub use resolve::{DigestResolver, IdentityResolver, SliceResolver};
pub use types::{Digest, Error, NodeHash, PublicKey, Seed, SessionSeed, Signature};
