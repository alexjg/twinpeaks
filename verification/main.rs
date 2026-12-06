//! Verus verification harness for twinpeaks (mounts the exact same src/ files Cargo builds).
extern crate alloc;

#[path = "../src/types.rs"]
pub mod types;
#[path = "../src/block.rs"]
pub mod block;

#[cfg(twinpeaks_full)]
#[path = "../src/trusted/mod.rs"]
pub(crate) mod trusted;
#[cfg(twinpeaks_full)]
#[path = "../src/domain.rs"]
pub mod domain;
#[cfg(twinpeaks_full)]
#[path = "../src/ggm.rs"]
pub mod ggm;
#[cfg(twinpeaks_full)]
#[path = "../src/merkle.rs"]
pub mod merkle;
#[cfg(twinpeaks_full)]
#[path = "../src/proof.rs"]
pub mod proof;
#[cfg(twinpeaks_full)]
#[path = "../src/spec.rs"]
pub mod spec;
#[cfg(twinpeaks_full)]
#[path = "../src/verify.rs"]
pub mod verify;
#[cfg(twinpeaks_full)]
#[path = "../src/slice.rs"]
pub mod slice;
#[cfg(twinpeaks_full)]
#[path = "../src/compact.rs"]
pub mod compact;
#[cfg(twinpeaks_full)]
#[path = "../src/frontier_writer.rs"]
pub mod frontier_writer;
#[cfg(twinpeaks_full)]
#[path = "../src/frontier_tracker.rs"]
pub mod frontier_tracker;
#[cfg(twinpeaks_full)]
#[path = "../src/writer.rs"]
pub mod writer;
#[cfg(twinpeaks_full)]
#[path = "../src/tracker.rs"]
pub mod tracker;
