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
#[path = "../src/resolve.rs"]
pub mod resolve;
#[cfg(twinpeaks_full)]
#[path = "../src/log.rs"]
pub mod log;
