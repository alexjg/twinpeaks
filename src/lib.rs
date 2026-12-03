//! **Twin Peaks** is a `no_std + alloc` signature scheme over append-only digest sequences,
//! designed for authenticated commit graphs that compact signatures while supporting keyless
//! boundary slicing, cryptographic fork redaction, and keyless reunification.
//!
//! # Overview
//!
//! Authenticated commit graphs avoid retaining one Ed25519 signature per edit forever by bundling
//! many commits by the same author under a single covering signature. Traditional batch or Merkle
//! signatures break down when a user **forks a history at an earlier commit and discards
//! everything after the fork**: either the discarded commits must still be revealed, or proof size
//! degrades linearly.
//!
//! Twin Peaks places a thin sequence layer between an author's Ed25519 key and their 32-octet
//! payload [`Digest`] values. Each single-process [`Writer`] generates an ephemeral secret
//! [`RootSeed`] (identifying the sequence publicly by its 16-octet [`SequenceId`]) and maintains
//! two parallel binary trees over leaf indices `[0, 2^H)` (`H = ceil_log2(n)` for `n` written
//! leaves):
//!
//! - **Binary Merkle digest tree:** Written leaves `[0, n)` carry
//!   `hash_leaf(digest[i], salt[i])`, and trailing unwritten leaves `[n, 2^H)` carry static
//!   domain-separated `UNWRITTEN` padding hashes.
//! - **GGM blinding-salt tree:** Rooted at [`RootSeed`], deriving independent 16-octet [`Seed`]
//!   subtrees and height-0 leaf blinding salts `salt[i]`.
//!
//! ```text
//!                        R_6  σ_6  (H = 3, n = 6, unwritten = 2)
//!                       /                                       \
//!             [0..4)                                            [4..8)
//!            /      \                                          /      \
//!       [0..2)      [2..4)                                [4..6)      UNWRITTEN[1]
//!        /  \        /  \                                  /  \         /      \
//!      L0    L1    L2    L3                              L4    L5     U0        U0
//! ```
//!
//! Every step signs **one** 32-octet root message (`R_n`, `seq_id`, `H` under [`Domain`])—even when
//! adopting arbitrarily many concurrent commits from other writers of the same author—retiring all
//! previous signatures of that sequence.
//!
//! # Proof Lifecycle & [`SeedMode`]
//!
//! Every proof uses the same [`PeakProof`] representation: a tree of height `H` with `unwritten`
//! trailing padding leaves (`n = 2^H - unwritten`), where `[0, n)` is partitioned left-to-right by
//! `run_lengths` into alternating hidden and revealed runs. Only [`SeedMode`] changes across the
//! lifecycle:
//!
//! | Stage | [`SeedMode`] | `hashes` | `seeds` | Key property |
//! | --- | --- | --- | --- | --- |
//! | Incremental commit ([`Writer::step`]) | [`SeedMode::LooseStep`] | `popcount(k)` left siblings | 1 step seed | 1 signature/step; `O(log k)` verify |
//! | Compacted prefix ([`PeakProof::full_peak`]) | [`SeedMode::Prefix`] | `0` | `popcount(n)` (`peaks(n)`) | Retires prior signatures for *any* `n` |
//! | Boundary slice (`redact = false`) | [`SeedMode::Prefix`] | hidden dyadic cover | `popcount(n)` (`peaks(n)`) | Keylessly reunitable via [`reunite_peak`] |
//! | Redacted fork / fallback (`redact = true`) | [`SeedMode::Revealed`] | hidden dyadic cover (`unwritten = 0`) | 1 per revealed dyadic block | Hides excised digests & exact pre-fork `n` |
//!
//! # Quickstart
//!
//! ```
//! use ed25519_dalek::{Signer, SigningKey};
//! use twinpeaks::{
//!     Digest, Domain, IdentityResolver, PeakProof, PublicKey, RootSeed, SeedMode,
//!     SequenceTracker, Signature, StepOutcome, Writer, reunite_peak, slice_proof_with,
//!     verify_proof,
//! };
//!
//! let sk = SigningKey::from_bytes(&[7u8; 32]);
//! let author = PublicKey(sk.verifying_key().to_bytes());
//! let domain = Domain::from_context(b"my-commit-graph-v1");
//!
//! // 1. Author signs 5 commits incrementally (1 signature per step):
//! let mut writer = Writer::new(domain, author, RootSeed::from_bytes([1u8; 16]));
//! let mut tracker = SequenceTracker::new(domain, author, writer.sequence_id());
//! let commits: Vec<Digest> = (0..5u8).map(|i| Digest([i + 1; 32])).collect();
//!
//! for &d in &commits {
//!     let out = writer
//!         .step(&[], d, |msg| Signature(sk.sign(msg).to_bytes()))
//!         .unwrap();
//!     let vp = verify_proof(&domain, &out.own_proof, &IdentityResolver).unwrap();
//!     match tracker.admit_step(d, &[], &out.extra_seeds, &out.own_proof, vp.root, true) {
//!         StepOutcome::Advanced { .. } => {}
//!         StepOutcome::Fallback(_) => unreachable!("contiguous steps advance"),
//!     }
//! }
//!
//! // 2. Receiver compacts all 5 commits into a single 0-hash SeedMode::Prefix proof:
//! let snap = tracker.snapshot().unwrap();
//! let full = PeakProof::full_peak(
//!     author,
//!     writer.sequence_id(),
//!     snap.count,
//!     snap.seeds,
//!     commits.clone(),
//!     snap.signature,
//! );
//! assert!(full.hashes.is_empty());
//! assert_eq!(verify_proof(&domain, &full, &IdentityResolver).unwrap().root, snap.root);
//!
//! // 3. Third-party fork redaction keeping commits {0, 1, 2} (no private key needed):
//! let forked = slice_proof_with(&full, |d| *d, |idx| idx <= 2, true).unwrap();
//! assert_eq!(forked.seed_mode, SeedMode::Revealed);
//! assert_eq!(forked.unwritten, 0);
//! assert_eq!(verify_proof(&domain, &forked, &IdentityResolver).unwrap().root, snap.root);
//!
//! // 4. Non-redacting boundary slice + keyless reunification back to 0 hashes:
//! let tail_slice = slice_proof_with(&full, |d| *d, |idx| idx >= 3, false).unwrap();
//! let (reunited, vp) = reunite_peak(&domain, &tail_slice, commits, &IdentityResolver).unwrap();
//! assert!(reunited.hashes.is_empty());
//! assert_eq!(vp.root, snap.root);
//! ```
//!
//! # Embedding Contract
//!
//! `twinpeaks` is intentionally independent of container wire formats and commit-graph schemas:
//!
//! - **Wire encoding & digest tables:** [`PeakProof<R>`] is a logical struct. Standalone callers
//!   use `PeakProof<Digest>` with [`IdentityResolver`]; container formats with deduplicated digest
//!   tables map entries to `PeakProof<u32>` via [`PeakProof::map_entries`] and resolve them during
//!   verification or slicing with [`SliceResolver`].
//! - **Causal ancestry checks:** Before calling [`SequenceTracker::admit_step`] with
//!   `causal_ok = true`, the host application is responsible for checking its causal graph rules
//!   (for example, that a commit's causal ancestors in the same sequence precede it) and
//!   resolving any [`AdoptedRun`] entries.
//! - **Sequence rotation:** Loose proofs carry `popcount(k)` sibling hashes (`<= 63`). Embeddings
//!   can cap incremental proof size further (for example, rotating [`Writer`] at fragment
//!   boundaries) by starting a fresh `Writer` with a new random [`RootSeed`].
//!
//! # Security Rules
//!
//! 1. **Never persist, clone, or share [`RootSeed`] or [`Writer`]:** Every process, tab, worker,
//!    or restart must generate a fresh random `RootSeed` (`RootSeed::random` under the `rand`
//!    feature, or [`RootSeed::from_bytes`] from OS CSPRNG bytes). Reusing a `RootSeed` across
//!    divergent histories signs two digests at the same leaf index, breaking salt hiding and
//!    sequence integrity.
//! 2. **Bind an application [`Domain`]:** Derive a protocol-specific [`Domain::from_context`] key
//!    whenever Ed25519 keys may be shared with other protocols.
//! 3. **Verify before tracking:** Always pass incoming loose proofs through [`verify_proof`] (or
//!    [`ProofVerifier`]) *before* [`SequenceTracker::admit_step`]; `admit_step` checks frontier
//!    seed/root consistency with zero signature verifications, assuming `own_proof` and `own_root`
//!    are already authenticated.
//!
//! # Paired APIs: Trait / Two-Phase vs. Closure / Budgeted Helpers
//!
//! Core protocol logic is formally verified with [Verus](https://github.com/verus-lang/verus).
//! Alongside the Verus-verified trait and two-phase entry points, ergonomic wrappers are provided
//! for ordinary Rust callers:
//!
//! | Operation | Trait / Two-Phase API | Convenience / Scheduler API |
//! | --- | --- | --- |
//! | Signing | [`Writer::prepare_step`] + [`Writer::complete_step`] | [`Writer::step`] |
//! | Verification | [`verify_proof`] + [`DigestResolver`] | [`verify_proof_with`], [`ProofVerifier`] |
//! | Slicing | [`slice_proof`] + [`KeepPredicate`] | [`slice_proof_with`] |
//!
//! # Cargo Features & `no_std`
//!
//! - `std` *(enabled by default)* — enables `std` in `blake3`/`ed25519-dalek` and implements
//!   `std::error::Error` for [`Error`].
//! - `rand` *(enabled by default)* — enables `RootSeed::random()` via `getrandom`.
//! - Disabling default features (`default-features = false`) compiles in `#![no_std]` mode using
//!   `alloc`. Stateless verification ([`verify_proof`] and [`ProofVerifier`]) performs **zero heap
//!   allocations** and uses `< 4 KiB` of stack space.
//!
//! # Module Organization
//!
//! - **High-level protocol API** (re-exported at the crate root): [`types`], [`domain::Domain`],
//!   [`proof`], [`writer`], [`verify`], [`tracker`], [`slice`](mod@slice), and [`reunite_peak`].
//! - **Low-level building blocks** (accessed via their submodules):
//!   - [`block`] — aligned dyadic intervals ([`block::Peak`]), minimal covers
//!     ([`block::CoverIter`]), and [`block::peaks`].
//!   - [`domain`] — keyed-BLAKE3 domain constants and raw hash functions ([`domain::hash_leaf`],
//!     [`domain::hash_node`], [`domain::hash_sign`]).
//!   - [`ggm`] — GGM subseed derivation ([`ggm::derive_subseed`]), [`ggm::SpineCache`], and
//!     streaming [`ggm::BlockSaltCursor`].
//!   - [`merkle`] — bounded stack machines ([`merkle::MerkleStack`] and
//!     [`merkle::TrackedMerkleStack`]).
//!   - [`compact`] — [`compact::reunite_peak`] plus [`compact::select_greedy_cover`] candidate
//!     selection.
#![cfg_attr(not(any(feature = "std", test, verus_keep_ghost)), no_std)]
#![cfg_attr(not(verus_keep_ghost), warn(missing_docs))]
#![cfg_attr(not(verus_keep_ghost), warn(rustdoc::broken_intra_doc_links))]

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

pub use compact::reunite_peak;
pub use domain::Domain;
pub use proof::{AdoptedRun, AdoptionRecord, PeakProof, SeedMode, VerifiedPeak};
#[cfg(not(verus_keep_ghost))]
pub use slice::slice_proof_with;
pub use slice::{KeepPredicate, slice_proof};
pub use tracker::{SequenceTracker, StepOutcome, TreeSnapshot};
pub use types::{Digest, Error, NodeHash, PublicKey, RootSeed, Seed, SequenceId, Signature};
pub use verify::{DigestResolver, IdentityResolver, SliceResolver, verify_proof};
#[cfg(not(verus_keep_ghost))]
pub use verify::{ProofVerifier, VerifyProgress, verify_proof_with};
pub use writer::{PreparedStep, StepOutput, Writer};
