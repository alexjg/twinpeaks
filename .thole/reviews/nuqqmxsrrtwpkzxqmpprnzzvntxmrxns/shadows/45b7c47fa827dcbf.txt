//! **Twin Peaks** is a `no_std + alloc` signature scheme for **compressed commit graphs**—systems
//! where authors create streams of commits, pack old commits into compressed bundles, and need to
//! verify, split, merge, or fork histories without keeping one signature per commit forever.
//!
//! # The Problem: Signatures in a Commit Graph
//!
//! Suppose you are building a versioned or collaborative system (such as a local-first document
//! store or a distributed VCS) around a directed acyclic **commit graph**:
//!
//! 1. **Live loose commits:** While editing, an author broadcasts individual commits one at a time.
//!    Peers need to verify each commit immediately as it arrives.
//! 2. **Compacting into fragments:** Over time, thousands of commits are packed into compressed
//!    storage or sync chunks (**fragments**). Retaining a separate 64-byte Ed25519 signature per
//!    commit forever bloats fragments—you want *one* signature to cover all of an author's commits
//!    in a fragment.
//! 3. **Splitting and merging fragments (without the private key):** Storage engines split large
//!    histories across fragment boundaries and later merge fragments back together on peers or
//!    servers that do not hold the author's signing key.
//! 4. **Forking and redacting history (without the private key):** A user may **fork** a graph at
//!    an earlier commit (keeping an ancestor-closed subset of commits) and permanently discard
//!    later or abandoned branches. Anyone holding the fork must still be able to verify the kept
//!    commits *without* retaining or leaking the discarded commits—or even leaking how many commits
//!    existed after the fork.
//! 5. **Concurrent tabs/devices without coordination:** One author may edit concurrently from two
//!    browser tabs, two CLI processes, or a restarted server using the same Ed25519 key, without
//!    coordinating a shared counter or persisting mutable signing state to disk.
//!
//! Plain per-commit signatures fail (2). Batch signatures over a flat list of commits fail (3) and
//! (4) because verifying a subset requires all original commits. Plain Merkle trees fail (4)
//! because discarded commits can be brute-force guessed against sibling hashes and the tree shape
//! leaks the pre-fork commit count. Twin Peaks solves (1)–(5) together.
//!
//! ---
//!
//! # Core Concepts & How They Map to Code
//!
//! ## 1. Entities in Your Commit Graph
//!
//! Twin Peaks does not prescribe a commit format, DAG layout, or wire encoding. Here is how the
//! objects you already have in a commit-graph engine map onto crate types:
//!
//! | Commit-graph concept | What it means in your system | Representation in `twinpeaks` |
//! | --- | --- | --- |
//! | **Commit** | One edit or node in your DAG (payload, parents, metadata), identified by its 32-byte content hash. | [`Digest`] (`[u8; 32]`) — Twin Peaks treats each commit hash as an opaque 32-byte value. |
//! | **Author** | A user or actor identity signing commits with an Ed25519 keypair (potentially across multiple tabs/devices). | [`PublicKey`] (`[u8; 32]`) + [`Signature`] (`[u8; 64]`). Your code keeps the private key and signs a 32-byte digest produced by [`Writer`]. |
//! | **Protocol / App Context** | Domain string isolating your commit-graph protocol from any other use of the same Ed25519 key. | [`Domain`] — constructed via [`Domain::from_context`]`(b"my-graph-v1")`. |
//! | **Loose commit** | A single newly created commit transmitted or stored before compaction. | `(Digest, PeakProof)` emitted by [`Writer::step`] (`StepOutput::own_proof`, using [`SeedMode::LooseStep`]). |
//! | **Fragment (bundle)** | A compressed chunk of commits stored or synced together, often with a shared lookup table of commit hashes. | One [`PeakProof`] per `(author, seq_id)` covering that sequence's commits in the fragment. Supports `PeakProof<Digest>` directly, or `PeakProof<u32>` indexing your fragment's commit table via [`SliceResolver`]. |
//! | **Fork (pruned graph)** | A copy of the graph restricted to an earlier point or causal branch, with later/unrelated commits permanently discarded. | [`slice_proof_with`]`(&proof, ..., keep, true)` — produces a redacted [`PeakProof`] ([`SeedMode::Revealed`]) authenticating only the kept commits. |
//!
//! ## 2. Entities Introduced by Twin Peaks
//!
//! Between an **author** and their **commits**, Twin Peaks introduces an ephemeral per-session
//! **sequence** and a sliceable **proof**:
//!
//! - **Writer & Sequence ([`Writer`], [`RootSeed`], [`SequenceId`]):**
//!   One live, in-memory signing session (for example, one open browser tab, worker, or server
//!   process). At startup, a [`Writer`] takes a fresh random 16-byte secret [`RootSeed`], derives a
//!   public 16-byte [`SequenceId`], and appends each commit [`Digest`] it signs to an append-only
//!   list (`0, 1, 2, …`) called its **sequence**. Two concurrent tabs for the same author simply
//!   create two independent `Writer`s with distinct `SequenceId`s—no cross-tab lock or persisted
//!   counter is needed.
//!
//! - **Adoption (`adopted` in [`Writer::step`], [`AdoptionRecord`], [`AdoptedRun`]):**
//!   How concurrent sessions consolidate their signatures. Suppose Tab A and Tab B both belong to
//!   Alice. When Tab A receives verified commits `[b0, b1]` created by Tab B that are causal
//!   ancestors of Tab A's next commit `a4`, Tab A passes `&[b0, b1]` as `adopted` when signing
//!   `a4`. Tab A appends `b0, b1, a4` onto Tab A's own sequence and signs **one** root covering all
//!   of them—emitting [`StepOutput::adoption`] alongside `own_proof` so receivers can fold both
//!   tabs' work under a single signature.
//!
//! - **Peak Proof, Revealed Runs & Hidden Runs ([`PeakProof<R>`], [`VerifiedPeak`]):**
//!   The single proof structure used across every stage of the system. A [`PeakProof`] carries one
//!   Ed25519 [`Signature`] over a sequence of `n` commits and authenticates a non-empty subset of
//!   them:
//!   - Commits included in the current message or fragment form **revealed runs** (listed in order
//!     in `proof.entries`).
//!   - Commits omitted from this proof (because they live in *another* fragment, preceded a loose
//!     commit, or were pruned on a fork) form **hidden runs** (summarized by Merkle subtree hashes
//!     in `proof.hashes`).
//!
//!   [`verify_proof`] (or work-budgeted [`ProofVerifier`]) verifies any `PeakProof` in a single
//!   stateless pass and returns a [`VerifiedPeak`].
//!
//! - **Blinding Salts, Seeds & Seed Modes ([`Seed`], [`SeedMode`]):**
//!   Why hidden commits cannot be guessed. Before commit `i` enters the Merkle tree, its [`Digest`]
//!   is hashed together with a secret 16-byte **blinding salt** derived from a binary tree of
//!   16-byte [`Seed`]s rooted at the writer's [`RootSeed`]. Knowing a subtree's [`Seed`] lets a
//!   verifier derive salts for commits *inside* that subtree while learning nothing about other
//!   subtrees. [`SeedMode`] records how much seed material a [`PeakProof`] carries:
//!   - [`SeedMode::LooseStep`] *(loose commit)* — 1 seed for the newly completed subtree ending at
//!     the new commit.
//!   - [`SeedMode::Prefix`] *(compacted fragment or boundary slice)* — seeds covering all `n`
//!     written commits `[0, n)` of the sequence, even if some commits are in hidden runs in
//!     adjacent fragments. This is what allows split fragments to be **reunited** later.
//!   - [`SeedMode::Revealed`] *(redacted fork or out-of-order fallback)* — seeds covering *only*
//!     the revealed commits. Ancestor seeds for hidden/discarded commits are left out of the
//!     proof, so discarded commits remain blinded by 128-bit salts.
//!
//! - **Sequence Tracker & Snapshot ([`SequenceTracker`], [`StepOutcome`], [`TreeSnapshot`]):**
//!   Lightweight per-`(author, seq_id)` state (about 4 KiB) kept by a receiver or compactor. As
//!   verified loose commits arrive in order, [`SequenceTracker::admit_step`] folds them into the
//!   sequence frontier with **zero** extra Ed25519 checks and retires previous signatures. Calling
//!   [`SequenceTracker::snapshot`] + [`PeakProof::full_peak`] exports **one** zero-hash
//!   `SeedMode::Prefix` proof covering all `n` commits seen so far (for *any* `n`, not just powers
//!   of two). If a loose commit arrives out of order (a sync gap), `admit_step` never blocks: it
//!   returns [`StepOutcome::Fallback`] with a standalone `SeedMode::Revealed` proof for that
//!   commit.
//!
//! - **Slicing & Reunification ([`slice_proof_with`], [`slice_proof`], [`reunite_peak`]):**
//!   Third-party operations requiring **no private key**:
//!   - **Boundary slice (`redact = false`):** [`slice_proof_with`]`(&proof, ..., keep, false)`
//!     narrows a proof to the commits stored in one fragment while keeping [`SeedMode::Prefix`].
//!   - **Reunification:** Once all `n` commits of a split sequence are available again,
//!     [`reunite_peak`] merges any `SeedMode::Prefix` slice back into a single **zero-hash**
//!     full-sequence proof.
//!   - **Fork redaction (`redact = true`):** [`slice_proof_with`]`(&proof, ..., keep, true)`
//!     permanently excises commits outside a fork, switching to [`SeedMode::Revealed`] and hiding
//!     both the discarded commits and the exact pre-fork commit count.
//!
//! ---
//!
//! # End-to-End Commit-Graph Walkthrough
//!
//! The example below walks through all five stages for one author: signing loose commits (including
//! adopting a commit from a second tab), ingesting them on a peer, compacting into a fragment,
//! splitting and reuniting across fragment boundaries, and redacting a fork.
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
//! // --- 1. Live editing: Tab A signs loose commits (and adopts one commit from Tab B) ---
//! let mut tab_a = Writer::new(domain, author, RootSeed::from_bytes([1u8; 16]));
//! let mut peer_tracker = SequenceTracker::new(domain, author, tab_a.sequence_id());
//!
//! let c0 = Digest([0x10; 32]);
//! let c1 = Digest([0x11; 32]);
//! let tab_b_commit = Digest([0x20; 32]); // already verified commit by the same author in Tab B
//! let c2 = Digest([0x12; 32]);           // merges tab_b_commit
//! let c3 = Digest([0x13; 32]);
//!
//! // Tab A signs c0 and c1 individually, then adopts tab_b_commit while signing c2 (still 1 sig!),
//! // then signs c3. Sequence leaves are now: [c0, c1, tab_b_commit, c2, c3] (n = 5).
//! for (adopted, own) in [
//!     (&[][..], c0),
//!     (&[][..], c1),
//!     (&[tab_b_commit][..], c2),
//!     (&[][..], c3),
//! ] {
//!     let step = tab_a
//!         .step(adopted, own, |msg| Signature(sk.sign(msg).to_bytes()))
//!         .unwrap();
//!
//!     // --- 2. Peer verifies each incoming loose commit statelessly, then tracks it ---
//!     let verified = verify_proof(&domain, &step.own_proof, &IdentityResolver).unwrap();
//!     match peer_tracker.admit_step(
//!         own,
//!         adopted,
//!         &step.extra_seeds,
//!         &step.own_proof,
//!         verified.root,
//!         true, // host checked causal ancestry
//!     ) {
//!         StepOutcome::Advanced { .. } => {}
//!         StepOutcome::Fallback(_) => unreachable!("in-order commits advance the tracker"),
//!     }
//! }
//!
//! // --- 3. Compaction: pack all 5 sequence commits into one 0-hash fragment proof ---
//! let all_commits = vec![c0, c1, tab_b_commit, c2, c3];
//! let snap = peer_tracker.snapshot().unwrap();
//! let fragment_proof = PeakProof::full_peak(
//!     author,
//!     tab_a.sequence_id(),
//!     snap.count,
//!     snap.seeds,
//!     snap.pad,
//!     all_commits.clone(),
//!     snap.signature,
//! );
//! assert!(fragment_proof.hashes.is_empty()); // 0 Merkle hashes, 1 signature for all 5 commits
//! assert_eq!(verify_proof(&domain, &fragment_proof, &IdentityResolver).unwrap().root, snap.root);
//!
//! // --- 4. Fragment split & reunification (redact = false, no private key needed) ---
//! // Suppose storage splits [0..3) into Fragment 1 and [3..5) into Fragment 2:
//! let frag1_proof = slice_proof_with(&fragment_proof, |d| *d, |idx| idx < 3, false).unwrap();
//! let frag2_proof = slice_proof_with(&fragment_proof, |d| *d, |idx| idx >= 3, false).unwrap();
//! assert_eq!(frag2_proof.seed_mode, SeedMode::Prefix);
//!
//! // Later, any peer with all 5 commits reunites either slice back into a 0-hash proof:
//! let (reunited, vp) =
//!     reunite_peak(&domain, &frag2_proof, all_commits, &IdentityResolver).unwrap();
//! assert!(reunited.hashes.is_empty());
//! assert_eq!(vp.root, snap.root);
//!
//! // --- 5. Forking & redaction (redact = true, no private key needed) ---
//! // A user forks the graph at c1 (keeping sequence indices {0, 1}) and discards the rest:
//! let fork_proof = slice_proof_with(&fragment_proof, |d| *d, |idx| idx <= 1, true).unwrap();
//! assert_eq!(fork_proof.seed_mode, SeedMode::Revealed);
//! assert_eq!(fork_proof.unwritten, 0); // exact pre-fork commit count (5 vs 6..=8) is hidden
//! assert_eq!(fork_proof.pad, None); // ...because the padding pad is dropped too
//! assert_eq!(fork_proof.entries, vec![c0, c1]);
//! assert_eq!(verify_proof(&domain, &fork_proof, &IdentityResolver).unwrap().root, snap.root);
//! ```
//!
//! ---
//!
//! # Integrating With Your Commit Graph
//!
//! ## Deduplicating Commit Hashes in Fragment Headers (`PeakProof<u32>`)
//!
//! In a multi-author commit fragment, commit hashes already live in a shared table `&[Digest]` so
//! parent pointers and proofs can reference commits by integer index instead of repeating 32-byte
//! hashes. [`PeakProof<R>`] is generic over its entry type `R`:
//!
//! - Use `PeakProof<Digest>` + [`IdentityResolver`] for standalone proofs.
//! - Convert to `PeakProof<u32>` via [`PeakProof::map_entries`] when serializing a fragment header,
//!   and verify or slice directly against your fragment's `&[Digest]` table with [`SliceResolver`].
//!
//! ## Causal Graph Rules Checked by the Host Engine
//!
//! Because Twin Peaks only sees opaque [`Digest`] values, your commit-graph layer enforces three
//! graph-level rules when signing with adoption or passing `causal_ok = true` to
//! [`SequenceTracker::admit_step`]:
//!
//! 1. **Same verified author:** Every adopted commit must already be authenticated under the same
//!    `domain` and `author` [`PublicKey`] (never adopt an unverified claim of authorship).
//! 2. **Causal ancestry within a sequence:** Whenever a [`Writer`] appends a new own commit `c`,
//!    every earlier commit in *that* writer's sequence must be a causal ancestor of `c`. (If the
//!    user checks out an older branch in the same tab so their next commit does *not* descend from
//!    their previous commit, simply start a new [`Writer`] with a fresh [`RootSeed`]!)
//! 3. **No duplicates in a sequence:** A commit [`Digest`] appears at most once in a given
//!    sequence.
//!
//! *(Note: if you fork a history with `redact = true` and your storage engine also maintains
//! auxiliary Bloom filters or lookup indexes keyed by raw commit hashes, rebuild those indexes from
//! the kept commits only so the index itself doesn't leak discarded commit hashes.)*
//!
//! ## Bounding Loose-Commit Proof Size (Sequence Rotation)
//!
//! A loose commit at sequence index `k` carries `popcount(k)` 32-byte sibling hashes (for example,
//! at most 10 hashes for `k < 1024`, average ~5). Long-lived writer sessions can bound loose proof
//! size to a small constant forever by starting a fresh [`Writer`] at natural fragment boundaries
//! (for example, once `writer.len() >= 1024`).
//!
//! ## Four Non-Negotiable Security Rules
//!
//! 1. **Never persist, clone, or share [`RootSeed`] or [`Writer`]:** Every process, tab, worker,
//!    or restart must generate a fresh random `RootSeed` (`RootSeed::random()` under the `rand`
//!    feature, or [`RootSeed::from_bytes`] from OS CSPRNG bytes). Restoring a `Writer` from disk or
//!    sharing a `RootSeed` across processes would sign two different commits at the same sequence
//!    index, breaking blinding-salt secrecy and sequence tracking.
//! 2. **Bind an application [`Domain`]:** Use a distinct [`Domain::from_context`] string whenever
//!    Ed25519 keys may be shared across protocols or format versions.
//! 3. **Always run [`verify_proof`] before [`SequenceTracker::admit_step`]:** `admit_step` folds a
//!    loose step into the receiver frontier with *zero* signature checks, assuming `own_proof` (and
//!    its returned `own_root`) already passed stateless verification.
//! 4. **After redacting, destroy every unredacted copy:** [`slice_proof`] with `redact = true`
//!    returns a new proof and cannot touch the one it was given. Discarded commits stay hidden
//!    only once the host deletes the source proof, any loose proofs of the same sequence that
//!    cover discarded commits, and any [`SequenceTracker`] for it (a tracker holds prefix seeds
//!    and the pad), from memory and from storage. This crate wipes only [`RootSeed`] on drop;
//!    seeds inside proofs and trackers are ordinary data that the host is responsible for.
//!
//! ---
//!
//! # Under the Hood: How Parallel Trees Enable Arbitrary-`n` Compaction & Redaction
//!
//! You do not need the internal tree geometry to call the high-level API, but a brief picture
//! explains the field names on [`PeakProof`] (`height`, `unwritten`, `run_lengths`, `hashes`,
//! `seeds`):
//!
//! After `n` commits (`1 <= n <= 2^63`), let `H = ceil_log2(n)` and `unwritten = 2^H - n`. The
//! sequence is embedded in two parallel binary trees of height `H` (`2^H` leaves):
//!
//! - **Merkle digest tree:** Written positions `0..n` hold blinded commit leaves
//!   `L_i = hash_leaf(commit_i, salt_i)`, while unused positions `n..2^H` are padding: each
//!   aligned block `(h, p)` of the minimal cover of `[n, 2^H)` hashes to `U(pad, h, p)`, blinded by
//!   a 16-byte per-signature `pad` derived from [`RootSeed`] and `n`.
//! - **GGM seed tree:** Rooted at [`RootSeed`], splitting top-down into 16-byte subtree [`Seed`]s
//!   and height-0 leaf blinding salts `salt_i`.
//!
//! ```text
//!                        R_6  σ_6  (height = 3, n = 6 commits, unwritten = 2)
//!                       /                                                   \
//!             [0..4)                                                        [4..8)
//!            /      \                                                      /      \
//!       [0..2)      [2..4)                                            [4..6)      U(pad_6, 1, 6)
//!        /  \        /  \                                              /  \
//!      L0    L1    L2    L3                                          L4    L5
//! ```
//!
//! - **Why arbitrary `n` needs only one signature:** Every step signs the single padded tree root
//!   `R_n` (binding `Domain`, `seq_id`, and `height`, *not* `n`). Because the proof carries the
//!   16-byte `pad` from which every padding hash is recomputed, a compacted proof for `n = 6` needs
//!   `0` Merkle hashes, `1` signature, the `pad`, and just `2` subtree seeds covering `[0..4)` and
//!   `[4..6)`.
//! - **Why fork redaction hides the pre-fork commit count:** When `redact = true` prunes commits
//!   `4..6` above, the excised written range `[4..6)` and the unwritten padding `[6..8)` merge into
//!   one hidden subtree `[4..8)` with `unwritten = 0`, and the `pad` is dropped. Without the pad,
//!   padding hashes look like any other hidden hash, making a fork from `n = 5, 6, 7,` or `8`
//!   commits indistinguishable (`(2^(H - 1), 2^H]`).
//!
//! | Proof stage | [`SeedMode`] | `hashes` | `seeds` | `unwritten` | `pad` |
//! | --- | --- | --- | --- | --- | --- |
//! | Loose commit ([`Writer::step`]) | [`SeedMode::LooseStep`] | `popcount(k)` left siblings | 1 tip-block seed | `2^H - n` | `Some` iff `unwritten > 0` |
//! | Compacted prefix ([`PeakProof::full_peak`]) | [`SeedMode::Prefix`] | `0` | `popcount(n)` prefix seeds | `2^H - n` | `Some` iff `unwritten > 0` |
//! | Boundary slice (`redact = false`) | [`SeedMode::Prefix`] | hidden subtree cover | `popcount(n)` prefix seeds | `2^H - n` | `Some` iff `unwritten > 0` |
//! | Redacted fork (`redact = true`) | [`SeedMode::Revealed`] | hidden subtree cover | 1 per revealed block | `0` | `None` |
//!
//! ---
//!
//! # API Reference & Module Layout
//!
//! ## Trait / Two-Phase APIs vs. Closure / Budgeted Helpers
//!
//! The trait and two-phase entry points are checked with
//! [Verus](https://github.com/verus-lang/verus); the closure and cooperative-scheduler wrappers
//! for everyday Rust callers are not. `VERIFICATION.md` in the repository says exactly what is
//! proved, what is assumed, and how to rerun the checks.
//!
//! | Operation | Two-Phase / Trait API | Closure / Scheduler Helper |
//! | --- | --- | --- |
//! | Signing commits | [`Writer::prepare_step`] + [`Writer::complete_step`] *(async / hardware keys)* | [`Writer::step`] *(synchronous closure)* |
//! | Verifying proofs | [`verify_proof`] + [`DigestResolver`] ([`IdentityResolver`], [`SliceResolver`]) | [`verify_proof_with`], [`ProofVerifier`] *(work-budgeted)* |
//! | Slicing & redacting | [`slice_proof`] + [`KeepPredicate`] | [`slice_proof_with`] |
//!
//! ## Cargo Features & `no_std`
//!
//! - `std` *(default)* — enables `std` in `blake3`/`ed25519-dalek` and implements
//!   `std::error::Error` for [`Error`].
//! - `rand` *(default)* — enables `RootSeed::random()` via OS entropy (`getrandom`).
//! - `default-features = false` — `#![no_std]` + `alloc`. Stateless verification ([`verify_proof`]
//!   and [`ProofVerifier`]) performs **zero heap allocations** and uses under 8 KiB of fixed working state (excluding the Ed25519 check).
//!
//! ## Modules
//!
//! - **Commit-graph protocol API** *(re-exported at the crate root)*:
//!   - [`types`] — [`Digest`], [`PublicKey`], [`Signature`], [`RootSeed`], [`SequenceId`],
//!     [`Seed`], [`NodeHash`], and [`Error`].
//!   - [`writer`] — [`Writer`] signing sessions, [`PreparedStep`], and [`StepOutput`].
//!   - [`proof`] — [`PeakProof`], [`SeedMode`], [`VerifiedPeak`], [`AdoptionRecord`], and
//!     [`AdoptedRun`].
//!   - [`verify`] — [`verify_proof`], [`ProofVerifier`], and [`DigestResolver`] implementations.
//!   - [`tracker`] — [`SequenceTracker`] loose-commit admission, [`StepOutcome`], and
//!     [`TreeSnapshot`].
//!   - [`slice`](mod@slice) — [`slice_proof`] and [`slice_proof_with`] for boundary splitting and
//!     fork redaction.
//!   - [`compact`] — [`reunite_peak`] fragment reunification and
//!     [`compact::select_greedy_cover`] proof cover selection.
//!   - [`domain`] — [`Domain`] protocol context keys (plus low-level keyed-BLAKE3 primitives).
//! - **Low-level tree & cursor primitives** *(accessed via submodules)*:
//!   - [`block`] — aligned dyadic intervals ([`block::Peak`]), minimal range covers
//!     ([`block::CoverIter`]), and [`block::peaks`].
//!   - [`ggm`] — binary seed tree derivation ([`ggm::derive_subseed`]), [`ggm::SpineCache`], and
//!     streaming [`ggm::BlockSaltCursor`].
//!   - [`merkle`] — bounded stack machines ([`merkle::MerkleStack`] and
//!     [`merkle::TrackedMerkleStack`]).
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
