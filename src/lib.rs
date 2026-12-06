//! Twin Peaks is a `no_std + alloc` signature scheme for compressed commit graphs: systems where
//! authors create streams of commits, pack older commits into bundles (fragments), and need to
//! verify, split, merge or fork histories without keeping one signature per commit.
//!
//! An author's signing session (a [`Writer`]) appends commit digests to an ephemeral sequence and,
//! at each step, signs one root covering every commit of the sequence so far. Any party can then
//! verify a proof statelessly, follow a sequence with a [`Tracker`] and compact it into one proof,
//! cut a proof down to the commits of one fragment and reunite the pieces, or redact a proof for a
//! fork, all without the author's key. The repository README lists the problems this addresses;
//! this page is the API guide.
//!
//! The crate has two layers. [`Writer`] and [`Tracker`] are the default: each keeps the digests of
//! its sequence (32 bytes per commit), so it can always build a compacted proof of the whole
//! sequence by itself. [`FrontierWriter`] and [`FrontierTracker`], the layer underneath, keep only
//! a few hashes and seeds and leave the digests to the caller; they are described in
//! [Advanced: memory-constrained hosts](#advanced-memory-constrained-hosts). Everything else
//! (verification, proofs, slicing, redaction, reunification) is shared by both layers.
//!
//! # Concepts and types
//!
//! Twin Peaks does not prescribe a commit format, graph layout or wire encoding. The middle
//! column uses the specification's terms; its glossary (`design/spec.md` in the repository, §1)
//! defines them.
//!
//! | Commit-graph idea | Twin Peaks term | Crate types |
//! | --- | --- | --- |
//! | A commit, identified by a 32-byte hash | leaf digest | [`Digest`] |
//! | The author's Ed25519 identity | author | [`PublicKey`], [`Signature`]; the private key stays in your code |
//! | Your protocol and format version | domain | [`Domain`], built with [`Domain::from_context`] |
//! | One signing session (a tab, worker or process) and the commits it signs, in order | writer and its sequence | [`Writer`], its secret [`RootSeed`] and public [`SequenceId`] |
//! | The commit hashes of a sequence, in the order they were appended | leaf log | [`Writer::leaves`], [`Tracker::leaves`] |
//! | Including another session's commits by the same author in a new commit | adoption | `adopted` in [`Writer::step`]; [`StepOutput::adopted`] and [`StepOutput::extra_seeds`] |
//! | A newly created commit sent to peers | loose proof | [`StepOutput::own_proof`], a [`PeakProof`] in [`SeedMode::LooseStep`] |
//! | Checking a proof | verification | [`verify_proof`], returning a [`Verified`] token with a [`ProofSummary`] |
//! | A peer following a session's commits as they arrive | tracker | [`Tracker`], [`StepOutcome`] |
//! | A fragment's proof for one session's commits | full-tree proof ([`SeedMode::Prefix`]) | [`Tracker::full_proof`], [`Writer::full_proof`] |
//! | A fragment header that stores commit hashes in a table | entry type and resolver | `PeakProof<u32>` via [`PeakProof::map_entries`], [`TableResolver`], [`DigestResolver`] |
//! | Splitting a session's proof across fragments, and merging it back | boundary slice, reunification | [`slice_proof`], [`slice_proof_with`], [`reunite_proof`] |
//! | Forking a graph and discarding the commits outside the fork | redacted proof ([`SeedMode::Revealed`]) | [`redact_proof`], [`redact_proof_with`] |
//! | A commit that cannot be tracked (gap or failed host check) | fallback form ([`SeedMode::Revealed`]) | [`StepOutcome::Fallback`], [`FallbackReason`], [`PeakProof::convert_loose_to_fallback`] |
//!
//! A [`PeakProof`] authenticates a non-empty subset of the leaves of one signed tree. The leaves
//! it carries form revealed runs (`entries`); the others form hidden runs, summarised by subtree
//! hashes (`hashes`). Its `seeds` let a verifier derive the salt that blinds each revealed leaf,
//! and [`SeedMode`] says which seeds it carries: the step seed of a loose proof, the prefix seeds
//! of the whole sequence (which make reunification possible), or only the seeds of revealed
//! blocks (which keep excised leaves hidden).
//!
//! # How the trees work
//!
//! After `n` leaves a writer signs the root of a binary Merkle tree of the minimal height `H`
//! with `n <= 2^H`. Leaf `i` hashes the commit digest together with a 16-byte salt from a GGM
//! seed tree rooted at the writer's [`RootSeed`], and the unused leaves `[n, 2^H)` are filled
//! with padding hashes blinded by a per-signature `pad`. The signed message binds the root, the
//! [`Domain`], the [`SequenceId`] and `H`, but not `n`. That is why one signature can cover any
//! number of leaves, and why a redacted proof, which merges the padding into its hidden suffix
//! and drops the pad, does not reveal `n`. The construction, a worked diagram, the proof forms
//! and their sizes, and the security analysis are in the specification (`design/spec.md` in the
//! repository, §§2–4, 8–10).
//!
//! # End-to-end walkthrough
//!
//! The example signs loose commits for one author (adopting a commit from a second tab), admits
//! them on a peer, compacts them into a fragment proof, splits and reunites it across fragment
//! boundaries, and redacts it for a fork.
//!
//! ```
//! use ed25519_dalek::{Signer, SigningKey};
//! use twinpeaks::{
//!     Digest, Domain, IdentityResolver, PublicKey, RootSeed, SeedMode, Signature, StepOutcome,
//!     Tracker, Writer, redact_proof_with, reunite_proof, slice_proof_with, verify_proof,
//! };
//!
//! let sk = SigningKey::from_bytes(&[7u8; 32]);
//! let author = PublicKey(sk.verifying_key().to_bytes());
//! let domain = Domain::from_context(b"my-commit-graph-v1");
//!
//! // 1. Live editing: tab A signs loose commits and adopts one commit from tab B.
//! let mut tab_a = Writer::new(domain, author, RootSeed::from_bytes([1u8; 16]));
//! let mut peer = Tracker::new(domain, author, tab_a.seq_id());
//!
//! let c0 = Digest([0x10; 32]);
//! let c1 = Digest([0x11; 32]);
//! let tab_b_commit = Digest([0x20; 32]); // already verified commit by the same author in tab B
//! let c2 = Digest([0x12; 32]);           // merges tab_b_commit
//! let c3 = Digest([0x13; 32]);
//!
//! // Tab A signs c0 and c1, then adopts tab_b_commit while signing c2 (still one signature),
//! // then signs c3.
//! for (adopted, own) in [
//!     (&[][..], c0),
//!     (&[][..], c1),
//!     (&[tab_b_commit][..], c2),
//!     (&[][..], c3),
//! ] {
//!     let step = tab_a
//!         .step(adopted, own, |msg| Signature(sk.sign(msg).to_bytes()))
//!         .unwrap();
//!     // Tab A sends `step.own_proof`, `step.adopted` and `step.extra_seeds` to its peers.
//!
//!     // 2. The peer verifies each loose commit statelessly, then tracks it. (The host has
//!     // also checked rules S1 to S3; had that failed, it would keep
//!     // `step.own_proof.convert_loose_to_fallback()` instead of calling `admit_step`.)
//!     let verified = verify_proof(&domain, &step.own_proof, &IdentityResolver).unwrap();
//!     match peer.admit_step(&verified, &step.adopted, &step.extra_seeds).unwrap() {
//!         StepOutcome::Advanced { .. } => {}
//!         StepOutcome::Fallback { .. } => unreachable!("in-order commits advance the tracker"),
//!     }
//! }
//!
//! // Both sides now hold the same leaf log, adopted commit included (n = 5).
//! let all_commits = vec![c0, c1, tab_b_commit, c2, c3];
//! assert_eq!(peer.leaves(), &all_commits[..]);
//! assert_eq!(tab_a.leaves(), peer.leaves());
//!
//! // 3. Compaction: one fragment proof with no hashes and one signature for all 5 commits.
//! // `full_proof` takes no arguments; its result is proved to verify.
//! let fragment_proof = peer.full_proof().unwrap();
//! assert_eq!(tab_a.full_proof().unwrap(), fragment_proof);
//! assert!(fragment_proof.hashes.is_empty());
//! let root = verify_proof(&domain, &fragment_proof, &IdentityResolver).unwrap().root();
//!
//! // 4. Boundary slices and reunification, without the private key.
//! // Storage puts [0, 3) in fragment 1 and [3, 5) in fragment 2.
//! let frag1_proof = slice_proof_with(&fragment_proof, |d| Some(*d), |idx, _| idx < 3).unwrap();
//! let frag2_proof = slice_proof_with(&fragment_proof, |d| Some(*d), |idx, _| idx >= 3).unwrap();
//! assert_eq!(frag2_proof.seed_mode, SeedMode::Prefix);
//!
//! // Later, any peer with all 5 commits reunites either slice into a proof with no hashes.
//! let (reunited, summary) =
//!     reunite_proof(&domain, &frag2_proof, all_commits, &IdentityResolver).unwrap();
//! assert!(reunited.hashes.is_empty());
//! assert_eq!(summary.root, root);
//!
//! // 5. Forking and redaction, without the private key.
//! // The user forks the graph at c1, keeping c0 and c1 and discarding the rest.
//! let fork_proof =
//!     redact_proof_with(&fragment_proof, |d| Some(*d), |_, commit| [c0, c1].contains(commit)).unwrap();
//! assert_eq!(fork_proof.seed_mode, SeedMode::Revealed);
//! assert_eq!(fork_proof.unwritten, 0); // the pre-fork count (5, versus 6..=8) is hidden
//! assert_eq!(fork_proof.pad, None); // because the pad is dropped as well
//! assert_eq!(fork_proof.entries, vec![c0, c1]);
//! assert_eq!(verify_proof(&domain, &fork_proof, &IdentityResolver).unwrap().root(), root);
//! ```
//!
//! # Integrating with a commit graph
//!
//! This section is written for a host that signs a git-like commit graph: commits with parents,
//! packed into bundles, synchronised between peers.
//!
//! ## Sequences and digests
//!
//! A sequence is not the commit graph. It is the list of commits one signing session signed, in
//! the order it appended them, plus any commits it adopted, at the positions where it adopted
//! them. Each process, tab or worker that signs has its own [`Writer`] and so its own sequence;
//! peers keep one [`Tracker`] per `(author, sequence ID)` they follow.
//!
//! A [`Digest`] is 32 bytes. If the native commit ID is shorter (SHA-1 git IDs are 20 bytes), use
//! a 32-byte collision-resistant hash of the commit object instead, such as SHA-256 or BLAKE3.
//!
//! ## What to persist
//!
//! [`Writer`] and [`Tracker`] hold their state in memory; persisting it is the host's job. For each
//! sequence a peer follows, store:
//!
//! - the leaf log, [`Tracker::leaves`]: the commit hashes in leaf order, adopted commits
//!   included at the positions where they were adopted. The order cannot be recovered from the
//!   commit graph: the graph does not record where in a sequence each adopted commit was placed,
//!   nor in what order concurrent commits were adopted.
//! - the authentication for those leaves: either the loose proofs as received (with their
//!   `adopted` and `extra_seeds`), or a compacted proof that replaced them.
//!
//! The simplest scheme is to store [`Tracker::full_proof`] whenever the host persists its state.
//! A full-tree `PeakProof<Digest>` lists every leaf it covers, in order, in its `entries`, so it
//! is both the leaf log and its authentication, and [`Tracker::resume`] rebuilds the tracker from
//! it alone. Loose proofs received after it was taken are stored as received. A separate copy of
//! [`Tracker::leaves`] is needed only alongside a proof that does not list every leaf by digest: a
//! boundary slice, or a table-indexed proof (`PeakProof<u32>`); [`Tracker::resume_with_leaves`]
//! takes the two together.
//!
//! A [`Writer`] is never persisted (security rule 1). To keep the author's own session, store
//! [`Writer::full_proof`] in the same way; after a restart it resumes as a [`Tracker`], since the
//! old sequence can no longer grow.
//!
//! ## On each commit
//!
//! The author's session calls [`Writer::step`] (or [`Writer::prepare_step`] and
//! [`Writer::complete_step`] for an asynchronous or hardware signer) with the commits it adopts
//! and the new commit's digest. It sends [`StepOutput::own_proof`] with the commit, and also
//! [`StepOutput::adopted`] and [`StepOutput::extra_seeds`] when the step adopted anything.
//!
//! ## On receiving a commit
//!
//! 1. Verify the proof with [`verify_proof`]. This is stateless: a commit whose proof verifies
//!    was signed by its author, whatever the tracker does with it next.
//! 2. Check the sequence rules S1 to S3 below for the commit and anything it adopts.
//! 3. Pass the [`Verified`] token, `adopted` and `extra_seeds` to [`Tracker::admit_step`] on the
//!    tracker for that `(author, sequence ID)`, creating it with [`Tracker::new`] on first sight.
//!
//! [`Tracker::admit_step`] returns [`StepOutcome::Advanced`] when the commit extends the tracked
//! sequence (Verus proves this for a tracker that has taken in exactly its writer's commits so
//! far). It returns [`StepOutcome::Fallback`] when it does not; the tracker is then unchanged.
//! Keep the fallback form as that commit's proof for now: it verifies on its own but cannot be
//! compacted. The [`FallbackReason`] says what to do next:
//!
//! - [`FallbackReason::Gap`] `{ needs_len }`: earlier commits of the sequence have not arrived
//!   yet. Either keep the original loose proof with its `adopted` and `extra_seeds`, and admit
//!   it again once [`Tracker::len`] is `needs_len` (after the missing commits are admitted in
//!   order), or, if the host can ask a peer for it, get the author's compacted proof and call
//!   [`Tracker::advance_from_proof`], which Verus proves succeeds for a tracker that has followed
//!   that writer. Once the tracker has advanced past the commit, it is covered and its fallback
//!   form can be dropped.
//! - [`FallbackReason::Stale`]: the tracker is already past the point where the commit
//!   attaches, for example because it was admitted before. Admitting it again cannot help.
//! - [`FallbackReason::Mismatch`]: the commit attaches at the tracker's length but does not fit
//!   it: its seeds or root disagree with the tracked state, or `adopted` and `extra_seeds` are not
//!   the ones it was made with. Admitting it again with the same arguments cannot help.
//!
//! If step 2 fails, do not call `admit_step`; keep [`PeakProof::convert_loose_to_fallback`] of the
//! proof instead.
//!
//! ## Packing a bundle
//!
//! When a bundle holds every commit of a sequence so far, store [`Tracker::full_proof`] with it:
//! one signature and no hashes for the whole sequence. Convert it with [`PeakProof::map_entries`]
//! if the bundle refers to commits by index into a table. When a bundle holds only part of a
//! sequence, store a boundary slice of the full proof ([`slice_proof`]); a later bundle that
//! gathers all the commits can merge the slices back with [`reunite_proof`].
//!
//! ## After a restart
//!
//! Start a fresh [`Writer`] with a new [`RootSeed`]. For each followed sequence, verify the stored
//! full-tree proof and pass the token to [`Tracker::resume`], which takes the leaf log from the
//! proof's entries. It recomputes the root from every digest, so the resumed tracker holds exactly
//! the leaves the signed root covers, and Verus proves that it succeeds on every full-tree proof
//! that [`verify_proof`] accepted with [`IdentityResolver`]. A proof that does not reveal every
//! leaf is rejected: a
//! redacted proof with [`Error::NotPrefixProof`], a boundary slice with [`Error::CannotAdvance`].
//! For those, or for a table-indexed proof, pass the stored log as well to
//! [`Tracker::resume_with_leaves`], which rejects a log with a wrong, missing, extra or misplaced
//! digest. Loose proofs received after that proof can then be admitted again, in order.
//!
//! ## Deleting old proofs, and losing the leaf log
//!
//! A compacted proof authenticates every leaf it covers, so once it is stored the loose proofs and
//! slices it replaces may be deleted. [`Tracker::full_proof`] is proved to verify, so with the
//! high-level types this is safe as soon as the proof is stored (`VERIFICATION.md` in the
//! repository states the theorem). A commit that fell back is covered only once the tracker has
//! advanced past it; until then keep its fallback form.
//!
//! If the leaf log is lost (both the stored log and every full-tree proof that lists it) and the
//! loose proofs for those leaves were deleted too, the host can no longer build or resume a compacted proof for that sequence.
//! Commits it already verified remain genuine, and any proof it still holds still verifies. To
//! compact the sequence again it must fetch the proofs again from a peer, for example a compacted
//! proof whose entries give the leaf order.
//!
//! ## Entry types and resolvers
//!
//! A multi-author fragment usually stores commit hashes once, in a table, and refers to them by
//! index. [`PeakProof<R>`] is generic over its entry type `R`:
//!
//! - Use `PeakProof<Digest>` with [`IdentityResolver`] for standalone proofs.
//! - Convert to `PeakProof<u32>` with [`PeakProof::map_entries`] for a fragment header, and
//!   verify or slice it against the fragment's `&[Digest]` table with [`TableResolver`].
//! - A [`DigestResolver`] returns `None` for an entry it cannot resolve (for [`TableResolver`],
//!   an index outside the table); verification, slicing, redaction and reunification then fail
//!   with [`Error::UnresolvedEntry`]. The closure forms ([`verify_proof_with`],
//!   [`slice_proof_with`], [`redact_proof_with`]) take a resolver `Fn(&R) -> Option<Digest>`,
//!   so `PeakProof<Digest>` callers pass `|d| Some(*d)`.
//!
//! ## Sequence rules the host enforces
//!
//! Twin Peaks sees only opaque [`Digest`] values, so the commit-graph layer enforces three rules
//! when a writer adopts commits and before it calls [`Tracker::admit_step`]. If a received commit
//! fails them, do not admit it; keep [`PeakProof::convert_loose_to_fallback`] of its proof as a
//! standalone proof instead.
//!
//! 1. Same verified author: every adopted commit is already authenticated under the same
//!    `domain` and author [`PublicKey`]. Never adopt a commit on an unverified claim of
//!    authorship.
//! 2. Causal ancestry: whenever a [`Writer`] appends a new commit `c` of its own, every earlier
//!    commit in that writer's sequence is a causal ancestor of `c`. If the user checks out an
//!    older branch so that the next commit does not descend from the previous one, start a new
//!    [`Writer`] with a fresh [`RootSeed`].
//! 3. No duplicates: a commit [`Digest`] appears at most once in a sequence.
//!
//! The specification (§3.1, rules S1 to S3) explains what each rule protects.
//!
//! ## Sequence rotation
//!
//! A loose proof for the commit at sequence index `k` carries `popcount(k)` 32-byte sibling
//! hashes (at most 10 for `k < 1024`, 5 on average). Starting a fresh [`Writer`] at a fragment
//! boundary once `writer.len()` passes a threshold (for example 1024) keeps loose proofs small,
//! and also bounds each leaf log (32 KiB at 1024 leaves). [`Writer::prepare_step`] returns
//! [`Error::SequenceFull`] if a sequence would exceed [`MAX_LEAVES`]; that also calls for a new
//! writer.
//!
//! # Security rules
//!
//! 1. Never persist, clone or share a [`RootSeed`] or a [`Writer`] (or [`FrontierWriter`]). Every
//!    process, tab, worker or restart generates a fresh random `RootSeed` (`RootSeed::random()`
//!    under the `rand` feature, or [`RootSeed::from_bytes`] with bytes from an OS CSPRNG). A
//!    restored or shared `RootSeed` signs two different commits at the same sequence index, which
//!    breaks salt secrecy and sequence tracking.
//! 2. Bind an application [`Domain`]. Use a distinct [`Domain::from_context`] string whenever
//!    Ed25519 keys may be shared across protocols or format versions.
//! 3. After redacting, destroy every unredacted copy. [`redact_proof`] (and
//!    [`redact_proof_with`]) returns a new proof and does not alter the one it was given.
//!    Discarded commits stay hidden only once the host deletes, from memory and from storage,
//!    the source proof, any loose proofs of the same sequence for discarded commits, and any
//!    tracker for that sequence ([`Tracker`] or [`FrontierTracker`]: a tracker holds prefix seeds
//!    and the pad) together with its stored leaf log. This crate wipes only [`RootSeed`] from
//!    memory on drop; seeds inside proofs and trackers are ordinary data that the host is
//!    responsible for.
//! 4. Rebuild any index keyed by raw commit hashes (Bloom filters, lookup tables) from the kept
//!    commits alone after a redacted fork, or the index leaks the discarded hashes.
//!
//! What redaction does and does not hide is set out in the specification (§9).
//!
//! # Advanced: memory-constrained hosts
//!
//! [`Writer`] and [`Tracker`] each hold their leaf log in memory, 32 bytes per commit. A host that
//! follows many sequences at once, runs on a small device, or already stores commit order
//! elsewhere (for example in its fragment tables) can use the layer underneath instead:
//! [`FrontierWriter`] (about 3 KiB) and [`FrontierTracker`] (about 4 KiB). They keep only the
//! frontier, a few hashes and seeds per sequence, and no digests. [`Writer`] and [`Tracker`] wrap
//! them, and [`Writer::frontier`] and [`Tracker::frontier`] give access to the wrapped value.
//!
//! What changes:
//!
//! - The host keeps the leaf log. For each `(author, sequence ID)` it must record the commit
//!   hashes in leaf order: on every advance, the step's adopted commits in adoption order, then
//!   its own commit. The order cannot be recovered from the commit graph.
//! - [`FrontierTracker::admit_step`] takes the commit's digest as an argument, so it also accepts
//!   tokens for table-indexed proofs (`PeakProof<u32>`).
//! - [`FrontierTracker::full_proof`] and [`FrontierWriter::full_proof`] take the entries from the
//!   caller and check only their count. Entries in the wrong order, or a wrong digest, give a
//!   proof that fails verification. So verify the result with [`verify_proof`] before discarding
//!   the proofs it replaces; the specification (§8.2) makes the same recommendation.
//! - There is no `resume`: create a tracker with [`FrontierTracker::new`] and call
//!   [`FrontierTracker::advance_from_proof`] with a verified compacted proof and the stored log.
//! - [`FrontierTracker::snapshot`] exports the state a full-tree proof needs, for hosts that build
//!   it later with [`PeakProof::full_tree`].
//!
//! Everything else, including verification, slicing, redaction and the security rules, is the
//! same. The example below shows only the differences from the walkthrough.
//!
//! ```
//! use ed25519_dalek::{Signer, SigningKey};
//! use twinpeaks::{
//!     Digest, Domain, FrontierTracker, FrontierWriter, IdentityResolver, PublicKey, RootSeed,
//!     Signature, StepOutcome, verify_proof,
//! };
//!
//! let sk = SigningKey::from_bytes(&[7u8; 32]);
//! let author = PublicKey(sk.verifying_key().to_bytes());
//! let domain = Domain::from_context(b"my-commit-graph-v1");
//! let mut writer = FrontierWriter::new(domain, author, RootSeed::from_bytes([2u8; 16]));
//! let mut tracker = FrontierTracker::new(domain, author, writer.seq_id());
//!
//! // The host's leaf log for this sequence, kept outside the tracker (for example on disk).
//! let mut log: Vec<Digest> = Vec::new();
//!
//! let other_tab_commit = Digest([0x20; 32]);
//! for (adopted, own) in [(&[][..], Digest([0x10; 32])), (&[other_tab_commit][..], Digest([0x11; 32]))] {
//!     let step = writer.step(adopted, own, |msg| Signature(sk.sign(msg).to_bytes())).unwrap();
//!     let verified = verify_proof(&domain, &step.own_proof, &IdentityResolver).unwrap();
//!     // The frontier tracker takes the commit's digest as well.
//!     match tracker.admit_step(&verified, own, &step.adopted, &step.extra_seeds).unwrap() {
//!         StepOutcome::Advanced { .. } => {
//!             // Record the leaves in order: adopted commits first, then the commit itself.
//!             log.extend_from_slice(&step.adopted);
//!             log.push(own);
//!         }
//!         StepOutcome::Fallback { .. } => unreachable!("in-order commits advance the tracker"),
//!     }
//! }
//!
//! // Compaction takes the log from the host and checks only its length, so verify the result
//! // before deleting the loose proofs it replaces.
//! let compacted = tracker.full_proof(log.clone()).unwrap();
//! assert_eq!(writer.full_proof(log.clone()).unwrap(), compacted);
//! let verified = verify_proof(&domain, &compacted, &IdentityResolver).unwrap();
//!
//! // A log in the wrong order still has the right length, so `full_proof` accepts it,
//! // but the proof it builds does not verify.
//! let mut swapped = log.clone();
//! swapped.swap(0, 1);
//! let bad = tracker.full_proof(swapped).unwrap();
//! assert!(verify_proof(&domain, &bad, &IdentityResolver).is_err());
//!
//! // After a restart: a new tracker catches up from the stored proof and log.
//! let mut restarted = FrontierTracker::new(domain, author, writer.seq_id());
//! assert_eq!(restarted.advance_from_proof(&verified, &log), Ok(3));
//! ```
//!
//! # API overview
//!
//! The trait-based and two-phase entry points are checked with
//! [Verus](https://github.com/verus-lang/verus) and the closure forms are not; `VERIFICATION.md`
//! in the repository says what is proved, what is assumed and how to rerun the checks.
//!
//! | Operation | Trait or two-phase API | Closure form |
//! | --- | --- | --- |
//! | Signing commits | [`Writer::prepare_step`] + [`Writer::complete_step`] (asynchronous or hardware signers) | [`Writer::step`] (synchronous closure) |
//! | Verifying proofs | [`verify_proof`] + [`DigestResolver`] ([`IdentityResolver`], [`TableResolver`]) | [`verify_proof_with`] |
//! | Tracking a sequence | [`Tracker::admit_step`], [`Tracker::advance_from_proof`], [`Tracker::resume`] (all take a [`Verified`] token) | — |
//! | Compacting a sequence | [`Tracker::full_proof`], [`Writer::full_proof`] | — |
//! | Boundary slicing | [`slice_proof`] + [`DigestResolver`] + [`KeepPredicate`] | [`slice_proof_with`] |
//! | Reunification | [`reunite_proof`] + [`DigestResolver`] | — |
//! | Fork redaction | [`redact_proof`] + [`DigestResolver`] + [`KeepPredicate`] | [`redact_proof_with`] |
//!
//! The low-level layer has the same signing and tracking methods on [`FrontierWriter`] and
//! [`FrontierTracker`], plus [`FrontierTracker::snapshot`] and [`PeakProof::full_tree`].
//!
//! # Cargo features and `no_std`
//!
//! - `std` (default): enables `std` in `blake3`/`ed25519-dalek` and implements
//!   `std::error::Error` for [`Error`].
//! - `rand` (default): enables `RootSeed::random()` via OS entropy (`getrandom`).
//! - `default-features = false`: `#![no_std]` with `alloc`. [`verify_proof`] performs no heap
//!   allocation and uses under 8 KiB of working state, excluding the Ed25519 check.
//!
//! # Modules
//!
//! The protocol API is re-exported at the crate root:
//!
//! - [`types`] holds [`Digest`], [`PublicKey`], [`Signature`], [`RootSeed`], [`SequenceId`],
//!   [`Seed`], [`NodeHash`] and [`Error`].
//! - [`writer`] holds [`Writer`], a signing session that keeps its leaf log, and re-exports
//!   [`PreparedStep`] and [`StepOutput`].
//! - [`tracker`] holds [`Tracker`], a receiver that keeps the leaf log it follows, and
//!   re-exports [`StepOutcome`], [`FallbackReason`] and [`TreeSnapshot`].
//! - [`proof`] holds [`PeakProof`], [`SeedMode`] and [`ProofSummary`].
//! - [`verify`] holds [`verify_proof`], the [`Verified`] token and the [`DigestResolver`]
//!   implementations.
//! - [`slice`](mod@slice) holds [`slice_proof`] and [`slice_proof_with`] for boundary slices,
//!   [`redact_proof`] and [`redact_proof_with`] for fork redaction, and [`KeepPredicate`].
//! - [`compact`] holds [`reunite_proof`].
//! - [`frontier_writer`] holds [`FrontierWriter`], and defines the [`PreparedStep`] and
//!   [`StepOutput`] types both writers use.
//! - [`frontier_tracker`] holds [`FrontierTracker`], and defines the [`StepOutcome`],
//!   [`FallbackReason`] and [`TreeSnapshot`] types both trackers use.
//!
//! Also at the crate root: [`Domain`], the application context bound into every root signature,
//! and [`MAX_LEAVES`] (`2^63`), the maximum number of leaves in one sequence. The hash functions
//! and fixed BLAKE3 keys are internal; their byte layouts are in §2.2 of the specification.
#![cfg_attr(not(any(feature = "std", test, verus_keep_ghost)), no_std)]
#![cfg_attr(not(verus_keep_ghost), warn(missing_docs))]
#![cfg_attr(not(verus_keep_ghost), warn(rustdoc::broken_intra_doc_links))]

extern crate alloc;

pub(crate) mod block;
pub mod compact;
pub(crate) mod domain;
pub mod frontier_tracker;
pub mod frontier_writer;
pub(crate) mod ggm;
#[cfg(all(test, not(verus_keep_ghost)))]
mod internal_tests;
pub(crate) mod merkle;
pub mod proof;
pub mod slice;
#[cfg(verus_keep_ghost)]
pub mod spec;
pub mod tracker;
pub(crate) mod trusted;
pub mod types;
pub mod verify;
pub mod writer;

pub use block::MAX_LEAVES;
pub use compact::reunite_proof;
pub use domain::Domain;
pub use frontier_tracker::{FallbackReason, FrontierTracker, StepOutcome, TreeSnapshot};
pub use frontier_writer::{FrontierWriter, PreparedStep, StepOutput};
pub use proof::{PeakProof, ProofSummary, SeedMode};
pub use slice::{KeepPredicate, redact_proof, slice_proof};
#[cfg(not(verus_keep_ghost))]
pub use slice::{redact_proof_with, slice_proof_with};
pub use tracker::Tracker;
pub use types::{Digest, Error, NodeHash, PublicKey, RootSeed, Seed, SequenceId, Signature};
#[cfg(not(verus_keep_ghost))]
pub use verify::verify_proof_with;
pub use verify::{DigestResolver, IdentityResolver, TableResolver, Verified, verify_proof};
pub use writer::Writer;
