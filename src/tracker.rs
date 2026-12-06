//! The receiver of one sequence ([`Tracker`]), the entry point for following and compacting
//! another session's commits (specification §7).
//!
//! A [`Tracker`] follows one `(author, sequence ID)`. It folds each verified commit of that
//! sequence into a small frontier of hashes and seeds, keeps the latest signed root, and keeps
//! the leaf log: the digest of every leaf it has taken in, in order, 32 bytes per leaf. So
//! [`Tracker::full_proof`] can compact everything tracked so far into one full-tree proof
//! ([`SeedMode::Prefix`](crate::SeedMode::Prefix): no hashes, one signature) at any time, with
//! no arguments.
//!
//! - Admitting a commit ([`Tracker::admit_step`]): verify the loose proof with
//!   [`verify_proof`](crate::verify_proof), then pass the [`Verified`] token and the step's
//!   `adopted` and `extra_seeds`. The tracker accepts only such a token, so it never sees an
//!   unverified proof, and it returns `Err` for a token of another domain, author or sequence,
//!   or for a proof that is not a loose step. If the commit extends the tracked sequence, the
//!   tracker advances without another Ed25519 check and returns [`StepOutcome::Advanced`].
//!   Otherwise it is left unchanged and returns [`StepOutcome::Fallback`] with the fallback
//!   form, a standalone proof for the commit that the caller keeps instead, and a
//!   [`FallbackReason`]: [`FallbackReason::Gap`] when earlier commits are missing (the step can
//!   be admitted once the tracker's length is `needs_len`), [`FallbackReason::Stale`] when the
//!   tracker is already past the step, and [`FallbackReason::Mismatch`] when the step attaches
//!   at the tracker's length but does not fit.
//! - Compacting ([`Tracker::full_proof`]): one proof over every tracked leaf. It returns
//!   `PeakProof<Digest>`; use [`PeakProof::map_entries`] for a table-indexed fragment.
//! - Catching up ([`Tracker::advance_from_proof`]): move forward over a verified compacted
//!   proof, given the digests of the leaves the tracker is missing.
//! - Resuming ([`Tracker::resume`]): rebuild a tracker after a restart from a stored full-tree
//!   proof alone, whose entries are the leaf log, checking every digest against the signed root.
//!   [`Tracker::resume_with_leaves`] takes a stored log as well, for a proof that does not list
//!   every leaf by digest (a boundary slice, or a table-indexed proof).
//!
//! # Examples
//!
//! A commit that arrives before its predecessor falls back with [`FallbackReason::Gap`]; once
//! the gap is filled, it can be admitted from its original loose proof.
//!
//! ```
//! use ed25519_dalek::{Signer, SigningKey};
//! use twinpeaks::{
//!     Digest, Domain, FallbackReason, IdentityResolver, PublicKey, RootSeed, Signature,
//!     StepOutcome, Tracker, Writer, verify_proof,
//! };
//!
//! let sk = SigningKey::from_bytes(&[11u8; 32]);
//! let author = PublicKey(sk.verifying_key().to_bytes());
//! let domain = Domain::from_context(b"tracker-demo");
//! let mut writer = Writer::new(domain, author, RootSeed::from_bytes([4u8; 16]));
//! let mut tracker = Tracker::new(domain, author, writer.seq_id());
//!
//! let steps: Vec<_> = (1..=3u8)
//!     .map(|i| writer.step(&[], Digest([i; 32]), |m| Signature(sk.sign(m).to_bytes())).unwrap())
//!     .collect();
//! let proofs: Vec<_> = steps
//!     .iter()
//!     .map(|s| verify_proof(&domain, &s.own_proof, &IdentityResolver).unwrap())
//!     .collect();
//!
//! // Commits 0 and 2 arrive; commit 1 is late.
//! tracker.admit_step(&proofs[0], &[], &[]).unwrap();
//! match tracker.admit_step(&proofs[2], &[], &[]).unwrap() {
//!     StepOutcome::Fallback { proof, reason } => {
//!         // Commit 2 extends a prefix of 2 leaves; the tracker has 1.
//!         assert_eq!(reason, FallbackReason::Gap { needs_len: 2 });
//!         // Keep the fallback form as commit 2's proof for now; it verifies on its own.
//!         verify_proof(&domain, &proof, &IdentityResolver).unwrap();
//!     }
//!     StepOutcome::Advanced { .. } => unreachable!("commit 1 is missing"),
//! }
//! assert_eq!(tracker.len(), 1);
//!
//! // Commit 1 arrives. The tracker's length is now 2, so commit 2 is admitted from its original
//! // loose proof.
//! tracker.admit_step(&proofs[1], &[], &[]).unwrap();
//! assert_eq!(tracker.len(), 2);
//! let outcome = tracker.admit_step(&proofs[2], &[], &[]).unwrap();
//! assert!(matches!(outcome, StepOutcome::Advanced { new_len: 3 }));
//! assert_eq!(tracker.leaves(), writer.leaves());
//!
//! // Offered again, commit 2 is stale: the tracker is already past it.
//! let outcome = tracker.admit_step(&proofs[2], &[], &[]).unwrap();
//! assert!(matches!(outcome, StepOutcome::Fallback { reason: FallbackReason::Stale, .. }));
//!
//! let compacted = tracker.full_proof().unwrap();
//! assert!(compacted.hashes.is_empty());
//! ```
//!
//! # Guarantees
//!
//! Verus proves that the tracker advances only over digests that are leaves of the signed tree
//! at their positions, that the log always equals the leaves the tracker has taken in, and that
//! [`Tracker::full_proof`] returns a proof that [`verify_proof`](crate::verify_proof) accepts
//! with [`IdentityResolver`](crate::IdentityResolver). Conversely, a tracker that follows one
//! [`Writer`](crate::Writer) (it has taken in exactly the writer's leaves, through that writer's
//! steps and proofs) advances on every step the writer completes, and catches up from the
//! writer's compacted proof when it is behind: Verus checks both by composing the writer's,
//! the verifier's and the tracker's contracts. `VERIFICATION.md` in the repository states the
//! theorems.
//!
//! [`FrontierTracker`], the layer underneath, tracks the same way but keeps no leaf log; see its
//! module for when to use it.
use crate::domain::Domain;
use crate::frontier_tracker::FrontierTracker;
#[cfg(verus_keep_ghost)]
use crate::frontier_tracker::verus_proofs::{
    spec_extension_accepted, spec_hist_roots, spec_prefix_seeds_from, spec_seeds_agree,
    spec_step_seeds, spec_step_seeds_ok,
};
#[doc(no_inline)]
pub use crate::frontier_tracker::{FallbackReason, StepOutcome, TreeSnapshot};
#[cfg(verus_keep_ghost)]
use crate::frontier_writer::verus_proofs::{spec_ext_split, spec_root_seeds};
use crate::proof::PeakProof;
#[cfg(verus_keep_ghost)]
use crate::proof::{SeedMode, spec_is_loose_form, spec_leaf_span};
#[cfg(verus_keep_ghost)]
use crate::spec::{abstract_peak_proof, spec_verify_proof};
use crate::types::{Digest, Error, PublicKey, Seed, SequenceId};
use crate::verify::Verified;
#[cfg(verus_keep_ghost)]
use crate::verify::{IdentityResolver, resolved_digests};
use crate::writer::{append_leaves, copy_leaves};
use alloc::vec::Vec;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/compose.rs"]
pub mod compose;

verus! {

/// The state of one followed sequence: its frontier, latest signed root and leaf log.
///
/// Admitting a step appends its adopted digests and then its own digest; advancing from a
/// compacted proof appends the tail digests. [`Tracker::full_proof`] then needs no
/// arguments, and Verus proves that its result verifies. [`Tracker::resume`] rebuilds a
/// tracker from that proof alone, as below. Internally a `Tracker` is
/// a [`FrontierTracker`] plus the log; [`Tracker::frontier`] returns the former.
///
/// ```
/// use ed25519_dalek::{Signer, SigningKey};
/// use twinpeaks::{
///     Digest, Domain, IdentityResolver, PublicKey, RootSeed, Signature, Tracker, Writer,
///     verify_proof,
/// };
///
/// let sk = SigningKey::from_bytes(&[9u8; 32]);
/// let author = PublicKey(sk.verifying_key().to_bytes());
/// let domain = Domain::from_context(b"tracker-resume-demo");
/// let mut writer = Writer::new(domain, author, RootSeed::from_bytes([2u8; 16]));
/// let mut tracker = Tracker::new(domain, author, writer.seq_id());
/// for i in 0..3u8 {
///     let d = Digest([i; 32]);
///     let step = writer.step(&[], d, |msg| Signature(sk.sign(msg).to_bytes())).unwrap();
///     let verified = verify_proof(&domain, &step.own_proof, &IdentityResolver).unwrap();
///     tracker.admit_step(&verified, &step.adopted, &step.extra_seeds).unwrap();
/// }
///
/// // Persist the compacted proof, then resume from it: its entries are the leaf log.
/// let stored_proof = tracker.full_proof().unwrap();
/// let verified = verify_proof(&domain, &stored_proof, &IdentityResolver).unwrap();
/// let resumed = Tracker::resume(&verified).unwrap();
/// assert_eq!(resumed.leaves(), tracker.leaves());
/// assert_eq!(resumed.full_proof().unwrap(), stored_proof);
/// ```
#[cfg_attr(not(verus_keep_ghost), derive(Clone))]
pub struct Tracker {
    frontier: FrontierTracker,
    leaves: Vec<Digest>,
}

impl Tracker {
    /// The log is the tracker's history. Established by [`Tracker::new`] and
    /// [`Tracker::resume`] (or [`Tracker::resume_with_leaves`]) and kept by every method.
    pub closed spec fn wf(&self) -> bool {
        self.leaves@ == self.frontier.history_spec()
    }

    /// [`Tracker::wf`] unfolded.
    pub proof fn lemma_wf(&self)
        ensures
            self.wf() == (self.leaves_spec() == self.frontier_spec().history_spec()),
    {
    }

    /// The leaf log.
    pub closed spec fn leaves_spec(&self) -> Seq<Digest> {
        self.leaves@
    }

    /// The wrapped frontier tracker.
    pub closed spec fn frontier_spec(&self) -> FrontierTracker {
        self.frontier
    }

    /// Create an empty tracker for `(domain, author, seq_id)`, as [`FrontierTracker::new`].
    pub fn new(domain: Domain, author: PublicKey, seq_id: SequenceId) -> (out: Self)
        ensures
            out.wf(),
            out.leaves_spec() == Seq::<Digest>::empty(),
            out.frontier_spec().len_spec() == 0,
            out.frontier_spec().domain_spec() == domain,
            out.frontier_spec().author_spec() == author,
            out.frontier_spec().seq_id_spec() == seq_id,
            forall|kr: Seed| #[trigger] out.frontier_spec().seeds_from(kr),
    {
        Self { frontier: FrontierTracker::new(domain, author, seq_id), leaves: Vec::new() }
    }

    /// Rebuild a tracker from a verified compacted proof that reveals every leaf of its span,
    /// such as a stored result of [`Tracker::full_proof`], using the proof's entries as the log.
    ///
    /// The tracker is created for the token's domain, author and sequence ID and advanced from
    /// empty with [`FrontierTracker::advance_from_proof`], with the entries as the whole tail:
    /// every digest is hashed with its salt and the rebuilt root must equal the verified root.
    /// The entries are copied into the log once. For a proof that reveals only some leaves, use
    /// [`Tracker::resume_with_leaves`] with a stored log.
    ///
    /// Verus proves that it returns `Ok` for every full-tree proof that
    /// [`verify_proof`](crate::verify_proof) accepted with
    /// [`IdentityResolver`](crate::IdentityResolver): a
    /// [`SeedMode::Prefix`](crate::SeedMode::Prefix) proof with one entry per leaf of its span,
    /// accepted by the specification with its own entries as the digests. (A token verified with
    /// another resolver vouches for the digests the entries resolve to, not for the entries.)
    ///
    /// # Errors
    ///
    /// - [`Error::NotPrefixProof`] if the proof is not a
    ///   [`SeedMode::Prefix`](crate::SeedMode::Prefix) proof, for example a redacted proof
    ///   ([`SeedMode::Revealed`](crate::SeedMode::Revealed)) or a loose step.
    /// - [`Error::CannotAdvance`] if the proof is a `Prefix` proof that does not reveal every leaf
    ///   of its span, for example a boundary slice, so that its entries are fewer than its span.
    pub fn resume(full: &Verified<'_, Digest>) -> (out: Result<Self, Error>)
        ensures
            match out {
                Ok(t) => {
                    &&& t.wf()
                    &&& t.leaves_spec() == full.proof_view().entries@
                    &&& t.frontier_spec().len_spec() as nat == full.proof_view().entries@.len()
                    &&& t.frontier_spec().len_spec() as nat
                        == spec_leaf_span(full.proof_view().height, full.proof_view().unwritten)
                    &&& t.frontier_spec().domain_spec() == full.domain_view()
                    &&& t.frontier_spec().author_spec() == full.proof_view().author
                    &&& t.frontier_spec().seq_id_spec() == full.proof_view().seq_id
                    &&& t.frontier_spec().root_spec() == full.summary_view().root
                    &&& forall|kr: Seed| spec_prefix_seeds_from(&full.proof_view(), kr)
                        ==> #[trigger] t.frontier_spec().seeds_from(kr)
                },
                Err(_) => true,
            },
            (out is Err && out->Err_0 == Error::NotPrefixProof)
                <==> full.proof_view().seed_mode != SeedMode::Prefix,
            out is Err ==> out->Err_0 != Error::WrongSequence,
            (full.proof_view().seed_mode == SeedMode::Prefix
                && full.proof_view().entries@.len()
                    == spec_leaf_span(full.proof_view().height, full.proof_view().unwritten)
                && spec_verify_proof(full.domain_view(), abstract_peak_proof(&full.proof_view(), full.proof_view().entries@))
                    == Some(full.summary_view().root)) ==> out is Ok,
    {
        let leaves = copy_leaves(full.proof().entries.as_slice());
        Self::resume_with_leaves(full, leaves)
    }

    /// Rebuild a tracker from a stored leaf log and a verified compacted proof
    /// ([`SeedMode::Prefix`](crate::SeedMode::Prefix)) for the same sequence whose span is the
    /// whole log. Use it when the proof does not list every leaf itself: a boundary slice, or a
    /// table-indexed proof (`R` other than [`Digest`]). For a full-tree proof over digests,
    /// [`Tracker::resume`] needs no separate log.
    ///
    /// The tracker is created for the token's domain, author and sequence ID and advanced from
    /// empty with [`FrontierTracker::advance_from_proof`], `leaves` being the whole tail: every
    /// digest is hashed with its salt and the rebuilt root must equal the verified root, so a log
    /// with a wrong, missing, extra or misplaced digest is rejected.
    ///
    /// # Errors
    ///
    /// - [`Error::NotPrefixProof`] if the proof is not a `Prefix` proof.
    /// - [`Error::CannotAdvance`] if `leaves` has the wrong length or does not rebuild the
    ///   verified root.
    ///
    /// Verus proves that it returns `Ok` when the proof is a `Prefix` proof, `leaves` has one digest
    /// per leaf of its span, and the specification accepts the proof with `leaves` as its digests
    /// (that is, a full-tree proof whose entries resolve to `leaves`).
    pub fn resume_with_leaves<R>(prefix: &Verified<'_, R>, leaves: Vec<Digest>) -> (out: Result<
        Self,
        Error,
    >)
        ensures
            match out {
                Ok(t) => {
                    &&& t.wf()
                    &&& t.leaves_spec() == leaves@
                    &&& t.frontier_spec().len_spec() as nat == leaves@.len()
                    &&& t.frontier_spec().len_spec() as nat
                        == spec_leaf_span(prefix.proof_view().height, prefix.proof_view().unwritten)
                    &&& t.frontier_spec().domain_spec() == prefix.domain_view()
                    &&& t.frontier_spec().author_spec() == prefix.proof_view().author
                    &&& t.frontier_spec().seq_id_spec() == prefix.proof_view().seq_id
                    &&& t.frontier_spec().root_spec() == prefix.summary_view().root
                    &&& forall|kr: Seed| spec_prefix_seeds_from(&prefix.proof_view(), kr)
                        ==> #[trigger] t.frontier_spec().seeds_from(kr)
                },
                Err(_) => true,
            },
            (out is Err && out->Err_0 == Error::NotPrefixProof)
                <==> prefix.proof_view().seed_mode != SeedMode::Prefix,
            out is Err ==> out->Err_0 != Error::WrongSequence,
            (prefix.proof_view().seed_mode == SeedMode::Prefix
                && leaves@.len() == spec_leaf_span(prefix.proof_view().height, prefix.proof_view().unwritten)
                && spec_verify_proof(prefix.domain_view(), abstract_peak_proof(&prefix.proof_view(), leaves@))
                    == Some(prefix.summary_view().root)) ==> out is Ok,
    {
        let proof = prefix.proof();
        let mut tracker = FrontierTracker::new(prefix.domain(), proof.author, proof.seq_id);
        match tracker.advance_from_proof(prefix, &leaves) {
            Ok(_) => {
                proof { assert(tracker.history_spec() =~= leaves@); }
                Ok(Self { frontier: tracker, leaves })
            },
            Err(e) => Err(e),
        }
    }

    /// The wrapped [`FrontierTracker`].
    pub fn frontier(&self) -> (out: &FrontierTracker)
        ensures *out == self.frontier_spec(),
    {
        &self.frontier
    }

    /// The digests of every leaf tracked so far, in leaf order.
    pub fn leaves(&self) -> (out: &[Digest])
        ensures out@ == self.leaves_spec(),
    {
        self.leaves.as_slice()
    }

    /// Application domain bound to this tracker.
    pub fn domain(&self) -> (out: Domain)
        ensures out == self.frontier_spec().domain_spec(),
    {
        self.frontier.domain()
    }

    /// Author's Ed25519 [`PublicKey`] bound to this tracker.
    pub fn author(&self) -> (out: PublicKey)
        ensures out == self.frontier_spec().author_spec(),
    {
        self.frontier.author()
    }

    /// [`SequenceId`] of the writer sequence this tracker follows.
    pub fn seq_id(&self) -> (out: SequenceId)
        ensures out == self.frontier_spec().seq_id_spec(),
    {
        self.frontier.seq_id()
    }

    /// Number of leaves tracked so far.
    pub fn len(&self) -> (out: u64)
        ensures out == self.frontier_spec().len_spec(),
    {
        self.frontier.len()
    }

    /// Return `true` iff no leaf has been tracked yet.
    pub fn is_empty(&self) -> (out: bool)
        ensures out == (self.frontier_spec().len_spec() == 0),
    {
        self.frontier.is_empty()
    }

    /// The tracker's [`TreeSnapshot`], as [`FrontierTracker::snapshot`].
    pub fn snapshot(&self) -> (out: Option<TreeSnapshot>)
        ensures
            out is Some <==> self.frontier_spec().len_spec() > 0,
    {
        self.frontier.snapshot()
    }

    /// Admit a verified loose step ([`SeedMode::LooseStep`](crate::SeedMode::LooseStep)), as
    /// [`FrontierTracker::admit_step`], taking the commit's digest from the proof's single entry.
    /// When the tracker advances, the log gains `adopted` and then that digest; otherwise it is
    /// unchanged.
    ///
    /// `step` is the [`Verified`] token [`verify_proof`](crate::verify_proof) returned for the
    /// loose proof; `adopted` and `extra_seeds` are the step's
    /// [`StepOutput::adopted`](crate::StepOutput::adopted) and
    /// [`StepOutput::extra_seeds`](crate::StepOutput::extra_seeds).
    ///
    /// # Errors
    ///
    /// As [`FrontierTracker::admit_step`]: [`Error::WrongSequence`] if the token is for another
    /// domain, author or sequence, and otherwise [`Error::NotLooseStep`] exactly when the proof is
    /// not a loose step, leaving `self` unchanged.
    ///
    /// # Fallback
    ///
    /// Otherwise, if the step does not advance the tracker, `self` is unchanged and it returns
    /// [`StepOutcome::Fallback`] with the fallback form of the proof and a [`FallbackReason`]
    /// (Verus proves exactly when each reason is returned; see `VERIFICATION.md`). In every case,
    /// keep the fallback form as the commit's proof for now; it verifies on its own (Verus proves
    /// that the specification accepts it under the token's domain, with the token's root, over the
    /// same digests as the step's proof, so [`verify_proof`](crate::verify_proof) returns `Ok` on
    /// it with the resolver that verified the step).
    ///
    /// - [`FallbackReason::Gap`] `{ needs_len }`: earlier commits of the sequence have not been
    ///   admitted. Either keep the original loose proof with its `adopted` and `extra_seeds` and
    ///   call `admit_step` again once [`Tracker::len`] is `needs_len` (the call is then
    ///   contiguous), or, if the host can ask a peer for it, get the author's compacted proof and
    ///   call [`Tracker::advance_from_proof`], which Verus proves succeeds for a tracker that has
    ///   followed that writer. Once the tracker has advanced past the commit, it is covered and
    ///   its fallback form can be dropped.
    /// - [`FallbackReason::Stale`]: the tracker is already past the point where the step
    ///   attaches, so retrying cannot help.
    /// - [`FallbackReason::Mismatch`]: the step attaches at the tracker's length but does not fit
    ///   (or `adopted` is longer than the step's leaf index). Retrying with the same arguments
    ///   cannot help; check that `adopted` and `extra_seeds` are the ones sent with the commit.
    ///
    /// Verus proves `FrontierTracker::admit_step`'s completeness here too, with the log in place
    /// of the history: a tracker that has admitted only the steps and proofs of one
    /// [`Writer`](crate::Writer), and whose log is that writer's log, advances on the writer's next
    /// step (`Ok(StepOutcome::Advanced { .. })`, never a fallback; see `VERIFICATION.md`).
    pub fn admit_step(
        &mut self,
        step: &Verified<'_, Digest>,
        adopted: &[Digest],
        extra_seeds: &[Seed],
    ) -> (out: Result<StepOutcome<Digest>, Error>)
        ensures
            match out {
                Ok(StepOutcome::Advanced { new_len }) => {
                    &&& step.proof_view().entries@.len() == 1
                    &&& final(self).frontier_spec().len_spec() == new_len
                    &&& new_len as nat == old(self).frontier_spec().len_spec() as nat + adopted@.len() + 1
                    &&& new_len as nat == spec_leaf_span(step.proof_view().height, step.proof_view().unwritten)
                    &&& final(self).frontier_spec().root_spec() == step.summary_view().root
                    &&& final(self).leaves_spec()
                        == old(self).leaves_spec() + adopted@.push(step.proof_view().entries@[0])
                    &&& forall|kr: Seed| old(self).frontier_spec().seeds_from(kr)
                        && extra_seeds@.push(step.proof_view().seeds@[0]) == spec_root_seeds(
                            old(self).frontier_spec().seq_id_spec(), kr, new_len as nat,
                        ).skip(spec_ext_split(old(self).frontier_spec().len_spec() as nat, new_len as nat))
                        ==> #[trigger] final(self).frontier_spec().seeds_from(kr)
                    &&& final(self).frontier_spec().seeds_spec() == spec_step_seeds(
                        old(self).frontier_spec().len_spec() as nat, new_len as nat, old(self).frontier_spec().seeds_spec(),
                        extra_seeds@, step.proof_view().seeds@[0])
                    &&& spec_step_seeds_ok(old(self).frontier_spec().seq_id_spec(),
                        old(self).frontier_spec().len_spec() as nat, old(self).frontier_spec().seeds_spec(),
                        new_len as nat, extra_seeds@, step.proof_view().seeds@[0])
                    &&& spec_extension_accepted(step.domain_view(), &step.proof_view(), step.summary_view().root,
                        old(self).frontier_spec().len_spec() as nat, old(self).frontier_spec().roots_spec(),
                        adopted@.push(step.proof_view().entries@[0]), final(self).frontier_spec().seeds_spec())
                    &&& final(self).frontier_spec().domain_spec() == old(self).frontier_spec().domain_spec()
                    &&& final(self).frontier_spec().author_spec() == old(self).frontier_spec().author_spec()
                    &&& final(self).frontier_spec().seq_id_spec() == old(self).frontier_spec().seq_id_spec()
                },
                Ok(StepOutcome::Fallback { proof: fb, reason }) => {
                    &&& *final(self) == *old(self)
                    &&& (reason matches FallbackReason::Gap { needs_len } ==> needs_len as int
                        == spec_leaf_span(step.proof_view().height, step.proof_view().unwritten) - adopted@.len() - 1)
                    &&& fb.seed_mode == SeedMode::Revealed
                    &&& fb.author == step.proof_view().author
                    &&& fb.seq_id == step.proof_view().seq_id
                    &&& fb.entries@ == step.proof_view().entries@
                    &&& fb.signature == step.proof_view().signature
                    &&& forall|digests: Seq<Digest>|
                        spec_verify_proof(step.domain_view(), #[trigger] abstract_peak_proof(&step.proof_view(), digests))
                            == Some(step.summary_view().root)
                        ==> spec_verify_proof(step.domain_view(), abstract_peak_proof(&fb, digests))
                            == Some(step.summary_view().root)
                },
                Err(_) => *final(self) == *old(self),
            },
            // The fallback reasons, exactly, as for `FrontierTracker::admit_step`.
            ({
                let t = old(self).frontier_spec();
                let p = step.proof_view();
                let n = t.len_spec() as nat;
                let m = n + adopted@.len() + 1;
                let needs = spec_leaf_span(p.height, p.unwritten) - adopted@.len() - 1;
                let fs = spec_step_seeds(n, m, t.seeds_spec(), extra_seeds@, p.seeds@[0]);
                let shaped = t.accepts_spec(step.domain_view(), p.author, p.seq_id) && spec_is_loose_form(&p);
                &&& (out matches Ok(StepOutcome::Fallback { reason: FallbackReason::Gap { .. }, .. }))
                    <==> (shaped && needs > n)
                &&& (out matches Ok(StepOutcome::Fallback { reason: FallbackReason::Stale, .. }))
                    <==> (shaped && 0 <= needs < n)
                &&& (out matches Ok(StepOutcome::Fallback { reason: FallbackReason::Mismatch, .. }))
                    <==> (shaped && (needs < 0 || (needs == n && !(
                        spec_step_seeds_ok(t.seq_id_spec(), n, t.seeds_spec(), m, extra_seeds@, p.seeds@[0])
                        && spec_extension_accepted(step.domain_view(), &p, step.summary_view().root, n,
                            t.roots_spec(), adopted@.push(p.entries@[0]), fs)))))
            }),
            (out is Err && out->Err_0 == Error::WrongSequence) <==> !old(self).frontier_spec().accepts_spec(
                step.domain_view(),
                step.proof_view().author,
                step.proof_view().seq_id,
            ),
            (out is Err && out->Err_0 == Error::NotLooseStep) <==> (old(self).frontier_spec().accepts_spec(
                step.domain_view(),
                step.proof_view().author,
                step.proof_view().seq_id,
            ) && !crate::proof::spec_is_loose_form(&step.proof_view())),
            out is Err ==> (out->Err_0 == Error::WrongSequence || out->Err_0 == Error::NotLooseStep),
            old(self).wf() ==> final(self).wf(),
            ({
                let t = old(self).frontier_spec();
                let p = step.proof_view();
                let n = t.len_spec() as nat;
                let m = n + adopted@.len() + 1;
                let ds = adopted@.push(p.entries@[0]);
                let fs = spec_step_seeds(n, m, t.seeds_spec(), extra_seeds@, p.seeds@[0]);
                &&& old(self).wf()
                &&& t.accepts_spec(step.domain_view(), p.author, p.seq_id)
                &&& spec_is_loose_form(&p)
                &&& m == spec_leaf_span(p.height, p.unwritten)
                &&& (spec_step_seeds_ok(t.seq_id_spec(), n, t.seeds_spec(), m, extra_seeds@, p.seeds@[0])
                    || exists|kr: Seed| t.seeds_from(kr) && extra_seeds@.push(p.seeds@[0])
                        == spec_root_seeds(t.seq_id_spec(), kr, m).skip(spec_ext_split(n, m)))
                &&& (spec_extension_accepted(step.domain_view(), &p, step.summary_view().root, n, t.roots_spec(), ds, fs)
                    || exists|kr: Seed| t.seeds_from(kr) && spec_extension_accepted(step.domain_view(), &p,
                        step.summary_view().root, n, spec_hist_roots(t.seq_id_spec(), kr, old(self).leaves_spec()), ds, fs))
            }) ==> out is Ok && out->Ok_0 is Advanced,
    {
        let proof = step.proof();
        // A loose proof has exactly one entry. For any other proof the frontier tracker returns
        // an error without using the digest passed to it.
        let own_digest = if proof.entries.len() == 1 { proof.entries[0] } else { Digest([0u8; 32]) };
        let out = self.frontier.admit_step(step, own_digest, adopted, extra_seeds);
        if let Ok(StepOutcome::Advanced { .. }) = &out {
            append_leaves(&mut self.leaves, adopted);
            self.leaves.push(own_digest);
            proof {
                assert(self.leaves@ =~= old(self).leaves@ + adopted@.push(own_digest));
            }
        }
        out
    }

    /// Advance from a verified compacted proof with the tail digests
    /// `[self.len(), target_n)`, as [`FrontierTracker::advance_from_proof`]. On success the log
    /// gains `tail_digests`; otherwise it is unchanged.
    ///
    /// Verus proves that it returns `Ok` on the verified [`Writer::full_proof`](crate::Writer::full_proof)
    /// of the writer this tracker follows, with the rest of the writer's log as `tail_digests`,
    /// whenever the tracker is behind and has taken in only that writer's steps and proofs (in
    /// general: when the proof's seeds agree with the stored ones and the specification accepts
    /// the proof over `self.leaves()` followed by `tail_digests`; see `VERIFICATION.md`).
    ///
    /// # Errors
    ///
    /// As [`FrontierTracker::advance_from_proof`], leaving `self` unchanged.
    pub fn advance_from_proof<R>(&mut self, prefix: &Verified<'_, R>, tail_digests: &[Digest]) -> (out: Result<u64, Error>)
        ensures
            match out {
                Ok(n) => {
                    &&& final(self).frontier_spec().len_spec() == n
                    &&& old(self).frontier_spec().len_spec() < n
                    &&& final(self).frontier_spec().root_spec() == prefix.summary_view().root
                    &&& final(self).leaves_spec() == old(self).leaves_spec() + tail_digests@
                    &&& final(self).frontier_spec().domain_spec() == old(self).frontier_spec().domain_spec()
                    &&& final(self).frontier_spec().author_spec() == old(self).frontier_spec().author_spec()
                    &&& final(self).frontier_spec().seq_id_spec() == old(self).frontier_spec().seq_id_spec()
                    &&& spec_seeds_agree(old(self).frontier_spec().seq_id_spec(), old(self).frontier_spec().len_spec() as nat,
                        old(self).frontier_spec().seeds_spec(), n as nat, prefix.proof_view().seeds@)
                    &&& forall|kr: Seed| spec_prefix_seeds_from(&prefix.proof_view(), kr)
                        ==> #[trigger] final(self).frontier_spec().seeds_from(kr)
                },
                Err(_) => *final(self) == *old(self),
            },
            (out is Err && out->Err_0 == Error::WrongSequence) <==> !old(self).frontier_spec().accepts_spec(
                prefix.domain_view(),
                prefix.proof_view().author,
                prefix.proof_view().seq_id,
            ),
            (out is Err && out->Err_0 == Error::NotPrefixProof) <==> (old(self).frontier_spec().accepts_spec(
                prefix.domain_view(),
                prefix.proof_view().author,
                prefix.proof_view().seq_id,
            ) && prefix.proof_view().seed_mode != SeedMode::Prefix),
            old(self).wf() ==> final(self).wf(),
            (old(self).wf()
                && old(self).frontier_spec().accepts_spec(prefix.domain_view(), prefix.proof_view().author,
                    prefix.proof_view().seq_id)
                && prefix.proof_view().seed_mode == SeedMode::Prefix
                && (old(self).frontier_spec().len_spec() as nat)
                    < spec_leaf_span(prefix.proof_view().height, prefix.proof_view().unwritten)
                && old(self).frontier_spec().len_spec() as nat + tail_digests@.len()
                    == spec_leaf_span(prefix.proof_view().height, prefix.proof_view().unwritten)
                && (spec_seeds_agree(old(self).frontier_spec().seq_id_spec(), old(self).frontier_spec().len_spec() as nat,
                        old(self).frontier_spec().seeds_spec(),
                        spec_leaf_span(prefix.proof_view().height, prefix.proof_view().unwritten), prefix.proof_view().seeds@)
                    || exists|kr: Seed| old(self).frontier_spec().seeds_from(kr)
                        && spec_prefix_seeds_from(&prefix.proof_view(), kr))
                && (spec_verify_proof(prefix.domain_view(),
                        abstract_peak_proof(&prefix.proof_view(), old(self).leaves_spec() + tail_digests@))
                        == Some(prefix.summary_view().root)
                    || spec_extension_accepted(prefix.domain_view(), &prefix.proof_view(), prefix.summary_view().root,
                        old(self).frontier_spec().len_spec() as nat, old(self).frontier_spec().roots_spec(), tail_digests@,
                        prefix.proof_view().seeds@)))
                ==> out is Ok,
    {
        let out = self.frontier.advance_from_proof(prefix, tail_digests);
        if out.is_ok() {
            append_leaves(&mut self.leaves, tail_digests);
        }
        out
    }

    /// Build the full-tree proof ([`SeedMode::Prefix`](crate::SeedMode::Prefix), no hashes) over
    /// every tracked leaf, signed by the latest admitted signature.
    ///
    /// Unlike [`FrontierTracker::full_proof`], it takes no entries: it uses
    /// [`Tracker::leaves`], so the result verifies (`verify_proof` with
    /// [`IdentityResolver`](crate::IdentityResolver) returns `Ok`). Use
    /// [`PeakProof::map_entries`] for a table-indexed fragment.
    ///
    /// # Errors
    ///
    /// - [`Error::EmptySequence`] if nothing has been tracked. No other error is possible.
    pub fn full_proof(&self) -> (out: Result<PeakProof<Digest>, Error>)
        ensures
            (out is Err && out->Err_0 == Error::EmptySequence) <==> self.frontier_spec().len_spec() == 0,
            self.wf() ==> (out is Err ==> out->Err_0 == Error::EmptySequence),
            match out {
                Ok(p) => {
                    &&& p.entries@ == self.leaves_spec()
                    &&& resolved_digests(p.entries@, &IdentityResolver) == Some(p.entries@)
                    &&& p.seed_mode == SeedMode::Prefix
                    &&& p.author == self.frontier_spec().author_spec()
                    &&& p.seq_id == self.frontier_spec().seq_id_spec()
                    &&& self.wf() ==> spec_verify_proof(
                        self.frontier_spec().domain_spec(), abstract_peak_proof(&p, p.entries@),
                    ) == Some(self.frontier_spec().root_spec())
                },
                Err(_) => true,
            },
    {
        proof { self.frontier.lemma_history_len(); }
        let out = self.frontier.full_proof(copy_leaves(self.leaves.as_slice()));
        proof {
            if out is Ok {
                let p = out->Ok_0;
                assert(resolved_digests(p.entries@, &IdentityResolver) =~~= Some(p.entries@));
            }
        }
        out
    }
}

} // verus!

#[cfg(not(verus_keep_ghost))]
impl core::fmt::Debug for Tracker {
    /// Prints the sequence's identity and length only; not the frontier or leaves.
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Tracker")
            .field("domain", &self.domain())
            .field("author", &self.author())
            .field("seq_id", &self.seq_id())
            .field("len", &self.len())
            .finish_non_exhaustive()
    }
}
