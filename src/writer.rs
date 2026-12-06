//! The signing session ([`Writer`]), the entry point for signing commits (specification §6).
//!
//! A [`Writer`] is one signing session for one author, such as a browser tab, a worker or one
//! run of a process. It starts a fresh sequence from a random [`RootSeed`], appends commit
//! digests to it, and at each step signs one root that covers every commit of the sequence so
//! far. It also keeps its leaf log: the digest of every leaf, in order, 32 bytes per leaf. So
//! [`Writer::full_proof`] can prove the whole session at any time, with no arguments.
//!
//! # Signing
//!
//! A step appends zero or more adopted commits (commits by the same author from other sessions,
//! already verified), then the writer's own commit, and is signed once however many it adopts.
//!
//! - [`Writer::step`] runs a step with a synchronous signing closure.
//! - [`Writer::prepare_step`] and [`Writer::complete_step`] split a step in two, for an
//!   asynchronous, hardware or remote signer, so that this crate never holds the secret key.
//!   `prepare_step` does not change the writer; the caller signs [`PreparedStep::message`] and
//!   passes the signature to `complete_step`, which checks it strictly against the author's key.
//!   `complete_step` rejects a prepared step if the writer has completed another step since, or
//!   if it was prepared by another writer. Dropping a [`PreparedStep`] leaves the writer as it
//!   was.
//!
//! Each step returns a [`StepOutput`]: the loose proof ([`StepOutput::own_proof`]) to send with
//! the commit, and, when the step adopted commits, the [`StepOutput::adopted`] digests and
//! [`StepOutput::extra_seeds`] a receiver also needs. The receiving side is
//! [`Tracker`](crate::Tracker). [`Writer::full_proof`] returns `PeakProof<Digest>`; use
//! [`PeakProof::map_entries`] to turn it into a table-indexed fragment proof (`PeakProof<u32>`).
//!
//! # Examples
//!
//! ```
//! # #[cfg(feature = "rand")] {
//! use ed25519_dalek::{Signer, SigningKey};
//! use twinpeaks::{
//!     Digest, Domain, IdentityResolver, PublicKey, RootSeed, Signature, StepOutcome, Tracker,
//!     Writer, redact_proof_with, verify_proof,
//! };
//!
//! let sk = SigningKey::from_bytes(&[7u8; 32]);
//! let author = PublicKey(sk.verifying_key().to_bytes());
//! let domain = Domain::from_context(b"my-commit-graph-v1");
//!
//! // One in-memory signing session (for example one open tab), and a peer's tracker for it.
//! let mut writer = Writer::new(domain, author, RootSeed::random().unwrap());
//! let mut tracker = Tracker::new(domain, author, writer.seq_id());
//!
//! let c0 = Digest([0x01; 32]);
//! let c1 = Digest([0x02; 32]);
//! for d in [c0, c1] {
//!     let step = writer
//!         .step(&[], d, |msg| Signature(sk.sign(msg).to_bytes()))
//!         .unwrap();
//!     // The writer sends step.own_proof (and step.adopted, step.extra_seeds) to its peers.
//!     // The tracker accepts only the token returned by verify_proof.
//!     let verified = verify_proof(&domain, &step.own_proof, &IdentityResolver).unwrap();
//!     let outcome = tracker.admit_step(&verified, &step.adopted, &step.extra_seeds).unwrap();
//!     assert!(matches!(outcome, StepOutcome::Advanced { .. }));
//! }
//!
//! // Compact both commits into one proof with no hashes and one signature.
//! let fragment_proof = tracker.full_proof().unwrap();
//! assert_eq!(writer.full_proof().unwrap(), fragment_proof);
//! let root = verify_proof(&domain, &fragment_proof, &IdentityResolver).unwrap().root();
//!
//! // Fork keeping only c0. `keep` sees each revealed commit's index and entry.
//! let fork_proof =
//!     redact_proof_with(&fragment_proof, |d| Some(*d), |_, commit| *commit == c0).unwrap();
//! assert_eq!(verify_proof(&domain, &fork_proof, &IdentityResolver).unwrap().root(), root);
//! # }
//! ```
//!
//! # Guarantees
//!
//! Verus proves that each completed step signs the root the specification computes for the
//! sequence, that the loose proof it returns is accepted with that root, and that
//! [`Writer::full_proof`] returns a proof that [`verify_proof`](crate::verify_proof) accepts
//! with [`IdentityResolver`](crate::IdentityResolver). The one hypothesis is that no step
//! prepared by another writer with the same sequence ID was completed, which would need a
//! reused root seed. `VERIFICATION.md` in the repository states the theorems.
//!
//! # Security
//!
//! Never persist, clone or share a [`Writer`] or its [`RootSeed`]. Create a new writer with a
//! fresh random root seed in every process, tab and worker, and after every restart. `Writer`
//! implements neither `Clone` nor any serialization trait. The crate-level guide lists the
//! other security rules.
//!
//! [`FrontierWriter`], the layer underneath, signs the same way but keeps no leaf log; see its
//! module for when to use it.
use crate::domain::Domain;
#[cfg(verus_keep_ghost)]
use crate::frontier_tracker::verus_proofs::spec_prefix_seeds_from;
use crate::frontier_writer::FrontierWriter;
#[cfg(verus_keep_ghost)]
use crate::frontier_writer::spec_step_accepted;
#[cfg(verus_keep_ghost)]
use crate::frontier_writer::verus_proofs::{spec_ext_split, spec_root_seeds};
#[doc(no_inline)]
pub use crate::frontier_writer::{PreparedStep, StepOutput};
use crate::proof::PeakProof;
#[cfg(verus_keep_ghost)]
use crate::proof::{SeedMode, spec_is_loose_form, spec_leaf_span};
#[cfg(verus_keep_ghost)]
use crate::spec::{abstract_peak_proof, spec_verify_proof};
#[cfg(verus_keep_ghost)]
use crate::trusted::ed25519_boundary::{valid_public_key, valid_signature};
use crate::types::{Digest, Error, PublicKey, RootSeed, SequenceId, Signature};
#[cfg(verus_keep_ghost)]
use crate::verify::{IdentityResolver, resolved_digests};
use alloc::vec::Vec;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// Copy the leaf log.
pub(crate) fn copy_leaves(leaves: &[Digest]) -> (out: Vec<Digest>)
    ensures out@ == leaves@,
{
    let mut out: Vec<Digest> = Vec::with_capacity(leaves.len());
    let mut i: usize = 0;
    while i < leaves.len()
        invariant
            i <= leaves.len(),
            out@ == leaves@.take(i as int),
        decreases leaves.len() - i,
    {
        out.push(leaves[i]);
        proof { assert(leaves@.take(i + 1) =~= leaves@.take(i as int).push(leaves@[i as int])); }
        i += 1;
    }
    proof { assert(leaves@.take(leaves.len() as int) =~= leaves@); }
    out
}

/// Append `digests` to `log`.
pub(crate) fn append_leaves(log: &mut Vec<Digest>, digests: &[Digest])
    ensures final(log)@ == old(log)@ + digests@,
{
    let mut i: usize = 0;
    while i < digests.len()
        invariant
            i <= digests.len(),
            log@ == old(log)@ + digests@.take(i as int),
        decreases digests.len() - i,
    {
        log.push(digests[i]);
        proof { assert(digests@.take(i + 1) =~= digests@.take(i as int).push(digests@[i as int])); }
        i += 1;
    }
    proof { assert(digests@.take(digests.len() as int) =~= digests@); }
}

/// One signing session: a sequence's frontier and root seed, and its leaf log.
///
/// Each completed step appends its adopted digests and then its own digest to
/// [`Writer::leaves`], so [`Writer::full_proof`] needs no arguments, and Verus proves that its
/// result verifies. The [module documentation](crate::writer) describes signing. Internally a
/// `Writer` is a [`FrontierWriter`] plus the log; [`Writer::frontier`] returns the former.
///
/// ```
/// use ed25519_dalek::{Signer, SigningKey};
/// use twinpeaks::{
///     Digest, Domain, IdentityResolver, PublicKey, Writer, RootSeed, Signature,
///     verify_proof,
/// };
///
/// let sk = SigningKey::from_bytes(&[7u8; 32]);
/// let author = PublicKey(sk.verifying_key().to_bytes());
/// let domain = Domain::from_context(b"writer-step-demo");
/// let mut writer = Writer::new(domain, author, RootSeed::from_bytes([1u8; 16]));
///
/// // Two-phase signing, for asynchronous or hardware signers.
/// let prepared = writer.prepare_step(&[], Digest([0xAA; 32])).unwrap();
/// let sig = Signature(sk.sign(prepared.message()).to_bytes());
/// writer.complete_step(prepared, sig).unwrap();
///
/// // One step that adopts a concurrent commit.
/// writer
///     .step(&[Digest([0xBB; 32])], Digest([0xCC; 32]), |msg| Signature(sk.sign(msg).to_bytes()))
///     .unwrap();
/// assert_eq!(writer.leaves(), &[Digest([0xAA; 32]), Digest([0xBB; 32]), Digest([0xCC; 32])]);
///
/// let full = writer.full_proof().unwrap();
/// verify_proof(&domain, &full, &IdentityResolver).unwrap();
/// ```
pub struct Writer {
    frontier: FrontierWriter,
    leaves: Vec<Digest>,
}

impl Writer {
    /// The log is the writer's history, the writer tracks its history, and its latest signature
    /// is valid for its tree root. Established by [`Writer::new`] and kept by every
    /// method, except by completing a step prepared on another writer with the same sequence ID
    /// and domain (which needs a reused root seed or a `hash_seq` collision).
    pub closed spec fn wf(&self) -> bool {
        &&& self.leaves@ == self.frontier.history_spec()
        &&& self.frontier.tracks_history()
        &&& (self.frontier.len_spec() > 0 ==> self.frontier.latest_signed_spec())
    }

    /// [`Writer::wf`] unfolded.
    pub proof fn lemma_wf(&self)
        ensures
            self.wf() == (self.leaves_spec() == self.frontier_spec().history_spec()
                && self.frontier_spec().tracks_history()
                && (self.frontier_spec().len_spec() > 0 ==> self.frontier_spec().latest_signed_spec())),
    {
    }

    /// The leaf log.
    pub closed spec fn leaves_spec(&self) -> Seq<Digest> {
        self.leaves@
    }

    /// The wrapped frontier writer.
    pub closed spec fn frontier_spec(&self) -> FrontierWriter {
        self.frontier
    }

    /// Create a fresh empty writer sequence, as [`FrontierWriter::new`].
    pub fn new(domain: Domain, author: PublicKey, root_seed: RootSeed) -> (out: Self)
        ensures
            out.wf(),
            out.leaves_spec() == Seq::<Digest>::empty(),
            out.frontier_spec().len_spec() == 0,
            out.frontier_spec().domain_spec() == domain,
            out.frontier_spec().author_spec() == author,
    {
        Self { frontier: FrontierWriter::new(domain, author, root_seed), leaves: Vec::new() }
    }

    /// The wrapped [`FrontierWriter`].
    pub fn frontier(&self) -> (out: &FrontierWriter)
        ensures *out == self.frontier_spec(),
    {
        &self.frontier
    }

    /// The digests of every leaf of the sequence so far, adopted and own, in leaf order.
    pub fn leaves(&self) -> (out: &[Digest])
        ensures out@ == self.leaves_spec(),
    {
        self.leaves.as_slice()
    }

    /// Application [`Domain`] bound to every root signature in this sequence.
    pub fn domain(&self) -> (out: Domain)
        ensures out == self.frontier_spec().domain_spec(),
    {
        self.frontier.domain()
    }

    /// Author's Ed25519 [`PublicKey`].
    pub fn author(&self) -> (out: PublicKey)
        ensures out == self.frontier_spec().author_spec(),
    {
        self.frontier.author()
    }

    /// Public [`SequenceId`] of this sequence.
    pub fn seq_id(&self) -> (out: SequenceId)
        ensures out == self.frontier_spec().seq_id_spec(),
    {
        self.frontier.seq_id()
    }

    /// Number of leaves committed so far.
    pub fn len(&self) -> (out: u64)
        ensures out == self.frontier_spec().len_spec(),
    {
        self.frontier.len()
    }

    /// Return `true` iff no leaf has been committed yet.
    pub fn is_empty(&self) -> (out: bool)
        ensures out == (self.frontier_spec().len_spec() == 0),
    {
        self.frontier.is_empty()
    }

    /// Phase 1 (keyless): prepare a step appending `adopted` then `own`, as
    /// [`FrontierWriter::prepare_step`].
    ///
    /// # Errors
    ///
    /// - [`Error::SequenceFull`] if `self.len() + adopted.len() + 1 > MAX_LEAVES`. No other error
    ///   is possible.
    pub fn prepare_step(&self, adopted: &[Digest], own: Digest) -> (out: Result<PreparedStep, Error>)
        ensures
            match out {
                Ok(ps) => {
                    &&& ps.same_origin(self.frontier_spec())
                    &&& ps.expected_len_spec() == self.frontier_spec().len_spec()
                    &&& ps.next_len_spec() as nat == self.frontier_spec().len_spec() as nat + adopted@.len() + 1
                    &&& ps.adopted_spec() == adopted@
                    &&& ps.own_spec() == own
                },
                Err(e) => e == Error::SequenceFull,
            },
            (out is Err && out->Err_0 == Error::SequenceFull)
                <==> (self.frontier_spec().len_spec() as nat + adopted@.len() + 1 > crate::block::MAX_LEAVES as nat),
    {
        self.frontier.prepare_step(adopted, own)
    }

    /// Phase 2: verify `signature` over [`PreparedStep::message`] and commit the step, as
    /// [`FrontierWriter::complete_step`]. On success the log gains the step's adopted digests and then its
    /// own digest.
    ///
    /// # Errors
    ///
    /// As [`FrontierWriter::complete_step`]: [`Error::StalePreparedStep`], [`Error::InvalidPublicKey`] or
    /// [`Error::InvalidSignature`]. In each case `self`, log included, is left unchanged.
    ///
    /// Verus passes on `FrontierWriter::complete_step`'s theorems (acceptance of the emitted
    /// proofs, the seeds and the shape of the loose proof, and `Ok` for a valid signature), and
    /// checks that they are what a [`Tracker`](crate::Tracker) that follows this writer needs to
    /// admit the step (see `VERIFICATION.md`).
    pub fn complete_step(&mut self, prepared: PreparedStep, signature: Signature) -> (out: Result<StepOutput, Error>)
        ensures
            out is Err ==> *final(self) == *old(self),
            out is Ok ==> final(self).frontier_spec().len_spec() == prepared.next_len_spec(),
            out is Ok ==> final(self).leaves_spec()
                == old(self).leaves_spec() + prepared.adopted_spec().push(prepared.own_spec()),
            (out is Err && out->Err_0 == Error::StalePreparedStep) <==> (
                old(self).frontier_spec().len_spec() != prepared.expected_len_spec()
                || old(self).frontier_spec().seq_id_spec() != prepared.seq_id_spec()
                || old(self).frontier_spec().domain_spec() != prepared.domain_spec()),
            (old(self).wf() && (prepared.prepared_by(old(self).frontier_spec())
                || prepared.same_origin(old(self).frontier_spec()))) ==> final(self).wf(),
            final(self).frontier_spec().root_seed_spec() == old(self).frontier_spec().root_seed_spec(),
            final(self).frontier_spec().seq_id_spec() == old(self).frontier_spec().seq_id_spec(),
            (prepared.prepared_by(old(self).frontier_spec()) || prepared.same_origin(old(self).frontier_spec()))
                ==> match out {
                Ok(o) => o.extra_seeds@.push(o.own_proof.seeds@[0]) == spec_root_seeds(
                    old(self).frontier_spec().seq_id_spec(),
                    old(self).frontier_spec().root_seed_spec(),
                    final(self).frontier_spec().len_spec() as nat,
                ).skip(spec_ext_split(
                    old(self).frontier_spec().len_spec() as nat,
                    final(self).frontier_spec().len_spec() as nat,
                )),
                Err(_) => true,
            },
            final(self).frontier_spec().domain_spec() == old(self).frontier_spec().domain_spec(),
            final(self).frontier_spec().author_spec() == old(self).frontier_spec().author_spec(),
            out matches Ok(o) ==> {
                &&& o.adopted@ == prepared.adopted_spec()
                &&& o.own_proof.entries@ == seq![prepared.own_spec()]
                &&& o.own_proof.author == old(self).frontier_spec().author_spec()
                &&& o.own_proof.seq_id == old(self).frontier_spec().seq_id_spec()
                &&& spec_is_loose_form(&o.own_proof)
                &&& spec_leaf_span(o.own_proof.height, o.own_proof.unwritten)
                    == final(self).frontier_spec().len_spec() as nat
                &&& final(self).frontier_spec().len_spec() as nat
                    == old(self).frontier_spec().len_spec() as nat + o.adopted@.len() + 1
            },
            (prepared.prepared_by(old(self).frontier_spec()) || prepared.same_origin(old(self).frontier_spec()))
                ==> match out {
                Ok(o) => spec_step_accepted(
                    old(self).frontier_spec().domain_spec(),
                    o,
                    old(self).frontier_spec().len_spec() as nat,
                    old(self).frontier_spec().roots_spec(),
                    prepared.own_spec(),
                    final(self).frontier_spec().prefix_seeds_spec(),
                    final(self).frontier_spec().len_spec() as nat,
                ),
                Err(_) => true,
            },
            (old(self).frontier_spec().len_spec() == prepared.expected_len_spec()
                && old(self).frontier_spec().seq_id_spec() == prepared.seq_id_spec()
                && old(self).frontier_spec().domain_spec() == prepared.domain_spec()
                && valid_public_key(old(self).frontier_spec().author_spec().0)
                && valid_signature(old(self).frontier_spec().author_spec().0, prepared.message_spec()@, signature.0))
                ==> out is Ok,
    {
        let ghost ds = prepared.adopted_spec().push(prepared.own_spec());
        let out = self.frontier.complete_step(prepared, signature);
        if let Ok(o) = &out {
            append_leaves(&mut self.leaves, &o.adopted);
            self.leaves.push(o.own_proof.entries[0]);
            proof {
                assert(self.leaves@ =~= old(self).leaves@ + ds);
            }
        }
        out
    }

    /// Build the full-tree proof ([`SeedMode::Prefix`](crate::SeedMode::Prefix), no hashes) over
    /// every leaf of the sequence, signed by the latest step's signature.
    ///
    /// Unlike [`FrontierWriter::full_proof`], it takes no entries: it uses [`Writer::leaves`], so
    /// the result verifies (`verify_proof` with [`IdentityResolver`](crate::IdentityResolver)
    /// returns `Ok`). Use [`PeakProof::map_entries`] for a table-indexed fragment.
    ///
    /// # Errors
    ///
    /// - [`Error::EmptySequence`] if no step has been completed. No other error is possible.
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
                    &&& spec_leaf_span(p.height, p.unwritten) == self.frontier_spec().len_spec() as nat
                    &&& spec_prefix_seeds_from(&p, self.frontier_spec().root_seed_spec())
                    &&& self.wf() ==> spec_verify_proof(
                        self.frontier_spec().domain_spec(), abstract_peak_proof(&p, p.entries@),
                    ) == Some(self.frontier_spec().tree_root_spec())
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
impl core::fmt::Debug for Writer {
    /// Prints the sequence's identity and length only; never the root seed, frontier or leaves.
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Writer")
            .field("domain", &self.domain())
            .field("author", &self.author())
            .field("seq_id", &self.seq_id())
            .field("len", &self.len())
            .finish_non_exhaustive()
    }
}

#[cfg(not(verus_keep_ghost))]
impl Writer {
    /// Run [`Writer::prepare_step`], call `sign` once on the 32-octet root message, and
    /// commit the step with [`Writer::complete_step`], as [`FrontierWriter::step`]. On success the
    /// log gains `adopted` and then `own`.
    ///
    /// # Errors
    ///
    /// As [`FrontierWriter::step`]: [`Error::SequenceFull`], [`Error::InvalidPublicKey`] or
    /// [`Error::InvalidSignature`]. On any error `self`, log included, is left unchanged.
    pub fn step<F: FnOnce(&[u8; 32]) -> Signature>(
        &mut self,
        adopted: &[Digest],
        own: Digest,
        sign: F,
    ) -> Result<StepOutput, Error> {
        let prepared = self.prepare_step(adopted, own)?;
        let sig = sign(prepared.message());
        self.complete_step(prepared, sig)
    }
}
