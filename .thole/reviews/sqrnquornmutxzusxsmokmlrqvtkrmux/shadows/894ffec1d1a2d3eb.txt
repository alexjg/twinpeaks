//! Per-session commit signing ([`Writer`]), multi-tab adoption, and two-phase signing.
//!
//! Each process signing for an author (such as a browser tab, CLI invocation, or worker) creates an
//! independent [`Writer`] backed by a fresh random [`RootSeed`]. On each step, the writer appends zero
//! or more adopted same-author [`Digest`] leaves followed by its own new [`Digest`] leaf, computes
//! the updated sequence Merkle root `R_{next_n}`, and signs **one** 32-octet root message—even when
//! adopting arbitrarily many digests in the same step.
//!
//! Signing is split into two phases so `twinpeaks` never needs to hold or manage the caller's
//! Ed25519 secret key:
//!
//! 1. [`Writer::prepare_step`] (keyless, `&self`) computes the candidate frontier and 32-octet
//!    signing message inside a [`PreparedStep`] without mutating the writer.
//! 2. The caller signs [`PreparedStep::message`] using any synchronous, async, hardware, or remote
//!    Ed25519 signer.
//! 3. [`Writer::complete_step`] (`&mut self`) verifies the returned [`Signature`] strictly against
//!    `self.author()`, commits the new frontier atomically, and emits a [`StepOutput`] containing a
//!    canonical [`SeedMode::LooseStep`] proof (plus an optional [`AdoptionRecord`]).
//!
//! Synchronous callers with an in-memory signing callback can call [`Writer::step`] to run both
//! phases in one call.
//!
//! # Security
//!
//! **Never persist, clone, or share a [`Writer`] or its [`RootSeed`].** If a process restarts,
//! crashes, or forks, construct a brand-new `Writer` with a fresh random `RootSeed`. Reusing a
//! `RootSeed` across divergent histories signs two distinct digests at the same leaf index,
//! breaking salt hiding and sequence integrity.
//!
//! # Examples
//!
//! ```
//! use ed25519_dalek::{Signer, SigningKey};
//! use twinpeaks::{
//!     Digest, Domain, IdentityResolver, PublicKey, RootSeed, Signature, Writer, verify_proof,
//! };
//!
//! let sk = SigningKey::from_bytes(&[7u8; 32]);
//! let author = PublicKey(sk.verifying_key().to_bytes());
//! let domain = Domain::from_context(b"example-v1");
//! let mut writer = Writer::new(domain, author, RootSeed::from_bytes([1u8; 16]));
//!
//! // Two-phase keyless signing (suitable for async or hardware signers):
//! let d0 = Digest([0xAA; 32]);
//! let prepared = writer.prepare_step(&[], d0).unwrap();
//! let sig = Signature(sk.sign(prepared.message()).to_bytes());
//! let step0 = writer.complete_step(prepared, sig).unwrap();
//! assert_eq!(
//!     verify_proof(&domain, &step0.own_proof, &IdentityResolver).unwrap().root,
//!     step0.own_root,
//! );
//!
//! // Adopting a concurrent commit from another writer in a single-signature step:
//! let concurrent = Digest([0xBB; 32]);
//! let d1 = Digest([0xCC; 32]);
//! let step1 = writer
//!     .step(&[concurrent], d1, |msg| Signature(sk.sign(msg).to_bytes()))
//!     .unwrap();
//! assert!(step1.adoption.is_some());
//! assert_eq!(writer.len(), 3);
//! ```
use crate::block::{MAX_LEAVES, Peak, tree_height};
#[cfg(verus_keep_ghost)]
use crate::block::{peak_end_excl, peak_valid, pow2, pow2_64_eq, pow2_pos, pow2_u64_shift};
use crate::domain::{Domain, hash_leaf, hash_node, hash_pad, hash_seq, hash_sign};
use crate::ggm::derive_subseed;
use crate::merkle::MerkleStack;
use crate::proof::{AdoptedRun, AdoptionRecord, PeakProof, SeedMode};
use crate::trusted::ed25519_boundary::EdKey;
use crate::types::{Digest, Error, NodeHash, PublicKey, RootSeed, Seed, SequenceId, Signature};
use crate::verify::fold_unwritten_tail;
use alloc::vec::Vec;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// Keyless candidate step produced by [`Writer::prepare_step`], awaiting one Ed25519 signature.
///
/// Inspect [`PreparedStep::message`] to obtain the 32-octet root digest to sign, then pass this
/// value and the resulting [`Signature`] to [`Writer::complete_step`]. Dropping a `PreparedStep`
/// leaves the [`Writer`] at its prior state.
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct PreparedStep {
    expected_n: u64,
    next_n: u64,
    height: u8,
    unwritten: u64,
    pad: Option<Seed>,
    root: NodeHash,
    message: [u8; 32],
    next_peaks: [Peak; 64],
    next_roots: [NodeHash; 64],
    next_len: usize,
    own_digest: Digest,
    adopted: Vec<Digest>,
    own_left_hashes: Vec<NodeHash>,
    own_seed: Seed,
    extra_seeds: Vec<Seed>,
}

impl PreparedStep {
    pub closed spec fn valid(&self) -> bool {
        &&& self.next_len <= 64
        &&& self.next_n >= 1
        &&& self.next_n <= MAX_LEAVES
        &&& self.height < 64
        &&& (self.unwritten as nat) < pow2(self.height as nat)
        &&& (self.next_n as nat) + (self.unwritten as nat) == pow2(self.height as nat)
        &&& forall|i: int| 0 <= i < self.next_len ==> peak_valid(self.next_peaks[i])
    }

    pub closed spec fn message_spec(&self) -> [u8; 32] {
        self.message
    }

    pub closed spec fn expected_len_spec(&self) -> u64 {
        self.expected_n
    }

    pub closed spec fn next_len_spec(&self) -> u64 {
        self.next_n
    }

    /// Return the 32-octet domain-separated root message (`hash_sign(domain, root, seq_id, height)`)
    /// to sign with the author's Ed25519 signing key.
    pub fn message(&self) -> (out: &[u8; 32])
        ensures *out == self.message_spec(),
    {
        &self.message
    }

    /// Return the binary Merkle tree height `H = ceil_log2(next_n)` after this step.
    pub fn height(&self) -> (out: u8) {
        self.height
    }

    /// Return the candidate sequence Merkle root `R_{next_n}` authenticated by [`PreparedStep::message`].
    pub fn root(&self) -> (out: NodeHash) {
        self.root
    }
}

/// Output emitted by [`Writer::complete_step`] and [`Writer::step`].
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct StepOutput {
    /// Canonical single-entry [`SeedMode::LooseStep`] proof for the writer's own digest at leaf
    /// `k = next_n - 1`, carrying `popcount(k)` left-sibling hashes, 1 step seed, and the
    /// padding pad `pad_{next_n}` when `next_n` is not a power of two.
    pub own_proof: PeakProof<Digest>,
    /// Sequence Merkle root `R_{k + 1}` after appending `adopted` and `own`.
    pub own_root: NodeHash,
    /// Extra 16-octet GGM seeds for newly completed frontier blocks in `peaks(k + 1)` prior to
    /// `step_block(k + 1)` (empty when `adopted` is empty).
    pub extra_seeds: Vec<Seed>,
    /// Optional [`AdoptionRecord`] bundling `adopted` and `extra_seeds` (`Some` iff
    /// `!adopted.is_empty()`).
    pub adoption: Option<AdoptionRecord>,
}

/// Ephemeral in-memory signing state for one writer sequence.
///
/// Stores at most 64 active frontier subtree roots (`peaks(n)`) alongside the sequence's secret
/// [`RootSeed`]. Intentionally omits `Clone` and serialization traits: never persist or share a
/// `Writer` across processes. When loose proof size (`popcount(k)` hashes) exceeds an embedding's
/// threshold or [`Writer::prepare_step`] reaches [`MAX_LEAVES`], rotate to a fresh `Writer` with a
/// new random `RootSeed`.
pub struct Writer {
    domain: Domain,
    author: PublicKey,
    root_seed: RootSeed,
    seq_id: SequenceId,
    n: u64,
    peaks: [Peak; 64],
    roots: [NodeHash; 64],
    len: usize,
}

/// Push one leaf `(Peak { height: 0, start: idx }, leaf_hash)` onto a writer frontier stack,
/// merging equal-height twin blocks.
#[verifier::spinoff_prover]
fn writer_push_leaf(
    peaks: &mut [Peak; 64],
    roots: &mut [NodeHash; 64],
    len: &mut usize,
    idx: u64,
    leaf_hash: NodeHash,
) -> (out: Result<(), Error>)
    requires
        *old(len) <= 64,
        idx < MAX_LEAVES,
        forall|i: int| 0 <= i < *old(len) ==> peak_valid(old(peaks)[i]),
    ensures
        *final(len) <= 64,
        out is Ok ==> ({
            &&& *final(len) >= 1
            &&& forall|i: int| 0 <= i < *final(len) ==> peak_valid(final(peaks)[i])
        }),
{
    proof {
        pow2_u64_shift(63);
        pow2_64_eq();
    }
    let mut cur_pk = Peak { height: 0, start: idx };
    let mut cur_root = leaf_hash;
    while *len > 0 && peaks[*len - 1].height == cur_pk.height
        invariant
            *len <= 64,
            peak_valid(cur_pk),
            forall|i: int| 0 <= i < *len ==> peak_valid(peaks[i]),
        decreases *len,
    {
        if cur_pk.height >= 63 {
            return Err(Error::InvalidPeak);
        }
        let top_idx = *len - 1;
        let left_pk = peaks[top_idx];
        let left_root = roots[top_idx];
        let next_h = cur_pk.height + 1;
        let next_pk = match Peak::new(next_h, left_pk.start) {
            Some(pk) => pk,
            None => return Err(Error::InvalidPeak),
        };
        *len = top_idx;
        cur_pk = next_pk;
        cur_root = hash_node(&left_root, &cur_root);
    }
    if *len >= 64 {
        return Err(Error::InvalidPeak);
    }
    let idx_slot = *len;
    peaks[idx_slot] = cur_pk;
    roots[idx_slot] = cur_root;
    *len = idx_slot + 1;
    Ok(())
}

/// Fold frontier blocks `peaks[0..len]` followed by the implicit unwritten tail `[n, 2^height)`
/// (blinded by `pad`) into the single sequence Merkle root `R_n`.
#[verifier::spinoff_prover]
fn compute_tree_root(
    peaks: &[Peak; 64],
    roots: &[NodeHash; 64],
    len: usize,
    n: u64,
    height: u8,
    unwritten: u64,
    pad: Option<Seed>,
) -> (out: Option<NodeHash>)
    requires
        len <= 64,
        height < 64,
        (n as nat) + (unwritten as nat) == pow2(height as nat),
        forall|i: int| 0 <= i < len ==> peak_valid(peaks[i]),
{
    proof {
        pow2_u64_shift(height);
        pow2_64_eq();
    }
    let mut stack = MerkleStack::new();
    let mut i: usize = 0;
    while i < len
        invariant
            i <= len,
            len <= 64,
            stack.valid(),
            forall|j: int| 0 <= j < len ==> peak_valid(peaks[j]),
        decreases len - i,
    {
        if stack.push_and_merge(peaks[i].height, roots[i]).is_err() {
            return None;
        }
        i += 1;
    }
    if fold_unwritten_tail(n, unwritten, pad, &mut stack).is_err() {
        return None;
    }
    stack.finish(height)
}

impl Writer {
    pub closed spec fn inv(&self) -> bool {
        &&& self.len <= 64
        &&& self.n <= MAX_LEAVES
        &&& forall|i: int| 0 <= i < self.len ==> peak_valid(self.peaks[i])
    }

    /// Create a fresh empty writer sequence (`len() == 0`) bound to `domain` and `author` from an
    /// ephemeral [`RootSeed`].
    pub fn new(domain: Domain, author: PublicKey, root_seed: RootSeed) -> (out: Self)
        ensures
            out.inv(),
            out.len_spec() == 0,
    {
        let seed_val = root_seed.as_seed();
        let seq_id = hash_seq(&seed_val.0);
        Self {
            domain,
            author,
            root_seed,
            seq_id,
            n: 0,
            peaks: [Peak { height: 0, start: 0 }; 64],
            roots: [NodeHash([0u8; 32]); 64],
            len: 0,
        }
    }

    pub closed spec fn len_spec(&self) -> u64 {
        self.n
    }

    pub closed spec fn domain_spec(&self) -> Domain {
        self.domain
    }

    pub closed spec fn author_spec(&self) -> PublicKey {
        self.author
    }

    pub closed spec fn seq_id_spec(&self) -> SequenceId {
        self.seq_id
    }

    /// Application [`Domain`] bound to every root signature in this sequence.
    pub fn domain(&self) -> (out: Domain)
        ensures out == self.domain_spec(),
    {
        self.domain
    }

    /// Author's Ed25519 [`PublicKey`] verified on each completed step.
    pub fn author(&self) -> (out: PublicKey)
        ensures out == self.author_spec(),
    {
        self.author
    }

    /// Public 16-octet [`SequenceId`] derived from this writer's secret [`RootSeed`].
    pub fn sequence_id(&self) -> (out: SequenceId)
        ensures out == self.seq_id_spec(),
    {
        self.seq_id
    }

    /// Total number of leaves (adopted + own) committed to this sequence so far.
    pub fn len(&self) -> (out: u64)
        ensures out == self.len_spec(),
    {
        self.n
    }

    /// Return `true` iff zero leaves have been committed to this sequence.
    pub fn is_empty(&self) -> (out: bool)
        ensures out == (self.len_spec() == 0),
    {
        self.n == 0
    }

    /// Phase 1 (keyless): compute the candidate frontier, tree root, and single 32-octet signing
    /// message for appending `adopted` followed by `own` without mutating `self`.
    ///
    /// Returns `None` if `self.len() + adopted.len() + 1 > MAX_LEAVES` (`2^63`), in which case the
    /// caller should rotate to a fresh [`Writer`] with a new random [`RootSeed`].
    #[verifier::spinoff_prover]
    #[allow(clippy::question_mark)]
    pub fn prepare_step(&self, adopted: &[Digest], own: Digest) -> (out: Option<PreparedStep>)
        requires self.inv(),
        ensures
            out is Some ==> ({
                let ps = out->Some_0;
                &&& ps.valid()
                &&& ps.expected_len_spec() == self.len_spec()
            }),
    {
        proof {
            pow2_u64_shift(63);
            pow2_64_eq();
        }
        let m = adopted.len() as u64;
        if m >= MAX_LEAVES - self.n {
            return None;
        }
        let k = self.n + m;
        let next_n = k + 1;

        let mut next_peaks = self.peaks;
        let mut next_roots = self.roots;
        let mut next_len = self.len;
        let k_root = self.root_seed.as_seed();

        let mut cur_idx = self.n;
        let mut i: usize = 0;
        let mut adopted_copy: Vec<Digest> = Vec::with_capacity(adopted.len());
        while i < adopted.len()
            invariant
                i <= adopted.len(),
                next_len <= 64,
                cur_idx as nat == self.n as nat + i as nat,
                (self.n as nat) + (adopted.len() as nat) < MAX_LEAVES as nat,
                forall|j: int| 0 <= j < next_len ==> peak_valid(next_peaks[j]),
            decreases adopted.len() - i,
        {
            let d = adopted[i];
            adopted_copy.push(d);
            let salt = derive_subseed(64, 0, k_root, 0, cur_idx);
            let lh = hash_leaf(&d, &salt);
            if writer_push_leaf(&mut next_peaks, &mut next_roots, &mut next_len, cur_idx, lh).is_err() {
                return None;
            }
            cur_idx += 1;
            i += 1;
        }

        // Snapshot `cover(0, k)` left-sibling hashes RIGHT BEFORE pushing leaf `k`!
        let mut own_left_hashes: Vec<NodeHash> = Vec::with_capacity(next_len);
        let mut lh_i: usize = 0;
        while lh_i < next_len
            invariant lh_i <= next_len, next_len <= 64,
            decreases next_len - lh_i,
        {
            own_left_hashes.push(next_roots[lh_i]);
            lh_i += 1;
        }

        let own_salt = derive_subseed(64, 0, k_root, 0, k);
        let own_lh = hash_leaf(&own, &own_salt);
        if writer_push_leaf(&mut next_peaks, &mut next_roots, &mut next_len, k, own_lh).is_err() {
            return None;
        }

        let height = tree_height(next_n);
        proof { pow2_u64_shift(height); }
        let tree_cap: u64 = 1u64 << height;
        let unwritten = tree_cap - next_n;
        // Per-signature padding pad, derived from the root seed (never from the GGM tree).
        let pad = if unwritten > 0 { Some(hash_pad(&k_root.0, next_n)) } else { None };

        let root = match compute_tree_root(
            &next_peaks,
            &next_roots,
            next_len,
            next_n,
            height,
            unwritten,
            pad,
        ) {
            Some(r) => r,
            None => return None,
        };
        let message = hash_sign(&self.domain, &root, &self.seq_id, height);

        // Derive seeds for newly completed frontier blocks (`end_excl > self.n`).
        // The last such block is always `step_block(next_n)` (`own_seed`).
        let mut new_seeds: Vec<Seed> = Vec::new();
        let mut p_idx: usize = 0;
        while p_idx < next_len
            invariant
                p_idx <= next_len,
                next_len <= 64,
                forall|j: int| 0 <= j < next_len ==> peak_valid(next_peaks[j]),
            decreases next_len - p_idx,
        {
            let pk = next_peaks[p_idx];
            if pk.end_excl() > self.n {
                let s = derive_subseed(64, 0, k_root, pk.height, pk.start);
                new_seeds.push(s);
            }
            p_idx += 1;
        }
        let own_seed = match new_seeds.pop() {
            Some(s) => s,
            None => return None,
        };

        Some(PreparedStep {
            expected_n: self.n,
            next_n,
            height,
            unwritten,
            pad,
            root,
            message,
            next_peaks,
            next_roots,
            next_len,
            own_digest: own,
            adopted: adopted_copy,
            own_left_hashes,
            own_seed,
            extra_seeds: new_seeds,
        })
    }

    /// Phase 2: strictly verify `signature` over [`PreparedStep::message`] against `self.author()`,
    /// advance `self`, and emit the canonical loose [`PeakProof`] plus optional [`AdoptionRecord`].
    ///
    /// If verification fails or `self` was already advanced since `prepared` was created, `self` is
    /// left completely unchanged.
    ///
    /// # Errors
    ///
    /// - [`Error::InvalidPeak`] if `self.len()` no longer matches the length when `prepared` was
    ///   built.
    /// - [`Error::InvalidPublicKey`] if `self.author()` is not a valid canonical Ed25519 point.
    /// - [`Error::InvalidSignature`] if `signature` fails strict Ed25519 verification over
    ///   `prepared.message()`.
    #[verifier::spinoff_prover]
    #[allow(clippy::vec_init_then_push)]
    pub fn complete_step(
        &mut self,
        prepared: PreparedStep,
        signature: Signature,
    ) -> (out: Result<StepOutput, Error>)
        requires
            old(self).inv(),
            prepared.valid(),
        ensures
            final(self).inv(),
            out is Err ==> *final(self) == *old(self),
            out is Ok ==> final(self).len_spec() == prepared.next_len_spec(),
    {
        if self.n != prepared.expected_n {
            return Err(Error::InvalidPeak);
        }
        let key = match EdKey::from_bytes(&self.author.0) {
            Some(k) => k,
            None => return Err(Error::InvalidPublicKey),
        };
        if !key.verify_strict(&prepared.message, &signature.0) {
            return Err(Error::InvalidSignature);
        }

        // Signature valid: commit writer state!
        self.n = prepared.next_n;
        self.peaks = prepared.next_peaks;
        self.roots = prepared.next_roots;
        self.len = prepared.next_len;

        let (first_hidden, run_lengths) = if prepared.next_n == 1 {
            let mut rl = Vec::with_capacity(1);
            rl.push(1u64);
            (false, rl)
        } else {
            let mut rl = Vec::with_capacity(2);
            rl.push(prepared.next_n - 1);
            rl.push(1u64);
            (true, rl)
        };
        let mut seeds = Vec::with_capacity(1);
        seeds.push(prepared.own_seed);
        let mut entries = Vec::with_capacity(1);
        entries.push(prepared.own_digest);
        let own_proof = PeakProof {
            author: self.author,
            seq_id: self.seq_id,
            height: prepared.height,
            unwritten: prepared.unwritten,
            pad: prepared.pad,
            first_hidden,
            run_lengths,
            seed_mode: SeedMode::LooseStep,
            seeds,
            hashes: prepared.own_left_hashes,
            entries,
            signature,
        };

        let mut extra_copy: Vec<Seed> = Vec::with_capacity(prepared.extra_seeds.len());
        let mut ei: usize = 0;
        while ei < prepared.extra_seeds.len()
            invariant ei <= prepared.extra_seeds.len(),
            decreases prepared.extra_seeds.len() - ei,
        {
            extra_copy.push(prepared.extra_seeds[ei]);
            ei += 1;
        }

        let adoption = if prepared.adopted.is_empty() {
            None
        } else {
            let mut runs = Vec::with_capacity(1);
            runs.push(AdoptedRun::Digests(prepared.adopted));
            Some(AdoptionRecord {
                adopted: runs,
                extra_seeds: extra_copy,
            })
        };

        Ok(StepOutput {
            own_proof,
            own_root: prepared.root,
            extra_seeds: prepared.extra_seeds,
            adoption,
        })
    }
}

} // verus!

#[cfg(not(verus_keep_ghost))]
impl Writer {
    /// Synchronous convenience helper executing [`Writer::prepare_step`], invoking `sign` **once**
    /// on the 32-octet root message, and committing via [`Writer::complete_step`].
    ///
    /// # Errors
    ///
    /// Returns [`Error::InvalidPeak`] if appending `adopted.len() + 1` leaves would exceed
    /// [`MAX_LEAVES`], or any error returned by [`Writer::complete_step`].
    pub fn step<F: FnMut(&[u8; 32]) -> Signature>(
        &mut self,
        adopted: &[Digest],
        own: Digest,
        mut sign: F,
    ) -> Result<StepOutput, Error> {
        let prepared = self.prepare_step(adopted, own).ok_or(Error::InvalidPeak)?;
        let sig = sign(prepared.message());
        self.complete_step(prepared, sig)
    }
}
