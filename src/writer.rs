//! Ephemeral in-memory Twin Peaks `Writer` with keyless two-phase signing (§6).
use crate::block::Peak;
#[cfg(verus_keep_ghost)]
use crate::block::{peak_end_excl, peak_valid, pow2, pow2_64_eq, pow2_pos, pow2_u64_shift};
use crate::domain::{Domain, hash_leaf, hash_node, hash_seq, hash_sign};
use crate::ggm::derive_subseed;
use crate::proof::{AdoptedRun, AdoptionRecord, PeakProof};
use crate::trusted::ed25519_boundary::EdKey;
use crate::types::{Digest, Error, NodeHash, PublicKey, RootSeed, Seed, SequenceId, Signature};
use alloc::vec::Vec;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// One new peak computed by [`Writer::prepare_step`] awaiting an Ed25519 signature (§6.2).
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct PreparedPeak {
    pub peak: Peak,
    pub root: NodeHash,
    pub seed: Seed,
    /// Exact 32-octet peak signing message `M(D, seq_id, height, start)` to sign with Ed25519.
    pub message: [u8; 32],
}

/// Keyless prepared step awaiting Ed25519 signatures for its `1 ..= floor_log2(m) + 2` new peaks.
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct PreparedStep {
    expected_n: u64,
    next_n: u64,
    next_peaks: [Peak; 64],
    next_roots: [NodeHash; 64],
    next_len: usize,
    own_digest: Digest,
    adopted: Vec<Digest>,
    own_siblings: Vec<NodeHash>,
    new_peaks: Vec<PreparedPeak>,
}

impl PreparedStep {
    pub closed spec fn valid(&self) -> bool {
        &&& self.next_len <= 64
        &&& self.new_peaks@.len() >= 1
        &&& forall|i: int| 0 <= i < self.next_len ==> peak_valid(self.next_peaks[i])
        &&& forall|i: int| 0 <= i < self.new_peaks@.len() ==> peak_valid(self.new_peaks@[i].peak)
    }

    pub closed spec fn peaks_spec(&self) -> Seq<PreparedPeak> {
        self.new_peaks@
    }

    pub closed spec fn expected_len_spec(&self) -> u64 {
        self.expected_n
    }

    pub closed spec fn next_len_spec(&self) -> u64 {
        self.next_n
    }

    /// New peaks to sign, left-to-right (the last entry is always the own peak).
    pub fn peaks(&self) -> (out: &[PreparedPeak])
        ensures out@ == self.peaks_spec(),
    {
        &self.new_peaks
    }

    /// Number of signatures required by [`Writer::complete_step`].
    pub fn signature_count(&self) -> (out: usize)
        ensures out == self.peaks_spec().len(),
    {
        self.new_peaks.len()
    }
}

/// Output emitted by [`Writer::complete_step`] / [`Writer::step`] (§6.2).
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct StepOutput {
    /// Canonical loose-form `PeakProof` for the writer's own digest at leaf `k`.
    pub own_proof: PeakProof<Digest>,
    /// Merkle root of the own peak.
    pub own_root: NodeHash,
    /// Extra `(seed, signature)` pairs for new peaks other than the own peak (left-to-right).
    pub extra: Vec<(Seed, Signature)>,
    /// Optional `AdoptionRecord` using direct `AdoptedRun::Digests` (present iff `m >= 1`).
    pub adoption: Option<AdoptionRecord>,
}

/// Ephemeral in-memory writer state for one author sequence (§6.1).
///
/// Holds `<= 64` active peak roots and a non-Copy, zeroized-on-drop `RootSeed`.
/// NEVER persist or share a `Writer` across processes (§6.4).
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

/// Push one leaf `(Peak { height: 0, start: idx }, leaf_hash)` onto a writer peak stack,
/// merging equal-height twin peaks and optionally recording the merged left-sibling hashes
/// (tallest-first).
#[verifier::spinoff_prover]
fn writer_push_leaf(
    peaks: &mut [Peak; 64],
    roots: &mut [NodeHash; 64],
    len: &mut usize,
    idx: u64,
    leaf_hash: NodeHash,
    record_siblings: bool,
) -> (out: Result<Vec<NodeHash>, Error>)
    requires
        *old(len) <= 64,
        idx < u64::MAX,
        forall|i: int| 0 <= i < *old(len) ==> peak_valid(old(peaks)[i]),
    ensures
        *final(len) <= 64,
        out is Ok ==> ({
            &&& *final(len) >= 1
            &&& forall|i: int| 0 <= i < *final(len) ==> peak_valid(final(peaks)[i])
        }),
{
    proof { pow2_64_eq(); }
    let mut cur_pk = Peak { height: 0, start: idx };
    let mut cur_root = leaf_hash;
    let mut sibs_rev: Vec<NodeHash> = Vec::new();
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
        if record_siblings {
            sibs_rev.push(left_root);
        }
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

    // Reverse `sibs_rev` so sibling hashes are tallest-first (left-to-right)!
    let mut sibs: Vec<NodeHash> = Vec::with_capacity(sibs_rev.len());
    let mut k = sibs_rev.len();
    while k > 0
        invariant k <= sibs_rev.len(),
        decreases k,
    {
        k -= 1;
        sibs.push(sibs_rev[k]);
    }
    Ok(sibs)
}

impl Writer {
    pub closed spec fn inv(&self) -> bool {
        &&& self.len <= 64
        &&& forall|i: int| 0 <= i < self.len ==> peak_valid(self.peaks[i])
    }

    /// Create a fresh writer sequence from an ephemeral `RootSeed` (§3.1, §6.1).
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

    pub fn domain(&self) -> (out: Domain)
        ensures out == self.domain_spec(),
    {
        self.domain
    }

    pub fn author(&self) -> (out: PublicKey)
        ensures out == self.author_spec(),
    {
        self.author
    }

    pub fn sequence_id(&self) -> (out: SequenceId)
        ensures out == self.seq_id_spec(),
    {
        self.seq_id
    }

    /// Number of leaves appended to this sequence so far.
    pub fn len(&self) -> (out: u64)
        ensures out == self.len_spec(),
    {
        self.n
    }

    pub fn is_empty(&self) -> (out: bool)
        ensures out == (self.len_spec() == 0),
    {
        self.n == 0
    }

    /// Keyless Phase 1 of §6.2: compute all new peaks and their 32-octet signing messages
    /// for appending `adopted` followed by `own` without mutating `self`.
    ///
    /// Returns `None` if `self.len() + adopted.len() + 1` would reach `2^64` (start a new
    /// sequence per §6.3).
    #[verifier::spinoff_prover]
    pub fn prepare_step(&self, adopted: &[Digest], own: Digest) -> (out: Option<PreparedStep>)
        requires self.inv(),
        ensures
            out is Some ==> ({
                let ps = out->Some_0;
                &&& ps.valid()
                &&& ps.expected_len_spec() == self.len_spec()
            }),
    {
        let m = adopted.len() as u64;
        if m > u64::MAX - self.n {
            return None;
        }
        let k = self.n + m;
        if k == u64::MAX {
            return None;
        }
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
                (self.n as nat) + (adopted.len() as nat) < u64::MAX as nat,
                forall|j: int| 0 <= j < next_len ==> peak_valid(next_peaks[j]),
            decreases adopted.len() - i,
        {
            let d = adopted[i];
            adopted_copy.push(d);
            let salt = derive_subseed(64, 0, k_root, 0, cur_idx);
            let lh = hash_leaf(&d, &salt);
            if writer_push_leaf(&mut next_peaks, &mut next_roots, &mut next_len, cur_idx, lh, false).is_err() {
                return None;
            }
            cur_idx += 1;
            i += 1;
        }

        let own_salt = derive_subseed(64, 0, k_root, 0, k);
        let own_lh = hash_leaf(&own, &own_salt);
        let own_siblings = match writer_push_leaf(
            &mut next_peaks, &mut next_roots, &mut next_len, k, own_lh, true,
        ) {
            Ok(sibs) => sibs,
            Err(_) => return None,
        };

        let mut new_peaks: Vec<PreparedPeak> = Vec::new();
        let mut p_idx: usize = 0;
        while p_idx < next_len
            invariant
                p_idx <= next_len,
                next_len <= 64,
                forall|j: int| 0 <= j < next_len ==> peak_valid(next_peaks[j]),
                forall|j: int| 0 <= j < new_peaks@.len() ==> peak_valid(new_peaks@[j].peak),
            decreases next_len - p_idx,
        {
            let pk = next_peaks[p_idx];
            let end_excl = pk.end_excl();
            if end_excl > self.n {
                let root = next_roots[p_idx];
                let seed = derive_subseed(64, 0, k_root, pk.height, pk.start);
                let message = hash_sign(&self.domain, &root, &self.seq_id, pk.height, pk.start);
                new_peaks.push(PreparedPeak { peak: pk, root, seed, message });
            }
            p_idx += 1;
        }
        if new_peaks.is_empty() {
            return None;
        }

        Some(PreparedStep {
            expected_n: self.n,
            next_n,
            next_peaks,
            next_roots,
            next_len,
            own_digest: own,
            adopted: adopted_copy,
            own_siblings,
            new_peaks,
        })
    }

    /// Phase 2 of §6.2: verify all supplied signatures against `self.author`, advance `self`,
    /// and emit the canonical loose `PeakProof` plus optional `AdoptionRecord`.
    ///
    /// On error, `self` is left completely untouched.
    #[verifier::spinoff_prover]
    #[allow(clippy::vec_init_then_push)]
    pub fn complete_step(
        &mut self,
        prepared: PreparedStep,
        signatures: &[Signature],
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
        if signatures.len() != prepared.new_peaks.len() {
            return Err(Error::SignatureCountMismatch);
        }
        let key = match EdKey::from_bytes(&self.author.0) {
            Some(k) => k,
            None => return Err(Error::InvalidPublicKey),
        };
        let mut i: usize = 0;
        while i < signatures.len()
            invariant
                self.inv(),
                *self == *old(self),
                i <= signatures.len(),
                signatures.len() == prepared.new_peaks.len(),
            decreases signatures.len() - i,
        {
            if !key.verify_strict(&prepared.new_peaks[i].message, &signatures[i].0) {
                return Err(Error::InvalidSignature);
            }
            i += 1;
        }

        // All signatures valid: commit writer state!
        self.n = prepared.next_n;
        self.peaks = prepared.next_peaks;
        self.roots = prepared.next_roots;
        self.len = prepared.next_len;

        let last_idx = prepared.new_peaks.len() - 1;
        let own_pk_info = prepared.new_peaks[last_idx];
        let own_sig = signatures[last_idx];
        let own_pk = own_pk_info.peak;

        let (first_hidden, run_lengths, hashes) = if own_pk.height == 0 {
            let mut rl = Vec::with_capacity(1);
            rl.push(1u64);
            (false, rl, Vec::new())
        } else {
            let sz = own_pk.size();
            proof { pow2_pos(own_pk.height as nat); }
            let mut rl = Vec::with_capacity(2);
            rl.push(sz - 1);
            rl.push(1u64);
            (true, rl, prepared.own_siblings)
        };
        let mut seeds = Vec::with_capacity(1);
        seeds.push(own_pk_info.seed);
        let mut entries = Vec::with_capacity(1);
        entries.push(prepared.own_digest);
        let own_proof = PeakProof {
            author: self.author,
            seq_id: self.seq_id,
            height: own_pk.height,
            start: own_pk.start,
            first_hidden,
            run_lengths,
            wide_seeds: true,
            seeds,
            hashes,
            entries,
            signature: own_sig,
        };

        let mut extra: Vec<(Seed, Signature)> = Vec::with_capacity(last_idx);
        let mut j: usize = 0;
        while j < last_idx
            invariant
                j <= last_idx,
                last_idx < prepared.new_peaks.len(),
                signatures.len() == prepared.new_peaks.len(),
            decreases last_idx - j,
        {
            extra.push((prepared.new_peaks[j].seed, signatures[j]));
            j += 1;
        }

        let adoption = if prepared.adopted.is_empty() {
            None
        } else {
            let mut extra_copy: Vec<(Seed, Signature)> = Vec::with_capacity(extra.len());
            let mut e_idx: usize = 0;
            while e_idx < extra.len()
                invariant e_idx <= extra.len(),
                decreases extra.len() - e_idx,
            {
                extra_copy.push(extra[e_idx]);
                e_idx += 1;
            }
            let mut runs = Vec::with_capacity(1);
            runs.push(AdoptedRun::Digests(prepared.adopted));
            Some(AdoptionRecord {
                adopted: runs,
                extra: extra_copy,
            })
        };

        Ok(StepOutput {
            own_proof,
            own_root: own_pk_info.root,
            extra,
            adoption,
        })
    }
}

} // verus!

#[cfg(not(verus_keep_ghost))]
impl Writer {
    /// Synchronous convenience helper calling `sign(&msg)` for each prepared peak.
    pub fn step<F: FnMut(&[u8; 32]) -> Signature>(
        &mut self,
        adopted: &[Digest],
        own: Digest,
        mut sign: F,
    ) -> Result<StepOutput, Error> {
        let prepared = self.prepare_step(adopted, own).ok_or(Error::InvalidPeak)?;
        let sigs: Vec<Signature> = prepared.peaks().iter().map(|p| sign(&p.message)).collect();
        self.complete_step(prepared, &sigs)
    }
}
