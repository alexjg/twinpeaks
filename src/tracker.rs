//! Receiver-side per-`(author, seq_id)` peak tracking, non-blocking §7.1–§7.2 step admission,
//! §7.3 fragment advancement, and §7.5 boundary snapshots.
use crate::block::{Peak, peaks};
#[cfg(verus_keep_ghost)]
use crate::block::{
    peak_end_excl, peak_subset, peak_valid, pow2, pow2_64_eq, pow2_pos, valid_tiling,
};
use crate::domain::{Domain, hash_leaf, hash_sign};
use crate::ggm::{SpineCache, derive_subseed};
use crate::merkle::MerkleStack;
#[cfg(verus_keep_ghost)]
use crate::proof::spec_is_loose_form;
use crate::proof::{PeakProof, VerifiedPeak};
use crate::trusted::ed25519_boundary::EdKey;
use crate::types::{Digest, NodeHash, PublicKey, Seed, SequenceId, Signature};
use alloc::vec::Vec;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// Stored active peak entry in [`SequenceTracker`] (§7).
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct PeakState {
    pub peak: Peak,
    pub root: NodeHash,
    pub seed: Seed,
    pub signature: Signature,
}

/// Outcome of §7.1 / §7.2 non-blocking loose-step admission.
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub enum StepOutcome<R> {
    /// Sequence advanced contiguously to `new_count = k + 1`; `new_peaks` are the newly active peaks.
    Advanced {
        new_count: u64,
        new_peaks: Vec<PeakState>,
    },
    /// Contiguity, GGM seed consistency, or an extra signature failed: tracker state is untouched,
    /// and the caller MUST admit the commit using the returned `wide_seeds = false` fallback proof (§7.2).
    Fallback(PeakProof<R>),
}

/// Active per-`(author, seq_id)` peak stack (`<= 64` entries, ~7.7 KiB max) (§7, §10).
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug))]
pub struct SequenceTracker {
    domain: Domain,
    author: PublicKey,
    seq_id: SequenceId,
    n: u64,
    stack: [PeakState; 64],
    len: usize,
}

fn zero_peak_state() -> (out: PeakState) {
    PeakState {
        peak: Peak { height: 0, start: 0 },
        root: NodeHash([0u8; 32]),
        seed: Seed([0u8; 16]),
        signature: Signature([0u8; 64]),
    }
}

fn seeds_eq(a: &Seed, b: &Seed) -> (out: bool)
    ensures out == (a.0@ == b.0@),
{
    let mut i: usize = 0;
    while i < 16
        invariant
            i <= 16,
            forall|j: int| 0 <= j < i ==> a.0[j] == b.0[j],
        decreases 16 - i,
    {
        if a.0[i] != b.0[i] {
            return false;
        }
        i += 1;
    }
    assert(a.0@ =~= b.0@);
    true
}

fn hashes_eq(a: &NodeHash, b: &NodeHash) -> (out: bool)
    ensures out == (a.0@ == b.0@),
{
    let mut i: usize = 0;
    while i < 32
        invariant
            i <= 32,
            forall|j: int| 0 <= j < i ==> a.0[j] == b.0[j],
        decreases 32 - i,
    {
        if a.0[i] != b.0[i] {
            return false;
        }
        i += 1;
    }
    assert(a.0@ =~= b.0@);
    true
}

impl SequenceTracker {
    pub closed spec fn inv(&self) -> bool {
        &&& self.len <= 64
        &&& forall|i: int| 0 <= i < self.len ==> peak_valid(self.stack[i].peak)
    }

    pub closed spec fn count_spec(&self) -> u64 {
        self.n
    }

    pub closed spec fn len_spec(&self) -> usize {
        self.len
    }

    /// Create an empty tracker at `n = 0` for `(domain, author, seq_id)`.
    pub fn new(domain: Domain, author: PublicKey, seq_id: SequenceId) -> (out: Self)
        ensures
            out.inv(),
            out.count_spec() == 0,
            out.len_spec() == 0,
    {
        Self {
            domain,
            author,
            seq_id,
            n: 0,
            stack: [zero_peak_state(); 64],
            len: 0,
        }
    }

    /// Contiguous verified leaf count `n`.
    pub fn count(&self) -> (out: u64)
        ensures out == self.count_spec(),
    {
        self.n
    }

    /// Number of currently active `PeakState` entries (`<= 64`).
    pub fn active_peak_count(&self) -> (out: usize)
        requires self.inv(),
        ensures out == self.len_spec(), out <= 64,
    {
        self.len
    }

    /// Read active peak `idx` (`0 <= idx < active_peak_count()`, tallest first / left-to-right).
    pub fn active_peak(&self, idx: usize) -> (out: PeakState)
        requires
            self.inv(),
            idx < self.len_spec(),
        ensures peak_valid(out.peak),
    {
        self.stack[idx]
    }

    /// Snapshot all currently active `PeakState` entries (e.g. at a fragment boundary commit §7.5).
    pub fn snapshot_peaks(&self) -> (out: Vec<PeakState>)
        requires self.inv(),
        ensures out@.len() == self.len_spec(),
    {
        let mut out = Vec::with_capacity(self.len);
        let mut i: usize = 0;
        while i < self.len
            invariant
                i <= self.len,
                self.len <= 64,
                out@.len() == i,
            decreases self.len - i,
        {
            out.push(self.stack[i]);
            i += 1;
        }
        out
    }

    /// Non-blocking §7.1 / §7.2 loose-step admission.
    ///
    /// Preconditions: `own_proof` has ALREADY passed stateless §5 `verify_proof` with verified
    /// root `own_root` and is in canonical loose form, and the embedding has already verified
    /// S1–S3 causal checks (`causal_ok`) and resolved `adopted` digests.
    ///
    /// - Never blocks or errors on sequence gaps (`n != k - m`), seed mismatches, or bad `extra`
    ///   signatures: returns [`StepOutcome::Fallback`] leaving `self` completely unchanged and
    ///   yielding a verified `wide_seeds = false` standalone proof.
    /// - On [`StepOutcome::Advanced`], updates `self` atomically to `k + 1`.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(80)]
    pub fn admit_step<R: Copy>(
        &mut self,
        own_digest: Digest,
        adopted: &[Digest],
        extra: &[(Seed, Signature)],
        own_proof: &PeakProof<R>,
        own_root: NodeHash,
        causal_ok: bool,
    ) -> (out: StepOutcome<R>)
        requires
            old(self).inv(),
            spec_is_loose_form(own_proof),
        ensures
            final(self).inv(),
            match out {
                StepOutcome::Advanced { new_count, .. } => final(self).count_spec() == new_count,
                StepOutcome::Fallback(fb) => *final(self) == *old(self) && !fb.wide_seeds,
            },
    {
        let k = own_proof.peak().end_incl();
        let m = adopted.len() as u64;
        if !causal_ok || k < m || self.n != k - m || k == u64::MAX {
            return StepOutcome::Fallback(own_proof.convert_loose_to_fallback());
        }
        if own_proof.author.0 != self.author.0 || own_proof.seq_id.0 != self.seq_id.0 {
            return StepOutcome::Fallback(own_proof.convert_loose_to_fallback());
        }
        let key = match EdKey::from_bytes(&self.author.0) {
            Some(k_ed) => k_ed,
            None => return StepOutcome::Fallback(own_proof.convert_loose_to_fallback()),
        };

        let next_n = k + 1;
        let target_peaks = peaks(next_n);
        let mut new_peak_blocks: Vec<Peak> = Vec::new();
        let mut ti: usize = 0;
        let t_len = target_peaks.len();
        while ti < t_len
            invariant
                ti <= t_len,
                target_peaks.valid(),
                t_len as nat == target_peaks.view().len(),
                valid_tiling(0, next_n as nat, target_peaks.view()),
                forall|j: int| 0 <= j < new_peak_blocks@.len() ==> peak_valid(new_peak_blocks@[j]),
            decreases t_len - ti,
        {
            let pk = target_peaks.get(ti);
            proof {
                crate::verify::verus_proofs::valid_tiling_bounds(0, next_n as nat, target_peaks.view(), ti as int);
            }
            if pk.end_excl() > self.n {
                new_peak_blocks.push(pk);
            }
            ti += 1;
        }

        if new_peak_blocks.is_empty() || extra.len() != new_peak_blocks.len() - 1 {
            return StepOutcome::Fallback(own_proof.convert_loose_to_fallback());
        }

        let mut built: Vec<PeakState> = Vec::with_capacity(new_peak_blocks.len());
        let mut np_idx: usize = 0;
        while np_idx < new_peak_blocks.len()
            invariant
                self.inv(),
                *self == *old(self),
                spec_is_loose_form(own_proof),
                np_idx <= new_peak_blocks.len(),
                new_peak_blocks.len() >= 1,
                extra.len() == new_peak_blocks.len() - 1,
                self.n + m == k,
                m == adopted.len() as u64,
                k < u64::MAX,
                next_n == k + 1,
                forall|j: int| 0 <= j < new_peak_blocks@.len() ==> peak_valid(new_peak_blocks@[j]),
                forall|j: int| 0 <= j < built@.len() ==> peak_valid(built@[j].peak),
                built@.len() == np_idx,
            decreases new_peak_blocks.len() - np_idx,
        {
            let m_blk = new_peak_blocks[np_idx];
            let is_own = np_idx + 1 == new_peak_blocks.len();
            let (s_blk, sig_blk) = if is_own {
                (own_proof.seeds[0], own_proof.signature)
            } else {
                extra[np_idx]
            };

            let mut m_stack = MerkleStack::new();
            // Step 4a: Seed consistency + fold merged stored PeakState entries inside `[m_blk.start, n)`.
            let mut si: usize = 0;
            while si < self.len
                invariant
                    self.inv(),
                    *self == *old(self),
                    spec_is_loose_form(own_proof),
                    m_stack.valid(),
                    peak_valid(m_blk),
                    si <= self.len,
                decreases self.len - si,
            {
                let entry = self.stack[si];
                if entry.peak.start >= m_blk.start && entry.peak.end_excl() <= self.n {
                    if entry.peak.height > m_blk.height || !entry.peak.is_subset_of(&m_blk) {
                        return StepOutcome::Fallback(own_proof.convert_loose_to_fallback());
                    }
                    proof { pow2_64_eq(); }
                    let expected_seed = derive_subseed(
                        m_blk.height,
                        m_blk.start,
                        s_blk,
                        entry.peak.height,
                        entry.peak.start,
                    );
                    if !seeds_eq(&entry.seed, &expected_seed) {
                        return StepOutcome::Fallback(own_proof.convert_loose_to_fallback());
                    }
                    if m_stack.push_and_merge(entry.peak.height, entry.root).is_err() {
                        return StepOutcome::Fallback(own_proof.convert_loose_to_fallback());
                    }
                }
                si += 1;
            }

            // Step 4b: Stream new leaves in `[max(m_blk.start, n), m_blk.end_excl())`.
            let start_leaf = if m_blk.start >= self.n { m_blk.start } else { self.n };
            let end_leaf = m_blk.end_excl();
            if start_leaf > end_leaf || end_leaf > next_n {
                return StepOutcome::Fallback(own_proof.convert_loose_to_fallback());
            }
            let mut spine = SpineCache::new(m_blk, s_blk);
            let mut leaf_idx = start_leaf;
            while leaf_idx < end_leaf
                invariant
                    self.inv(),
                    *self == *old(self),
                    spec_is_loose_form(own_proof),
                    m_stack.valid(),
                    spine.inv(),
                    spine.root_peak() == m_blk,
                    peak_valid(m_blk),
                    m_blk.start <= start_leaf,
                    self.n <= start_leaf,
                    start_leaf <= leaf_idx,
                    leaf_idx <= end_leaf,
                    end_leaf == peak_end_excl(m_blk),
                    end_leaf <= next_n,
                    next_n == k + 1,
                    self.n + m == k,
                    m == adopted.len() as u64,
                decreases end_leaf - leaf_idx,
            {
                let leaf_pk = Peak { height: 0, start: leaf_idx };
                proof {
                    pow2_64_eq();
                    assert(peak_valid(leaf_pk));
                    assert(peak_subset(leaf_pk, m_blk));
                }
                let salt = spine.derive(leaf_pk);
                let d = if leaf_idx == k {
                    own_digest
                } else {
                    let off = (leaf_idx - self.n) as usize;
                    adopted[off]
                };
                let lh = hash_leaf(&d, &salt);
                if m_stack.push_and_merge(0, lh).is_err() {
                    return StepOutcome::Fallback(own_proof.convert_loose_to_fallback());
                }
                leaf_idx += 1;
            }

            // Step 4c: Verify folded root and signature.
            let root = match m_stack.finish(m_blk.height) {
                Some(r) => r,
                None => return StepOutcome::Fallback(own_proof.convert_loose_to_fallback()),
            };
            if is_own {
                if !hashes_eq(&root, &own_root) {
                    return StepOutcome::Fallback(own_proof.convert_loose_to_fallback());
                }
            } else {
                let msg = hash_sign(&self.domain, &root, &self.seq_id, m_blk.height, m_blk.start);
                if !key.verify_strict(&msg, &sig_blk.0) {
                    return StepOutcome::Fallback(own_proof.convert_loose_to_fallback());
                }
            }

            built.push(PeakState {
                peak: m_blk,
                root,
                seed: s_blk,
                signature: sig_blk,
            });
            np_idx += 1;
        }

        // Step 5: Atomic commit — keep stored entries with `end_excl <= first_p`, then append `built`.
        let first_p = new_peak_blocks[0].start;
        let mut next_stack = [zero_peak_state(); 64];
        let mut next_len: usize = 0;
        let mut ki: usize = 0;
        while ki < self.len
            invariant
                self.inv(),
                ki <= self.len,
                next_len <= ki,
                next_len <= 64,
                forall|j: int| 0 <= j < next_len ==> peak_valid(next_stack[j].peak),
            decreases self.len - ki,
        {
            let e = self.stack[ki];
            if e.peak.end_excl() <= first_p {
                next_stack[next_len] = e;
                next_len += 1;
            }
            ki += 1;
        }
        if built.len() > 64 - next_len {
            return StepOutcome::Fallback(own_proof.convert_loose_to_fallback());
        }
        let mut bi: usize = 0;
        while bi < built.len()
            invariant
                bi <= built.len(),
                next_len <= 64,
                built.len() - bi <= 64 - next_len,
                forall|j: int| 0 <= j < built@.len() ==> peak_valid(built@[j].peak),
                forall|j: int| 0 <= j < next_len ==> peak_valid(next_stack[j].peak),
            decreases built.len() - bi,
        {
            next_stack[next_len] = built[bi];
            next_len += 1;
            bi += 1;
        }

        self.n = next_n;
        self.stack = next_stack;
        self.len = next_len;

        StepOutcome::Advanced {
            new_count: next_n,
            new_peaks: built,
        }
    }

    /// §7.3 Advance `(n, stack)` from a verified `wide_seeds = true` fragment proof covering
    /// peak `(H_m, P_m)` (`P_m <= n <= E`) when `tail_digests` supplies all leaves `[n, E]`.
    ///
    /// Returns `true` iff `self` was advanced to `E + 1`; on `false`, `self` is unchanged.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(60)]
    pub fn advance_from_verified_peak(
        &mut self,
        verified: &VerifiedPeak,
        signature: Signature,
        tail_digests: &[Digest],
    ) -> (out: bool)
        requires
            old(self).inv(),
            peak_valid(verified.peak),
        ensures
            final(self).inv(),
            !out ==> *final(self) == *old(self),
            out ==> final(self).count_spec() as nat == peak_end_excl(verified.peak),
    {
        if verified.author.0 != self.author.0 || verified.seq_id.0 != self.seq_id.0 {
            return false;
        }
        let s_root = match verified.wide_seed {
            Some(s) => s,
            None => return false,
        };
        let pk = verified.peak;
        let end_excl = pk.end_excl();
        if pk.start > self.n || self.n >= end_excl {
            return false;
        }
        let needed = end_excl - self.n;
        if (tail_digests.len() as u64) != needed {
            return false;
        }

        let mut m_stack = MerkleStack::new();
        let mut next_stack = [zero_peak_state(); 64];
        let mut next_len: usize = 0;

        let mut si: usize = 0;
        while si < self.len
            invariant
                self.inv(),
                m_stack.valid(),
                peak_valid(pk),
                si <= self.len,
                next_len <= si,
                next_len <= 64,
                forall|j: int| 0 <= j < next_len ==> peak_valid(next_stack[j].peak),
            decreases self.len - si,
        {
            let entry = self.stack[si];
            if entry.peak.start >= pk.start {
                if entry.peak.height > pk.height || !entry.peak.is_subset_of(&pk) {
                    return false;
                }
                proof { pow2_64_eq(); }
                let expected = derive_subseed(
                    pk.height, pk.start, s_root, entry.peak.height, entry.peak.start,
                );
                if !seeds_eq(&entry.seed, &expected) {
                    return false;
                }
                if m_stack.push_and_merge(entry.peak.height, entry.root).is_err() {
                    return false;
                }
            } else {
                next_stack[next_len] = entry;
                next_len += 1;
            }
            si += 1;
        }

        let mut spine = SpineCache::new(pk, s_root);
        let mut off: usize = 0;
        proof { pow2_64_eq(); }
        while off < tail_digests.len()
            invariant
                self.inv(),
                *self == *old(self),
                m_stack.valid(),
                spine.inv(),
                spine.root_peak() == pk,
                peak_valid(pk),
                pk.start <= self.n,
                off <= tail_digests.len(),
                (self.n as nat) + (tail_digests.len() as nat) == peak_end_excl(pk),
                peak_end_excl(pk) <= u64::MAX as nat,
                peak_end_excl(pk) < pow2(64),
            decreases tail_digests.len() - off,
        {
            let leaf_idx = self.n + (off as u64);
            let leaf_pk = Peak { height: 0, start: leaf_idx };
            proof {
                pow2_64_eq();
                assert(peak_valid(leaf_pk));
                assert(peak_subset(leaf_pk, pk));
            }
            let salt = spine.derive(leaf_pk);
            let lh = hash_leaf(&tail_digests[off], &salt);
            if m_stack.push_and_merge(0, lh).is_err() {
                return false;
            }
            off += 1;
        }

        let root = match m_stack.finish(pk.height) {
            Some(r) => r,
            None => return false,
        };
        if !hashes_eq(&root, &verified.root) || next_len >= 64 {
            return false;
        }
        next_stack[next_len] = PeakState {
            peak: pk,
            root,
            seed: s_root,
            signature,
        };
        next_len += 1;

        self.n = end_excl;
        self.stack = next_stack;
        self.len = next_len;
        true
    }
}

} // verus!
