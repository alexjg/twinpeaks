//! Receiver-side sequence tracking ([`SequenceTracker`]) for folding loose commits into fragments.
//!
//! While any [`PeakProof`] can be verified statelessly via [`verify_proof`](crate::verify_proof),
//! receivers that observe a stream of incremental commits from an `(author, seq_id)` pair can
//! maintain a compact [`SequenceTracker`] (`<= 64` [`FrontierBlock`] entries plus 1 [`Signature`],
//! about 4 KiB) to retire older signatures and compact the entire verified prefix `[0, n)`—even when
//! `n` is not a power of two—into **one** zero-hash [`SeedMode::Prefix`] proof:
//!
//! 1. **Loose-step admission ([`SequenceTracker::admit_step`]):** After verifying an incoming
//!    [`SeedMode::LooseStep`] proof via [`verify_proof`](crate::verify_proof), pass it to
//!    `admit_step`. If the step is contiguous (`n == k - m`), GGM seeds are consistent with prior
//!    frontier blocks, and the folded frontier root matches `own_root`, the tracker advances to
//!    `k + 1` with **zero additional Ed25519 verifications**. If a network gap or inconsistency
//!    prevents advancing, `admit_step` leaves the tracker untouched and returns
//!    [`StepOutcome::Fallback`] containing a standalone `SeedMode::Revealed` proof for `own_digest`.
//! 2. **Compacted snapshot ([`SequenceTracker::snapshot`]):** At any `count() >= 1`, `snapshot()`
//!    exports a [`TreeSnapshot`] carrying `peaks(n)` seeds, the padding pad, and the latest root
//!    signature, ready to wrap with [`PeakProof::full_peak`] into a single zero-hash proof.
//! 3. **Fragment catch-up ([`SequenceTracker::advance_from_verified_peak`]):** Peers syncing from
//!    an already-compacted `SeedMode::Prefix` proof can jump their tracker forward from `n` to
//!    `target_n` by supplying the missing tail digests `[n, target_n)`.
//!
//! # Examples
//!
//! ```
//! use ed25519_dalek::{Signer, SigningKey};
//! use twinpeaks::{
//!     Digest, Domain, IdentityResolver, PeakProof, PublicKey, RootSeed, SequenceTracker,
//!     Signature, StepOutcome, Writer, verify_proof,
//! };
//!
//! let sk = SigningKey::from_bytes(&[11u8; 32]);
//! let author = PublicKey(sk.verifying_key().to_bytes());
//! let domain = Domain::from_context(b"tracker-demo");
//! let mut writer = Writer::new(domain, author, RootSeed::from_bytes([4u8; 16]));
//! let mut tracker = SequenceTracker::new(domain, author, writer.sequence_id());
//!
//! let digests = [Digest([1; 32]), Digest([2; 32]), Digest([3; 32])];
//! for &d in &digests {
//!     let step = writer
//!         .step(&[], d, |msg| Signature(sk.sign(msg).to_bytes()))
//!         .unwrap();
//!     // Always verify the incoming loose proof statelessly first:
//!     let vp = verify_proof(&domain, &step.own_proof, &IdentityResolver).unwrap();
//!     match tracker.admit_step(d, &[], &step.extra_seeds, &step.own_proof, vp.root, true) {
//!         StepOutcome::Advanced { new_count } => assert!(new_count >= 1),
//!         StepOutcome::Fallback(_) => unreachable!("contiguous steps advance"),
//!     }
//! }
//!
//! // Compact all 3 commits (non-power-of-two!) into a single 0-hash proof:
//! let snap = tracker.snapshot().unwrap();
//! let full = PeakProof::full_peak(
//!     author,
//!     writer.sequence_id(),
//!     snap.count,
//!     snap.seeds,
//!     snap.pad,
//!     digests.to_vec(),
//!     snap.signature,
//! );
//! assert!(full.hashes.is_empty());
//! assert_eq!(verify_proof(&domain, &full, &IdentityResolver).unwrap().root, snap.root);
//! ```
#[cfg(verus_keep_ghost)]
use crate::block::{
    MAX_LEAVES, peak_end_excl, peak_subset, peak_valid, pow2, pow2_64_eq, pow2_pos, pow2_u64_shift,
    valid_tiling,
};
use crate::block::{Peak, peaks};
use crate::domain::{Domain, hash_leaf};
use crate::ggm::{SpineCache, derive_subseed};
use crate::merkle::MerkleStack;
use crate::proof::{PeakProof, SeedMode, VerifiedPeak, tree_written_count};
#[cfg(verus_keep_ghost)]
use crate::proof::{spec_is_loose_form, spec_tree_bounds, spec_written_count};
use crate::types::{Digest, NodeHash, PublicKey, Seed, SequenceId, Signature};
use crate::verify::fold_unwritten_tail;
use alloc::vec::Vec;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// One active dyadic block in a [`SequenceTracker`]'s verified prefix `peaks(n)`.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct FrontierBlock {
    /// Aligned dyadic leaf interval `[start, start + 2^height)` covered by this frontier entry.
    pub peak: Peak,
    /// Verified Merkle subtree root hash of `peak`.
    pub root: NodeHash,
    /// Verified 16-octet GGM subtree seed covering `peak`.
    pub seed: Seed,
}

/// Self-contained single-signature prefix state exported by [`SequenceTracker::snapshot`].
///
/// Combine with the `count` leaf entries via [`PeakProof::full_peak`] to construct a canonical
/// zero-hash [`SeedMode::Prefix`] proof over `[0, count)`.
#[derive(PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug))]
pub struct TreeSnapshot {
    /// Number of contiguous verified leaves `n` (`1 <= count <= 2^63`).
    pub count: u64,
    /// Minimal binary tree height `ceil_log2(count)`.
    pub height: u8,
    /// Trailing unwritten leaf count `2^height - count`.
    pub unwritten: u64,
    /// Verified Merkle root of the height-`height` tree.
    pub root: NodeHash,
    /// `peaks(count)` (`popcount(count)`) 16-octet GGM seeds covering `[0, count)`.
    pub seeds: Vec<Seed>,
    /// Padding pad of the signed tree (`Some` iff `unwritten > 0`).
    pub pad: Option<Seed>,
    /// Single Ed25519 signature authenticating `(root, seq_id, height)` under the tracker's domain.
    pub signature: Signature,
}

/// Result of [`SequenceTracker::admit_step`].
#[allow(clippy::large_enum_variant)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub enum StepOutcome<R> {
    /// Step was contiguous and seed-consistent; tracker advanced to `new_count = k + 1`.
    Advanced {
        /// Updated contiguous verified leaf count `k + 1` in the [`SequenceTracker`].
        new_count: u64,
    },
    /// Step could not advance the frontier (for example, due to an out-of-order gap `n != k - m`,
    /// `causal_ok == false`, or a GGM seed mismatch): the tracker was left untouched, and the
    /// caller should retain this standalone [`SeedMode::Revealed`] proof for the commit instead.
    Fallback(PeakProof<R>),
}

/// Per-`(author, seq_id)` receiver state tracking the verified prefix `[0, n)` in about 4 KiB.
///
/// Stores `peaks(n)` (`<= 64` [`FrontierBlock`] entries) plus the latest tree root, padding pad,
/// and signature.
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug))]
pub struct SequenceTracker {
    domain: Domain,
    author: PublicKey,
    seq_id: SequenceId,
    n: u64,
    frontier: [FrontierBlock; 64],
    len: usize,
    latest_height: u8,
    latest_unwritten: u64,
    latest_pad: Option<Seed>,
    latest_root: NodeHash,
    latest_sig: Signature,
}

fn zero_frontier_block() -> (out: FrontierBlock) {
    FrontierBlock {
        peak: Peak { height: 0, start: 0 },
        root: NodeHash([0u8; 32]),
        seed: Seed([0u8; 16]),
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

/// Fold a candidate `frontier[0..len]` + unwritten tail `[n, 2^height)` (blinded by `pad`) into the
/// tree root.
#[verifier::spinoff_prover]
fn fold_frontier_root(
    frontier: &[FrontierBlock; 64],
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
        forall|i: int| 0 <= i < len ==> peak_valid(frontier[i].peak),
    ensures
        out is Some ==> (pad is Some <==> unwritten > 0),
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
            forall|j: int| 0 <= j < len ==> peak_valid(frontier[j].peak),
        decreases len - i,
    {
        if stack.push_and_merge(frontier[i].peak.height, frontier[i].root).is_err() {
            return None;
        }
        i += 1;
    }
    if fold_unwritten_tail(n, unwritten, pad, &mut stack).is_err() {
        return None;
    }
    stack.finish(height)
}

impl SequenceTracker {
    pub closed spec fn inv(&self) -> bool {
        &&& self.len <= 64
        &&& self.n <= MAX_LEAVES
        &&& (self.n > 0 ==> (
            spec_tree_bounds(self.latest_height, self.latest_unwritten)
            && self.n as nat == spec_written_count(self.latest_height, self.latest_unwritten)
            && (self.latest_pad is Some <==> self.latest_unwritten > 0)
        ))
        &&& forall|i: int| 0 <= i < self.len ==> peak_valid(self.frontier[i].peak)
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
            frontier: [zero_frontier_block(); 64],
            len: 0,
            latest_height: 0,
            latest_unwritten: 0,
            latest_pad: None,
            latest_root: NodeHash([0u8; 32]),
            latest_sig: Signature([0u8; 64]),
        }
    }

    /// Application domain bound to this tracker.
    pub fn domain(&self) -> (out: Domain) {
        self.domain
    }

    /// Contiguous verified leaf count `n`.
    pub fn count(&self) -> (out: u64)
        ensures out == self.count_spec(),
    {
        self.n
    }

    /// Number of active [`FrontierBlock`] entries (`popcount(self.count())`, `0..=64`).
    pub fn frontier_len(&self) -> (out: usize)
        requires self.inv(),
        ensures out == self.len_spec(), out <= 64,
    {
        self.len
    }

    /// Return the `idx`-th active [`FrontierBlock`] in tallest-first `peaks(self.count())` order.
    ///
    /// # Panics / Preconditions
    ///
    /// Panics if `idx >= self.frontier_len()`.
    pub fn frontier_block(&self, idx: usize) -> (out: FrontierBlock)
        requires self.inv(), idx < self.len_spec(),
    {
        self.frontier[idx]
    }

    /// Export a single-signature [`TreeSnapshot`] covering `[0, self.count())`, or `None` when
    /// `self.count() == 0`.
    pub fn snapshot(&self) -> (out: Option<TreeSnapshot>)
        requires self.inv(),
        ensures
            match out {
                Some(snap) => {
                    &&& self.count_spec() > 0
                    &&& snap.count == self.count_spec()
                    &&& spec_tree_bounds(snap.height, snap.unwritten)
                    &&& snap.count as nat == spec_written_count(snap.height, snap.unwritten)
                    &&& snap.seeds@.len() == self.len_spec()
                    &&& (snap.pad is Some <==> snap.unwritten > 0)
                }
                None => self.count_spec() == 0,
            },
    {
        if self.n == 0 {
            return None;
        }
        let mut seeds: Vec<Seed> = Vec::with_capacity(self.len);
        let mut i: usize = 0;
        while i < self.len
            invariant
                i <= self.len,
                self.len <= 64,
                seeds@.len() == i,
            decreases self.len - i,
        {
            seeds.push(self.frontier[i].seed);
            i += 1;
        }
        Some(TreeSnapshot {
            count: self.n,
            height: self.latest_height,
            unwritten: self.latest_unwritten,
            root: self.latest_root,
            seeds,
            pad: self.latest_pad,
            signature: self.latest_sig,
        })
    }

    /// Attempt to advance the tracked prefix from `n` to `k + 1` using a pre-verified canonical
    /// loose-step proof (`own_proof`) and any `adopted` same-author digests.
    ///
    /// Never blocks or returns `Err`: if `causal_ok` is `false`, `self.count() != k - m` (sequence
    /// gap), `extra_seeds` has the wrong length, GGM seeds disagree with previously stored frontier
    /// blocks, or the folded frontier root disagrees with `own_root`, `self` remains completely
    /// unchanged and [`StepOutcome::Fallback`] returns a standalone [`SeedMode::Revealed`] proof
    /// for `own_digest`. Performs **zero** Ed25519 signature checks.
    ///
    /// # Security & Preconditions
    ///
    /// - `own_proof.is_loose_form()` **must** be `true` (checked statically for Verus callers;
    ///   calling on a non-loose proof may panic when deriving the fallback seed).
    /// - `own_proof` **must** already have passed [`verify_proof`](crate::verify_proof) under
    ///   `self.domain()` with `own_digest` as its sole entry, yielding `own_root = verified.root`.
    ///   `admit_step` does **not** re-verify the Ed25519 signature!
    /// - The host embedding must already have resolved `adopted` digests as valid same-author
    ///   commits and validated its causal ordering invariants (`causal_ok`).
    #[verifier::spinoff_prover]
    #[verifier::rlimit(90)]
    pub fn admit_step<R: Copy>(
        &mut self,
        own_digest: Digest,
        adopted: &[Digest],
        extra_seeds: &[Seed],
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
                StepOutcome::Advanced { new_count } => final(self).count_spec() == new_count,
                StepOutcome::Fallback(fb) => *final(self) == *old(self)
                    && fb.seed_mode == SeedMode::Revealed,
            },
    {
        let next_n = match own_proof.written_count() {
            Some(n) => n,
            None => return StepOutcome::Fallback(own_proof.convert_loose_to_fallback()),
        };
        let k = next_n - 1;
        let m = adopted.len() as u64;
        if !causal_ok || k < m || self.n != k - m {
            return StepOutcome::Fallback(own_proof.convert_loose_to_fallback());
        }
        if own_proof.author.0 != self.author.0 || own_proof.seq_id.0 != self.seq_id.0 {
            return StepOutcome::Fallback(own_proof.convert_loose_to_fallback());
        }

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

        if new_peak_blocks.is_empty() || extra_seeds.len() != new_peak_blocks.len() - 1 {
            return StepOutcome::Fallback(own_proof.convert_loose_to_fallback());
        }

        let mut built: Vec<FrontierBlock> = Vec::with_capacity(new_peak_blocks.len());
        let mut np_idx: usize = 0;
        while np_idx < new_peak_blocks.len()
            invariant
                self.inv(),
                *self == *old(self),
                spec_is_loose_form(own_proof),
                np_idx <= new_peak_blocks.len(),
                new_peak_blocks.len() >= 1,
                extra_seeds.len() == new_peak_blocks.len() - 1,
                self.n + m == k,
                m == adopted.len() as u64,
                next_n == k + 1,
                next_n <= MAX_LEAVES,
                forall|j: int| 0 <= j < new_peak_blocks@.len() ==> peak_valid(new_peak_blocks@[j]),
                forall|j: int| 0 <= j < built@.len() ==> peak_valid(built@[j].peak),
                built@.len() == np_idx,
            decreases new_peak_blocks.len() - np_idx,
        {
            let m_blk = new_peak_blocks[np_idx];
            let is_own = np_idx + 1 == new_peak_blocks.len();
            let s_blk = if is_own {
                own_proof.seeds[0]
            } else {
                extra_seeds[np_idx]
            };

            let mut m_stack = MerkleStack::new();
            // Step 4a: Seed consistency + fold merged stored FrontierBlock entries inside `[m_blk.start, n)`.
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
                let entry = self.frontier[si];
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

            let blk_root = match m_stack.finish(m_blk.height) {
                Some(r) => r,
                None => return StepOutcome::Fallback(own_proof.convert_loose_to_fallback()),
            };
            built.push(FrontierBlock {
                peak: m_blk,
                root: blk_root,
                seed: s_blk,
            });
            np_idx += 1;
        }

        // Assemble candidate frontier: kept stored entries with `end_excl <= first_p`, then `built`.
        let first_p = new_peak_blocks[0].start;
        let mut next_frontier = [zero_frontier_block(); 64];
        let mut next_len: usize = 0;
        let mut ki: usize = 0;
        while ki < self.len
            invariant
                self.inv(),
                ki <= self.len,
                next_len <= ki,
                next_len <= 64,
                forall|j: int| 0 <= j < next_len ==> peak_valid(next_frontier[j].peak),
            decreases self.len - ki,
        {
            let e = self.frontier[ki];
            if e.peak.end_excl() <= first_p {
                next_frontier[next_len] = e;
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
                forall|j: int| 0 <= j < next_len ==> peak_valid(next_frontier[j].peak),
            decreases built.len() - bi,
        {
            next_frontier[next_len] = built[bi];
            next_len += 1;
            bi += 1;
        }

        // Verify folded tree root (frontier + unwritten tail) matches the verified `own_root`!
        let tree_root = match fold_frontier_root(
            &next_frontier,
            next_len,
            next_n,
            own_proof.height,
            own_proof.unwritten,
            own_proof.pad,
        ) {
            Some(r) => r,
            None => return StepOutcome::Fallback(own_proof.convert_loose_to_fallback()),
        };
        if !hashes_eq(&tree_root, &own_root) {
            return StepOutcome::Fallback(own_proof.convert_loose_to_fallback());
        }

        // Atomic commit!
        self.n = next_n;
        self.frontier = next_frontier;
        self.len = next_len;
        self.latest_height = own_proof.height;
        self.latest_unwritten = own_proof.unwritten;
        self.latest_pad = own_proof.pad;
        self.latest_root = own_root;
        self.latest_sig = own_proof.signature;

        StepOutcome::Advanced { new_count: next_n }
    }

    /// Fast-forward the tracker from `self.count()` to `target_n = 2^verified.height - verified.unwritten`
    /// using a verified [`SeedMode::Prefix`] proof and the missing tail digests
    /// `[self.count(), target_n)`.
    ///
    /// Checks GGM seed consistency against all existing frontier blocks in `[0, self.count())`,
    /// hashes `tail_digests`, and verifies that the reconstructed root (folding the unwritten tail
    /// with `pad`) matches `verified.root` before committing. Returns `true` iff the tracker
    /// advanced; on `false`, `self` is unchanged.
    ///
    /// # Security
    ///
    /// `verified` must be the [`VerifiedPeak`] returned by [`verify_proof`](crate::verify_proof)
    /// under `self.domain()` for the `SeedMode::Prefix` proof whose `seeds`, `pad`, and
    /// `signature` are passed as `prefix_seeds`, `pad`, and `signature`.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(90)]
    pub fn advance_from_verified_peak(
        &mut self,
        verified: &VerifiedPeak,
        prefix_seeds: &[Seed],
        pad: Option<Seed>,
        signature: Signature,
        tail_digests: &[Digest],
    ) -> (out: bool)
        requires old(self).inv(),
        ensures
            final(self).inv(),
            !out ==> *final(self) == *old(self),
            out ==> ({
                &&& spec_tree_bounds(verified.height, verified.unwritten)
                &&& final(self).count_spec() as nat == spec_written_count(verified.height, verified.unwritten)
            }),
    {
        if !matches!(verified.seed_mode, SeedMode::Prefix) {
            return false;
        }
        if verified.author.0 != self.author.0 || verified.seq_id.0 != self.seq_id.0 {
            return false;
        }
        let target_n = match tree_written_count(verified.height, verified.unwritten) {
            Some(n) => n,
            None => return false,
        };
        if self.n >= target_n {
            return false;
        }
        let needed = target_n - self.n;
        if (tail_digests.len() as u64) != needed {
            return false;
        }

        let target_peaks = peaks(target_n);
        proof { crate::block::spec_peaks_len_bound(target_n); }
        let t_len = target_peaks.len();
        if prefix_seeds.len() != t_len {
            return false;
        }

        let mut next_frontier = [zero_frontier_block(); 64];
        let mut next_len: usize = 0;

        let mut ti: usize = 0;
        while ti < t_len
            invariant
                self.inv(),
                *self == *old(self),
                target_peaks.valid(),
                t_len as nat == target_peaks.view().len(),
                t_len <= 64,
                prefix_seeds@.len() == t_len,
                valid_tiling(0, target_n as nat, target_peaks.view()),
                ti <= t_len,
                next_len == ti,
                self.n < target_n,
                (tail_digests@.len() as u64) == target_n - self.n,
                forall|j: int| 0 <= j < next_len ==> peak_valid(next_frontier[j].peak),
            decreases t_len - ti,
        {
            let m_blk = target_peaks.get(ti);
            let s_blk = prefix_seeds[ti];
            proof {
                crate::verify::verus_proofs::valid_tiling_bounds(0, target_n as nat, target_peaks.view(), ti as int);
            }
            if m_blk.end_excl() <= self.n {
                // Entirely inside already-tracked prefix `[0, self.n)`: verify seed consistency
                // against existing frontier block and reuse its Merkle root!
                if ti >= self.len {
                    return false;
                }
                let existing = self.frontier[ti];
                if existing.peak.height != m_blk.height
                    || existing.peak.start != m_blk.start
                    || !seeds_eq(&existing.seed, &s_blk)
                {
                    return false;
                }
                next_frontier[next_len] = existing;
                next_len += 1;
            } else {
                // Straddles or lies after `self.n`: fold any merged existing frontier blocks
                // inside `[m_blk.start, self.n)` (verifying seed consistency), then stream
                // `[max(m_blk.start, self.n), m_blk.end_excl())` from `tail_digests`.
                let mut m_stack = MerkleStack::new();
                let mut si: usize = 0;
                while si < self.len
                    invariant
                        self.inv(),
                        *self == *old(self),
                        m_stack.valid(),
                        peak_valid(m_blk),
                        si <= self.len,
                    decreases self.len - si,
                {
                    let entry = self.frontier[si];
                    if entry.peak.start >= m_blk.start && entry.peak.end_excl() <= self.n {
                        if entry.peak.height > m_blk.height || !entry.peak.is_subset_of(&m_blk) {
                            return false;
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
                            return false;
                        }
                        if m_stack.push_and_merge(entry.peak.height, entry.root).is_err() {
                            return false;
                        }
                    }
                    si += 1;
                }

                let start_leaf = if m_blk.start >= self.n { m_blk.start } else { self.n };
                let end_leaf = m_blk.end_excl();
                if start_leaf > end_leaf || end_leaf > target_n {
                    return false;
                }
                let mut spine = SpineCache::new(m_blk, s_blk);
                let mut leaf_idx = start_leaf;
                while leaf_idx < end_leaf
                    invariant
                        self.inv(),
                        *self == *old(self),
                        m_stack.valid(),
                        spine.inv(),
                        spine.root_peak() == m_blk,
                        peak_valid(m_blk),
                        m_blk.start <= start_leaf,
                        self.n <= start_leaf,
                        start_leaf <= leaf_idx,
                        leaf_idx <= end_leaf,
                        end_leaf == peak_end_excl(m_blk),
                        end_leaf <= target_n,
                        (tail_digests@.len() as u64) == target_n - self.n,
                    decreases end_leaf - leaf_idx,
                {
                    let leaf_pk = Peak { height: 0, start: leaf_idx };
                    proof {
                        pow2_64_eq();
                        assert(peak_valid(leaf_pk));
                        assert(peak_subset(leaf_pk, m_blk));
                    }
                    let salt = spine.derive(leaf_pk);
                    let off = (leaf_idx - self.n) as usize;
                    let lh = hash_leaf(&tail_digests[off], &salt);
                    if m_stack.push_and_merge(0, lh).is_err() {
                        return false;
                    }
                    leaf_idx += 1;
                }

                let blk_root = match m_stack.finish(m_blk.height) {
                    Some(r) => r,
                    None => return false,
                };
                next_frontier[next_len] = FrontierBlock {
                    peak: m_blk,
                    root: blk_root,
                    seed: s_blk,
                };
                next_len += 1;
            }
            ti += 1;
        }

        let tree_root = match fold_frontier_root(
            &next_frontier,
            next_len,
            target_n,
            verified.height,
            verified.unwritten,
            pad,
        ) {
            Some(r) => r,
            None => return false,
        };
        if !hashes_eq(&tree_root, &verified.root) {
            return false;
        }

        self.n = target_n;
        self.frontier = next_frontier;
        self.len = next_len;
        self.latest_height = verified.height;
        self.latest_unwritten = verified.unwritten;
        self.latest_pad = pad;
        self.latest_root = verified.root;
        self.latest_sig = signature;
        true
    }
}

} // verus!
