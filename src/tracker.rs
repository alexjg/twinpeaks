//! Receiver-side per-`(author, seq_id)` frontier tracking, non-blocking §7.1–§7.2 step admission,
//! §7.3 fragment advancement, and single-signature snapshots.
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

/// Stored active frontier block in [`SequenceTracker`] (`cover(0, n)`, no per-block signature) (§7).
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct FrontierBlock {
    pub peak: Peak,
    pub root: NodeHash,
    pub seed: Seed,
}

/// Self-contained single-signature snapshot of a sequence at leaf count `count` (`1 <= count <= MAX_LEAVES`).
#[derive(PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug))]
pub struct TreeSnapshot {
    pub count: u64,
    pub height: u8,
    pub unwritten: u64,
    pub root: NodeHash,
    pub seeds: Vec<Seed>,
    pub signature: Signature,
}

/// Outcome of §7.1 / §7.2 non-blocking loose-step admission.
#[allow(clippy::large_enum_variant)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub enum StepOutcome<R> {
    /// Sequence advanced contiguously to `new_count = k + 1`.
    Advanced {
        new_count: u64,
    },
    /// Contiguity, GGM seed consistency, or folded root check failed: tracker state is untouched,
    /// and the caller MUST admit the commit using the returned `SeedMode::Revealed` fallback proof (§7.2).
    Fallback(PeakProof<R>),
}

/// Active per-`(author, seq_id)` frontier tracker (`<= 64` blocks + 1 signature, ~3.8 KiB max) (§7, §10).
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

/// Fold a candidate `frontier[0..len]` + unwritten tail `[n, 2^height)` into the tree root.
#[verifier::spinoff_prover]
fn fold_frontier_root(
    frontier: &[FrontierBlock; 64],
    len: usize,
    n: u64,
    height: u8,
    unwritten: u64,
) -> (out: Option<NodeHash>)
    requires
        len <= 64,
        height < 64,
        (n as nat) + (unwritten as nat) == pow2(height as nat),
        forall|i: int| 0 <= i < len ==> peak_valid(frontier[i].peak),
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
    if fold_unwritten_tail(n, unwritten, &mut stack).is_err() {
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

    /// Number of active frontier blocks `cover(0, n)` (`<= 64`).
    pub fn frontier_len(&self) -> (out: usize)
        requires self.inv(),
        ensures out == self.len_spec(), out <= 64,
    {
        self.len
    }

    /// Read the `idx`-th active frontier block (`idx < self.frontier_len()`).
    pub fn frontier_block(&self, idx: usize) -> (out: FrontierBlock)
        requires self.inv(), idx < self.len_spec(),
    {
        self.frontier[idx]
    }

    /// Capture a single-signature [`TreeSnapshot`] covering `[0, self.count())` (returns `None`
    /// when `self.count() == 0`).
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
            signature: self.latest_sig,
        })
    }

    /// Non-blocking §7.1 / §7.2 loose-step admission.
    ///
    /// Preconditions: `own_proof` has ALREADY passed stateless §5 `verify_proof` with verified
    /// root `own_root` and is in canonical loose form, and the embedding has already verified
    /// S1–S3 causal checks (`causal_ok`) and resolved `adopted` digests.
    ///
    /// - Never blocks or errors on sequence gaps (`n != k - m`), seed mismatches, or root
    ///   disagreements: returns [`StepOutcome::Fallback`] leaving `self` completely unchanged
    ///   and yielding a verified `SeedMode::Revealed` standalone proof.
    /// - Performs ZERO extra Ed25519 verifications even when adopting `m >= 1` digests.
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
        self.latest_root = own_root;
        self.latest_sig = own_proof.signature;

        StepOutcome::Advanced { new_count: next_n }
    }

    /// §7.3 Advance `(n, frontier, latest)` from a verified `SeedMode::Prefix` fragment proof
    /// covering `[0, target_n)` (`self.n < target_n`) when `tail_digests` supplies all leaves
    /// `[self.n, target_n)` and `prefix_seeds` carries `cover(0, target_n)`.
    ///
    /// Returns `true` iff `self` was advanced to `target_n`; on `false`, `self` is unchanged.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(90)]
    pub fn advance_from_verified_peak(
        &mut self,
        verified: &VerifiedPeak,
        prefix_seeds: &[Seed],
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
        self.latest_root = verified.root;
        self.latest_sig = signature;
        true
    }
}

} // verus!
