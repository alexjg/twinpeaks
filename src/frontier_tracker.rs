//! The receiver without a leaf log ([`FrontierTracker`]), the layer underneath
//! [`Tracker`](crate::Tracker) (specification §7).
//!
//! A [`FrontierTracker`] follows one `(author, seq_id)` like a [`Tracker`](crate::Tracker), with
//! the same admission, fallback and catch-up rules (the [`tracker`](crate::tracker) module
//! describes them). It stores one Merkle root and seed per block of `peaks(n)` (at most 64),
//! plus the latest signed root and its [`Signature`], about 4 KiB in all, and none of the
//! digests it takes in.
//!
//! Use it only when the 32 bytes per commit that a `Tracker` keeps in memory matter, for example
//! on a host that follows many sequences at once, or when the host already records the order of
//! each sequence's commits. The caller then takes on three things:
//!
//! - Keeping the leaf log for each `(author, seq_id)`: on every
//!   [`StepOutcome::Advanced`], the step's adopted digests in order, then the commit's own digest;
//!   on every [`FrontierTracker::advance_from_proof`], the tail digests. The order cannot be
//!   recovered from the commit graph.
//! - Passing the commit's digest to [`FrontierTracker::admit_step`]. It need not be trusted: the
//!   tracker advances only if the digest rebuilds the verified root. Because the digest is passed
//!   separately, `admit_step` also accepts tokens for table-indexed proofs.
//! - Checking compacted proofs. [`FrontierTracker::full_proof`] takes the entries from the caller
//!   and checks only their count, so run its result through
//!   [`verify_proof`](crate::verify_proof) before discarding the proofs it replaces.
//!
//! There is no `resume`: after a restart, create a tracker with [`FrontierTracker::new`] and pass
//! a verified compacted proof and the whole stored log to
//! [`FrontierTracker::advance_from_proof`]. [`FrontierTracker::full_proof`] is
//! [`FrontierTracker::snapshot`], which exports a [`TreeSnapshot`] with the prefix seeds, the pad
//! and the latest signature, followed by [`PeakProof::full_tree`]; a caller that stores snapshots
//! can take those two steps itself. The crate-level guide has a section on this layer
//! ("Advanced: memory-constrained hosts").
//!
//! # Examples
//!
//! ```
//! use ed25519_dalek::{Signer, SigningKey};
//! use twinpeaks::{
//!     Digest, Domain, FrontierTracker, FrontierWriter, IdentityResolver, PeakProof, PublicKey,
//!     RootSeed, Signature, StepOutcome, verify_proof,
//! };
//!
//! let sk = SigningKey::from_bytes(&[11u8; 32]);
//! let author = PublicKey(sk.verifying_key().to_bytes());
//! let domain = Domain::from_context(b"tracker-demo");
//! let mut writer = FrontierWriter::new(domain, author, RootSeed::from_bytes([4u8; 16]));
//! let mut tracker = FrontierTracker::new(domain, author, writer.seq_id());
//!
//! // The caller's leaf log.
//! let digests = [Digest([1; 32]), Digest([2; 32]), Digest([3; 32])];
//! for &d in &digests {
//!     let step = writer
//!         .step(&[], d, |msg| Signature(sk.sign(msg).to_bytes()))
//!         .unwrap();
//!     // The tracker accepts only a token produced by verify_proof, and takes the digest too.
//!     let verified = verify_proof(&domain, &step.own_proof, &IdentityResolver).unwrap();
//!     match tracker.admit_step(&verified, d, &[], &step.extra_seeds).unwrap() {
//!         StepOutcome::Advanced { new_len } => assert!(new_len >= 1),
//!         StepOutcome::Fallback { .. } => unreachable!("contiguous steps advance"),
//!     }
//! }
//!
//! // Compact all 3 commits (not a power of two) into one proof with no hashes. `full_proof` does
//! // not check the digests it is given, so verify the result.
//! let full = tracker.full_proof(digests.to_vec()).unwrap();
//! assert!(full.hashes.is_empty());
//! let verified_full = verify_proof(&domain, &full, &IdentityResolver).unwrap();
//!
//! // The same proof in two steps, for a caller that stores the snapshot.
//! let snap = tracker.snapshot().unwrap();
//! assert_eq!(verified_full.root(), snap.root);
//! let from_snapshot = PeakProof::full_tree(
//!     author,
//!     writer.seq_id(),
//!     snap.len,
//!     snap.seeds,
//!     snap.pad,
//!     digests.to_vec(),
//!     snap.signature,
//! )
//! .unwrap();
//! assert_eq!(from_snapshot, full);
//!
//! // After a restart, a fresh tracker catches up from the compacted proof and the log.
//! let mut peer = FrontierTracker::new(domain, author, writer.seq_id());
//! assert_eq!(peer.advance_from_proof(&verified_full, &digests), Ok(3));
//! assert_eq!(peer.snapshot(), tracker.snapshot());
//! ```
#[cfg(verus_keep_ghost)]
use crate::block::spec_cover;
use crate::block::{Block, Blocks, peaks};
#[cfg(verus_keep_ghost)]
use crate::block::{
    MAX_LEAVES, block_end_excl, block_subset, block_valid, peaks_extension, pow2, pow2_64_eq,
    pow2_pos, pow2_u64_shift, spec_cover_valid_tiling, spec_peaks, spec_tree_height, valid_tiling,
};
#[cfg(verus_keep_ghost)]
use crate::domain::spec_hash_sign;
use crate::domain::{Domain, hash_leaf};
#[cfg(verus_keep_ghost)]
use crate::frontier_writer::verus_proofs::{lemma_ext_split, spec_ext_split, spec_root_seeds};
#[cfg(verus_keep_ghost)]
use crate::ggm::spec_derive_subseed;
use crate::ggm::{SpineCache, derive_subseed};
use crate::merkle::MerkleStack;
#[cfg(verus_keep_ghost)]
use crate::merkle::verus_proofs::{spec_node_hash, spec_proj};
#[cfg(verus_keep_ghost)]
use crate::merkle::{
    lemma_push_aligned, lemma_stack_single, spec_feed_blocks, spec_feed_blocks_append,
    spec_push_and_merge, spec_push_and_merge_ok, stack_span, strict_height_stack,
};
use crate::proof::{PeakProof, SeedMode, tree_leaf_span};
#[cfg(verus_keep_ghost)]
use crate::proof::{spec_is_full_tree, spec_is_loose_form, spec_leaf_span, spec_tree_bounds};
#[cfg(verus_keep_ghost)]
use crate::slice::verus_proofs::{lemma_filter_empty, lemma_filter_push, spec_hidden_frames};
#[cfg(verus_keep_ghost)]
use crate::spec::spec_unwritten_blocks;
#[cfg(verus_keep_ghost)]
use crate::spec::{abstract_peak_proof, spec_verify_proof};
#[cfg(verus_keep_ghost)]
use crate::trusted::ed25519_boundary::{valid_public_key, valid_signature};
use crate::types::{Digest, Error, NodeHash, PublicKey, Seed, SequenceId, Signature};
use crate::verify::{Verified, fold_unwritten_tail};
use alloc::vec::Vec;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use verus_proofs::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/frontier_tracker.rs"]
pub mod verus_proofs;

verus! {

/// One active dyadic block in a [`FrontierTracker`]'s verified prefix `peaks(n)`.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
struct FrontierBlock {
    /// Aligned dyadic leaf interval `[start, start + 2^height)` covered by this frontier entry.
    block: Block,
    /// Verified Merkle subtree root hash of `block`.
    root: NodeHash,
    /// Verified 16-octet GGM subtree seed covering `block`.
    seed: Seed,
}

/// Self-contained prefix state, under one signature, exported by [`FrontierTracker::snapshot`]
/// (and [`Tracker::snapshot`](crate::Tracker::snapshot)).
///
/// Combine it with the `len` leaf entries via [`PeakProof::full_tree`] to construct the
/// full-tree proof ([`SeedMode::Prefix`], no hashes) over `[0, len)`, as
/// [`FrontierTracker::full_proof`] does. A snapshot from a tracker always describes the minimal
/// tree for `len` (every verified proof has the minimal height for its span), so that call fails
/// only if the entry count is wrong.
#[derive(PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug))]
pub struct TreeSnapshot {
    /// Number of contiguous verified leaves `n` (`1 <= len <= 2^63`).
    pub len: u64,
    /// Minimal binary tree height `ceil_log2(len)`.
    pub height: u8,
    /// Trailing unwritten leaf count `2^height - len`.
    pub unwritten: u64,
    /// Verified Merkle root of the height-`height` tree.
    pub root: NodeHash,
    /// The prefix seeds: one 16-octet GGM seed per block of `peaks(len)` (`popcount(len)` in
    /// all), covering `[0, len)`.
    pub seeds: Vec<Seed>,
    /// The pad of the signed tree (`Some` iff `unwritten > 0`).
    pub pad: Option<Seed>,
    /// The Ed25519 signature authenticating `(root, seq_id, height)` under the tracker's domain.
    pub signature: Signature,
}

/// Result of [`Tracker::admit_step`](crate::Tracker::admit_step) and
/// [`FrontierTracker::admit_step`].
#[allow(clippy::large_enum_variant)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub enum StepOutcome<R> {
    /// The step was contiguous and seed-consistent; the tracker advanced to `new_len = k + 1`.
    Advanced {
        /// Updated contiguous verified leaf count `k + 1` in the tracker.
        new_len: u64,
    },
    /// The step could not advance the frontier: the tracker was left untouched, and the caller
    /// should keep `proof` instead, the fallback form of the commit's loose proof (a standalone
    /// [`SeedMode::Revealed`] proof for the commit). `reason` says why, and so whether the same
    /// step can be admitted later. Verus proves that `proof` verifies under the step's domain with
    /// the step's root wherever the step's loose proof does.
    Fallback {
        /// The fallback form of the step's loose proof.
        proof: PeakProof<R>,
        /// Why the step did not advance the tracker.
        reason: FallbackReason,
    },
}

/// Why [`FrontierTracker::admit_step`] (or [`Tracker::admit_step`](crate::Tracker::admit_step))
/// returned [`StepOutcome::Fallback`].
///
/// A loose step at leaf `k` with `adopted.len() == a` is contiguous for a tracker of length
/// `k - a`: it attaches exactly where the tracked sequence ends. The reason compares that length
/// with the tracker's, so it is only as accurate as the `adopted` slice passed with the step.
/// [`Tracker::admit_step`](crate::Tracker::admit_step) says what to do in each case.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub enum FallbackReason {
    /// The step is ahead of the tracker (a gap): it extends a prefix of `needs_len` leaves, and
    /// the tracker has fewer. Once the tracker's length is `needs_len`, the same call is
    /// contiguous and can be retried.
    Gap {
        /// The tracker length at which the step is contiguous: `k - adopted.len()`.
        needs_len: u64,
    },
    /// The step attaches before the tracker's current length: the tracker has already moved
    /// past where it would attach, so this call will never advance it.
    Stale,
    /// The step is contiguous but does not fit: its seeds or root disagree with the tracked
    /// state, or `adopted` / `extra_seeds` are not the ones the step was made with. Also returned
    /// when `adopted` has more digests than the step's leaf index `k`, so that no tracker length
    /// makes the step contiguous.
    Mismatch,
}

/// Per-`(author, seq_id)` receiver state tracking the verified prefix `[0, n)` in about 4 KiB,
/// without a leaf log.
///
/// Stores a Merkle root and GGM seed for each of the `popcount(n)` (`<= 64`) blocks of
/// `peaks(n)`, plus the latest tree root, pad, and signature, and no digests
/// ([`Tracker`](crate::Tracker) adds them; see the
/// [module documentation](crate::frontier_tracker)).
#[cfg_attr(not(verus_keep_ghost), derive(Clone))]
pub struct FrontierTracker {
    domain: Domain,
    author: PublicKey,
    seq_id: SequenceId,
    state: TrackerState,
}

/// The tracked prefix of a [`FrontierTracker`], replaced as a whole when the tracker advances.
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
struct TrackerState {
    n: u64,
    frontier: [FrontierBlock; 64],
    len: usize,
    latest_height: u8,
    latest_unwritten: u64,
    latest_pad: Option<Seed>,
    latest_root: NodeHash,
    latest_sig: Signature,
    /// The digests of the leaves `[0, n)`, in order (verification only; absent from the Cargo
    /// build).
    #[cfg(verus_keep_ghost)]
    history: Ghost<Seq<Digest>>,
}

/// The tracker's history invariant: `st.history` holds the `n` digests tracked so far; when
/// `n > 0`, the stored roots are the node hashes of the blocks of `peaks(n)` over the tracked tree
/// (`st.history` salted from the stored seeds, then the stored padding), the stored root is the
/// root of that tree, and the stored signature is a valid signature by `author` over it.
#[verifier::opaque]
spec fn state_hist_ok(domain: Domain, author: PublicKey, seq_id: SequenceId, st: TrackerState) -> bool {
    let n = st.n as nat;
    let seeds = Seq::new(st.len as nat, |i: int| st.frontier[i].seed);
    let tf = spec_tracked_fold(seq_id, seeds, st.history@, st.latest_pad, st.latest_unwritten as nat);
    &&& st.history@.len() == n
    &&& n > 0 ==> {
        &&& forall|j: int| 0 <= j < st.len ==> st.frontier[j].root == spec_node_hash(tf, #[trigger] spec_peaks(n)[j])
        &&& st.latest_root == spec_node_hash(tf, Block { height: st.latest_height, start: 0 })
        &&& valid_public_key(author.0)
        &&& valid_signature(author.0, spec_hash_sign(domain, st.latest_root, seq_id, st.latest_height)@, st.latest_sig.0)
    }
}

fn zero_frontier_block() -> (out: FrontierBlock) {
    FrontierBlock {
        block: Block { height: 0, start: 0 },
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

pub(crate) fn bytes_eq<const N: usize>(a: &[u8; N], b: &[u8; N]) -> (out: bool)
    ensures out == (a@ == b@),
{
    let mut i: usize = 0;
    while i < N
        invariant
            i <= N,
            forall|j: int| 0 <= j < i ==> a[j] == b[j],
        decreases N - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    assert(a@ =~= b@);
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

/// The `(height, root)` frames of `frontier[0..len]`.
spec fn spec_frontier_proj(frontier: [FrontierBlock; 64], len: nat) -> Seq<(u8, NodeHash)> {
    Seq::new(len, |i: int| (frontier[i].block.height, frontier[i].root))
}

/// The blocks of `frontier[0..len]`.
spec fn spec_frontier_blocks(frontier: [FrontierBlock; 64], len: nat) -> Seq<Block> {
    Seq::new(len, |i: int| frontier[i].block)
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
        forall|i: int| 0 <= i < len ==> block_valid(frontier[i].block),
    ensures
        out is Some ==> (pad is Some <==> unwritten > 0),
        out matches Some(r) ==> spec_feed_blocks(
            Seq::empty(),
            spec_frontier_proj(*frontier, len as nat) + spec_unwritten_blocks(pad, spec_cover(n as nat, unwritten as nat)),
        ) == seq![(height, r)],
        valid_tiling(0, n as nat, spec_frontier_blocks(*frontier, len as nat)) && (pad is Some <==> unwritten > 0)
            ==> out is Some,
{
    // `tiled`: the frontier tiles `[0, n)`, so every push and the final fold succeed.
    let ghost tiled = valid_tiling(0, n as nat, spec_frontier_blocks(*frontier, len as nat))
        && (pad is Some <==> unwritten > 0);
    proof {
        pow2_u64_shift(height);
        pow2_64_eq();
        crate::block::pow2_mono(height as nat, 63);
        assert(spec_frontier_blocks(*frontier, len as nat).skip(0) =~= spec_frontier_blocks(*frontier, len as nat));
    }
    let mut stack = MerkleStack::new();
    let mut i: usize = 0;
    while i < len
        invariant
            i <= len,
            len <= 64,
            stack.valid(),
            forall|j: int| 0 <= j < len ==> block_valid(frontier[j].block),
            stack.view() == spec_feed_blocks(Seq::empty(), spec_frontier_proj(*frontier, i as nat)),
            (n as nat) <= pow2(63),
            tiled == (valid_tiling(0, n as nat, spec_frontier_blocks(*frontier, len as nat))
                && (pad is Some <==> unwritten > 0)),
            tiled ==> strict_height_stack(stack.view()) && stack_span(stack.view()) <= n as nat
                && valid_tiling(stack_span(stack.view()), (n - stack_span(stack.view())) as nat,
                    spec_frontier_blocks(*frontier, len as nat).skip(i as int)),
        decreases len - i,
    {
        proof {
            if tiled {
                let bs = spec_frontier_blocks(*frontier, len as nat);
                assert(bs.skip(i as int)[0] == frontier[i as int].block);
                assert(bs.skip(i as int).skip(1) =~= bs.skip(i + 1));
                lemma_push_aligned(stack.view(), frontier[i as int].block.height, frontier[i as int].root);
            }
        }
        if stack.push_and_merge(frontier[i].block.height, frontier[i].root).is_err() {
            return None;
        }
        proof {
            let x = (frontier[i as int].block.height, frontier[i as int].root);
            assert(spec_frontier_proj(*frontier, (i + 1) as nat) =~= spec_frontier_proj(*frontier, i as nat).push(x));
            lemma_feed_push(Seq::empty(), spec_frontier_proj(*frontier, i as nat), x);
        }
        i += 1;
    }
    let ghost before = stack.view();
    if fold_unwritten_tail(n, unwritten, pad, &mut stack).is_err() {
        return None;
    }
    proof {
        spec_feed_blocks_append(
            Seq::empty(),
            spec_frontier_proj(*frontier, len as nat),
            spec_unwritten_blocks(pad, spec_cover(n as nat, unwritten as nat)),
        );
        if tiled {
            lemma_stack_single(stack.view(), height as nat);
        }
    }
    stack.finish(height)
}

/// The [`StepOutcome::Fallback`] result with `reason` for a loose step that cannot advance the
/// tracker (`Err(Error::NotLooseStep)` if the proof is not in loose form).
fn fallback<R: Copy>(proof: &PeakProof<R>, reason: FallbackReason) -> (out: Result<StepOutcome<R>, Error>)
    ensures
        spec_is_loose_form(proof) ==> match out {
            Ok(StepOutcome::Fallback { proof: fb, reason: r }) => {
                &&& r == reason
                &&& fb.seed_mode == SeedMode::Revealed
                &&& fb.author == proof.author
                &&& fb.seq_id == proof.seq_id
                &&& fb.entries@ == proof.entries@
                &&& fb.signature == proof.signature
                &&& forall|domain: Domain, digests: Seq<Digest>|
                    #[trigger] spec_verify_proof(domain, abstract_peak_proof(proof, digests)) is Some
                    ==> spec_verify_proof(domain, abstract_peak_proof(&fb, digests))
                        == spec_verify_proof(domain, abstract_peak_proof(proof, digests))
            }
            _ => false,
        },
        !spec_is_loose_form(proof) ==> (out is Err && out->Err_0 == Error::NotLooseStep),
{
    match proof.convert_loose_to_fallback() {
        Some(fb) => Ok(StepOutcome::Fallback { proof: fb, reason }),
        None => Err(Error::NotLooseStep),
    }
}

/// A stack of strictly decreasing heights spanning `span` leaves (opaque, to keep the leaf loop of
/// [`FrontierTracker::step_block_root`] small).
#[verifier::opaque]
spec fn leaf_stack_ok(stack: Seq<(u8, NodeHash)>, span: nat) -> bool {
    strict_height_stack(stack) && stack_span(stack) == span
}

/// Pushing the leaf at `i` onto a stack spanning the leaves `[lo, i)` of a block `[lo, hi)`
/// succeeds and spans `[lo, i + 1)`.
proof fn lemma_leaf_push(stack: Seq<(u8, NodeHash)>, x: NodeHash, lo: nat, i: nat, hi: nat)
    requires
        leaf_stack_ok(stack, (i - lo) as nat),
        lo <= i < hi,
        hi - lo <= pow2(63),
    ensures
        spec_push_and_merge_ok(stack, 0),
        leaf_stack_ok(spec_push_and_merge(stack, 0, x), (i + 1 - lo) as nat),
{
    reveal(leaf_stack_ok);
    assert(pow2(0) == 1);
    lemma_push_aligned(stack, 0, x);
}

/// A stack spanning a whole block of height `h` is a single entry of height `h`.
proof fn lemma_leaf_finish(stack: Seq<(u8, NodeHash)>, h: nat)
    requires
        leaf_stack_ok(stack, pow2(h)),
    ensures
        stack.len() == 1,
        stack[0].0 as nat == h,
{
    reveal(leaf_stack_ok);
    lemma_stack_single(stack, h);
}

/// The hypotheses of the completeness clause of [`FrontierTracker::admit_step`] for the tracker
/// `t` and a step verified under `domain` with root `root` (opaque, to keep the body's contexts
/// small; the clause itself states them in full).
#[verifier::opaque]
spec fn admit_hyp<R>(
    t: FrontierTracker,
    domain: Domain,
    p: PeakProof<R>,
    root: NodeHash,
    own_digest: Digest,
    adopted: Seq<Digest>,
    extra: Seq<Seed>,
) -> bool {
    let n = t.len_spec() as nat;
    let m = n + adopted.len() + 1;
    let fs = spec_step_seeds(n, m, t.seeds_spec(), extra, p.seeds@[0]);
    &&& t.accepts_spec(domain, p.author, p.seq_id)
    &&& spec_is_loose_form(&p)
    &&& m == spec_leaf_span(p.height, p.unwritten)
    &&& (spec_step_seeds_ok(t.seq_id_spec(), n, t.seeds_spec(), m, extra, p.seeds@[0])
        || exists|kr: Seed| t.seeds_from(kr) && extra.push(p.seeds@[0])
            == spec_root_seeds(t.seq_id_spec(), kr, m).skip(spec_ext_split(n, m)))
    &&& (spec_extension_accepted(domain, &p, root, n, t.roots_spec(), adopted.push(own_digest), fs)
        || exists|kr: Seed| t.seeds_from(kr) && spec_extension_accepted(domain, &p, root, n,
            spec_hist_roots(t.seq_id_spec(), kr, t.history_spec()), adopted.push(own_digest), fs))
}

impl FrontierTracker {
    /// Invariant established by [`FrontierTracker::new`] and preserved because the fields are
    /// private.
    #[verifier::type_invariant]
    closed spec fn inv(self) -> bool {
        &&& self.state.len <= 64
        &&& self.state.n <= MAX_LEAVES
        &&& (self.state.n > 0 ==> (
            spec_tree_bounds(self.state.latest_height, self.state.latest_unwritten)
            && self.state.n as nat == spec_leaf_span(self.state.latest_height, self.state.latest_unwritten)
            && self.state.latest_height as nat == spec_tree_height(self.state.n as nat)
            && (self.state.latest_pad is Some <==> self.state.latest_unwritten > 0)
        ))
        &&& self.state.len as nat == spec_peaks(self.state.n as nat).len()
        &&& forall|i: int| 0 <= i < self.state.len ==> self.state.frontier[i].block == spec_peaks(self.state.n as nat)[i]
        &&& forall|i: int| 0 <= i < self.state.len ==> block_valid(self.state.frontier[i].block)
        &&& state_hist_ok(self.domain, self.author, self.seq_id, self.state)
    }

    pub closed spec fn len_spec(&self) -> u64 {
        self.state.n
    }

    pub closed spec fn frontier_len_spec(&self) -> usize {
        self.state.len
    }

    /// The tracked root (meaningful when `len_spec() > 0`).
    pub closed spec fn root_spec(&self) -> NodeHash {
        self.state.latest_root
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

    /// The stored prefix seeds, one per frontier block, tallest first.
    pub closed spec fn seeds_spec(&self) -> Seq<Seed> {
        Seq::new(self.state.len as nat, |i: int| self.state.frontier[i].seed)
    }

    /// The stored seeds are those a writer with root seed `kr` derives for the blocks of
    /// `peaks(len())` (true of an empty tracker for every `kr`). A tracker that has advanced only
    /// over steps and proofs whose seeds come from `kr` keeps this property.
    pub open spec fn seeds_from(&self, kr: Seed) -> bool {
        self.seeds_spec() == spec_root_seeds(self.seq_id_spec(), kr, self.len_spec() as nat)
    }

    /// The digests of the leaves `[0, len())` tracked so far, in order: the own and adopted
    /// digests of every admitted step and the tail digests of every advance.
    pub closed spec fn history_spec(&self) -> Seq<Digest> {
        self.state.history@
    }

    /// The tracked history has one digest per tracked leaf.
    pub proof fn lemma_history_len(tracked &self)
        ensures self.history_spec().len() == self.len_spec() as nat,
    {
        use_type_invariant(self);
        reveal(state_hist_ok);
    }

    /// The stored Merkle roots, one per frontier block, tallest first.
    pub closed spec fn roots_spec(&self) -> Seq<NodeHash> {
        Seq::new(self.state.len as nat, |i: int| self.state.frontier[i].root)
    }

    /// The stored frontier blocks `peaks(len())`, each with its stored root.
    closed spec fn old_frames_spec(&self) -> Seq<(Block, NodeHash)> {
        spec_hidden_frames(spec_peaks(self.state.n as nat), self.roots_spec())
    }

    /// The pad of the latest signed tree (meaningful when `len_spec() > 0`).
    pub closed spec fn pad_spec(&self) -> Option<Seed> {
        self.state.latest_pad
    }

    /// The latest root signature (meaningful when `len_spec() > 0`).
    pub closed spec fn signature_spec(&self) -> Signature {
        self.state.latest_sig
    }

    /// Whether a token verified under `domain` for `(author, seq_id)` belongs to this tracker.
    pub closed spec fn accepts_spec(&self, domain: Domain, author: PublicKey, seq_id: SequenceId) -> bool {
        &&& self.domain == domain
        &&& self.author == author
        &&& self.seq_id == seq_id
    }

    /// [`FrontierTracker::accepts_spec`] is agreement with the tracker's domain, author and
    /// sequence ID.
    pub proof fn lemma_accepts(&self, domain: Domain, author: PublicKey, seq_id: SequenceId)
        ensures
            self.accepts_spec(domain, author, seq_id) == (self.domain_spec() == domain
                && self.author_spec() == author && self.seq_id_spec() == seq_id),
    {
    }

    /// Create an empty tracker at `n = 0` for `(domain, author, seq_id)`.
    pub fn new(domain: Domain, author: PublicKey, seq_id: SequenceId) -> (out: Self)
        ensures
            out.len_spec() == 0,
            out.frontier_len_spec() == 0,
            out.history_spec() == Seq::<Digest>::empty(),
            out.domain_spec() == domain,
            out.author_spec() == author,
            out.seq_id_spec() == seq_id,
            out.accepts_spec(domain, author, seq_id),
            forall|kr: Seed| #[trigger] out.seeds_from(kr),
    {
        proof {
            reveal(state_hist_ok);
            assert(spec_peaks(0) =~= Seq::<Block>::empty());
        }
        let out = Self {
            domain,
            author,
            seq_id,
            state: TrackerState {
                n: 0,
                frontier: [zero_frontier_block(); 64],
                len: 0,
                latest_height: 0,
                latest_unwritten: 0,
                latest_pad: None,
                latest_root: NodeHash([0u8; 32]),
                latest_sig: Signature([0u8; 64]),
                #[cfg(verus_keep_ghost)]
                history: Ghost(Seq::empty()),
            },
        };
        proof {
            assert forall|kr: Seed| #[trigger] out.seeds_from(kr) by {
                assert(out.seeds_spec() =~= spec_root_seeds(seq_id, kr, 0));
            }
        }
        out
    }

    /// Application domain bound to this tracker.
    pub fn domain(&self) -> (out: Domain)
        ensures out == self.domain_spec(),
    {
        self.domain
    }

    /// Author's Ed25519 [`PublicKey`] bound to this tracker.
    pub fn author(&self) -> (out: PublicKey)
        ensures out == self.author_spec(),
    {
        self.author
    }

    /// [`SequenceId`] of the writer sequence this tracker follows.
    pub fn seq_id(&self) -> (out: SequenceId)
        ensures out == self.seq_id_spec(),
    {
        self.seq_id
    }

    /// Contiguous verified leaf count `n`.
    pub fn len(&self) -> (out: u64)
        ensures out == self.len_spec(),
    {
        self.state.n
    }

    /// Return `true` iff no leaf has been verified yet (`n == 0`).
    pub fn is_empty(&self) -> (out: bool)
        ensures out == (self.len_spec() == 0),
    {
        self.state.n == 0
    }

    /// Export a single-signature [`TreeSnapshot`] covering `[0, self.len())`, or `None` when
    /// `self.len() == 0`.
    pub fn snapshot(&self) -> (out: Option<TreeSnapshot>)
        ensures
            match out {
                Some(snap) => {
                    &&& self.len_spec() > 0
                    &&& snap.len == self.len_spec()
                    &&& spec_tree_bounds(snap.height, snap.unwritten)
                    &&& snap.len as nat == spec_leaf_span(snap.height, snap.unwritten)
                    &&& snap.height as nat == spec_tree_height(snap.len as nat)
                    &&& snap.seeds@.len() == self.frontier_len_spec()
                    &&& snap.seeds@.len() == spec_peaks(snap.len as nat).len()
                    &&& snap.seeds@ == self.seeds_spec()
                    &&& (snap.pad is Some <==> snap.unwritten > 0)
                    &&& snap.pad == self.pad_spec()
                    &&& snap.signature == self.signature_spec()
                    &&& snap.root == self.root_spec()
                }
                None => self.len_spec() == 0,
            },
    {
        proof { use_type_invariant(self); }
        if self.state.n == 0 {
            return None;
        }
        let mut seeds: Vec<Seed> = Vec::with_capacity(self.state.len);
        let mut i: usize = 0;
        while i < self.state.len
            invariant
                i <= self.state.len,
                self.state.len <= 64,
                seeds@.len() == i,
                forall|j: int| 0 <= j < i ==> seeds@[j] == self.state.frontier[j].seed,
            decreases self.state.len - i,
        {
            seeds.push(self.state.frontier[i].seed);
            i += 1;
        }
        proof { assert(seeds@ =~= self.seeds_spec()); }
        Some(TreeSnapshot {
            len: self.state.n,
            height: self.state.latest_height,
            unwritten: self.state.latest_unwritten,
            root: self.state.latest_root,
            seeds,
            pad: self.state.latest_pad,
            signature: self.state.latest_sig,
        })
    }

    /// Build the full-tree proof ([`SeedMode::Prefix`], no hashes) over all `self.len()` tracked
    /// leaves, signed by the latest admitted signature.
    ///
    /// `entries` is the full ordered list of leaf entries `[0, self.len())`: the digests (or
    /// table keys `R`) of every leaf of the sequence, own and adopted. The tracker does not store
    /// them, so the caller supplies them.
    ///
    /// This is exactly [`FrontierTracker::snapshot`] followed by [`PeakProof::full_tree`] with the
    /// tracker's author, sequence ID, seeds, pad and signature. Like `full_tree`, it checks only
    /// the shape of the inputs, not that `entries` are the leaves that were signed. Run the
    /// result through [`verify_proof`](crate::verify_proof) before discarding the proofs it
    /// replaces. [`Tracker::full_proof`](crate::Tracker::full_proof) keeps the entries itself and
    /// needs no such check.
    ///
    /// Verus proves that the specification (§5) accepts the result with the tracked root when
    /// `entries` are the digests the tracker took in, in order: the adopted and own digests of
    /// every admitted step and the tail digests of every advance. As `verify_proof` accepts
    /// everything the specification accepts, it then returns `Ok` for the result when `entries`
    /// resolve to those digests. The same holds for a [`TreeSnapshot`] passed to
    /// [`PeakProof::full_tree`] with those entries, which is what this function does.
    ///
    /// # Errors
    ///
    /// - [`Error::EmptySequence`] if `self.len() == 0`.
    /// - [`Error::InvalidEntries`] if `entries.len() != self.len()`.
    ///
    /// No other error is possible: a non-empty tracker always holds the minimal tree height for
    /// `self.len()`, `popcount(self.len())` seeds and a pad exactly when that tree has padding,
    /// which is what `full_tree` checks.
    pub fn full_proof<R>(&self, entries: Vec<R>) -> (out: Result<PeakProof<R>, Error>)
        ensures
            (out == Err::<PeakProof<R>, Error>(Error::EmptySequence)) <==> self.len_spec() == 0,
            (out == Err::<PeakProof<R>, Error>(Error::InvalidEntries)) <==> (self.len_spec() > 0
                && entries@.len() != self.len_spec() as nat),
            match out {
                Ok(p) => {
                    &&& self.len_spec() > 0
                    &&& spec_is_full_tree(&p, self.len_spec())
                    &&& p.author == self.author_spec()
                    &&& p.seq_id == self.seq_id_spec()
                    &&& p.seeds@ == self.seeds_spec()
                    &&& p.pad == self.pad_spec()
                    &&& p.entries@ == entries@
                    &&& p.signature == self.signature_spec()
                    &&& spec_verify_proof(self.domain_spec(), abstract_peak_proof(&p, self.history_spec()))
                        == Some(self.root_spec())
                }
                Err(e) => e == Error::EmptySequence || e == Error::InvalidEntries,
            },
    {
        proof { use_type_invariant(self); }
        let snap = match self.snapshot() {
            Some(snap) => snap,
            None => return Err(Error::EmptySequence),
        };
        let out = PeakProof::full_tree(
            self.author,
            self.seq_id,
            snap.len,
            snap.seeds,
            snap.pad,
            entries,
            snap.signature,
        );
        proof {
            if out is Ok {
                self.lemma_full_output(out->Ok_0);
            }
        }
        out
    }

    /// The full-tree proof [`FrontierTracker::full_proof`] returns is accepted by the
    /// specification with the tracked root when its entries are the tracked history.
    proof fn lemma_full_output<R>(self, p: PeakProof<R>)
        requires
            self.inv(),
            self.state.n > 0,
            spec_is_full_tree(&p, self.state.n),
            p.author == self.author,
            p.seq_id == self.seq_id,
            p.seeds@ == self.seeds_spec(),
            p.pad == self.state.latest_pad,
            p.signature == self.state.latest_sig,
        ensures
            spec_verify_proof(self.domain, abstract_peak_proof(&p, self.state.history@)) == Some(self.state.latest_root),
    {
        reveal(state_hist_ok);
        pow2_64_eq();
        crate::block::pow2_u64_shift(63);
        assert(p.unwritten == self.state.latest_unwritten);
        assert(p.height == self.state.latest_height);
        assert(Seq::new(self.state.len as nat, |i: int| self.state.frontier[i].seed) == self.seeds_spec());
        lemma_tracked_full_accepted(self.domain, &p, self.seeds_spec(), self.state.history@);
    }

    /// Whether a token for `(domain, author, seq_id)` belongs to this tracker.
    fn same_sequence(&self, domain: &Domain, author: &PublicKey, seq_id: &SequenceId) -> (out: bool)
        ensures
            out == self.accepts_spec(*domain, *author, *seq_id),
    {
        let ok = bytes_eq(&self.domain.0, &domain.0) && bytes_eq(&self.author.0, &author.0)
            && bytes_eq(&self.seq_id.0, &seq_id.0);
        proof {
            if self.domain.0@ == domain.0@ {
                assert(self.domain.0 =~= domain.0);
            }
            if self.author.0@ == author.0@ {
                assert(self.author.0 =~= author.0);
            }
            if self.seq_id.0@ == seq_id.0@ {
                assert(self.seq_id.0 =~= seq_id.0);
            }
        }
        ok
    }

    /// The history invariant holds for the state an advance commits: the new roots are the
    /// extension fold's node hashes, the new root is its root, and the signature is valid for it.
    proof fn lemma_commit(self, st: TrackerState, ds: Seq<Digest>, fs: Seq<Seed>, split: int)
        requires
            self.inv(),
            st.n as nat == self.state.n as nat + ds.len(),
            st.history@ == self.state.history@ + ds,
            st.len <= 64,
            st.len as nat == spec_peaks(st.n as nat).len(),
            fs.len() == spec_peaks(st.n as nat).len(),
            forall|j: int| 0 <= j < st.len ==> st.frontier[j].seed == fs[j]
                && st.frontier[j].root == spec_node_hash(
                    spec_ext_fold(self.seq_id, self.roots_spec(), self.state.n as nat, st.n as nat, fs, ds,
                        st.latest_pad, st.latest_unwritten),
                    #[trigger] spec_peaks(st.n as nat)[j],
                ),
            spec_ext_ready(self.roots_spec(), self.state.n as nat, st.n as nat, ds, st.latest_pad,
                st.latest_height, st.latest_unwritten, split),
            forall|j: int| 0 <= j < split ==> fs[j] == self.seeds_spec()[j],
            spec_inside_seeds_ok(self.seq_id, spec_peaks(self.state.n as nat), self.seeds_spec(),
                spec_peaks(st.n as nat)[split], fs[split], self.state.n as nat),
            st.latest_root == spec_node_hash(
                spec_ext_fold(self.seq_id, self.roots_spec(), self.state.n as nat, st.n as nat, fs, ds,
                    st.latest_pad, st.latest_unwritten),
                Block { height: st.latest_height, start: 0 },
            ),
            valid_public_key(self.author.0),
            valid_signature(self.author.0, spec_hash_sign(self.domain, st.latest_root, self.seq_id,
                st.latest_height)@, st.latest_sig.0),
        ensures
            state_hist_ok(self.domain, self.author, self.seq_id, st),
    {
        let new_seeds = Seq::new(st.len as nat, |i: int| st.frontier[i].seed);
        assert forall|j: int| 0 <= j < fs.len() implies new_seeds[j] == fs[j] by {
            let pj = spec_peaks(st.n as nat)[j];
            assert(st.frontier[j].seed == fs[j]);
        }
        assert(new_seeds =~= fs);
        reveal(state_hist_ok);
        let n = self.state.n as nat;
        let m = st.n as nat;
        let hist = self.state.history@;
        let s_old = self.seeds_spec();
        let roots = self.roots_spec();
        pow2_64_eq();
        if n > 0 {
            crate::block::pow2_mono(self.state.latest_height as nat, 63);
        }
        assert(n > 0 ==> forall|j: int| 0 <= j < spec_peaks(n).len()
            ==> roots[j] == spec_node_hash(
                spec_tracked_fold(self.seq_id, s_old, hist, self.state.latest_pad, self.state.latest_unwritten as nat),
                #[trigger] spec_peaks(n)[j]));
        lemma_tracker_hist_step(self.seq_id, hist, roots, n, m, ds, s_old, fs, self.state.latest_pad,
            self.state.latest_unwritten as nat, st.latest_pad, st.latest_height, st.latest_unwritten, split);
    }

    /// Under the hypotheses of [`FrontierTracker::advance_from_proof`]'s completeness clauses,
    /// the proof's seeds `p.seeds@` agree with the stored ones and the verified `root` is the root
    /// of the extension fold.
    proof fn lemma_advance_ready<R>(self, domain: Domain, p: PeakProof<R>, root: NodeHash, ds: Seq<Digest>, m: nat, split: int)
        requires
            self.inv(),
            p.seq_id == self.seq_id,
            p.seed_mode == SeedMode::Prefix,
            spec_ext_ready(self.roots_spec(), self.state.n as nat, m, ds, p.pad, p.height, p.unwritten, split),
            p.seeds@.len() == spec_peaks(m).len(),
            (self.state.n == 0 && spec_verify_proof(domain, abstract_peak_proof(&p, ds)) == Some(root))
                || ((spec_seeds_agree(self.seq_id, self.state.n as nat, self.seeds_spec(), m, p.seeds@)
                    || exists|kr: Seed| self.seeds_from(kr) && spec_prefix_seeds_from(&p, kr))
                && (spec_verify_proof(domain, abstract_peak_proof(&p, self.state.history@ + ds)) == Some(root)
                    || spec_extension_accepted(domain, &p, root, self.state.n as nat, self.roots_spec(), ds, p.seeds@))),
        ensures
            spec_seeds_agree(self.seq_id, self.state.n as nat, self.seeds_spec(), m, p.seeds@),
            root == spec_node_hash(
                spec_ext_fold(self.seq_id, self.roots_spec(), self.state.n as nat, m, p.seeds@, ds, p.pad, p.unwritten),
                Block { height: p.height, start: 0 },
            ),
    {
        reveal(state_hist_ok);
        let n = self.state.n as nat;
        let hist = self.state.history@;
        let s_old = self.seeds_spec();
        let roots = self.roots_spec();
        let fs = p.seeds@;
        pow2_64_eq();
        crate::block::pow2_mono(p.height as nat, 63);
        if n == 0 {
            lemma_seeds_agree_empty(self.seq_id, s_old, m, fs);
            assert(hist + ds =~= ds);
        } else if exists|kr: Seed| self.seeds_from(kr) && spec_prefix_seeds_from(&p, kr) {
            let kr = choose|kr: Seed| self.seeds_from(kr) && spec_prefix_seeds_from(&p, kr);
            lemma_root_seeds_agree(self.seq_id, kr, n, m);
        }
        if spec_extension_accepted(domain, &p, root, n, roots, ds, fs) {
            lemma_ext_accepted_root(domain, &p, root, roots, n, m, fs, ds, split);
        } else {
            lemma_full_digests_root(domain, &p, hist + ds, root);
            lemma_seeds_agree_split(self.seq_id, n, s_old, m, fs, split);
            if n > 0 {
                crate::block::pow2_mono(self.state.latest_height as nat, 63);
            }
            assert(n > 0 ==> forall|j: int| 0 <= j < spec_peaks(n).len()
                ==> roots[j] == spec_node_hash(
                    spec_tracked_fold(self.seq_id, s_old, hist, self.state.latest_pad, self.state.latest_unwritten as nat),
                    #[trigger] spec_peaks(n)[j]));
            lemma_tracker_hist_step(self.seq_id, hist, roots, n, m, ds, s_old, fs, self.state.latest_pad,
                self.state.latest_unwritten as nat, p.pad, p.height, p.unwritten, split);
        }
    }

    /// When the stored seeds derive from the root seed `kr`, the stored roots are the node hashes
    /// of the blocks of `peaks(len())` over the full tree of the tracked history salted from `kr`
    /// (the frontier roots of a writer with root seed `kr` that has written that history).
    pub proof fn lemma_roots_from(tracked &self, kr: Seed)
        requires
            self.seeds_from(kr),
        ensures
            self.roots_spec() == spec_hist_roots(self.seq_id_spec(), kr, self.history_spec()),
    {
        use_type_invariant(self);
        self.lemma_roots_hist(kr);
    }

    /// [`FrontierTracker::lemma_roots_from`] under the type invariant.
    proof fn lemma_roots_hist(self, kr: Seed)
        requires
            self.inv(),
            self.seeds_spec() == spec_root_seeds(self.seq_id, kr, self.state.n as nat),
        ensures
            self.roots_spec() == spec_hist_roots(self.seq_id, kr, self.state.history@),
    {
        reveal(state_hist_ok);
        let n = self.state.n as nat;
        let hist = self.state.history@;
        let q = spec_peaks(n);
        let hr = spec_hist_roots(self.seq_id, kr, hist);
        if n == 0 {
            assert(spec_peaks(0) =~= Seq::<Block>::empty());
        } else {
            pow2_64_eq();
            crate::block::pow2_mono(self.state.latest_height as nat, 63);
            spec_cover_valid_tiling(0, n as u64);
            crate::block::verus_proofs::valid_tiling_sorted(0, n, q);
            assert forall|j: int| 0 <= j < q.len() implies self.roots_spec()[j] == hr[j] by {
                assert(self.state.frontier[j].root == spec_node_hash(spec_tracked_fold(self.seq_id,
                    self.seeds_spec(), hist, self.state.latest_pad, self.state.latest_unwritten as nat), q[j]));
                lemma_tracked_hist_node(self.seq_id, kr, hist, self.state.latest_pad,
                    self.state.latest_unwritten as nat, q[j]);
            }
        }
        assert(self.roots_spec() =~= hr);
    }

    /// Under the hypotheses of [`FrontierTracker::admit_step`]'s completeness clause, the step's
    /// seeds pass the tracker's checks and the verified `root` is the root of the extension fold
    /// over the frontier seeds the step gives.
    proof fn lemma_step_ready<R>(
        self,
        domain: Domain,
        p: PeakProof<R>,
        root: NodeHash,
        ds: Seq<Digest>,
        extra: Seq<Seed>,
        m: nat,
        split: int,
    )
        requires
            self.inv(),
            p.seq_id == self.seq_id,
            spec_ext_ready(self.roots_spec(), self.state.n as nat, m, ds, p.pad, p.height, p.unwritten, split),
            split == spec_ext_split(self.state.n as nat, m),
            spec_step_seeds_ok(self.seq_id, self.state.n as nat, self.seeds_spec(), m, extra, p.seeds@[0])
                || exists|kr: Seed| self.seeds_from(kr) && extra.push(p.seeds@[0])
                    == spec_root_seeds(self.seq_id, kr, m).skip(spec_ext_split(self.state.n as nat, m)),
            spec_extension_accepted(domain, &p, root, self.state.n as nat, self.roots_spec(), ds,
                spec_step_seeds(self.state.n as nat, m, self.seeds_spec(), extra, p.seeds@[0]))
                || exists|kr: Seed| self.seeds_from(kr) && spec_extension_accepted(domain, &p, root,
                    self.state.n as nat, spec_hist_roots(self.seq_id, kr, self.state.history@), ds,
                    spec_step_seeds(self.state.n as nat, m, self.seeds_spec(), extra, p.seeds@[0])),
        ensures
            spec_step_seeds_ok(self.seq_id, self.state.n as nat, self.seeds_spec(), m, extra, p.seeds@[0]),
            root == spec_node_hash(
                spec_ext_fold(self.seq_id, self.roots_spec(), self.state.n as nat, m,
                    spec_step_seeds(self.state.n as nat, m, self.seeds_spec(), extra, p.seeds@[0]), ds, p.pad,
                    p.unwritten),
                Block { height: p.height, start: 0 },
            ),
    {
        let n = self.state.n as nat;
        let s_old = self.seeds_spec();
        let roots = self.roots_spec();
        let own = p.seeds@[0];
        let fs = spec_step_seeds(n, m, s_old, extra, own);
        pow2_64_eq();
        crate::block::pow2_mono(p.height as nat, 63);
        if !spec_step_seeds_ok(self.seq_id, n, s_old, m, extra, own) {
            let kr = choose|kr: Seed| self.seeds_from(kr) && extra.push(own)
                == spec_root_seeds(self.seq_id, kr, m).skip(spec_ext_split(n, m));
            lemma_root_seeds_step(self.seq_id, kr, n, m, extra, own);
        }
        if !spec_extension_accepted(domain, &p, root, n, roots, ds, fs) {
            let kr = choose|kr: Seed| self.seeds_from(kr) && spec_extension_accepted(domain, &p, root, n,
                spec_hist_roots(self.seq_id, kr, self.state.history@), ds, fs);
            self.lemma_roots_hist(kr);
        }
        assert(fs.len() == spec_peaks(m).len());
        lemma_ext_accepted_root(domain, &p, root, roots, n, m, fs, ds, split);
    }

    /// Step 4a of [`FrontierTracker::admit_step`] and [`FrontierTracker::advance_from_proof`]
    /// for a new frontier block `m_blk` with seed `s_blk`: check that the seed of every stored
    /// frontier block inside `[m_blk.start, n)` derives from `s_blk`, and push those blocks onto
    /// the empty `m_stack`. Returns `false` if a check or a push fails, which it does not when
    /// the stored seeds derive from `s_blk` and `m_blk` meets the stored frontier as a block of a
    /// longer frontier does ([`spec_straddle_geom`]): the stack then spans
    /// `[m_blk.start, max(m_blk.start, n))`.
    #[verifier::spinoff_prover]
    fn fold_stored_inside(&self, m_blk: Block, s_blk: Seed, m_stack: &mut MerkleStack) -> (ok: bool)
        requires
            block_valid(m_blk),
            old(m_stack).valid(),
            old(m_stack).view() == Seq::<(u8, NodeHash)>::empty(),
        ensures
            final(m_stack).valid(),
            ok ==> final(m_stack).view() == spec_feed_blocks(Seq::empty(), spec_proj(
                self.old_frames_spec().filter(spec_inside_pred(m_blk.start as nat, self.state.n as nat)),
            )),
            ok ==> spec_inside_seeds_ok(self.seq_id, spec_peaks(self.state.n as nat), self.seeds_spec(),
                m_blk, s_blk, self.state.n as nat),
            self.state.n == 0 ==> ok && final(m_stack).view() == old(m_stack).view(),
            spec_inside_ready(self.seq_id, spec_peaks(self.state.n as nat), self.seeds_spec(), m_blk, s_blk,
                self.state.n as nat) ==> ok && strict_height_stack(final(m_stack).view())
                    && m_blk.start as nat + stack_span(final(m_stack).view()) == spec_leaf_lo(m_blk, self.state.n as nat)
                    && spec_leaf_lo(m_blk, self.state.n as nat) <= block_end_excl(m_blk),
    {
        proof {
            use_type_invariant(self);
            lemma_inside_ready(self.seq_id, spec_peaks(self.state.n as nat), self.seeds_spec(), m_blk, s_blk,
                self.state.n as nat);
            if self.state.n == 0 {
                assert(spec_peaks(0) =~= Seq::<Block>::empty());
            }
        }
        let ghost old_f = self.old_frames_spec();
        let ghost pred = spec_inside_pred(m_blk.start as nat, self.state.n as nat);
        let ghost n = self.state.n as nat;
        let ghost q = spec_peaks(n);
        // `good`: the stored seeds derive from `s_blk` and the stored blocks inside `m_blk` are
        // `q[k0..]`, tiling `[m_blk.start, n)`, so every check and push succeeds.
        let ghost good = spec_inside_seeds_ok(self.seq_id, q, self.seeds_spec(), m_blk, s_blk, n)
            && spec_straddle_geom(q, n, m_blk);
        let ghost k0: int = if good && (m_blk.start as nat) < n {
            choose|k: int| 0 <= k < q.len() && (#[trigger] q[k]).start == m_blk.start
        } else {
            q.len() as int
        };
        proof {
            assert(old_f.take(0) =~= Seq::<(Block, NodeHash)>::empty());
            lemma_filter_empty(old_f.take(0), pred);
            assert(spec_proj(Seq::<(Block, NodeHash)>::empty()) =~= Seq::<(u8, NodeHash)>::empty());
            if good {
                lemma_inside_suffix(q, n, m_blk, k0);
            }
        }
        let mut si: usize = 0;
        while si < self.state.len
            invariant
                self.inv(),
                m_stack.valid(),
                block_valid(m_blk),
                si <= self.state.len,
                old_f == self.old_frames_spec(),
                old_f.len() == self.state.len,
                pred == spec_inside_pred(m_blk.start as nat, self.state.n as nat),
                n == self.state.n as nat,
                q == spec_peaks(n),
                m_stack.view() == spec_feed_blocks(Seq::empty(), spec_proj(old_f.take(si as int).filter(pred))),
                forall|j: int| 0 <= j < si && (#[trigger] spec_peaks(self.state.n as nat)[j]).start as nat >= m_blk.start as nat
                    && block_end_excl(spec_peaks(self.state.n as nat)[j]) <= self.state.n as nat
                    ==> self.state.frontier[j].seed == spec_derive_subseed(self.seq_id, m_blk.height as nat,
                        m_blk.start as nat, s_blk, spec_peaks(self.state.n as nat)[j].height as nat,
                        spec_peaks(self.state.n as nat)[j].start as nat),
                good == (spec_inside_seeds_ok(self.seq_id, q, self.seeds_spec(), m_blk, s_blk, n)
                    && spec_straddle_geom(q, n, m_blk)),
                good == spec_inside_ready(self.seq_id, q, self.seeds_spec(), m_blk, s_blk, n),
                good ==> spec_inside_suffix(q, n, m_blk, k0),
                good ==> strict_height_stack(m_stack.view()) && m_blk.start as nat + stack_span(m_stack.view())
                    == if si <= k0 { m_blk.start as nat } else { block_end_excl(q[si - 1]) },
            decreases self.state.len - si,
        {
            let entry = self.state.frontier[si];
            let ghost fed = old_f.take(si as int).filter(pred);
            proof {
                assert(old_f[si as int] == (entry.block, entry.root));
                assert(old_f.take(si + 1) =~= old_f.take(si as int).push(old_f[si as int]));
                lemma_filter_push(old_f.take(si as int), old_f[si as int], pred);
                if good {
                    assert(entry.block == q[si as int]);
                    assert(entry.seed == self.seeds_spec()[si as int]);
                }
            }
            if entry.block.start >= m_blk.start && entry.block.end_excl() <= self.state.n {
                proof {
                    if good {
                        lemma_inside_push(q, n, m_blk, k0, si as int, m_stack.view(), entry.root);
                    }
                }
                if entry.block.height > m_blk.height || !entry.block.is_subset_of(&m_blk) {
                    return false;
                }
                proof { pow2_64_eq(); }
                let expected_seed = derive_subseed(
                    &self.seq_id,
                    m_blk.height,
                    m_blk.start,
                    s_blk,
                    entry.block.height,
                    entry.block.start,
                );
                if !seeds_eq(&entry.seed, &expected_seed) {
                    return false;
                }
                proof { assert(entry.seed.0 =~= expected_seed.0); }
                if m_stack.push_and_merge(entry.block.height, entry.root).is_err() {
                    return false;
                }
                proof {
                    lemma_proj_push(fed, (entry.block, entry.root));
                    lemma_feed_push(Seq::empty(), spec_proj(fed), (entry.block.height, entry.root));
                }
            } else {
                proof {
                    if good {
                        assert(si < k0);
                    }
                }
            }
            si += 1;
        }
        proof {
            assert(old_f.take(self.state.len as int) =~= old_f);
            let ss = self.seeds_spec();
            assert forall|j: int| 0 <= j < q.len() && (#[trigger] q[j]).start as nat >= m_blk.start as nat
                && block_end_excl(q[j]) <= self.state.n as nat
                implies ss[j] == spec_derive_subseed(self.seq_id, m_blk.height as nat, m_blk.start as nat, s_blk,
                    q[j].height as nat, q[j].start as nat) by {
                assert(ss[j] == self.state.frontier[j].seed);
            }
            if good {
                lemma_inside_end(q, n, m_blk, k0);
            }
        }
        true
    }

    /// Steps 4a and 4b of [`FrontierTracker::admit_step`] for a new frontier block `m_blk` with
    /// seed `s_blk`: fold the stored frontier blocks inside it ([`Self::fold_stored_inside`]),
    /// then stream the leaves of `m_blk` from `max(m_blk.start, n)` (`adopted` at `[n, k)` and
    /// `own_digest` at `k`). Returns the root of `m_blk`, or `None` if the step must fall back,
    /// which it does not when the stored seeds inside `m_blk` derive from `s_blk`, `m_blk` meets
    /// the stored frontier as a block of a longer frontier does, and it ends by `k + 1`.
    #[verifier::spinoff_prover]
    fn step_block_root(
        &self,
        m_blk: Block,
        s_blk: Seed,
        k: u64,
        own_digest: Digest,
        adopted: &[Digest],
    ) -> (out: Option<NodeHash>)
        requires
            block_valid(m_blk),
            self.state.n as nat + adopted@.len() == k as nat,
            k < MAX_LEAVES,
        ensures
            out matches Some(r) ==> spec_feed_blocks(Seq::empty(), spec_proj(spec_block_fold(
                self.seq_id, self.old_frames_spec(), m_blk, s_blk, self.state.n as nat, adopted@.push(own_digest),
            ))) == seq![(m_blk.height, r)],
            out is Some ==> spec_inside_seeds_ok(self.seq_id, spec_peaks(self.state.n as nat), self.seeds_spec(),
                m_blk, s_blk, self.state.n as nat),
            spec_inside_ready(self.seq_id, spec_peaks(self.state.n as nat), self.seeds_spec(), m_blk, s_blk,
                self.state.n as nat) && block_end_excl(m_blk) <= k + 1 ==> out is Some,
    {
        hide(strict_height_stack);
        let next_n = k + 1;
        let ghost n = self.state.n as nat;
        let ghost ds = adopted@.push(own_digest);
        let ghost fed = self.old_frames_spec().filter(spec_inside_pred(m_blk.start as nat, n));
        // `ready`: the stored seeds inside `m_blk` derive from `s_blk` and `m_blk` meets the
        // stored frontier as a block of a longer frontier does, so the fold succeeds and the
        // stack spans `[m_blk.start, leaf_idx)` throughout.
        let ghost ready = spec_inside_ready(self.seq_id, spec_peaks(n), self.seeds_spec(), m_blk, s_blk, n)
            && block_end_excl(m_blk) <= next_n as nat;
        let mut m_stack = MerkleStack::new();
        if !self.fold_stored_inside(m_blk, s_blk, &mut m_stack) {
            return None;
        }

        // Step 4b: Stream new leaves in `[max(m_blk.start, n), m_blk.end_excl())`.
        let start_leaf = if m_blk.start >= self.state.n { m_blk.start } else { self.state.n };
        let end_leaf = m_blk.end_excl();
        if start_leaf > end_leaf || end_leaf > next_n {
            return None;
        }
        proof {
            if ready {
                assert(leaf_stack_ok(m_stack.view(), (start_leaf - m_blk.start) as nat)) by {
                    reveal(leaf_stack_ok);
                }
            }
            assert(spec_leaf_range_frames(self.seq_id, m_blk, s_blk, start_leaf as nat, start_leaf as nat, n, ds)
                =~= Seq::<(Block, NodeHash)>::empty());
            assert(fed + Seq::<(Block, NodeHash)>::empty() =~= fed);
        }
        let mut spine = SpineCache::new(self.seq_id, m_blk, s_blk);
        let mut leaf_idx = start_leaf;
        while leaf_idx < end_leaf
            invariant
                m_stack.valid(),
                spine.inv(),
                spine.root_block() == m_blk,
                spine.root_seed_spec() == s_blk,
                spine.seq_id_spec() == self.seq_id,
                block_valid(m_blk),
                m_blk.start <= start_leaf,
                self.state.n <= start_leaf,
                start_leaf <= leaf_idx,
                leaf_idx <= end_leaf,
                end_leaf == block_end_excl(m_blk),
                end_leaf <= next_n,
                next_n == k + 1,
                n == self.state.n as nat,
                n + adopted@.len() == k as nat,
                ds == adopted@.push(own_digest),
                m_stack.view() == spec_feed_blocks(Seq::empty(), spec_proj(
                    fed + spec_leaf_range_frames(self.seq_id, m_blk, s_blk, start_leaf as nat, leaf_idx as nat, n, ds),
                )),
                ready == (spec_inside_ready(self.seq_id, spec_peaks(n), self.seeds_spec(), m_blk, s_blk, n)
                    && block_end_excl(m_blk) <= next_n as nat),
                ready ==> leaf_stack_ok(m_stack.view(), (leaf_idx - m_blk.start) as nat),
            decreases end_leaf - leaf_idx,
        {
            let leaf_blk = Block { height: 0, start: leaf_idx };
            proof {
                pow2_64_eq();
                assert(block_valid(leaf_blk));
                assert(block_subset(leaf_blk, m_blk));
            }
            let salt = spine.derive(leaf_blk);
            let d = if leaf_idx == k {
                own_digest
            } else {
                let off = (leaf_idx - self.state.n) as usize;
                adopted[off]
            };
            let lh = hash_leaf(&d, &salt, &self.seq_id);
            proof {
                if ready {
                    crate::block::pow2_mono(m_blk.height as nat, 63);
                    lemma_leaf_push(m_stack.view(), lh, m_blk.start as nat, leaf_idx as nat, block_end_excl(m_blk));
                }
            }
            if m_stack.push_and_merge(0, lh).is_err() {
                return None;
            }
            proof {
                let prev = fed + spec_leaf_range_frames(self.seq_id, m_blk, s_blk, start_leaf as nat, leaf_idx as nat, n, ds);
                let f = (leaf_blk, lh);
                assert(d == ds[leaf_idx - n]);
                assert(fed + spec_leaf_range_frames(self.seq_id, m_blk, s_blk, start_leaf as nat, (leaf_idx + 1) as nat, n, ds)
                    =~= prev.push(f));
                lemma_proj_push(prev, f);
                lemma_feed_push(Seq::empty(), spec_proj(prev), (0u8, lh));
            }
            leaf_idx += 1;
        }
        proof {
            if ready {
                lemma_leaf_finish(m_stack.view(), m_blk.height as nat);
            }
        }
        m_stack.finish(m_blk.height)
    }

    /// Steps 4a and 4b of [`FrontierTracker::advance_from_proof`] for a new frontier block `m_blk`
    /// with seed `s_blk`: fold the stored frontier blocks inside it
    /// ([`Self::fold_stored_inside`]), then stream the leaves of `m_blk` from
    /// `max(m_blk.start, n)` (`tail_digests` from `n`). Returns the root of `m_blk`, or `None` if
    /// the advance must fail.
    #[verifier::spinoff_prover]
    fn prefix_block_root(
        &self,
        m_blk: Block,
        s_blk: Seed,
        target_n: u64,
        tail_digests: &[Digest],
    ) -> (out: Option<NodeHash>)
        requires
            block_valid(m_blk),
            self.state.n as nat + tail_digests@.len() == target_n as nat,
            target_n <= MAX_LEAVES,
        ensures
            out matches Some(r) ==> spec_feed_blocks(Seq::empty(), spec_proj(spec_block_fold(
                self.seq_id, self.old_frames_spec(), m_blk, s_blk, self.state.n as nat, tail_digests@,
            ))) == seq![(m_blk.height, r)],
            out is Some ==> spec_inside_seeds_ok(self.seq_id, spec_peaks(self.state.n as nat), self.seeds_spec(),
                m_blk, s_blk, self.state.n as nat),
            self.state.n == 0 && block_end_excl(m_blk) <= target_n as nat ==> out is Some,
            spec_inside_ready(self.seq_id, spec_peaks(self.state.n as nat), self.seeds_spec(), m_blk, s_blk,
                self.state.n as nat) && block_end_excl(m_blk) <= target_n as nat ==> out is Some,
    {
        let ghost n = self.state.n as nat;
        let ghost ds = tail_digests@;
        let ghost fed = self.old_frames_spec().filter(spec_inside_pred(m_blk.start as nat, n));
        // `ready`: the stored seeds inside `m_blk` derive from `s_blk` and `m_blk` meets the
        // stored frontier as a block of a longer frontier does, so the fold succeeds and the
        // stack spans `[m_blk.start, leaf_idx)` throughout.
        let ghost ready = spec_inside_ready(self.seq_id, spec_peaks(n), self.seeds_spec(), m_blk, s_blk, n)
            && block_end_excl(m_blk) <= target_n as nat;
        proof {
            if n == 0 {
                assert(spec_peaks(0) =~= Seq::<Block>::empty());
                lemma_inside_ready(self.seq_id, spec_peaks(n), self.seeds_spec(), m_blk, s_blk, n);
            }
            if ready {
                lemma_inside_ready(self.seq_id, spec_peaks(n), self.seeds_spec(), m_blk, s_blk, n);
            }
        }
        let mut m_stack = MerkleStack::new();
        if !self.fold_stored_inside(m_blk, s_blk, &mut m_stack) {
            return None;
        }

        let start_leaf = if m_blk.start >= self.state.n { m_blk.start } else { self.state.n };
        let end_leaf = m_blk.end_excl();
        if start_leaf > end_leaf || end_leaf > target_n {
            return None;
        }
        proof {
            assert(spec_leaf_range_frames(self.seq_id, m_blk, s_blk, start_leaf as nat, start_leaf as nat, n, ds)
                =~= Seq::<(Block, NodeHash)>::empty());
            assert(fed + Seq::<(Block, NodeHash)>::empty() =~= fed);
            crate::block::pow2_mono(m_blk.height as nat, 63);
            assert(pow2(0) == 1);
        }
        let mut spine = SpineCache::new(self.seq_id, m_blk, s_blk);
        let mut leaf_idx = start_leaf;
        while leaf_idx < end_leaf
            invariant
                m_stack.valid(),
                spine.inv(),
                spine.root_block() == m_blk,
                spine.root_seed_spec() == s_blk,
                spine.seq_id_spec() == self.seq_id,
                block_valid(m_blk),
                m_blk.start <= start_leaf,
                self.state.n <= start_leaf,
                start_leaf <= leaf_idx,
                leaf_idx <= end_leaf,
                end_leaf == block_end_excl(m_blk),
                end_leaf <= target_n,
                n == self.state.n as nat,
                n + tail_digests@.len() == target_n as nat,
                ds == tail_digests@,
                m_stack.view() == spec_feed_blocks(Seq::empty(), spec_proj(
                    fed + spec_leaf_range_frames(self.seq_id, m_blk, s_blk, start_leaf as nat, leaf_idx as nat, n, ds),
                )),
                pow2(m_blk.height as nat) <= pow2(63),
                pow2(0) == 1,
                ready == (spec_inside_ready(self.seq_id, spec_peaks(n), self.seeds_spec(), m_blk, s_blk, n)
                    && block_end_excl(m_blk) <= target_n as nat),
                n == 0 && block_end_excl(m_blk) <= target_n as nat ==> ready,
                ready ==> strict_height_stack(m_stack.view())
                    && stack_span(m_stack.view()) == leaf_idx - m_blk.start,
            decreases end_leaf - leaf_idx,
        {
            let leaf_blk = Block { height: 0, start: leaf_idx };
            proof {
                pow2_64_eq();
                assert(block_valid(leaf_blk));
                assert(block_subset(leaf_blk, m_blk));
            }
            let salt = spine.derive(leaf_blk);
            let off = (leaf_idx - self.state.n) as usize;
            let lh = hash_leaf(&tail_digests[off], &salt, &self.seq_id);
            proof {
                if ready {
                    lemma_push_aligned(m_stack.view(), 0, lh);
                }
            }
            if m_stack.push_and_merge(0, lh).is_err() {
                return None;
            }
            proof {
                let prev = fed + spec_leaf_range_frames(self.seq_id, m_blk, s_blk, start_leaf as nat, leaf_idx as nat, n, ds);
                let f = (leaf_blk, lh);
                assert(fed + spec_leaf_range_frames(self.seq_id, m_blk, s_blk, start_leaf as nat, (leaf_idx + 1) as nat, n, ds)
                    =~= prev.push(f));
                lemma_proj_push(prev, f);
                lemma_feed_push(Seq::empty(), spec_proj(prev), (0u8, lh));
            }
            leaf_idx += 1;
        }
        proof {
            if ready {
                lemma_stack_single(m_stack.view(), m_blk.height as nat);
            }
        }
        m_stack.finish(m_blk.height)
    }

    /// Attempt to advance the tracked prefix from `n` to `k + 1` using a verified loose proof
    /// and any `adopted` same-author digests.
    ///
    /// `step` is the [`Verified`] token returned by [`verify_proof`](crate::verify_proof) for the
    /// incoming loose proof. The proof, its verified root, step seed, pad, signature, author and
    /// sequence ID are all taken from the token, so neither an unverified proof nor a root that
    /// does not belong to the proof can reach the tracker. Performs no Ed25519 signature
    /// check.
    ///
    /// `own_digest` is the commit digest at leaf `k`, the proof's sole entry. It does not need to
    /// be trusted: the tracker hashes it (with `adopted`) into a candidate root and advances only
    /// if that matches the verified root.
    ///
    /// When it advances, the `adopted` digests and `own_digest` are leaves of the signed tree:
    /// Verus proves that the specification (§5) accepts, under the token's domain and with the
    /// verified root, a proof with the token's header and signature that hides `[0, self.len())`
    /// under the stored frontier roots and reveals `adopted` and then `own_digest` at the leaves
    /// `self.len()..=k`, with each leaf's salt derived from the seed the tracker then stores for
    /// the frontier block containing it (see `VERIFICATION.md`).
    ///
    /// Verus also proves the converse (completeness): for a token of the tracker's own domain,
    /// author and sequence ID whose proof is in loose form with span
    /// `self.len() + adopted.len() + 1` (the step is contiguous), it returns
    /// [`StepOutcome::Advanced`] when the seeds pass its
    /// checks (`extra_seeds` has one seed for each new frontier block but the last, and the
    /// resulting frontier seeds agree with the stored ones) and the specification accepts that
    /// revealed-run proof. Past the sequence, shape and contiguity checks this is an exact
    /// characterization: it advances if and only if both hold. The seed condition holds whenever
    /// the stored seeds and the step's seeds derive from one writer's root seed, and acceptance
    /// whenever, in addition, the writer accepted the step over the history this tracker took in.
    /// So a tracker that has admitted only its writer's steps and proofs, and has taken in the
    /// writer's whole history, always advances on the writer's next step (see `VERIFICATION.md`).
    ///
    /// # Errors
    ///
    /// In each case `self` is left unchanged.
    ///
    /// - [`Error::WrongSequence`] if `step` was verified under a domain other than
    ///   `self.domain()`, or its proof is for a different author or sequence ID than this tracker.
    /// - [`Error::NotLooseStep`] if the proof does not have the loose-proof shape
    ///   ([`PeakProof::is_loose_form`] is `false`).
    ///
    /// # Fallback
    ///
    /// Otherwise `admit_step` never blocks: if the step does not advance the tracker, `self`
    /// remains unchanged and it returns `Ok(`[`StepOutcome::Fallback`]`)` with the fallback form
    /// of the proof, a standalone [`SeedMode::Revealed`] proof for the commit, and a
    /// [`FallbackReason`]. With `m = adopted.len()`, the step is contiguous when
    /// `self.len() == k - m`, and the reason is:
    ///
    /// - [`FallbackReason::Gap`] with `needs_len = k - m` if `k - m > self.len()`: commits are
    ///   missing. Once `self.len() == needs_len`, the same call is contiguous; it then advances
    ///   exactly when the seeds and root fit, as above.
    /// - [`FallbackReason::Stale`] if `k - m < self.len()`: the tracker is already past the
    ///   point where the step attaches.
    /// - [`FallbackReason::Mismatch`] if the step is contiguous but `extra_seeds` has the wrong
    ///   length, GGM seeds disagree with the stored frontier blocks, or the folded frontier root
    ///   disagrees with the verified root; and also if `k < m`.
    ///
    /// Verus proves each reason's condition (for `Mismatch`: contiguous and the seed check or the
    /// acceptance above fails, or `k < m`), and, from this contract, that each reason is returned
    /// exactly when its condition holds (see `VERIFICATION.md`).
    ///
    /// Verus also proves that the fallback form verifies: the specification accepts it under the
    /// token's domain, with the token's root, over the same digests as the step's proof (see
    /// [`PeakProof::convert_loose_to_fallback`]), so [`verify_proof`](crate::verify_proof) with
    /// the resolver that verified the step returns `Ok` on it with the same root.
    ///
    /// # Causality
    ///
    /// The host embedding must already have resolved `adopted` digests as valid same-author
    /// commits and checked its causal ordering rules (see the crate-level guide). A host whose own
    /// causality check fails for this commit should not call `admit_step`; it should call
    /// [`PeakProof::convert_loose_to_fallback`] on the proof itself and keep that standalone proof.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(90)]
    pub fn admit_step<R: Copy>(
        &mut self,
        step: &Verified<'_, R>,
        own_digest: Digest,
        adopted: &[Digest],
        extra_seeds: &[Seed],
    ) -> (out: Result<StepOutcome<R>, Error>)
        ensures
            match out {
                Ok(StepOutcome::Advanced { new_len }) => {
                    &&& final(self).len_spec() == new_len
                    &&& new_len as nat == old(self).len_spec() as nat + adopted@.len() + 1
                    &&& new_len as nat == spec_leaf_span(step.proof_view().height, step.proof_view().unwritten)
                    &&& final(self).root_spec() == step.summary_view().root
                    &&& final(self).history_spec() == old(self).history_spec() + adopted@.push(own_digest)
                    &&& spec_extension_accepted(
                        step.domain_view(),
                        &step.proof_view(),
                        step.summary_view().root,
                        old(self).len_spec() as nat,
                        old(self).roots_spec(),
                        adopted@.push(own_digest),
                        final(self).seeds_spec(),
                    )
                    &&& forall|kr: Seed| old(self).seeds_from(kr)
                        && extra_seeds@.push(step.proof_view().seeds@[0]) == spec_root_seeds(old(self).seq_id_spec(), kr,
                            new_len as nat).skip(spec_ext_split(old(self).len_spec() as nat, new_len as nat))
                        ==> #[trigger] final(self).seeds_from(kr)
                    &&& final(self).seeds_spec() == spec_step_seeds(old(self).len_spec() as nat, new_len as nat,
                        old(self).seeds_spec(), extra_seeds@, step.proof_view().seeds@[0])
                    &&& spec_step_seeds_ok(old(self).seq_id_spec(), old(self).len_spec() as nat, old(self).seeds_spec(),
                        new_len as nat, extra_seeds@, step.proof_view().seeds@[0])
                    &&& final(self).domain_spec() == old(self).domain_spec()
                    &&& final(self).author_spec() == old(self).author_spec()
                    &&& final(self).seq_id_spec() == old(self).seq_id_spec()
                }
                Ok(StepOutcome::Fallback { proof: fb, reason }) => {
                    &&& *final(self) == *old(self)
                    &&& spec_is_loose_form(&step.proof_view())
                    &&& fb.seed_mode == SeedMode::Revealed
                    &&& fb.author == step.proof_view().author
                    &&& fb.seq_id == step.proof_view().seq_id
                    &&& fb.entries@ == step.proof_view().entries@
                    &&& fb.signature == step.proof_view().signature
                    // The fallback verifies on its own: the specification accepts it under the
                    // token's domain, with the token's root, over any digests it accepts the step's
                    // proof over (`Verified::lemma_verified` gives such digests).
                    &&& forall|digests: Seq<Digest>|
                        spec_verify_proof(step.domain_view(), #[trigger] abstract_peak_proof(&step.proof_view(), digests))
                            == Some(step.summary_view().root)
                        ==> spec_verify_proof(step.domain_view(), abstract_peak_proof(&fb, digests))
                            == Some(step.summary_view().root)
                    // Why it fell back: `needs` is the tracker length at which the step is
                    // contiguous (negative if `adopted` is longer than the step's leaf index).
                    &&& {
                        let p = step.proof_view();
                        let n = old(self).len_spec() as nat;
                        let m = n + adopted@.len() + 1;
                        let needs = spec_leaf_span(p.height, p.unwritten) - adopted@.len() - 1;
                        match reason {
                            FallbackReason::Gap { needs_len } => needs_len as int == needs && needs > n,
                            FallbackReason::Stale => 0 <= needs < n,
                            FallbackReason::Mismatch => needs < 0 || (needs == n && !(
                                spec_step_seeds_ok(old(self).seq_id_spec(), n, old(self).seeds_spec(), m, extra_seeds@, p.seeds@[0])
                                && spec_extension_accepted(step.domain_view(), &p, step.summary_view().root, n,
                                    old(self).roots_spec(), adopted@.push(own_digest),
                                    spec_step_seeds(n, m, old(self).seeds_spec(), extra_seeds@, p.seeds@[0])))),
                        }
                    }
                }
                Err(_) => *final(self) == *old(self),
            },
            (out is Err && out->Err_0 == Error::WrongSequence) <==> !old(self).accepts_spec(
                step.domain_view(),
                step.proof_view().author,
                step.proof_view().seq_id,
            ),
            (out is Err && out->Err_0 == Error::NotLooseStep) <==> (old(self).accepts_spec(
                step.domain_view(),
                step.proof_view().author,
                step.proof_view().seq_id,
            ) && !spec_is_loose_form(&step.proof_view())),
            out is Err ==> (out->Err_0 == Error::WrongSequence || out->Err_0 == Error::NotLooseStep),
            ({
                let p = step.proof_view();
                let n = old(self).len_spec() as nat;
                let m = n + adopted@.len() + 1;
                let fs = spec_step_seeds(n, m, old(self).seeds_spec(), extra_seeds@, p.seeds@[0]);
                &&& old(self).accepts_spec(step.domain_view(), p.author, p.seq_id)
                &&& spec_is_loose_form(&p)
                &&& m == spec_leaf_span(p.height, p.unwritten)
                &&& (spec_step_seeds_ok(old(self).seq_id_spec(), n, old(self).seeds_spec(), m, extra_seeds@, p.seeds@[0])
                    || exists|kr: Seed| old(self).seeds_from(kr) && extra_seeds@.push(p.seeds@[0])
                        == spec_root_seeds(old(self).seq_id_spec(), kr, m).skip(spec_ext_split(n, m)))
                &&& (spec_extension_accepted(step.domain_view(), &p, step.summary_view().root, n, old(self).roots_spec(),
                        adopted@.push(own_digest), fs)
                    || exists|kr: Seed| old(self).seeds_from(kr) && spec_extension_accepted(step.domain_view(), &p,
                        step.summary_view().root, n, spec_hist_roots(old(self).seq_id_spec(), kr, old(self).history_spec()),
                        adopted@.push(own_digest), fs))
            }) ==> out is Ok && out->Ok_0 is Advanced,
    {
        proof { use_type_invariant(&*self); }
        let own_proof = step.proof();
        let own_root = step.root();
        let step_domain = step.domain();
        // `hyp`: the hypotheses of the completeness clause, under which the step advances.
        let ghost hyp = admit_hyp(*self, step.domain_view(), step.proof_view(), step.summary_view().root, own_digest,
            adopted@, extra_seeds@);
        proof { reveal(admit_hyp); }
        if !self.same_sequence(&step_domain, &own_proof.author, &own_proof.seq_id) {
            return Err(Error::WrongSequence);
        }
        let k = match own_proof.loose_leaf_index() {
            Some(k) => k,
            None => return Err(Error::NotLooseStep),
        };
        let next_n = k + 1;
        let m = adopted.len() as u64;
        // Contiguity: the step attaches at `k - m`, which must be the tracked length.
        if k < m {
            return fallback(own_proof, FallbackReason::Mismatch);
        }
        let needs_len = k - m;
        if needs_len != self.state.n {
            let reason = if needs_len > self.state.n {
                FallbackReason::Gap { needs_len }
            } else {
                FallbackReason::Stale
            };
            return fallback(own_proof, reason);
        }

        // `peaks(next_n)` is the stored blocks of `peaks(n)` that end at or before
        // `peaks(next_n)[split].start`, followed by the blocks `peaks(next_n)[split..]` that end
        // after `n`.
        let ghost split: int = spec_ext_split(self.state.n as nat, next_n as nat);
        proof {
            lemma_ext_split(self.state.n, next_n);
            crate::block::spec_peaks_len_bound(next_n);
            step.lemma_verified();
            lemma_token_facts(step.domain_view(), step.proof_view(), own_root);
            if hyp {
                // Then the seeds pass every check and `own_root` is the root of the extension fold.
                self.lemma_step_ready(step.domain_view(), step.proof_view(), own_root, adopted@.push(own_digest),
                    extra_seeds@, next_n as nat, split);
            }
        }
        let target_peaks = peaks(next_n);
        let mut new_blocks: Vec<Block> = Vec::new();
        let mut ti: usize = 0;
        let t_len = target_peaks.len();
        while ti < t_len
            invariant
                ti <= t_len,
                target_peaks.valid(),
                t_len as nat == target_peaks.view().len(),
                valid_tiling(0, next_n as nat, target_peaks.view()),
                peaks_extension(spec_peaks(self.state.n as nat), target_peaks.view(), self.state.n as nat, split),
                new_blocks@ == target_peaks.view().subrange(split, if ti < split { split } else { ti as int }),
                forall|j: int| 0 <= j < new_blocks@.len() ==> block_valid(new_blocks@[j]),
            decreases t_len - ti,
        {
            let blk = target_peaks.get(ti);
            proof {
                crate::verify::verus_proofs::valid_tiling_bounds(0, next_n as nat, target_peaks.view(), ti as int);
            }
            if blk.end_excl() > self.state.n {
                proof {
                    assert(target_peaks.view().subrange(split, ti + 1)
                        =~= target_peaks.view().subrange(split, ti as int).push(blk));
                }
                new_blocks.push(blk);
            }
            ti += 1;
        }

        // `peaks(next_n)` has a block ending at `next_n > n`, so `new_blocks` is not empty.
        proof { assert(new_blocks@.len() == t_len - split); }
        if extra_seeds.len() != new_blocks.len() - 1 {
            return fallback(own_proof, FallbackReason::Mismatch);
        }

        // Ghost view of the advance: the new frontier `tp = peaks(next_n)` with seeds `fs` (the
        // stored seeds of the kept blocks, then `extra_seeds` and the step seed), the new digests
        // `ds`, and the extension fold `g` (stored frontier, leaves of `ds`, unwritten tail).
        let ghost n0 = self.state.n as nat;
        let ghost tp = target_peaks.view();
        let ghost ds = adopted@.push(own_digest);
        let ghost roots = self.roots_spec();
        let ghost fs = Seq::new(t_len as nat, |j: int|
            if j < split {
                self.state.frontier[j].seed
            } else if j + 1 == t_len {
                own_proof.seeds@[0]
            } else {
                extra_seeds@[j - split]
            });
        let ghost g = spec_ext_fold(self.seq_id, roots, n0, next_n as nat, fs, ds, own_proof.pad, own_proof.unwritten);
        proof {
            assert(fs =~= spec_step_seeds(n0, next_n as nat, self.seeds_spec(), extra_seeds@, own_proof.seeds@[0]));
            assert(spec_ext_ready(roots, n0, next_n as nat, ds, own_proof.pad, own_proof.height, own_proof.unwritten, split));
            lemma_ext_tree(self.seq_id, roots, n0, next_n as nat, fs, ds, own_proof.pad, own_proof.height, own_proof.unwritten, split);
            assert(self.old_frames_spec() == spec_hidden_frames(spec_peaks(n0), roots));
        }

        let mut built: Vec<FrontierBlock> = Vec::with_capacity(new_blocks.len());
        let mut np_idx: usize = 0;
        while np_idx < new_blocks.len()
            invariant
                self.inv(),
                *self == *old(self),
                spec_is_loose_form(own_proof),
                *own_proof == step.proof_view(),
                self.accepts_spec(step.domain_view(), step.proof_view().author, step.proof_view().seq_id),
                hyp == admit_hyp(*old(self), step.domain_view(), step.proof_view(), step.summary_view().root,
                    own_digest, adopted@, extra_seeds@),
                hyp ==> spec_seeds_agree(self.seq_id, n0, self.seeds_spec(), next_n as nat, fs),
                np_idx <= new_blocks.len(),
                new_blocks.len() >= 1,
                extra_seeds.len() == new_blocks.len() - 1,
                self.state.n + m == k,
                m == adopted.len() as u64,
                next_n == k + 1,
                next_n <= MAX_LEAVES,
                forall|j: int| 0 <= j < new_blocks@.len() ==> block_valid(new_blocks@[j]),
                forall|j: int| 0 <= j < built@.len() ==> block_valid(built@[j].block),
                forall|j: int| 0 <= j < built@.len() ==> built@[j].block == new_blocks@[j],
                forall|j: int| 0 <= j < built@.len() ==> built@[j].root == spec_node_hash(g, tp[split + j]),
                forall|j: int| 0 <= j < built@.len() ==> built@[j].seed == fs[split + j],
                built@.len() == np_idx,
                np_idx > 0 ==> spec_inside_seeds_ok(self.seq_id, spec_peaks(n0), self.seeds_spec(), tp[split],
                    fs[split], n0),
                new_blocks@ == tp.subrange(split, t_len as int),
                self.old_frames_spec() == spec_hidden_frames(spec_peaks(n0), roots),
                n0 == self.state.n as nat,
                tp == target_peaks.view(),
                tp == spec_peaks(next_n as nat),
                t_len as nat == tp.len(),
                0 <= split <= t_len,
                ds == adopted@.push(own_digest),
                roots == self.roots_spec(),
                fs.len() == t_len,
                forall|j: int| 0 <= j < split ==> fs[j] == self.state.frontier[j].seed,
                forall|j: int| split <= j < t_len ==> fs[j] == (if j + 1 == t_len { own_proof.seeds@[0] } else { extra_seeds@[j - split] }),
                forall|j: int| 0 <= j < split ==> roots[j] == spec_node_hash(g, #[trigger] tp[j]),
                spec_ext_ready(roots, n0, next_n as nat, ds, own_proof.pad, own_proof.height, own_proof.unwritten, split),
                g == spec_ext_fold(self.seq_id, roots, n0, next_n as nat, fs, ds, own_proof.pad, own_proof.unwritten),
            decreases new_blocks.len() - np_idx,
        {
            let m_blk = new_blocks[np_idx];
            let is_own = np_idx + 1 == new_blocks.len();
            let s_blk = if is_own {
                own_proof.seeds[0]
            } else {
                extra_seeds[np_idx]
            };
            proof {
                if hyp {
                    // The seeds agree, so the stored blocks inside `m_blk` derive from its seed.
                    let idx = split + np_idx;
                    assert(m_blk == tp[idx]);
                    assert(s_blk == fs[idx]);
                    pow2_64_eq();
                    lemma_straddle_geom(n0, next_n as nat, split, idx);
                    lemma_inside_ready(self.seq_id, spec_peaks(n0), self.seeds_spec(), m_blk, s_blk, n0);
                    spec_cover_valid_tiling(0, next_n);
                    crate::verify::verus_proofs::valid_tiling_bounds(0, next_n as nat, tp, idx);
                }
            }
            // Steps 4a and 4b: fold the stored blocks inside `m_blk` and its new leaves.
            let blk_root = match self.step_block_root(m_blk, s_blk, k, own_digest, adopted) {
                Some(r) => r,
                None => {
                    proof { reveal(admit_hyp); }
                    return fallback(own_proof, FallbackReason::Mismatch);
                },
            };
            proof {
                let idx = split + np_idx;
                assert(m_blk == tp[idx]);
                assert(s_blk == fs[idx]);
                lemma_block_root_node(
                    self.seq_id, roots, n0, next_n as nat, fs, ds, own_proof.pad, own_proof.height,
                    own_proof.unwritten, split, idx, blk_root,
                );
            }
            built.push(FrontierBlock {
                block: m_blk,
                root: blk_root,
                seed: s_blk,
            });
            np_idx += 1;
        }

        // Assemble candidate frontier: kept stored entries with `end_excl <= first_p`, then `built`.
        let first_p = new_blocks[0].start;
        let mut next_frontier = [zero_frontier_block(); 64];
        let mut next_len: usize = 0;
        let mut ki: usize = 0;
        // The stored frontier is `peaks(n)`, so this keeps exactly its first `split` blocks,
        // which are `peaks(next_n)[..split]`.
        while ki < self.state.len
            invariant
                self.inv(),
                ki <= self.state.len,
                peaks_extension(spec_peaks(self.state.n as nat), target_peaks.view(), self.state.n as nat, split),
                first_p == target_peaks.view()[split].start,
                next_len == if ki < split { ki as int } else { split },
                forall|j: int| 0 <= j < next_len ==> next_frontier[j].block == target_peaks.view()[j],
                forall|j: int| 0 <= j < next_len ==> next_frontier[j].root == spec_node_hash(g, tp[j]),
                forall|j: int| 0 <= j < next_len ==> next_frontier[j].seed == fs[j],
                forall|j: int| 0 <= j < next_len ==> block_valid(next_frontier[j].block),
                n0 == self.state.n as nat,
                tp == target_peaks.view(),
                tp == spec_peaks(next_n as nat),
                t_len as nat == tp.len(),
                0 <= split <= t_len,
                ds == adopted@.push(own_digest),
                roots == self.roots_spec(),
                fs.len() == t_len,
                forall|j: int| 0 <= j < split ==> fs[j] == self.state.frontier[j].seed,
                forall|j: int| split <= j < t_len ==> fs[j] == (if j + 1 == t_len { own_proof.seeds@[0] } else { extra_seeds@[j - split] }),
                forall|j: int| 0 <= j < split ==> roots[j] == spec_node_hash(g, #[trigger] tp[j]),
                spec_ext_ready(roots, n0, next_n as nat, ds, own_proof.pad, own_proof.height, own_proof.unwritten, split),
                g == spec_ext_fold(self.seq_id, roots, n0, next_n as nat, fs, ds, own_proof.pad, own_proof.unwritten),
            decreases self.state.len - ki,
        {
            let e = self.state.frontier[ki];
            proof {
                // Trigger `peaks_extension`: below `split` the stored block is `peaks(next_n)[ki]`.
                assert(e.block == spec_peaks(self.state.n as nat)[ki as int]);
                if ki < split {
                    assert(e.block == target_peaks.view()[ki as int]);
                    assert(e.root == roots[ki as int]);
                }
            }
            if e.block.end_excl() <= first_p {
                next_frontier[next_len] = e;
                next_len += 1;
            }
            ki += 1;
        }
        // Then `built` holds the blocks `peaks(next_n)[split..]`, so the candidate frontier is
        // exactly `peaks(next_n)`, block for block, and fits in 64 entries.
        proof {
            assert(next_len + built.len() == t_len);
            assert forall|j: int| 0 <= j < built@.len() implies built@[j].block == target_peaks.view()[split + j] by {
                assert(new_blocks@[j] == target_peaks.view().subrange(split, t_len as int)[j]);
            }
        }
        let mut bi: usize = 0;
        while bi < built.len()
            invariant
                bi <= built.len(),
                next_len == split + bi,
                split + built.len() == t_len,
                t_len <= 64,
                forall|j: int| 0 <= j < built@.len() ==> block_valid(built@[j].block),
                forall|j: int| 0 <= j < built@.len() ==> built@[j].block == target_peaks.view()[split + j],
                forall|j: int| 0 <= j < built@.len() ==> built@[j].root == spec_node_hash(g, tp[split + j]),
                forall|j: int| 0 <= j < built@.len() ==> built@[j].seed == fs[split + j],
                forall|j: int| 0 <= j < next_len ==> next_frontier[j].block == target_peaks.view()[j],
                forall|j: int| 0 <= j < next_len ==> next_frontier[j].root == spec_node_hash(g, tp[j]),
                forall|j: int| 0 <= j < next_len ==> next_frontier[j].seed == fs[j],
                forall|j: int| 0 <= j < next_len ==> block_valid(next_frontier[j].block),
                n0 == self.state.n as nat,
                tp == target_peaks.view(),
                tp == spec_peaks(next_n as nat),
                t_len as nat == tp.len(),
                0 <= split <= t_len,
                ds == adopted@.push(own_digest),
                roots == self.roots_spec(),
                fs.len() == t_len,
                forall|j: int| 0 <= j < split ==> fs[j] == self.state.frontier[j].seed,
                forall|j: int| split <= j < t_len ==> fs[j] == (if j + 1 == t_len { own_proof.seeds@[0] } else { extra_seeds@[j - split] }),
                forall|j: int| 0 <= j < split ==> roots[j] == spec_node_hash(g, #[trigger] tp[j]),
                spec_ext_ready(roots, n0, next_n as nat, ds, own_proof.pad, own_proof.height, own_proof.unwritten, split),
                g == spec_ext_fold(self.seq_id, roots, n0, next_n as nat, fs, ds, own_proof.pad, own_proof.unwritten),
            decreases built.len() - bi,
        {
            next_frontier[next_len] = built[bi];
            next_len += 1;
            bi += 1;
        }
        proof {
            assert(next_len == t_len);
            assert(spec_frontier_blocks(next_frontier, next_len as nat) =~= tp);
        }

        // Check that the folded tree root (frontier and unwritten tail) matches the verified
        // `own_root`.
        let tree_root = match fold_frontier_root(
            &next_frontier,
            next_len,
            next_n,
            own_proof.height,
            own_proof.unwritten,
            own_proof.pad,
        ) {
            Some(r) => r,
            None => return fallback(own_proof, FallbackReason::Mismatch),
        };
        proof {
            // The rebuilt root is the root of `g`.
            assert(spec_frontier_proj(next_frontier, next_len as nat)
                =~= Seq::new(tp.len(), |j: int| (tp[j].height, spec_node_hash(g, tp[j]))));
            lemma_ext_root(self.seq_id, roots, n0, next_n as nat, fs, ds, own_proof.pad, own_proof.height,
                own_proof.unwritten, split, tree_root);
        }
        if !hashes_eq(&tree_root, &own_root) {
            return fallback(own_proof, FallbackReason::Mismatch);
        }
        proof {
            // The accepted root is the root of `g`, so the revealed-run proof of `ds` is accepted.
            assert(tree_root.0 =~= own_root.0);
            lemma_extension_accepted(step.domain_view(), own_proof, own_root, roots, n0, next_n as nat, fs, ds, split);
            lemma_ext_root(self.seq_id, roots, n0, next_n as nat, fs, ds, own_proof.pad, own_proof.height,
                own_proof.unwritten, split, own_root);
        }

        // Commit atomically.
        let new_state = TrackerState {
            n: next_n,
            frontier: next_frontier,
            len: next_len,
            latest_height: own_proof.height,
            latest_unwritten: own_proof.unwritten,
            latest_pad: own_proof.pad,
            latest_root: own_root,
            latest_sig: own_proof.signature,
            #[cfg(verus_keep_ghost)]
            history: Ghost(self.state.history@ + ds),
        };
        proof {
            self.lemma_commit(new_state, ds, fs, split);
            pow2_64_eq();
            lemma_step_seeds_from(self.seq_id, n0, next_n as nat, self.seeds_spec(), fs, extra_seeds@,
                own_proof.seeds@[0], split);
            lemma_seeds_agree_join(self.seq_id, n0, self.seeds_spec(), next_n as nat, fs, split);
        }
        let ghost s_old = self.seeds_spec();
        self.state = new_state;
        proof {
            assert(self.seeds_spec() =~= fs);
            assert forall|kr: Seed| s_old == spec_root_seeds(self.seq_id, kr, n0)
                && extra_seeds@.push(own_proof.seeds@[0])
                    == spec_root_seeds(self.seq_id, kr, next_n as nat).skip(spec_ext_split(n0, next_n as nat))
                implies #[trigger] self.seeds_from(kr) by {
                assert(fs == spec_root_seeds(self.seq_id, kr, next_n as nat));
            }
        }

        Ok(StepOutcome::Advanced { new_len: next_n })
    }

    /// Steps 3 and 4 of [`FrontierTracker::advance_from_proof`]: fill `next_frontier` with the
    /// blocks of `peaks(target_n)`, each with the proof's seed for it and its root (the stored root
    /// of a block inside the tracked prefix, after checking that the proof's seed for it is the
    /// stored one, or the root rebuilt by [`Self::prefix_block_root`]). Returns `false` if a check
    /// fails, which it does exactly when the proof's seeds disagree with the stored ones.
    #[verifier::spinoff_prover]
    fn prefix_frontier<R>(
        &self,
        proof_ref: &PeakProof<R>,
        target_peaks: &Blocks,
        target_n: u64,
        tail_digests: &[Digest],
        next_frontier: &mut [FrontierBlock; 64],
    ) -> (ok: bool)
        requires
            target_peaks.valid(),
            target_peaks.view() == spec_peaks(target_n as nat),
            valid_tiling(0, target_n as nat, target_peaks.view()),
            target_peaks.view().len() <= 64,
            proof_ref.seeds@.len() == target_peaks.view().len(),
            self.state.n < target_n,
            target_n <= MAX_LEAVES,
            self.state.n as nat + tail_digests@.len() == target_n as nat,
            spec_ext_ready(self.roots_spec(), self.state.n as nat, target_n as nat, tail_digests@, proof_ref.pad,
                proof_ref.height, proof_ref.unwritten, spec_ext_split(self.state.n as nat, target_n as nat)),
        ensures
            ok ==> forall|j: int| 0 <= j < target_peaks.view().len()
                ==> (#[trigger] final(next_frontier)[j]).block == target_peaks.view()[j]
                    && block_valid(final(next_frontier)[j].block),
            ok ==> forall|j: int| 0 <= j < target_peaks.view().len()
                ==> (#[trigger] final(next_frontier)[j]).seed == proof_ref.seeds@[j],
            ok ==> forall|j: int| 0 <= j < target_peaks.view().len()
                ==> (#[trigger] final(next_frontier)[j]).root == spec_node_hash(
                    spec_ext_fold(self.seq_id, self.roots_spec(), self.state.n as nat, target_n as nat,
                        proof_ref.seeds@, tail_digests@, proof_ref.pad, proof_ref.unwritten),
                    target_peaks.view()[j]),
            ok <==> spec_seeds_agree(self.seq_id, self.state.n as nat, self.seeds_spec(), target_n as nat,
                proof_ref.seeds@),
    {
        proof { use_type_invariant(self); }
        let ghost n0 = self.state.n as nat;
        let ghost tp = target_peaks.view();
        let ghost ds = tail_digests@;
        let ghost roots = self.roots_spec();
        let ghost fs = proof_ref.seeds@;
        let ghost split = spec_ext_split(n0, target_n as nat);
        let ghost pad = proof_ref.pad;
        let ghost unwritten = proof_ref.unwritten;
        let ghost height = proof_ref.height;
        let ghost g = spec_ext_fold(self.seq_id, roots, n0, target_n as nat, fs, ds, pad, unwritten);
        let ghost agree = spec_seeds_agree(self.seq_id, n0, self.seeds_spec(), target_n as nat, fs);
        proof {
            lemma_ext_tree(self.seq_id, roots, n0, target_n as nat, fs, ds, pad, height, unwritten, split);
            assert(self.old_frames_spec() == spec_hidden_frames(spec_peaks(n0), roots));
        }
        let prefix_seeds: &[Seed] = proof_ref.seeds.as_slice();
        let t_len = target_peaks.len();
        let mut ti: usize = 0;
        while ti < t_len
            invariant
                self.inv(),
                target_peaks.valid(),
                t_len as nat == target_peaks.view().len(),
                t_len <= 64,
                prefix_seeds@ == proof_ref.seeds@,
                prefix_seeds@.len() == t_len,
                valid_tiling(0, target_n as nat, target_peaks.view()),
                peaks_extension(spec_peaks(self.state.n as nat), target_peaks.view(), self.state.n as nat, split),
                ti <= t_len,
                forall|j: int| 0 <= j < ti ==> next_frontier[j].block == target_peaks.view()[j],
                forall|j: int| 0 <= j < ti ==> next_frontier[j].root == spec_node_hash(g, tp[j]),
                forall|j: int| 0 <= j < ti ==> next_frontier[j].seed == fs[j],
                forall|j: int| 0 <= j < ti ==> block_valid(next_frontier[j].block),
                self.state.n < target_n,
                target_n <= MAX_LEAVES,
                self.state.n as nat + tail_digests@.len() == target_n as nat,
                n0 == self.state.n as nat,
                tp == target_peaks.view(),
                tp == spec_peaks(target_n as nat),
                ds == tail_digests@,
                roots == self.roots_spec(),
                fs == prefix_seeds@,
                self.old_frames_spec() == spec_hidden_frames(spec_peaks(n0), roots),
                forall|j: int| 0 <= j < split ==> roots[j] == spec_node_hash(g, #[trigger] tp[j]),
                spec_ext_ready(roots, n0, target_n as nat, ds, pad, height, unwritten, split),
                g == spec_ext_fold(self.seq_id, roots, n0, target_n as nat, fs, ds, pad, unwritten),
                agree == spec_seeds_agree(self.seq_id, n0, self.seeds_spec(), target_n as nat, fs),
                spec_seeds_agree_upto(self.seq_id, n0, self.seeds_spec(), target_n as nat, fs, ti as int),
            decreases t_len - ti,
        {
            let m_blk = target_peaks.get(ti);
            let s_blk = prefix_seeds[ti];
            proof {
                crate::verify::verus_proofs::valid_tiling_bounds(0, target_n as nat, target_peaks.view(), ti as int);
                assert(m_blk == tp[ti as int]);
            }
            if m_blk.end_excl() <= self.state.n {
                // Entirely inside the tracked prefix `[0, self.n)`: the stored frontier is
                // `peaks(self.n)`, so its block `ti` is `m_blk`. Check seed consistency against it
                // and reuse its Merkle root.
                proof {
                    assert(ti < split);
                    assert(m_blk == spec_peaks(self.state.n as nat)[ti as int]);
                }
                let existing = self.state.frontier[ti];
                proof {
                    assert(existing.seed == self.seeds_spec()[ti as int]);
                    if agree {
                        assert(block_end_excl(spec_peaks(target_n as nat)[ti as int]) <= n0);
                        assert(existing.seed.0@ == s_blk.0@);
                    }
                }
                if !seeds_eq(&existing.seed, &s_blk) {
                    return false;
                }
                proof {
                    assert(existing.seed.0 =~= s_blk.0);
                    assert(existing.root == roots[ti as int]);
                    lemma_seeds_agree_upto_push(self.seq_id, n0, self.seeds_spec(), target_n as nat, fs, ti as int);
                }
                next_frontier[ti] = existing;
            } else {
                // Straddles or lies after `self.n`: fold any merged existing frontier blocks
                // inside `[m_blk.start, self.n)` (verifying seed consistency), then stream
                // `[max(m_blk.start, self.n), m_blk.end_excl())` from `tail_digests`.
                proof {
                    pow2_64_eq();
                    lemma_straddle_geom(n0, target_n as nat, split, ti as int);
                    lemma_inside_ready(self.seq_id, spec_peaks(n0), self.seeds_spec(), m_blk, s_blk, n0);
                }
                let blk_root = match self.prefix_block_root(m_blk, s_blk, target_n, tail_digests) {
                    Some(r) => r,
                    None => return false,
                };
                proof {
                    lemma_seeds_agree_upto_push(self.seq_id, n0, self.seeds_spec(), target_n as nat, fs, ti as int);
                    lemma_block_root_node(
                        self.seq_id, roots, n0, target_n as nat, fs, ds, pad, height, unwritten, split,
                        ti as int, blk_root,
                    );
                }
                next_frontier[ti] = FrontierBlock {
                    block: m_blk,
                    root: blk_root,
                    seed: s_blk,
                };
            }
            ti += 1;
        }
        proof {
            lemma_seeds_agree_upto_all(self.seq_id, n0, self.seeds_spec(), target_n as nat, fs);
        }
        true
    }

    /// Fast-forward the tracker from `self.len()` to the span `target_n` of a verified
    /// [`SeedMode::Prefix`] proof, using the missing tail digests `[self.len(), target_n)`.
    ///
    /// `prefix` is the [`Verified`] token returned by [`verify_proof`](crate::verify_proof) for
    /// the prefix proof; its seeds, pad, signature, author, sequence ID and verified root are taken
    /// from the token. The tracker checks GGM seed consistency against all existing frontier blocks
    /// in `[0, self.len())`, hashes `tail_digests`, and requires the reconstructed root (folding
    /// the unwritten tail with the pad) to equal the verified root before committing. Returns the
    /// new count `target_n`.
    ///
    /// When it advances, the `tail_digests` are leaves of the signed tree: Verus proves that the
    /// specification (§5) accepts, under the token's domain and with the verified root, a proof
    /// with the token's header and signature that hides `[0, self.len())` under the stored
    /// frontier roots and reveals `tail_digests` at the leaves `self.len()..target_n`, with each
    /// leaf's salt derived from the proof's seed for the frontier block containing it, which the
    /// tracker then stores (see `VERIFICATION.md`).
    ///
    /// # Errors
    ///
    /// In each case `self` is left unchanged.
    ///
    /// - [`Error::WrongSequence`] if `prefix` was verified under a domain other than
    ///   `self.domain()`, or its proof is for a different author or sequence ID than this tracker.
    /// - [`Error::NotPrefixProof`] if the proof's `seed_mode` is not [`SeedMode::Prefix`].
    /// - [`Error::StaleProof`] if `target_n <= self.len()`.
    /// - [`Error::CannotAdvance`] if `tail_digests.len() != target_n - self.len()`, the proof's
    ///   seeds disagree with the tracked frontier, or the rebuilt root differs from the verified
    ///   root (for example because `tail_digests` are wrong).
    ///
    /// Verus also proves the converse (completeness): for a token of the tracker's own domain,
    /// author and sequence ID, a `Prefix` proof whose span `s` exceeds `self.len()`, and
    /// `s - self.len()` tail digests, it returns `Ok` when the proof's seeds agree with the stored
    /// ones and the specification accepts the proof over the tracked digests followed by
    /// `tail_digests` (a full-tree proof whose entries resolve to them). Seed agreement holds
    /// vacuously on an empty tracker, and whenever the stored seeds and the proof's seeds are both
    /// derived from one writer's root seed: a tracker that has admitted only that writer's steps
    /// and proofs keeps its seeds so derived. So a tracker that is behind its writer always
    /// catches up from the writer's compacted proof and the digests it is missing (see
    /// `VERIFICATION.md`).
    #[verifier::spinoff_prover]
    #[verifier::rlimit(90)]
    pub fn advance_from_proof<R>(
        &mut self,
        prefix: &Verified<'_, R>,
        tail_digests: &[Digest],
    ) -> (out: Result<u64, Error>)
        ensures
            match out {
                Ok(n) => {
                    let p = prefix.proof_view();
                    &&& final(self).len_spec() == n
                    &&& old(self).len_spec() < n
                    &&& spec_tree_bounds(p.height, p.unwritten)
                    &&& n as nat == spec_leaf_span(p.height, p.unwritten)
                    &&& p.height as nat == spec_tree_height(n as nat)
                    &&& tail_digests@.len() == n - old(self).len_spec()
                    &&& final(self).root_spec() == prefix.summary_view().root
                    &&& final(self).seeds_spec() == p.seeds@
                    &&& final(self).history_spec() == old(self).history_spec() + tail_digests@
                    &&& final(self).domain_spec() == old(self).domain_spec()
                    &&& final(self).author_spec() == old(self).author_spec()
                    &&& final(self).seq_id_spec() == old(self).seq_id_spec()
                    &&& spec_extension_accepted(
                        prefix.domain_view(),
                        &p,
                        prefix.summary_view().root,
                        old(self).len_spec() as nat,
                        old(self).roots_spec(),
                        tail_digests@,
                        final(self).seeds_spec(),
                    )
                    &&& spec_seeds_agree(old(self).seq_id_spec(), old(self).len_spec() as nat, old(self).seeds_spec(),
                        n as nat, p.seeds@)
                    &&& forall|kr: Seed| spec_prefix_seeds_from(&p, kr) ==> #[trigger] final(self).seeds_from(kr)
                }
                Err(_) => *final(self) == *old(self),
            },
            (out is Err && out->Err_0 == Error::WrongSequence) <==> !old(self).accepts_spec(
                prefix.domain_view(),
                prefix.proof_view().author,
                prefix.proof_view().seq_id,
            ),
            (out is Err && out->Err_0 == Error::NotPrefixProof) <==> (old(self).accepts_spec(
                prefix.domain_view(),
                prefix.proof_view().author,
                prefix.proof_view().seq_id,
            ) && prefix.proof_view().seed_mode != SeedMode::Prefix),
            (old(self).len_spec() == 0
                && old(self).accepts_spec(prefix.domain_view(), prefix.proof_view().author, prefix.proof_view().seq_id)
                && prefix.proof_view().seed_mode == SeedMode::Prefix
                && tail_digests@.len() == spec_leaf_span(prefix.proof_view().height, prefix.proof_view().unwritten)
                && spec_verify_proof(prefix.domain_view(), abstract_peak_proof(&prefix.proof_view(), tail_digests@))
                    == Some(prefix.summary_view().root)) ==> out is Ok,
            (old(self).accepts_spec(prefix.domain_view(), prefix.proof_view().author, prefix.proof_view().seq_id)
                && prefix.proof_view().seed_mode == SeedMode::Prefix
                && (old(self).len_spec() as nat) < spec_leaf_span(prefix.proof_view().height, prefix.proof_view().unwritten)
                && old(self).len_spec() as nat + tail_digests@.len()
                    == spec_leaf_span(prefix.proof_view().height, prefix.proof_view().unwritten)
                && (spec_seeds_agree(old(self).seq_id_spec(), old(self).len_spec() as nat, old(self).seeds_spec(),
                        spec_leaf_span(prefix.proof_view().height, prefix.proof_view().unwritten), prefix.proof_view().seeds@)
                    || exists|kr: Seed| old(self).seeds_from(kr) && spec_prefix_seeds_from(&prefix.proof_view(), kr))
                && (spec_verify_proof(prefix.domain_view(),
                        abstract_peak_proof(&prefix.proof_view(), old(self).history_spec() + tail_digests@))
                        == Some(prefix.summary_view().root)
                    || spec_extension_accepted(prefix.domain_view(), &prefix.proof_view(), prefix.summary_view().root,
                        old(self).len_spec() as nat, old(self).roots_spec(), tail_digests@, prefix.proof_view().seeds@)))
                ==> out is Ok,
    {
        proof { use_type_invariant(&*self); }
        let proof_ref = prefix.proof();
        let root = prefix.root();
        let prefix_domain = prefix.domain();
        if !self.same_sequence(&prefix_domain, &proof_ref.author, &proof_ref.seq_id) {
            return Err(Error::WrongSequence);
        }
        if !matches!(proof_ref.seed_mode, SeedMode::Prefix) {
            return Err(Error::NotPrefixProof);
        }
        proof {
            prefix.lemma_verified();
            lemma_token_facts(prefix.domain_view(), prefix.proof_view(), root);
        }
        // `hyp`: the hypotheses of the completeness clauses, under which the advance succeeds.
        let ghost span = spec_leaf_span(proof_ref.height, proof_ref.unwritten);
        let ghost hyp = (self.state.n == 0
            && tail_digests@.len() == span
            && spec_verify_proof(prefix.domain_view(), abstract_peak_proof(&prefix.proof_view(), tail_digests@))
                == Some(root))
            || ((self.state.n as nat) < span
                && self.state.n as nat + tail_digests@.len() == span
                && (spec_seeds_agree(self.seq_id, self.state.n as nat, self.seeds_spec(), span, proof_ref.seeds@)
                    || exists|kr: Seed| self.seeds_from(kr) && spec_prefix_seeds_from(&prefix.proof_view(), kr))
                && (spec_verify_proof(prefix.domain_view(),
                        abstract_peak_proof(&prefix.proof_view(), self.state.history@ + tail_digests@)) == Some(root)
                    || spec_extension_accepted(prefix.domain_view(), &prefix.proof_view(), root,
                        self.state.n as nat, self.roots_spec(), tail_digests@, proof_ref.seeds@)));
        let height = proof_ref.height;
        let unwritten = proof_ref.unwritten;
        let pad = proof_ref.pad;
        let signature = proof_ref.signature;
        let prefix_seeds: &[Seed] = proof_ref.seeds.as_slice();
        let target_n = match tree_leaf_span(height, unwritten) {
            Some(n) => n,
            None => {
                // Unreachable: a verified proof satisfies the tree bounds.
                proof { assert(false); }
                return Err(Error::InvalidGeometry);
            }
        };
        // A verified proof has the minimal height for its span, so the tracker's type invariant
        // (minimal height for its count) holds after the advance.
        proof { assert(height as nat == spec_tree_height(target_n as nat)); }
        if self.state.n >= target_n {
            return Err(Error::StaleProof);
        }
        let needed = target_n - self.state.n;
        if (tail_digests.len() as u64) != needed {
            return Err(Error::CannotAdvance);
        }

        let ghost split: int = spec_ext_split(self.state.n as nat, target_n as nat);
        proof { lemma_ext_split(self.state.n, target_n); }
        let target_peaks = peaks(target_n);
        proof { crate::block::spec_peaks_len_bound(target_n); }
        let t_len = target_peaks.len();
        if prefix_seeds.len() != t_len {
            // Unreachable: a verified `Prefix` proof has one seed per block of `peaks(target_n)`.
            proof { assert(false); }
            return Err(Error::CannotAdvance);
        }

        // Ghost view of the advance: the new frontier `tp = peaks(target_n)` with the proof's
        // seeds `fs`, the tail digests `ds`, and the extension fold `g` (stored frontier, leaves
        // of `ds`, unwritten tail).
        let ghost n0 = self.state.n as nat;
        let ghost tp = target_peaks.view();
        let ghost ds = tail_digests@;
        let ghost roots = self.roots_spec();
        let ghost fs = prefix_seeds@;
        let ghost g = spec_ext_fold(self.seq_id, roots, n0, target_n as nat, fs, ds, pad, unwritten);
        proof {
            assert(spec_ext_ready(roots, n0, target_n as nat, ds, pad, height, unwritten, split));
            if hyp {
                // Then the seeds agree and `root` is the root of `g`, so every check passes.
                self.lemma_advance_ready(prefix.domain_view(), prefix.proof_view(), root, ds, target_n as nat, split);
            }
        }

        // Steps 3 and 4: the candidate frontier, block for block `peaks(target_n)`.
        let mut next_frontier = [zero_frontier_block(); 64];
        if !self.prefix_frontier(proof_ref, &target_peaks, target_n, tail_digests, &mut next_frontier) {
            return Err(Error::CannotAdvance);
        }
        let next_len = t_len;
        proof {
            assert forall|j: int| 0 <= j < next_len implies block_valid(next_frontier[j].block)
                && next_frontier[j].block == tp[j] && next_frontier[j].seed == fs[j]
                && next_frontier[j].root == spec_node_hash(g, tp[j]) by {
                assert(next_frontier[j] == next_frontier[j]);
            }
            assert(spec_frontier_blocks(next_frontier, next_len as nat) =~= tp);
        }
        let tree_root = match fold_frontier_root(
            &next_frontier,
            next_len,
            target_n,
            height,
            unwritten,
            pad,
        ) {
            Some(r) => r,
            None => return Err(Error::CannotAdvance),
        };
        proof {
            // The rebuilt root is the root of `g`.
            assert(spec_frontier_proj(next_frontier, next_len as nat)
                =~= Seq::new(tp.len(), |j: int| (tp[j].height, spec_node_hash(g, tp[j]))));
            lemma_ext_root(self.seq_id, roots, n0, target_n as nat, fs, ds, pad, height, unwritten, split, tree_root);
        }
        if !hashes_eq(&tree_root, &root) {
            return Err(Error::CannotAdvance);
        }
        proof {
            // The accepted root is the root of `g`, so the revealed-run proof of `ds` is accepted.
            assert(tree_root.0 =~= root.0);
            lemma_extension_accepted(prefix.domain_view(), proof_ref, root, roots, n0, target_n as nat, fs, ds, split);
        }

        let new_state = TrackerState {
            n: target_n,
            frontier: next_frontier,
            len: next_len,
            latest_height: height,
            latest_unwritten: unwritten,
            latest_pad: pad,
            latest_root: root,
            latest_sig: signature,
            #[cfg(verus_keep_ghost)]
            history: Ghost(self.state.history@ + ds),
        };
        proof {
            lemma_seeds_agree_split(self.seq_id, n0, self.seeds_spec(), target_n as nat, fs, split);
            self.lemma_commit(new_state, ds, fs, split);
        }
        self.state = new_state;
        proof { assert(self.seeds_spec() =~= fs); }
        Ok(target_n)
    }
}

} // verus!

#[cfg(not(verus_keep_ghost))]
impl core::fmt::Debug for FrontierTracker {
    /// Prints the sequence's identity and length only; not the frontier or leaves.
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("FrontierTracker")
            .field("domain", &self.domain())
            .field("author", &self.author())
            .field("seq_id", &self.seq_id())
            .field("len", &self.len())
            .finish_non_exhaustive()
    }
}
