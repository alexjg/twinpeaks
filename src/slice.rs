//! Boundary slices ([`slice_proof`]) and redaction for forks ([`redact_proof`]), without the
//! private key (specification §8).
//!
//! Any party holding a [`PeakProof`], without the author's Ed25519 private key or
//! [`RootSeed`](crate::RootSeed), can restrict the proof to any non-empty subset of its revealed
//! leaves with `O(entries.len() + hashes.len() + height)` hashing work and memory, without
//! expanding hidden runs or padding (see [`slice_proof`] for the full cost):
//!
//! - Boundary slicing ([`slice_proof`], [`slice_proof_with`]) keeps [`SeedMode::Prefix`] (the
//!   prefix seeds), `proof.unwritten` and `proof.pad`, and replaces newly hidden runs with the
//!   hashes of their covers. It is used when splitting a sequence across transport or storage
//!   fragments that a third party may later reunite into one full-tree proof with
//!   [`reunite_proof`](crate::reunite_proof).
//! - Redaction ([`redact_proof`], [`redact_proof_with`]) emits [`SeedMode::Revealed`], with seeds
//!   only for blocks of kept leaves, and merges any unwritten leaves into the trailing hidden run
//!   (`unwritten = 0`, `pad = None`). Excised digests stay blinded by 128-bit salts whose
//!   ancestor seeds are absent from the output. Because padding blocks are blinded by the dropped
//!   per-signature pad, no hidden hash is recognisable as padding, and the pre-fork leaf count
//!   `n` is hidden within `(2^(height - 1), 2^height]`.
//!
//! Both operations take a [`KeepPredicate`] (or, in the `_with` forms, a closure) that is called
//! once per revealed leaf with its index and its entry, so callers can select by commit
//! directly.
//!
//! Slicing composes: a boundary slice can be sliced or redacted again, and a redacted proof can
//! be redacted again, down to any non-empty subset of the remaining revealed leaves. Redaction
//! hides the excised leaves only once every unredacted copy is destroyed (see [`redact_proof`]).
//!
//! Both operations succeed on every proof the specification accepts, under any domain and with
//! any signature, when `keep` keeps at least one revealed leaf; boundary slicing also needs a
//! proof that carries prefix seeds. On a structurally well-formed proof (which every accepted
//! proof is) the only possible errors are [`Error::MissingPrefixSeeds`] (boundary slicing only),
//! [`Error::UnresolvedEntry`] and [`Error::EmptySlice`], each exactly when its condition holds (see
//! the error sections of [`slice_proof`] and [`redact_proof`]; proved in Verus).
//!
//! # Examples
//!
//! ```
//! use ed25519_dalek::{Signer, SigningKey};
//! use twinpeaks::{
//!     Digest, Domain, IdentityResolver, PublicKey, RootSeed, SeedMode, Signature, Writer,
//!     redact_proof_with, slice_proof_with, verify_proof,
//! };
//!
//! let sk = SigningKey::from_bytes(&[21u8; 32]);
//! let author = PublicKey(sk.verifying_key().to_bytes());
//! let domain = Domain::from_context(b"slice-demo");
//! let mut writer = Writer::new(domain, author, RootSeed::from_bytes([6u8; 16]));
//!
//! let leaves: Vec<Digest> = (0..5u8).map(|i| Digest([i; 32])).collect();
//! for &d in &leaves {
//!     writer.step(&[], d, |m| Signature(sk.sign(m).to_bytes())).unwrap();
//! }
//! // One full-tree proof over the writer's whole session.
//! let full = writer.full_proof().unwrap();
//! let root = verify_proof(&domain, &full, &IdentityResolver).unwrap().root();
//!
//! // 1. The boundary slice [2, 5) keeps SeedMode::Prefix for later reunification.
//! let boundary = slice_proof_with(&full, |d| Some(*d), |idx, _| idx >= 2).unwrap();
//! assert_eq!(boundary.seed_mode, SeedMode::Prefix);
//! assert_eq!(boundary.entries.len(), 3);
//! assert_eq!(verify_proof(&domain, &boundary, &IdentityResolver).unwrap().root(), root);
//!
//! // 2. A redacted proof for a fork keeping {0, 1, 2}, selected by entry, omits the wider seeds
//! //    and hides the unwritten count.
//! let kept = &leaves[..3];
//! let forked = redact_proof_with(&full, |d| Some(*d), |_, d| kept.contains(d)).unwrap();
//! assert_eq!(forked.seed_mode, SeedMode::Revealed);
//! assert_eq!(forked.unwritten, 0);
//! assert_eq!(forked.pad, None);
//! assert_eq!(verify_proof(&domain, &forked, &IdentityResolver).unwrap().root(), root);
//! ```
use crate::block::{Block, Blocks, CoverIter, peaks, step_block};
#[cfg(verus_keep_ghost)]
use crate::block::{
    block_end_excl, block_size, block_subset, block_valid, pow2, pow2_64_eq, pow2_pos,
    pow2_u64_shift, spec_cover, spec_cover_valid_tiling, valid_tiling,
};
#[cfg(verus_keep_ghost)]
use crate::domain::Domain;
use crate::domain::{hash_leaf, hash_unwritten};
#[cfg(verus_keep_ghost)]
use crate::ggm::spec_derive_subseed;
use crate::ggm::{BlockSaltCursor, SpineCache};
use crate::merkle::TrackedMerkleStack;
#[cfg(verus_keep_ghost)]
use crate::merkle::verus_proofs::{
    lemma_stack_at_empty, lemma_stack_at_push, lemma_stack_at_single, spec_feed_tracked,
    spec_has_block, spec_stack_at,
};
use crate::proof::{PeakProof, SeedMode, tree_leaf_span};
#[cfg(verus_keep_ghost)]
use crate::proof::{spec_leaf_span, spec_tree_bounds};
#[cfg(verus_keep_ghost)]
use crate::spec::spec_verify_resolved;
#[cfg(verus_keep_ghost)]
use crate::spec::{
    spec_derive_from_cover, spec_proof_revealed_pairs, spec_revealed_blocks, spec_revealed_pairs,
    spec_revealed_total, spec_sum_runs,
};
use crate::types::{Error, NodeHash, Seed, SequenceId};
use crate::verify::{CoveringSeedCursor, DigestResolver};
#[cfg(verus_keep_ghost)]
use crate::verify::{entries_resolve, resolved_digests};
use alloc::vec::Vec;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/slice.rs"]
pub mod verus_proofs;
#[cfg(verus_keep_ghost)]
use verus_proofs::{
    lemma_accepted_well_formed, lemma_derive_leaf, lemma_derive_leaf_own, lemma_derive_some_subset,
    lemma_emit_ready, lemma_filter_elems, lemma_filter_empty, lemma_filter_push,
    lemma_leaf_run_frames_split, lemma_pair_push, lemma_revealed_blocks_revealed,
    lemma_revealed_blocks_unfold, lemma_revealed_pairs_entries_push,
    lemma_revealed_pairs_extend_last, lemma_revealed_pairs_len, lemma_revealed_pairs_push,
    lemma_revealed_pairs_unfold_hidden, lemma_revealed_pairs_unfold_revealed,
    lemma_revealed_total_push, lemma_run_hidden_next, lemma_seeds_derived_concat,
    lemma_slice_accepts, lemma_slice_fold_unfold_hidden, lemma_slice_fold_unfold_revealed,
    lemma_sorted_concat, lemma_sorted_take, lemma_subset_height, lemma_walk_ready_end,
    lemma_walk_ready_init, lemma_walk_ready_next, lemma_walk_ready_run, spec_blocks_sorted,
    spec_hidden_frames, spec_hidden_run_blocks, spec_input_fold, spec_leaf_frame, spec_leaf_pairs,
    spec_leaf_run_frames, spec_leaf_salt, spec_pair_blocks, spec_pair_seeds, spec_reveals_leaf,
    spec_run_hidden, spec_seeds_derived, spec_slice_fold, spec_unwritten_frames, spec_walk_ready,
};

verus! {

/// Predicate selecting which revealed leaves to retain during [`slice_proof`] and
/// [`redact_proof`].
///
/// Called exactly once per leaf that is revealed in the input [`PeakProof`], in ascending index
/// order, with that leaf's sequence index (`0 <= leaf_index < s`, where `s` is the proof's span)
/// and its entry from [`PeakProof::entries`]. Leaves that are already hidden stay hidden. Callers
/// outside Verus can pass a plain closure `Fn(u64, &R) -> bool` via [`slice_proof_with`] or
/// [`redact_proof_with`].
pub trait KeepPredicate<R> {
    spec fn spec_keep(&self, leaf_index: u64, entry: R) -> bool;

    /// Return `true` to keep the revealed leaf at sequence index `leaf_index` whose entry is
    /// `entry`, or `false` to excise it into a hidden run.
    fn keep(&self, leaf_index: u64, entry: &R) -> (out: bool)
        ensures out == self.spec_keep(leaf_index, *entry);
}

/// The keep predicate as a filter over `(leaf_index, entry)` pairs.
pub open spec fn spec_keep_pair<R, K: KeepPredicate<R>>(keep: &K) -> spec_fn((u64, R)) -> bool {
    |x: (u64, R)| keep.spec_keep(x.0, x.1)
}

/// The `(blocks, seeds)` pairs from which the seed of each block of `proof`'s revealed runs is
/// derived (§5 step 4): its covering seeds under `Prefix` (`cover(0, s)` with `seeds`) or
/// `LooseStep` (`step_block(s)` with `seeds`), and under `Revealed` the blocks of its revealed
/// runs paired in order with `seeds`.
pub open spec fn spec_seed_sources<R>(proof: &PeakProof<R>) -> (Seq<Block>, Seq<Seed>) {
    let n = spec_leaf_span(proof.height, proof.unwritten);
    match proof.seed_mode {
        SeedMode::Revealed => (spec_revealed_blocks(0, proof.first_hidden, proof.run_lengths@), proof.seeds@),
        SeedMode::Prefix => (crate::block::spec_peaks(n), proof.seeds@),
        SeedMode::LooseStep => (seq![crate::block::spec_step_block(n)], proof.seeds@),
    }
}

/// The structure the slicers need of `proof`, which does not depend on the domain, the author key
/// or the signature: tree bounds, a pad exactly when the tree has padding, positive runs that sum
/// to the leaf span, one entry per revealed leaf, one hash per block of the covers of the hidden
/// runs, and the seeds §5 consumes: one per block of `peaks(span)` under `Prefix`, one per block of
/// the covers of the revealed runs under `Revealed`, and under `LooseStep` one, for the step
/// block, which contains every revealed block. The specification's acceptance of `proof` under
/// any domain implies it (`verus_proofs::lemma_accepted_well_formed`).
pub open spec fn spec_slice_well_formed<R>(proof: &PeakProof<R>) -> bool {
    let n = spec_leaf_span(proof.height, proof.unwritten);
    let runs = proof.run_lengths@;
    let rb = spec_revealed_blocks(0, proof.first_hidden, runs);
    &&& spec_tree_bounds(proof.height, proof.unwritten)
    &&& (proof.pad is Some <==> proof.unwritten > 0)
    &&& runs.len() >= 1
    &&& (forall|i: int| 0 <= i < runs.len() ==> runs[i] >= 1)
    &&& spec_sum_runs(runs) == n
    &&& proof.entries@.len() == spec_revealed_total(proof.first_hidden, runs)
    &&& proof.hashes@.len() == spec_revealed_blocks(0, !proof.first_hidden, runs).len()
    &&& match proof.seed_mode {
        SeedMode::Prefix => proof.seeds@.len() == crate::block::spec_peaks(n).len(),
        SeedMode::Revealed => proof.seeds@.len() == rb.len(),
        SeedMode::LooseStep => proof.seeds@.len() == 1 && forall|j: int| 0 <= j < rb.len()
            ==> block_subset(#[trigger] rb[j], crate::block::spec_step_block(n)),
    }
}

/// `proof` carries the prefix seeds a boundary slice keeps: it is a `Prefix` proof, or a
/// `LooseStep` proof of span 1 (whose step block is `peaks(1)`).
pub open spec fn spec_carries_prefix_seeds<R>(proof: &PeakProof<R>) -> bool {
    proof.seed_mode == SeedMode::Prefix
        || (proof.seed_mode == SeedMode::LooseStep && spec_leaf_span(proof.height, proof.unwritten) == 1)
}

/// `proof` is well formed for the slicers and, for a boundary slice (`!redact`), carries prefix
/// seeds (opaque, to keep `slice_impl` small).
#[verifier::opaque]
spec fn spec_slice_ready<R>(proof: &PeakProof<R>, redact: bool) -> bool {
    &&& spec_slice_well_formed(proof)
    &&& (redact || spec_carries_prefix_seeds(proof))
}

/// The header facts of a ready input that `slice_impl` checks before its walk, and readiness of
/// the walk.
#[cfg(verus_keep_ghost)]
proof fn lemma_slice_ready_header<R>(proof: &PeakProof<R>, redact: bool)
    requires spec_slice_ready(proof, redact),
    ensures
        spec_tree_bounds(proof.height, proof.unwritten),
        proof.pad is Some <==> proof.unwritten > 0,
        redact || spec_carries_prefix_seeds(proof),
        proof.run_lengths@.len() >= 1,
        proof.seed_mode == SeedMode::Prefix ==> proof.seeds@.len()
            == crate::block::spec_peaks(spec_leaf_span(proof.height, proof.unwritten)).len(),
        proof.seed_mode == SeedMode::LooseStep ==> proof.seeds@.len() == 1,
        spec_walk_ready(proof, 0, proof.first_hidden, 0, 0, 0, 0),
{
    reveal(spec_slice_ready);
    lemma_walk_ready_init(proof);
}

/// For a ready input, what `emit_outputs` needs to succeed on output runs that reveal the input's
/// revealed pairs filtered by `keep` and end at the output's span (see `lemma_emit_ready`).
#[cfg(verus_keep_ghost)]
proof fn lemma_slice_ready_emit<R, Res: DigestResolver<R>, K: KeepPredicate<R>>(
    proof: &PeakProof<R>,
    resolver: &Res,
    keep: &K,
    redact: bool,
    fh: bool,
    runs: Seq<u64>,
    entries: Seq<R>,
)
    requires
        spec_slice_ready(proof, redact),
        spec_sum_runs(runs) == (if redact { pow2(proof.height as nat) } else {
            spec_leaf_span(proof.height, proof.unwritten) }),
        forall|i: int| 0 <= i < runs.len() ==> runs[i] >= 1,
        spec_revealed_pairs(0, fh, runs, entries) == spec_proof_revealed_pairs(proof).filter(spec_keep_pair(keep)),
    ensures
        forall|i: int| 0 <= i < spec_hidden_run_blocks(0, fh, runs).len() ==> spec_has_block(
            spec_feed_tracked(Seq::empty(), Seq::empty(), spec_input_fold(proof, resolver)).1,
            #[trigger] spec_hidden_run_blocks(0, fh, runs)[i]),
        redact ==> ({
            let src = spec_seed_sources(proof);
            &&& spec_blocks_sorted(src.0)
            &&& forall|i: int| 0 <= i < spec_revealed_blocks(0, fh, runs).len() ==> spec_derive_from_cover(
                proof.seq_id, src.0, src.1, #[trigger] spec_revealed_blocks(0, fh, runs)[i]) is Some
        }),
{
    reveal(spec_slice_ready);
    lemma_emit_ready(proof, resolver, keep, redact, fh, runs, entries);
}

/// Output runs and entries under construction: `(first_hidden, run_lengths)` with adjacent
/// same-kind segments coalesced, the kind of the last run, the leaf count `total` covered so far,
/// and the kept entries.
struct SliceOut<R> {
    first_hidden: bool,
    last_hidden: bool,
    run_lengths: Vec<u64>,
    total: u64,
    entries: Vec<R>,
}

impl<R: Copy> SliceOut<R> {
    spec fn runs_wf(&self) -> bool {
        &&& self.total as nat == spec_sum_runs(self.run_lengths@)
        &&& forall|i: int| 0 <= i < self.run_lengths@.len() ==> self.run_lengths@[i] >= 1
        &&& (self.run_lengths@.len() >= 1 ==> self.last_hidden
            == spec_run_hidden(self.first_hidden, (self.run_lengths@.len() - 1) as nat))
    }

    spec fn wf(&self) -> bool {
        &&& self.runs_wf()
        &&& self.entries@.len() == spec_revealed_total(self.first_hidden, self.run_lengths@)
    }

    spec fn pairs(&self) -> Seq<(u64, R)> {
        spec_revealed_pairs(0, self.first_hidden, self.run_lengths@, self.entries@)
    }

    fn new() -> (out: Self)
        ensures
            out.wf(),
            out.total == 0,
            out.run_lengths@.len() == 0,
            out.pairs() == Seq::<(u64, R)>::empty(),
    {
        SliceOut {
            first_hidden: false,
            last_hidden: false,
            run_lengths: Vec::new(),
            total: 0,
            entries: Vec::new(),
        }
    }

    /// Push a positive-length `(is_hidden, len)` segment into `(first_hidden, run_lengths)`,
    /// coalescing adjacent same-kind segments by summing `u64` lengths. A revealed segment's
    /// entries must already be in `entries`.
    fn push_segment(&mut self, is_hidden: bool, len: u64, max_total: u64) -> (out: Result<(), Error>)
        requires
            len >= 1,
            old(self).total <= max_total,
            old(self).runs_wf(),
            old(self).entries@.len() == spec_revealed_total(old(self).first_hidden, old(self).run_lengths@)
                + (if is_hidden { 0nat } else { len as nat }),
        ensures
            final(self).entries@ == old(self).entries@,
            (old(self).total as nat) + (len as nat) <= max_total as nat ==> out is Ok,
            out is Ok ==> ({
                &&& final(self).wf()
                &&& final(self).total <= max_total
                &&& final(self).total as nat == old(self).total as nat + len as nat
                &&& final(self).run_lengths@.len() >= 1
                &&& final(self).pairs() == spec_revealed_pairs(
                    0, old(self).first_hidden, old(self).run_lengths@, old(self).entries@,
                ) + (if is_hidden {
                    Seq::empty()
                } else {
                    spec_leaf_pairs(
                        old(self).total as nat,
                        len as nat,
                        old(self).entries@,
                        spec_revealed_total(old(self).first_hidden, old(self).run_lengths@),
                    )
                })
            }),
    {
        if len > max_total - self.total {
            return Err(Error::InvalidRuns);
        }
        let ghost prev_runs = self.run_lengths@;
        let ghost prev_fh = self.first_hidden;
        let ghost ents = self.entries@;
        if self.run_lengths.is_empty() {
            self.first_hidden = is_hidden;
            self.last_hidden = is_hidden;
            self.run_lengths.push(len);
            proof {
                assert(self.run_lengths@ =~= prev_runs.push(len));
                lemma_sum_runs_push(prev_runs, len);
                lemma_revealed_total_push(is_hidden, prev_runs, len);
                lemma_revealed_pairs_push(0, is_hidden, prev_runs, len, ents);
                assert(spec_revealed_pairs(0, prev_fh, prev_runs, ents) =~= Seq::empty());
                assert(spec_revealed_pairs(0, is_hidden, prev_runs, ents) =~= Seq::empty());
            }
        } else if self.last_hidden == is_hidden {
            let prev_val = match self.run_lengths.pop() {
                Some(v) => v,
                None => {
                    assert(false);
                    0u64
                }
            };
            proof {
                lemma_sum_runs_last_le(prev_runs);
            }
            let next_val = prev_val + len;
            self.run_lengths.push(next_val);
            proof {
                assert(self.run_lengths@ =~= prev_runs.update((prev_runs.len() - 1) as int, next_val));
                lemma_sum_runs_set_last(prev_runs, next_val);
                lemma_revealed_pairs_extend_last(0, prev_fh, prev_runs, len, ents);
            }
        } else {
            self.last_hidden = is_hidden;
            self.run_lengths.push(len);
            proof {
                lemma_sum_runs_push(prev_runs, len);
                lemma_run_hidden_next(prev_fh, (prev_runs.len() - 1) as nat);
                lemma_revealed_total_push(prev_fh, prev_runs, len);
                lemma_revealed_pairs_push(0, prev_fh, prev_runs, len, ents);
            }
        }
        self.total += len;
        Ok(())
    }

    /// Record one revealed input leaf at index `total` with entry `entry`: append `entry` and a
    /// revealed segment of 1 if `kept`, a hidden segment of 1 otherwise.
    fn push_leaf(&mut self, entry: R, kept: bool, max_total: u64) -> (out: Result<(), Error>)
        requires
            old(self).wf(),
            old(self).total <= max_total,
        ensures
            (old(self).total as nat) + 1 <= max_total as nat ==> out is Ok,
            out is Ok ==> ({
                &&& final(self).wf()
                &&& final(self).total <= max_total
                &&& final(self).total as nat == old(self).total as nat + 1
                &&& final(self).run_lengths@.len() >= 1
                &&& final(self).pairs() == if kept {
                    old(self).pairs().push((old(self).total, entry))
                } else {
                    old(self).pairs()
                }
            }),
    {
        let ghost prev = *self;
        if kept {
            self.entries.push(entry);
            proof {
                lemma_revealed_pairs_entries_push(0, prev.first_hidden, prev.run_lengths@, prev.entries@, entry);
            }
        }
        let r = self.push_segment(!kept, 1, max_total);
        proof {
            if kept && r is Ok {
                assert(spec_leaf_pairs(
                    prev.total as nat,
                    1,
                    prev.entries@.push(entry),
                    spec_revealed_total(prev.first_hidden, prev.run_lengths@),
                ) =~= seq![(prev.total, entry)]);
            }
            if !kept && r is Ok {
                assert(prev.pairs() + Seq::empty() =~= prev.pairs());
            }
        }
        r
    }
}

#[cfg(verus_keep_ghost)]
proof fn lemma_sum_runs_last_le(s: Seq<u64>)
    requires s.len() >= 1,
    ensures s.last() as nat <= spec_sum_runs(s),
    decreases s.len(),
{
    if s.len() == 1 {
        assert(s.skip(1) =~= Seq::empty());
    } else {
        assert(s.skip(1).last() == s.last());
        lemma_sum_runs_last_le(s.skip(1));
    }
}

#[cfg(verus_keep_ghost)]
proof fn lemma_sum_runs_push(s: Seq<u64>, x: u64)
    ensures spec_sum_runs(s.push(x)) == spec_sum_runs(s) + x as nat,
    decreases s.len(),
{
    if s.len() == 0 {
        assert(s.push(x)[0] == x);
        assert(s.push(x).skip(1) =~= Seq::empty());
        assert(spec_sum_runs(Seq::empty()) == 0);
    } else {
        assert(s.push(x)[0] == s[0]);
        assert(s.push(x).skip(1) =~= s.skip(1).push(x));
        lemma_sum_runs_push(s.skip(1), x);
    }
}

#[cfg(verus_keep_ghost)]
proof fn lemma_sum_runs_set_last(s: Seq<u64>, new_val: u64)
    requires s.len() >= 1,
    ensures
        spec_sum_runs(s.update((s.len() - 1) as int, new_val))
            == (spec_sum_runs(s) - s.last() as nat) + new_val as nat,
    decreases s.len(),
{
    let upd = s.update((s.len() - 1) as int, new_val);
    if s.len() == 1 {
        assert(upd.skip(1) =~= Seq::empty());
        assert(s.skip(1) =~= Seq::empty());
    } else {
        assert(upd[0] == s[0]);
        assert(upd.skip(1) =~= s.skip(1).update((s.skip(1).len() - 1) as int, new_val));
        assert(s.skip(1).last() == s.last());
        lemma_sum_runs_last_le(s.skip(1));
        lemma_sum_runs_set_last(s.skip(1), new_val);
    }
}

/// Left-to-right cursor over `(block, seed)` source pairs deriving the seeds of blocks requested
/// in increasing position, with a [`SpineCache`] reusing GGM nodes under the current source block.
struct SeedCursor {
    idx: usize,
    spine: Option<SpineCache>,
}

impl SeedCursor {
    /// Every source block before the cursor ends by `min_pos`, and the spine (if any) is rooted at
    /// the source pair under the cursor.
    spec fn inv(&self, seq_id: SequenceId, cs: Seq<(Block, Seed)>, min_pos: nat) -> bool {
        &&& self.idx <= cs.len()
        &&& forall|j: int| 0 <= j < self.idx ==> block_end_excl(#[trigger] cs[j].0) <= min_pos
        &&& match self.spine {
            Some(sc) => {
                &&& (self.idx as int) < cs.len()
                &&& sc.inv()
                &&& sc.root_block() == cs[self.idx as int].0
                &&& sc.root_seed_spec() == cs[self.idx as int].1
                &&& sc.seq_id_spec() == seq_id
            },
            None => true,
        }
    }

    fn new() -> (out: Self)
        ensures out.idx == 0 && out.spine is None,
    {
        SeedCursor { idx: 0, spine: None }
    }

    /// Derive `seed(target)` from the first source pair whose block contains it, for targets
    /// requested at non-decreasing positions; `None` if the source block at the cursor does not
    /// contain `target`.
    fn derive(&mut self, seq_id: &SequenceId, cs: &[(Block, Seed)], target: Block) -> (out: Option<Seed>)
        requires
            old(self).inv(*seq_id, cs@, target.start as nat),
            block_valid(target),
            forall|j: int| 0 <= j < cs@.len() ==> block_valid(cs@[j].0),
        ensures
            final(self).inv(*seq_id, cs@, block_end_excl(target)),
            out is Some ==> spec_derive_from_cover(*seq_id, spec_pair_blocks(cs@), spec_pair_seeds(cs@), target) == out,
            (spec_blocks_sorted(spec_pair_blocks(cs@))
                && spec_derive_from_cover(*seq_id, spec_pair_blocks(cs@), spec_pair_seeds(cs@), target) is Some)
                ==> out is Some,
    {
        let ghost bv = spec_pair_blocks(cs@);
        let ghost complete = spec_blocks_sorted(bv)
            && spec_derive_from_cover(*seq_id, bv, spec_pair_seeds(cs@), target) is Some;
        let ghost mut cj: int = 0;
        proof {
            if complete {
                // The source block that contains `target`.
                lemma_derive_some_subset(*seq_id, bv, spec_pair_seeds(cs@), target);
                cj = choose|j: int| 0 <= j < bv.len() && block_subset(target, #[trigger] bv[j]);
            }
        }
        let len = cs.len();
        while self.idx < len && cs[self.idx].0.end_excl() <= target.start
            invariant
                self.idx <= len,
                len == cs@.len(),
                block_valid(target),
                forall|j: int| 0 <= j < cs@.len() ==> block_valid(cs@[j].0),
                forall|j: int| 0 <= j < self.idx ==> block_end_excl(#[trigger] cs@[j].0) <= target.start as nat,
                match self.spine {
                    Some(sc) => {
                        &&& (self.idx as int) < cs@.len()
                        &&& sc.inv()
                        &&& sc.root_block() == cs@[self.idx as int].0
                        &&& sc.root_seed_spec() == cs@[self.idx as int].1
                        &&& sc.seq_id_spec() == *seq_id
                    },
                    None => true,
                },
            decreases len - self.idx,
        {
            self.idx += 1;
            self.spine = None;
        }
        proof {
            pow2_pos(target.height as nat);
            if complete {
                // Source blocks before the cursor end by `target.start`, so the containing block is
                // at or after it; one strictly between would end after `target.start` and before it.
                assert(bv[cj] == cs@[cj].0);
                assert(cj >= self.idx);
                if (self.idx as int) < cj {
                    assert(bv[self.idx as int] == cs@[self.idx as int].0);
                    assert(block_end_excl(bv[self.idx as int]) <= bv[cj].start as nat);
                    assert(false);
                }
                lemma_subset_height(target, bv[cj]);
            }
        }
        if self.idx >= len {
            return None;
        }
        let anc = cs[self.idx].0;
        if target.height > anc.height || !target.is_subset_of(&anc) {
            return None;
        }
        let s_anc = cs[self.idx].1;
        let mut sc = match self.spine.take() {
            Some(existing) => existing,
            None => SpineCache::new(*seq_id, anc, s_anc),
        };
        let derived = sc.derive(target);
        self.spine = Some(sc);
        proof {
            let bs = spec_pair_blocks(cs@);
            let ss = spec_pair_seeds(cs@);
            assert forall|j: int| 0 <= j < self.idx implies block_end_excl(bs[j]) <= target.start as nat by {
                assert(bs[j] == cs@[j].0);
            }
            crate::verify::verus_proofs::spec_derive_from_cover_skip(*seq_id, bs, ss, target, self.idx as int);
            assert(bs.skip(self.idx as int)[0] == anc);
            assert(ss.skip(self.idx as int)[0] == s_anc);
        }
        Some(derived)
    }
}

/// Stream the leaf salts of one revealed input cover block `b` with seed `s_b`: replay each leaf
/// hash into `stack` and record each leaf in `out`, kept or excised as `keep` decides.
#[allow(clippy::too_many_arguments)]
fn slice_revealed_block<R: Copy, Res: DigestResolver<R>, K: KeepPredicate<R>>(
    proof: &PeakProof<R>,
    b: Block,
    s_b: Seed,
    resolver: &Res,
    keep: &K,
    out_cap: u64,
    entry_idx: &mut usize,
    stack: &mut TrackedMerkleStack,
    out: &mut SliceOut<R>,
) -> (res: Result<(), Error>)
    requires
        block_valid(b),
        block_end_excl(b) <= out_cap as nat,
        (out_cap as nat) <= pow2(63),
        old(out).wf(),
        old(out).total == b.start,
        *old(entry_idx) <= proof.entries@.len(),
        old(stack).valid(),
        spec_stack_at(old(stack).stack_view(), b.start as nat),
        forall|l: nat| b.start as nat <= l < block_end_excl(b) ==> #[trigger] spec_leaf_salt(
            proof.seq_id, spec_seed_sources(proof).0, spec_seed_sources(proof).1, l,
        ) == spec_derive_subseed(proof.seq_id, b.height as nat, b.start as nat, s_b, 0, l),
    ensures
        final(stack).valid(),
        *final(entry_idx) <= proof.entries@.len(),
        res is Ok ==> spec_stack_at(final(stack).stack_view(), block_end_excl(b)),
        (*old(entry_idx) as nat + block_size(b) <= proof.entries@.len()
            && forall|j: int| *old(entry_idx) <= j < *old(entry_idx) + block_size(b)
                ==> (#[trigger] resolver.spec_resolve(proof.entries@[j])) is Some)
            ==> res is Ok,
        *old(entry_idx) as nat + block_size(b) <= proof.entries@.len()
            ==> (res is Ok || res->Err_0 == Error::UnresolvedEntry),
        res is Ok ==> forall|j: int| *old(entry_idx) <= j < *final(entry_idx)
            ==> (#[trigger] resolver.spec_resolve(proof.entries@[j])) is Some,
        res is Ok ==> ({
            &&& *final(entry_idx) as nat == *old(entry_idx) as nat + block_size(b)
            &&& (final(stack).stack_view(), final(stack).recorded_view()) == spec_feed_tracked(
                old(stack).stack_view(),
                old(stack).recorded_view(),
                spec_leaf_run_frames(
                    proof.seq_id, spec_seed_sources(proof).0, spec_seed_sources(proof).1, resolver,
                    b.start as nat, block_size(b), proof.entries@, *old(entry_idx) as nat,
                ),
            )
            &&& final(out).wf()
            &&& final(out).total as nat == block_end_excl(b)
            &&& final(out).pairs() == old(out).pairs() + spec_leaf_pairs(
                b.start as nat,
                block_size(b),
                proof.entries@,
                *old(entry_idx) as nat,
            ).filter(spec_keep_pair(keep))
        }),
{
    let ghost start_entry = *entry_idx;
    let ghost src = spec_seed_sources(proof);
    let ghost all_salts = crate::ggm::spec_stream_block_salts(proof.seq_id, b.height as nat, b.start as nat, s_b);
    let mut cursor = BlockSaltCursor::new(proof.seq_id, b, s_b);
    proof {
        crate::ggm::spec_stream_block_salts_len(proof.seq_id, b.height as nat, b.start as nat, s_b);
        lemma_filter_empty(spec_leaf_pairs(b.start as nat, 0, proof.entries@, start_entry as nat), spec_keep_pair(keep));
        assert(old(out).pairs() + Seq::<(u64, R)>::empty() =~= old(out).pairs());
        assert(all_salts.skip(0) =~= all_salts);
        assert(spec_leaf_run_frames(proof.seq_id, src.0, src.1, resolver, b.start as nat, 0, proof.entries@, start_entry as nat)
            =~= Seq::<(Block, NodeHash)>::empty());
    }
    let mut leaf_pos: u64 = b.start;
    while !cursor.is_empty()
        invariant
            stack.valid(),
            cursor.inv(),
            src == spec_seed_sources(proof),
            all_salts == crate::ggm::spec_stream_block_salts(proof.seq_id, b.height as nat, b.start as nat, s_b),
            all_salts.len() == block_size(b),
            cursor.remaining_salts() == all_salts.skip((leaf_pos - b.start) as int),
            forall|l: nat| b.start as nat <= l < block_end_excl(b) ==> #[trigger] spec_leaf_salt(
                proof.seq_id, src.0, src.1, l,
            ) == spec_derive_subseed(proof.seq_id, b.height as nat, b.start as nat, s_b, 0, l),
            (stack.stack_view(), stack.recorded_view()) == spec_feed_tracked(
                old(stack).stack_view(),
                old(stack).recorded_view(),
                spec_leaf_run_frames(
                    proof.seq_id, src.0, src.1, resolver, b.start as nat, (leaf_pos - b.start) as nat,
                    proof.entries@, start_entry as nat,
                ),
            ),
            b.start <= leaf_pos,
            (leaf_pos as nat) + cursor.remaining_salts().len() == block_end_excl(b),
            block_end_excl(b) <= out_cap as nat,
            (out_cap as nat) <= pow2(63),
            block_valid(b),
            spec_stack_at(stack.stack_view(), leaf_pos as nat),
            start_entry == *old(entry_idx),
            forall|j: int| start_entry <= j < *entry_idx
                ==> (#[trigger] resolver.spec_resolve(proof.entries@[j])) is Some,
            out.wf(),
            out.total == leaf_pos,
            *entry_idx as nat == start_entry as nat + (leaf_pos - b.start) as nat,
            *entry_idx <= proof.entries@.len(),
            out.pairs() == old(out).pairs() + spec_leaf_pairs(
                b.start as nat,
                (leaf_pos - b.start) as nat,
                proof.entries@,
                start_entry as nat,
            ).filter(spec_keep_pair(keep)),
        decreases cursor.remaining_salts().len(),
    {
        let salt = match cursor.next_salt() {
            Some(s) => s,
            None => {
                assert(false);
                Seed([0u8; 16])
            }
        };
        if *entry_idx >= proof.entries.len() {
            return Err(Error::InvalidEntries);
        }
        let entry_ref = proof.entries[*entry_idx];
        proof {
            assert(proof.entries@[*entry_idx as int] == entry_ref);
        }
        *entry_idx += 1;
        let d = match resolver.resolve(&entry_ref) {
            Some(d) => d,
            None => return Err(Error::UnresolvedEntry),
        };
        proof {
            assert(resolver.spec_resolve(proof.entries@[*entry_idx - 1]) is Some);
        }
        let leaf_h = hash_leaf(&d, &salt, &proof.seq_id);
        let ghost k0 = (leaf_pos - b.start) as nat;
        let ghost prev_frames = spec_leaf_run_frames(
            proof.seq_id, src.0, src.1, resolver, b.start as nat, k0, proof.entries@, start_entry as nat,
        );
        proof {
            pow2_64_eq();
            assert(pow2(0) == 1);
            lemma_stack_at_push(stack.stack_view(), stack.recorded_view(), Block { height: 0, start: leaf_pos }, leaf_h);
        }
        if stack.push_and_merge(Block { height: 0, start: leaf_pos }, leaf_h).is_err() {
            return Err(Error::InvalidGeometry);
        }
        proof {
            crate::ggm::spec_stream_block_salts_index(proof.seq_id, b.height as nat, b.start as nat, s_b, k0);
            assert(all_salts.skip(k0 as int)[0] == all_salts[k0 as int]);
            assert(salt == spec_leaf_salt(proof.seq_id, src.0, src.1, leaf_pos as nat));
            let fr = spec_leaf_frame(proof.seq_id, src.0, src.1, resolver, leaf_pos as nat, entry_ref);
            assert(fr == (Block { height: 0, start: leaf_pos }, leaf_h));
            assert(proof.entries@[start_entry + k0] == entry_ref);
            assert(prev_frames.push(fr) =~= spec_leaf_run_frames(
                proof.seq_id, src.0, src.1, resolver, b.start as nat, k0 + 1, proof.entries@, start_entry as nat,
            ));
            crate::merkle::verus_proofs::lemma_feed_tracked_push(
                old(stack).stack_view(), old(stack).recorded_view(), prev_frames, fr,
            );
            assert(all_salts.skip(k0 as int).skip(1) =~= all_salts.skip(k0 + 1 as int));
        }
        let kept = keep.keep(leaf_pos, &entry_ref);
        let ghost k = (leaf_pos - b.start) as nat;
        let ghost prev = spec_leaf_pairs(b.start as nat, k, proof.entries@, start_entry as nat);
        let ghost prev_out = out.pairs();
        if out.push_leaf(entry_ref, kept, out_cap).is_err() {
            return Err(Error::InvalidRuns);
        }
        proof {
            assert(spec_leaf_pairs(b.start as nat, k + 1, proof.entries@, start_entry as nat)
                =~= prev.push((leaf_pos, entry_ref)));
            lemma_filter_push(prev, (leaf_pos, entry_ref), spec_keep_pair(keep));
            if kept {
                assert(prev_out.push((leaf_pos, entry_ref)) =~= old(out).pairs()
                    + prev.filter(spec_keep_pair(keep)).push((leaf_pos, entry_ref)));
            }
        }
        leaf_pos += 1;
    }
    Ok(())
}

/// Walk one revealed input run `[pos, pos + c)`: obtain the seed of each block of
/// `cover(pos, c)` (derived from the covering seeds, or under `SeedMode::Revealed` consumed from
/// `proof.seeds` and recorded in `cover_seeds`) and slice the block's leaves.
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments)]
fn slice_revealed_run<R: Copy, Res: DigestResolver<R>, K: KeepPredicate<R>>(
    proof: &PeakProof<R>,
    resolver: &Res,
    keep: &K,
    pos: u64,
    c: u64,
    out_cap: u64,
    covering_cursor: &mut Option<CoveringSeedCursor>,
    seed_idx: &mut usize,
    cover_seeds: &mut Vec<(Block, Seed)>,
    entry_idx: &mut usize,
    stack: &mut TrackedMerkleStack,
    out: &mut SliceOut<R>,
) -> (res: Result<(), Error>)
    requires
        (pos as nat) + (c as nat) <= out_cap as nat,
        (out_cap as nat) < pow2(64),
        (out_cap as nat) <= pow2(63),
        old(stack).valid(),
        spec_stack_at(old(stack).stack_view(), pos as nat),
        match *old(covering_cursor) {
            Some(wc) => {
                &&& wc.inv(proof.seeds@, pos as nat)
                &&& wc.blocks_view() == spec_seed_sources(proof).0
                &&& wc.seq_id_spec() == proof.seq_id
                &&& spec_blocks_sorted(spec_seed_sources(proof).0)
            },
            None => {
                let k_end = old(cover_seeds)@.len() + spec_cover(pos as nat, c as nat).len();
                &&& *old(seed_idx) <= proof.seeds@.len()
                &&& spec_pair_seeds(old(cover_seeds)@) == proof.seeds@.take(*old(seed_idx) as int)
                &&& spec_seed_sources(proof).0.len() >= k_end
                &&& spec_seed_sources(proof).0.take(k_end as int)
                    == spec_pair_blocks(old(cover_seeds)@) + spec_cover(pos as nat, c as nat)
                &&& spec_blocks_sorted(spec_seed_sources(proof).0.take(k_end as int))
            },
        },
        spec_seed_sources(proof).1 == proof.seeds@,
        forall|j: int| 0 <= j < old(cover_seeds)@.len() ==> block_valid(old(cover_seeds)@[j].0),
        *old(entry_idx) <= proof.entries@.len(),
        old(out).wf(),
        old(out).total == pos,
    ensures
        final(stack).valid(),
        forall|j: int| 0 <= j < final(cover_seeds)@.len() ==> block_valid(final(cover_seeds)@[j].0),
        *final(entry_idx) <= proof.entries@.len(),
        res is Ok ==> spec_stack_at(final(stack).stack_view(), (pos as nat) + (c as nat)),
        (*old(covering_cursor) is None && res is Ok)
            ==> *final(seed_idx) as nat == *old(seed_idx) as nat + spec_cover(pos as nat, c as nat).len(),
        (*old(entry_idx) as nat + c as nat <= proof.entries@.len()
            && (forall|j: int| *old(entry_idx) <= j < *old(entry_idx) + c
                ==> (#[trigger] resolver.spec_resolve(proof.entries@[j])) is Some)
            && match *old(covering_cursor) {
                Some(_) => forall|j: int| 0 <= j < spec_cover(pos as nat, c as nat).len()
                    ==> spec_derive_from_cover(proof.seq_id, spec_seed_sources(proof).0, spec_seed_sources(proof).1,
                        #[trigger] spec_cover(pos as nat, c as nat)[j]) is Some,
                None => *old(seed_idx) as nat + spec_cover(pos as nat, c as nat).len() <= proof.seeds@.len(),
            })
            ==> res is Ok,
        (*old(entry_idx) as nat + c as nat <= proof.entries@.len()
            && match *old(covering_cursor) {
                Some(_) => forall|j: int| 0 <= j < spec_cover(pos as nat, c as nat).len()
                    ==> spec_derive_from_cover(proof.seq_id, spec_seed_sources(proof).0, spec_seed_sources(proof).1,
                        #[trigger] spec_cover(pos as nat, c as nat)[j]) is Some,
                None => *old(seed_idx) as nat + spec_cover(pos as nat, c as nat).len() <= proof.seeds@.len(),
            })
            ==> (res is Ok || res->Err_0 == Error::UnresolvedEntry),
        res is Ok ==> forall|j: int| *old(entry_idx) <= j < *final(entry_idx)
            ==> (#[trigger] resolver.spec_resolve(proof.entries@[j])) is Some,
        match (*old(covering_cursor), *final(covering_cursor)) {
            (Some(_), Some(wc)) => {
                &&& final(cover_seeds)@ == old(cover_seeds)@
                &&& (res is Ok ==> wc.inv(proof.seeds@, (pos as nat) + (c as nat)))
                &&& wc.blocks_view() == spec_seed_sources(proof).0
                &&& wc.seq_id_spec() == proof.seq_id
                &&& (res is Ok ==> forall|j: int| 0 <= j < spec_cover(pos as nat, c as nat).len()
                    ==> spec_derive_from_cover(proof.seq_id, spec_seed_sources(proof).0, spec_seed_sources(proof).1,
                        #[trigger] spec_cover(pos as nat, c as nat)[j]) is Some)
            },
            (None, None) => {
                &&& *final(seed_idx) <= proof.seeds@.len()
                &&& spec_pair_seeds(final(cover_seeds)@) == proof.seeds@.take(*final(seed_idx) as int)
                &&& (res is Ok ==> spec_pair_blocks(final(cover_seeds)@)
                    == spec_pair_blocks(old(cover_seeds)@) + spec_cover(pos as nat, c as nat))
            },
            _ => false,
        },
        res is Ok ==> ({
            &&& *final(entry_idx) as nat == *old(entry_idx) as nat + c as nat
            &&& (final(stack).stack_view(), final(stack).recorded_view()) == spec_feed_tracked(
                old(stack).stack_view(),
                old(stack).recorded_view(),
                spec_leaf_run_frames(
                    proof.seq_id, spec_seed_sources(proof).0, spec_seed_sources(proof).1, resolver,
                    pos as nat, c as nat, proof.entries@, *old(entry_idx) as nat,
                ),
            )
            &&& final(out).wf()
            &&& final(out).total as nat == (pos as nat) + (c as nat)
            &&& final(out).pairs() == old(out).pairs() + spec_leaf_pairs(
                pos as nat,
                c as nat,
                proof.entries@,
                *old(entry_idx) as nat,
            ).filter(spec_keep_pair(keep))
        }),
{
    let ghost start_entry = *entry_idx;
    let ghost start_blocks = spec_pair_blocks(cover_seeds@);
    let ghost src = spec_seed_sources(proof);
    let ghost all_cover = spec_cover(pos as nat, c as nat);
    let ghost k_end = cover_seeds@.len() + all_cover.len();
    let ghost mut done_bs: Seq<Block> = Seq::empty();
    proof {
        spec_cover_valid_tiling(pos, c);
        lemma_filter_empty(spec_leaf_pairs(pos as nat, 0, proof.entries@, start_entry as nat), spec_keep_pair(keep));
        assert(old(out).pairs() + Seq::<(u64, R)>::empty() =~= old(out).pairs());
        assert(done_bs + all_cover =~= all_cover);
        assert(spec_leaf_run_frames(proof.seq_id, src.0, src.1, resolver, pos as nat, 0, proof.entries@, start_entry as nat)
            =~= Seq::<(Block, NodeHash)>::empty());
    }
    let mut cover = CoverIter::new(pos, c);
    while cover.rem > 0
        invariant
            stack.valid(),
            src == spec_seed_sources(proof),
            src.1 == proof.seeds@,
            all_cover == spec_cover(pos as nat, c as nat),
            done_bs + cover.spec_remaining() == all_cover,
            (stack.stack_view(), stack.recorded_view()) == spec_feed_tracked(
                old(stack).stack_view(),
                old(stack).recorded_view(),
                spec_leaf_run_frames(
                    proof.seq_id, src.0, src.1, resolver, pos as nat, (cover.pos - pos) as nat,
                    proof.entries@, start_entry as nat,
                ),
            ),
            match *covering_cursor {
                Some(wc) => {
                    &&& wc.blocks_view() == src.0
                    &&& wc.seq_id_spec() == proof.seq_id
                    &&& spec_blocks_sorted(src.0)
                    &&& forall|j: int| 0 <= j < done_bs.len()
                        ==> spec_derive_from_cover(proof.seq_id, src.0, src.1, #[trigger] done_bs[j]) is Some
                },
                None => {
                    &&& k_end == start_blocks.len() + all_cover.len()
                    &&& src.0.len() >= k_end
                    &&& src.0.take(k_end as int) == start_blocks + all_cover
                    &&& spec_blocks_sorted(src.0.take(k_end as int))
                },
            },
            pos <= cover.pos,
            (cover.pos as nat) + (cover.rem as nat) == (pos as nat) + (c as nat),
            (pos as nat) + (c as nat) <= out_cap as nat,
            (out_cap as nat) < pow2(64),
            (out_cap as nat) <= pow2(63),
            spec_stack_at(stack.stack_view(), cover.pos as nat),
            start_entry == *old(entry_idx),
            forall|j: int| start_entry <= j < *entry_idx
                ==> (#[trigger] resolver.spec_resolve(proof.entries@[j])) is Some,
            *old(covering_cursor) is None
                ==> (*seed_idx as nat) + cover.spec_remaining().len() == (*old(seed_idx) as nat) + all_cover.len(),
            valid_tiling(cover.pos as nat, cover.rem as nat, cover.spec_remaining()),
            forall|j: int| 0 <= j < cover_seeds@.len() ==> block_valid(cover_seeds@[j].0),
            match (*old(covering_cursor), *covering_cursor) {
                (Some(_), Some(wc)) => wc.inv(proof.seeds@, cover.pos as nat) && cover_seeds@ == old(cover_seeds)@,
                (None, None) => {
                    &&& *seed_idx <= proof.seeds@.len()
                    &&& spec_pair_seeds(cover_seeds@) == proof.seeds@.take(*seed_idx as int)
                    &&& spec_pair_blocks(cover_seeds@) + cover.spec_remaining()
                        == start_blocks + spec_cover(pos as nat, c as nat)
                },
                _ => false,
            },
            *entry_idx <= proof.entries@.len(),
            *entry_idx as nat == start_entry as nat + (cover.pos - pos) as nat,
            out.wf(),
            out.total == cover.pos,
            out.pairs() == old(out).pairs() + spec_leaf_pairs(
                pos as nat,
                (cover.pos - pos) as nat,
                proof.entries@,
                start_entry as nat,
            ).filter(spec_keep_pair(keep)),
        decreases cover.rem,
    {
        let ghost prev_bs = cover.spec_remaining();
        let ghost prev_pos = cover.pos;
        let ghost prev_rem = cover.rem;
        let b = match cover.next_block() {
            Some(b) => b,
            None => {
                assert(false);
                Block { height: 0, start: 0 }
            }
        };
        proof {
            crate::verify::verus_proofs::valid_tiling_bounds(prev_pos as nat, prev_rem as nat, prev_bs, 0);
            spec_cover_valid_tiling(cover.pos, cover.rem);
            assert(b.start == prev_pos);
            assert(block_end_excl(b) == cover.pos as nat);
        }
        let ghost prev_done = done_bs;
        proof {
            assert((done_bs + prev_bs)[done_bs.len() as int] == b);
        }
        let s_b = match covering_cursor {
            Some(wc) => match wc.derive(b, &proof.seeds) {
                Ok(s) => {
                    proof {
                        lemma_run_block_salts_cover(proof, b, s);
                    }
                    s
                },
                Err(e) => {
                    return Err(e);
                }
            },
            None => {
                if *seed_idx >= proof.seeds.len() {
                    return Err(Error::InvalidSeeds);
                }
                let s = proof.seeds[*seed_idx];
                let ghost prev_cs = cover_seeds@;
                let ghost k = *seed_idx as int;
                *seed_idx += 1;
                cover_seeds.push((b, s));
                proof {
                    lemma_pair_push(prev_cs, (b, s));
                    assert(proof.seeds@.take(*seed_idx as int)
                        =~= proof.seeds@.take(*seed_idx as int - 1).push(s));
                    assert(spec_pair_blocks(prev_cs).push(b) + cover.spec_remaining()
                        =~= spec_pair_blocks(prev_cs) + prev_bs);
                    assert(spec_pair_blocks(prev_cs).len() == k);
                    assert((start_blocks + all_cover)[k] == (spec_pair_blocks(prev_cs) + prev_bs)[k]);
                    assert(src.0.take(k_end as int)[k] == b);
                    lemma_sorted_take(src.0.take(k_end as int), k + 1);
                    assert(src.0.take(k_end as int).take(k + 1) =~= src.0.take(k + 1));
                    lemma_run_block_salts_own(proof, k, b);
                }
                s
            }
        };
        proof {
            done_bs = done_bs.push(b);
            assert(done_bs + cover.spec_remaining() =~= prev_done + prev_bs);
            if *covering_cursor is Some {
                assert forall|j: int| 0 <= j < done_bs.len()
                    implies spec_derive_from_cover(proof.seq_id, src.0, src.1, #[trigger] done_bs[j]) is Some by {
                    if j < prev_done.len() {
                        assert(done_bs[j] == prev_done[j]);
                    }
                }
            }
        }
        let ghost k = (prev_pos - pos) as nat;
        let ghost e0 = *entry_idx;
        let ghost prev_seg = spec_leaf_pairs(pos as nat, k, proof.entries@, start_entry as nat);
        let ghost prev_stack = stack.stack_view();
        let ghost prev_rec = stack.recorded_view();
        match slice_revealed_block(proof, b, s_b, resolver, keep, out_cap, entry_idx, stack, out) {
            Ok(()) => {},
            Err(e) => {
                return Err(e);
            }
        }
        proof {
            lemma_leaf_run_frames_split(
                proof.seq_id, src.0, src.1, resolver, pos as nat, k, block_size(b), proof.entries@,
                start_entry as nat,
            );
            crate::merkle::verus_proofs::lemma_feed_tracked_append(
                old(stack).stack_view(),
                old(stack).recorded_view(),
                spec_leaf_run_frames(proof.seq_id, src.0, src.1, resolver, pos as nat, k, proof.entries@, start_entry as nat),
                spec_leaf_run_frames(proof.seq_id, src.0, src.1, resolver, b.start as nat, block_size(b), proof.entries@, e0 as nat),
            );
            let bseg = spec_leaf_pairs(b.start as nat, block_size(b), proof.entries@, e0 as nat);
            let kf = spec_keep_pair(keep);
            assert(prev_seg + bseg
                =~= spec_leaf_pairs(pos as nat, k + block_size(b), proof.entries@, start_entry as nat));
            Seq::filter_distributes_over_add(prev_seg, bseg, kf);
            assert(old(out).pairs() + prev_seg.filter(kf) + bseg.filter(kf)
                =~= old(out).pairs() + (prev_seg.filter(kf) + bseg.filter(kf)));
        }
    }
    proof {
        assert(cover.spec_remaining().len() == 0);
        assert(spec_pair_blocks(cover_seeds@) + cover.spec_remaining() =~= spec_pair_blocks(cover_seeds@));
        assert(done_bs + cover.spec_remaining() =~= done_bs);
    }
    Ok(())
}

/// Under covering seeds, a leaf's salt inside a revealed block derives from the block's seed.
#[cfg(verus_keep_ghost)]
proof fn lemma_run_block_salts_cover<R>(proof: &PeakProof<R>, b: Block, s_b: Seed)
    requires
        block_valid(b),
        spec_blocks_sorted(spec_seed_sources(proof).0),
        spec_derive_from_cover(proof.seq_id, spec_seed_sources(proof).0, spec_seed_sources(proof).1, b) == Some(s_b),
    ensures
        forall|l: nat| b.start as nat <= l < block_end_excl(b) ==> #[trigger] spec_leaf_salt(
            proof.seq_id, spec_seed_sources(proof).0, spec_seed_sources(proof).1, l,
        ) == spec_derive_subseed(proof.seq_id, b.height as nat, b.start as nat, s_b, 0, l),
{
    let src = spec_seed_sources(proof);
    assert forall|l: nat| b.start as nat <= l < block_end_excl(b) implies #[trigger] spec_leaf_salt(
        proof.seq_id, src.0, src.1, l,
    ) == spec_derive_subseed(proof.seq_id, b.height as nat, b.start as nat, s_b, 0, l) by {
        lemma_derive_leaf(proof.seq_id, src.0, src.1, b, s_b, l);
    }
}

/// Under `Revealed` seeds, a leaf's salt inside revealed block `k` derives from seed `k`.
#[cfg(verus_keep_ghost)]
proof fn lemma_run_block_salts_own<R>(proof: &PeakProof<R>, k: int, b: Block)
    requires
        0 <= k < spec_seed_sources(proof).0.len(),
        k < spec_seed_sources(proof).1.len(),
        spec_seed_sources(proof).0[k] == b,
        spec_blocks_sorted(spec_seed_sources(proof).0.take(k + 1)),
    ensures
        forall|l: nat| b.start as nat <= l < block_end_excl(b) ==> #[trigger] spec_leaf_salt(
            proof.seq_id, spec_seed_sources(proof).0, spec_seed_sources(proof).1, l,
        ) == spec_derive_subseed(proof.seq_id, b.height as nat, b.start as nat, spec_seed_sources(proof).1[k], 0, l),
{
    let src = spec_seed_sources(proof);
    assert forall|l: nat| b.start as nat <= l < block_end_excl(b) implies #[trigger] spec_leaf_salt(
        proof.seq_id, src.0, src.1, l,
    ) == spec_derive_subseed(proof.seq_id, b.height as nat, b.start as nat, src.1[k], 0, l) by {
        lemma_derive_leaf_own(proof.seq_id, src.0, src.1, k, l);
    }
}

/// Steps 3 and 4 of §8.1 over the output runs `(first_hidden, run_lengths)`: emit the recorded
/// hash of each block of every hidden run's cover and, when `redact`, the seed of each block of
/// every revealed run's cover, derived from `cover_seeds`.
#[allow(clippy::too_many_arguments)]
fn emit_outputs(
    seq_id: &SequenceId,
    stack: &TrackedMerkleStack,
    cover_seeds: &[(Block, Seed)],
    first_hidden: bool,
    run_lengths: &[u64],
    redact: bool,
    out_hashes: &mut Vec<NodeHash>,
    out_seeds: &mut Vec<Seed>,
) -> (res: Result<(), Error>)
    requires
        spec_sum_runs(run_lengths@) < pow2(64),
        forall|j: int| 0 <= j < cover_seeds@.len() ==> block_valid(cover_seeds@[j].0),
        redact ==> old(out_seeds)@.len() == 0,
        old(out_hashes)@.len() == 0,
    ensures
        !redact ==> final(out_seeds)@ == old(out_seeds)@,
        ((forall|i: int| 0 <= i < spec_hidden_run_blocks(0, first_hidden, run_lengths@).len()
            ==> spec_has_block(stack.recorded_view(), #[trigger] spec_hidden_run_blocks(0, first_hidden, run_lengths@)[i]))
            && (redact ==> spec_blocks_sorted(spec_pair_blocks(cover_seeds@))
                && forall|i: int| 0 <= i < spec_revealed_blocks(0, first_hidden, run_lengths@).len()
                    ==> spec_derive_from_cover(*seq_id, spec_pair_blocks(cover_seeds@), spec_pair_seeds(cover_seeds@),
                        #[trigger] spec_revealed_blocks(0, first_hidden, run_lengths@)[i]) is Some))
            ==> res is Ok,
        res is Ok ==> ({
            let hb = spec_hidden_run_blocks(0, first_hidden, run_lengths@);
            &&& final(out_hashes)@.len() == hb.len()
            &&& forall|i: int| 0 <= i < hb.len()
                ==> stack.recorded_view().contains((#[trigger] hb[i], final(out_hashes)@[i]))
        }),
        (res is Ok && redact) ==> spec_seeds_derived(
            *seq_id,
            spec_pair_blocks(cover_seeds@),
            spec_pair_seeds(cover_seeds@),
            spec_revealed_blocks(0, first_hidden, run_lengths@),
            final(out_seeds)@,
        ),
{
    let ghost out_cap = spec_sum_runs(run_lengths@);
    let ghost src_b = spec_pair_blocks(cover_seeds@);
    let ghost src_s = spec_pair_seeds(cover_seeds@);
    let ghost all_blocks = spec_revealed_blocks(0, first_hidden, run_lengths@);
    let ghost mut done_blocks: Seq<Block> = Seq::empty();
    let ghost all_hb = spec_hidden_run_blocks(0, first_hidden, run_lengths@);
    let ghost mut done_hb: Seq<Block> = Seq::empty();
    let mut out_pos: u64 = 0;
    let mut out_is_hidden = first_hidden;
    let mut oi: usize = 0;
    let ghost mut out_done: nat = 0;
    let mut seed_cursor = SeedCursor::new();
    let mut hint: usize = 0;
    let ghost complete = (forall|i: int| 0 <= i < all_hb.len() ==> spec_has_block(stack.recorded_view(), #[trigger] all_hb[i]))
        && (redact ==> spec_blocks_sorted(src_b)
            && forall|i: int| 0 <= i < all_blocks.len() ==> spec_derive_from_cover(*seq_id, src_b, src_s, #[trigger] all_blocks[i]) is Some);
    proof {
        pow2_64_eq();
        assert(run_lengths@.skip(0) =~= run_lengths@);
        assert(done_blocks + all_blocks =~= all_blocks);
        assert(done_hb + all_hb =~= all_hb);
    }
    while oi < run_lengths.len()
        invariant
            oi <= run_lengths@.len(),
            pow2(64) == 0x1_0000_0000_0000_0000nat,
            (out_cap) < pow2(64),
            out_done <= out_cap,
            out_pos as nat == out_done,
            out_done + spec_sum_runs(run_lengths@.skip(oi as int)) == out_cap,
            forall|j: int| 0 <= j < cover_seeds@.len() ==> block_valid(cover_seeds@[j].0),
            src_b == spec_pair_blocks(cover_seeds@),
            src_s == spec_pair_seeds(cover_seeds@),
            all_blocks == spec_revealed_blocks(0, first_hidden, run_lengths@),
            all_blocks == done_blocks + spec_revealed_blocks(out_pos as nat, out_is_hidden, run_lengths@.skip(oi as int)),
            !redact ==> out_seeds@ == old(out_seeds)@,
            redact ==> spec_seeds_derived(*seq_id, src_b, src_s, done_blocks, out_seeds@),
            all_hb == spec_hidden_run_blocks(0, first_hidden, run_lengths@),
            all_hb == done_hb + spec_hidden_run_blocks(out_pos as nat, out_is_hidden, run_lengths@.skip(oi as int)),
            out_hashes@.len() == done_hb.len(),
            forall|i: int| 0 <= i < done_hb.len()
                ==> stack.recorded_view().contains((#[trigger] done_hb[i], out_hashes@[i])),
            seed_cursor.inv(*seq_id, cover_seeds@, out_pos as nat),
            complete == ((forall|i: int| 0 <= i < all_hb.len() ==> spec_has_block(stack.recorded_view(), #[trigger] all_hb[i]))
                && (redact ==> spec_blocks_sorted(src_b)
                    && forall|i: int| 0 <= i < all_blocks.len() ==> spec_derive_from_cover(*seq_id, src_b, src_s, #[trigger] all_blocks[i]) is Some)),
        decreases run_lengths@.len() - oi,
    {
        let c = run_lengths[oi];
        let ghost rem_out = run_lengths@.skip(oi as int);
        proof {
            assert(rem_out[0] == c);
            assert(rem_out.skip(1) =~= run_lengths@.skip((oi + 1) as int));
            assert(out_done + (c as nat) <= out_cap);
            assert((out_pos as nat) + (c as nat) <= out_cap);
            lemma_revealed_blocks_unfold(out_pos as nat, out_is_hidden, run_lengths@, oi as int);
            lemma_revealed_blocks_unfold(out_pos as nat, !out_is_hidden, run_lengths@, oi as int);
            assert(!!out_is_hidden == out_is_hidden);
        }
        let ghost rest = spec_revealed_blocks((out_pos + c) as nat, !out_is_hidden, run_lengths@.skip(oi + 1));
        let ghost rest_hb = spec_hidden_run_blocks((out_pos + c) as nat, !out_is_hidden, run_lengths@.skip(oi + 1));
        let ghost seg = spec_cover(out_pos as nat, c as nat);
        let mut cover = CoverIter::new(out_pos, c);
        if out_is_hidden {
            let ghost hb0 = done_hb;
            proof {
                assert(Seq::<Block>::empty() + seg =~= seg);
                assert(all_hb == hb0 + (seg + rest_hb));
            }
            while cover.rem > 0
                invariant
                    (cover.pos as nat) + (cover.rem as nat) == (out_pos as nat) + (c as nat),
                    (out_pos as nat) + (c as nat) <= out_cap,
                    (out_cap) < pow2(64),
                    !redact ==> out_seeds@ == old(out_seeds)@,
                    seg == spec_cover(out_pos as nat, c as nat),
                    done_hb.len() >= hb0.len(),
                    hb0 + seg == done_hb + cover.spec_remaining(),
                    out_hashes@.len() == done_hb.len(),
                    forall|i: int| 0 <= i < done_hb.len()
                        ==> stack.recorded_view().contains((#[trigger] done_hb[i], out_hashes@[i])),
                    seed_cursor.inv(*seq_id, cover_seeds@, out_pos as nat),
                    all_hb == hb0 + (seg + rest_hb),
                    all_hb == spec_hidden_run_blocks(0, first_hidden, run_lengths@),
                    all_blocks == spec_revealed_blocks(0, first_hidden, run_lengths@),
                    src_b == spec_pair_blocks(cover_seeds@),
                    src_s == spec_pair_seeds(cover_seeds@),
                    complete == ((forall|i: int| 0 <= i < all_hb.len() ==> spec_has_block(stack.recorded_view(), #[trigger] all_hb[i]))
                        && (redact ==> spec_blocks_sorted(src_b)
                            && forall|i: int| 0 <= i < all_blocks.len() ==> spec_derive_from_cover(*seq_id, src_b, src_s, #[trigger] all_blocks[i]) is Some)),
                decreases cover.rem,
            {
                let ghost prev_bs = cover.spec_remaining();
                let ghost prev_hb = done_hb;
                let ghost prev_hashes = out_hashes@;
                let b = match cover.next_block() {
                    Some(b) => b,
                    None => {
                        assert(false);
                        Block { height: 0, start: 0 }
                    }
                };
                proof {
                    if complete {
                        assert(all_hb =~= (done_hb + prev_bs) + rest_hb);
                        assert(((done_hb + prev_bs) + rest_hb)[done_hb.len() as int] == prev_bs[0]);
                        assert(all_hb[done_hb.len() as int] == b);
                    }
                }
                match stack.lookup_from(b, hint) {
                    Some((h_val, i)) => {
                        out_hashes.push(h_val);
                        hint = i + 1;
                        proof {
                            assert(stack.recorded_view()[i as int] == (b, h_val));
                        }
                    },
                    None => {
                        return Err(Error::InvalidHashes);
                    }
                }
                proof {
                    done_hb = done_hb.push(b);
                    assert(done_hb + cover.spec_remaining() =~= prev_hb + prev_bs);
                    assert forall|i: int| 0 <= i < done_hb.len()
                        implies stack.recorded_view().contains((#[trigger] done_hb[i], out_hashes@[i])) by {
                        if i < prev_hb.len() {
                            assert(done_hb[i] == prev_hb[i]);
                            assert(out_hashes@[i] == prev_hashes[i]);
                        }
                    }
                }
            }
            proof {
                assert(done_blocks + (Seq::<Block>::empty() + rest) =~= done_blocks + rest);
                assert(cover.spec_remaining().len() == 0);
                assert(done_hb + cover.spec_remaining() =~= done_hb);
                assert(hb0 + (seg + rest_hb) =~= (hb0 + seg) + rest_hb);
            }
        } else {
            proof {
                assert(done_hb + (Seq::<Block>::empty() + rest_hb) =~= done_hb + rest_hb);
            }
            if redact {
                let ghost prev_seeds = out_seeds@;
                proof {
                    if complete {
                        assert forall|j: int| 0 <= j < seg.len() implies spec_derive_from_cover(
                            *seq_id, src_b, src_s, #[trigger] seg[j]) is Some by {
                            assert(all_blocks[done_blocks.len() + j] == seg[j]);
                        }
                    }
                }
                match emit_revealed_seeds(seq_id, cover_seeds, &mut seed_cursor, &mut cover, out_seeds) {
                    Ok(()) => {},
                    Err(e) => {
                        return Err(e);
                    }
                }
                proof {
                    lemma_seeds_derived_concat(
                        *seq_id,
                        src_b,
                        src_s,
                        done_blocks,
                        spec_cover(out_pos as nat, c as nat),
                        prev_seeds,
                        out_seeds@,
                    );
                }
            }
            proof {
                let seg = spec_cover(out_pos as nat, c as nat);
                assert(done_blocks + (seg + rest) =~= (done_blocks + seg) + rest);
                done_blocks = done_blocks + seg;
            }
        }
        proof { out_done = out_done + c as nat; }
        out_pos += c;
        out_is_hidden = !out_is_hidden;
        oi += 1;
    }
    proof {
        assert(run_lengths@.skip(oi as int).len() == 0);
        assert(done_blocks + Seq::<Block>::empty() =~= done_blocks);
        assert(done_hb + Seq::<Block>::empty() =~= done_hb);
    }
    Ok(())
}

/// Emit `seed(b)` for each remaining block `b` of `cover`, derived from `cover_seeds`.
fn emit_revealed_seeds(
    seq_id: &SequenceId,
    cover_seeds: &[(Block, Seed)],
    cursor: &mut SeedCursor,
    cover: &mut CoverIter,
    out_seeds: &mut Vec<Seed>,
) -> (res: Result<(), Error>)
    requires
        (old(cover).pos as nat) + (old(cover).rem as nat) < pow2(64),
        forall|j: int| 0 <= j < cover_seeds@.len() ==> block_valid(cover_seeds@[j].0),
        old(cursor).inv(*seq_id, cover_seeds@, old(cover).pos as nat),
    ensures
        final(cursor).inv(*seq_id, cover_seeds@, (old(cover).pos as nat) + (old(cover).rem as nat)),
        (spec_blocks_sorted(spec_pair_blocks(cover_seeds@))
            && forall|j: int| 0 <= j < old(cover).spec_remaining().len() ==> spec_derive_from_cover(
                *seq_id, spec_pair_blocks(cover_seeds@), spec_pair_seeds(cover_seeds@),
                #[trigger] old(cover).spec_remaining()[j]) is Some)
            ==> res is Ok,
        res is Ok ==> ({
            let base = old(out_seeds)@;
            &&& final(out_seeds)@.len() >= base.len()
            &&& final(out_seeds)@.take(base.len() as int) == base
            &&& spec_seeds_derived(
                *seq_id,
                spec_pair_blocks(cover_seeds@),
                spec_pair_seeds(cover_seeds@),
                old(cover).spec_remaining(),
                final(out_seeds)@.skip(base.len() as int),
            )
        }),
{
    let ghost src_b = spec_pair_blocks(cover_seeds@);
    let ghost src_s = spec_pair_seeds(cover_seeds@);
    let ghost base = out_seeds@;
    let ghost all = cover.spec_remaining();
    let ghost mut done: Seq<Block> = Seq::empty();
    let ghost complete = spec_blocks_sorted(src_b)
        && forall|j: int| 0 <= j < all.len() ==> spec_derive_from_cover(*seq_id, src_b, src_s, #[trigger] all[j]) is Some;
    proof {
        assert(done + cover.spec_remaining() =~= all);
        assert(out_seeds@.take(base.len() as int) =~= base);
        assert(out_seeds@.skip(base.len() as int) =~= Seq::<Seed>::empty());
    }
    while cover.rem > 0
        invariant
            (cover.pos as nat) + (cover.rem as nat) < pow2(64),
            forall|j: int| 0 <= j < cover_seeds@.len() ==> block_valid(cover_seeds@[j].0),
            src_b == spec_pair_blocks(cover_seeds@),
            src_s == spec_pair_seeds(cover_seeds@),
            done + cover.spec_remaining() == all,
            base == old(out_seeds)@,
            out_seeds@.len() >= base.len(),
            out_seeds@.take(base.len() as int) == base,
            spec_seeds_derived(*seq_id, src_b, src_s, done, out_seeds@.skip(base.len() as int)),
            (cover.pos as nat) + (cover.rem as nat) == (old(cover).pos as nat) + (old(cover).rem as nat),
            cursor.inv(*seq_id, cover_seeds@, cover.pos as nat),
            all == old(cover).spec_remaining(),
            complete == (spec_blocks_sorted(src_b)
                && forall|j: int| 0 <= j < all.len() ==> spec_derive_from_cover(*seq_id, src_b, src_s, #[trigger] all[j]) is Some),
        decreases cover.rem,
    {
        let ghost prev_bs = cover.spec_remaining();
        let b = match cover.next_block() {
            Some(b) => b,
            None => {
                assert(false);
                Block { height: 0, start: 0 }
            }
        };
        let ghost prev_seeds = out_seeds@;
        proof {
            assert((done + prev_bs)[done.len() as int] == b);
        }
        match cursor.derive(seq_id, cover_seeds, b) {
            Some(s_b) => out_seeds.push(s_b),
            None => {
                return Err(Error::InvalidSeeds);
            }
        }
        proof {
            let nd = done.push(b);
            let ns = out_seeds@.skip(base.len() as int);
            assert(nd + cover.spec_remaining() =~= done + prev_bs);
            assert(out_seeds@.take(base.len() as int) =~= base);
            assert(ns =~= prev_seeds.skip(base.len() as int).push(out_seeds@.last()));
            assert forall|i: int| 0 <= i < nd.len() implies
                spec_derive_from_cover(*seq_id, src_b, src_s, #[trigger] nd[i]) == Some(ns[i]) by {
                if i < done.len() {
                    assert(nd[i] == done[i]);
                }
            }
            done = nd;
        }
    }
    proof {
        assert(cover.spec_remaining().len() == 0);
        assert(done + cover.spec_remaining() =~= done);
    }
    Ok(())
}

/// Replay one hidden input run `[pos, pos + c)`: push each block of `cover(pos, c)` with the
/// next hash of `hashes` into `stack`.
fn slice_hidden_run(
    hashes: &[NodeHash],
    pos: u64,
    c: u64,
    hash_idx: &mut usize,
    stack: &mut TrackedMerkleStack,
) -> (res: Result<(), Error>)
    requires
        (pos as nat) + (c as nat) < pow2(64),
        (pos as nat) + (c as nat) <= pow2(63),
        *old(hash_idx) <= hashes@.len(),
        old(stack).valid(),
        spec_stack_at(old(stack).stack_view(), pos as nat),
    ensures
        final(stack).valid(),
        *final(hash_idx) <= hashes@.len(),
        res is Ok ==> spec_stack_at(final(stack).stack_view(), (pos as nat) + (c as nat)),
        *old(hash_idx) as nat + spec_cover(pos as nat, c as nat).len() <= hashes@.len() ==> res is Ok,
        res is Ok ==> ({
            &&& *final(hash_idx) as nat == *old(hash_idx) as nat + spec_cover(pos as nat, c as nat).len()
            &&& (final(stack).stack_view(), final(stack).recorded_view()) == spec_feed_tracked(
                old(stack).stack_view(),
                old(stack).recorded_view(),
                spec_hidden_frames(spec_cover(pos as nat, c as nat), hashes@.skip(*old(hash_idx) as int)),
            )
        }),
{
    let ghost h0 = *hash_idx;
    let ghost all_cover = spec_cover(pos as nat, c as nat);
    let ghost hs = hashes@.skip(h0 as int);
    let ghost mut done: Seq<Block> = Seq::empty();
    let mut cover = CoverIter::new(pos, c);
    proof {
        assert(done + all_cover =~= all_cover);
        assert(spec_hidden_frames(done, hs) =~= Seq::<(Block, NodeHash)>::empty());
    }
    while cover.rem > 0
        invariant
            stack.valid(),
            (cover.pos as nat) + (cover.rem as nat) == (pos as nat) + (c as nat),
            (pos as nat) + (c as nat) < pow2(64),
            (pos as nat) + (c as nat) <= pow2(63),
            spec_stack_at(stack.stack_view(), cover.pos as nat),
            h0 == *old(hash_idx),
            *hash_idx <= hashes@.len(),
            *hash_idx as nat == h0 as nat + done.len(),
            hs == hashes@.skip(h0 as int),
            all_cover == spec_cover(pos as nat, c as nat),
            done + cover.spec_remaining() == all_cover,
            (stack.stack_view(), stack.recorded_view()) == spec_feed_tracked(
                old(stack).stack_view(),
                old(stack).recorded_view(),
                spec_hidden_frames(done, hs),
            ),
        decreases cover.rem,
    {
        let ghost prev_bs = cover.spec_remaining();
        let ghost prev_done = done;
        let b = match cover.next_block() {
            Some(b) => b,
            None => {
                assert(false);
                Block { height: 0, start: 0 }
            }
        };
        if *hash_idx >= hashes.len() {
            return Err(Error::InvalidHashes);
        }
        let h_val = hashes[*hash_idx];
        *hash_idx += 1;
        proof {
            lemma_stack_at_push(stack.stack_view(), stack.recorded_view(), b, h_val);
        }
        if stack.push_and_merge(b, h_val).is_err() {
            return Err(Error::InvalidGeometry);
        }
        proof {
            crate::merkle::verus_proofs::lemma_feed_tracked_push(
                old(stack).stack_view(), old(stack).recorded_view(), spec_hidden_frames(prev_done, hs), (b, h_val),
            );
            done = done.push(b);
            assert(hs[prev_done.len() as int] == h_val);
            assert(spec_hidden_frames(done, hs) =~= spec_hidden_frames(prev_done, hs).push((b, h_val)));
            assert(done + cover.spec_remaining() =~= prev_done + prev_bs);
        }
    }
    proof {
        assert(cover.spec_remaining().len() == 0);
        assert(done + cover.spec_remaining() =~= done);
    }
    Ok(())
}

/// Replay the padding blocks of `cover(n, unwritten)`, blinded by `pad`, into `stack`.
fn replay_unwritten_tail(
    pad: &Seed,
    n: u64,
    unwritten: u64,
    stack: &mut TrackedMerkleStack,
) -> (res: Result<(), Error>)
    requires
        (n as nat) + (unwritten as nat) < pow2(64),
        (n as nat) + (unwritten as nat) <= pow2(63),
        old(stack).valid(),
        spec_stack_at(old(stack).stack_view(), n as nat),
    ensures
        final(stack).valid(),
        res is Ok,
        spec_stack_at(final(stack).stack_view(), (n as nat) + (unwritten as nat)),
        res is Ok ==> (final(stack).stack_view(), final(stack).recorded_view()) == spec_feed_tracked(
            old(stack).stack_view(),
            old(stack).recorded_view(),
            spec_unwritten_frames(Some(*pad), spec_cover(n as nat, unwritten as nat)),
        ),
{
    let ghost all_cover = spec_cover(n as nat, unwritten as nat);
    let ghost mut done: Seq<Block> = Seq::empty();
    let mut uw_cover = CoverIter::new(n, unwritten);
    proof {
        assert(done + all_cover =~= all_cover);
        assert(spec_unwritten_frames(Some(*pad), done) =~= Seq::<(Block, NodeHash)>::empty());
    }
    while uw_cover.rem > 0
        invariant
            stack.valid(),
            (uw_cover.pos as nat) + (uw_cover.rem as nat) == (n as nat) + (unwritten as nat),
            (n as nat) + (unwritten as nat) < pow2(64),
            (n as nat) + (unwritten as nat) <= pow2(63),
            spec_stack_at(stack.stack_view(), uw_cover.pos as nat),
            all_cover == spec_cover(n as nat, unwritten as nat),
            done + uw_cover.spec_remaining() == all_cover,
            (stack.stack_view(), stack.recorded_view()) == spec_feed_tracked(
                old(stack).stack_view(),
                old(stack).recorded_view(),
                spec_unwritten_frames(Some(*pad), done),
            ),
        decreases uw_cover.rem,
    {
        let ghost prev_bs = uw_cover.spec_remaining();
        let ghost prev_done = done;
        let b = match uw_cover.next_block() {
            Some(b) => b,
            None => {
                assert(false);
                Block { height: 0, start: 0 }
            }
        };
        let h_val = hash_unwritten(pad, b.height, b.start);
        proof {
            lemma_stack_at_push(stack.stack_view(), stack.recorded_view(), b, h_val);
        }
        if stack.push_and_merge(b, h_val).is_err() {
            return Err(Error::InvalidGeometry);
        }
        proof {
            crate::merkle::verus_proofs::lemma_feed_tracked_push(
                old(stack).stack_view(), old(stack).recorded_view(), spec_unwritten_frames(Some(*pad), prev_done), (b, h_val),
            );
            done = done.push(b);
            assert(spec_unwritten_frames(Some(*pad), done)
                =~= spec_unwritten_frames(Some(*pad), prev_done).push((b, h_val)));
            assert(done + uw_cover.spec_remaining() =~= prev_done + prev_bs);
        }
    }
    proof {
        assert(uw_cover.spec_remaining().len() == 0);
        assert(done + uw_cover.spec_remaining() =~= done);
    }
    Ok(())
}

/// Restrict `proof` to the non-empty subset of its revealed leaves accepted by `keep`, keeping
/// prefix seeds and the pad (`redact == false`) or dropping them (`redact == true`).
///
/// Shared implementation of [`slice_proof`] and [`redact_proof`].
#[verifier::spinoff_prover]
#[verifier::rlimit(90)]
fn slice_impl<R: Copy, Res: DigestResolver<R>, K: KeepPredicate<R>>(
    proof: &PeakProof<R>,
    resolver: &Res,
    keep: &K,
    redact: bool,
) -> (out: Result<PeakProof<R>, Error>)
    ensures
        out is Ok ==> ({
            let p = out->Ok_0;
            &&& p.author == proof.author
            &&& p.seq_id == proof.seq_id
            &&& p.height == proof.height
            &&& p.signature == proof.signature
            &&& (redact ==> (p.seed_mode == SeedMode::Revealed && p.unwritten == 0 && p.pad is None))
            &&& (!redact ==> (p.seed_mode == SeedMode::Prefix && p.unwritten == proof.unwritten
                && p.pad == proof.pad))
            &&& (p.pad is Some <==> p.unwritten > 0)
            &&& p.entries@.len() >= 1
            &&& p.run_lengths@.len() >= 1
            &&& spec_tree_bounds(p.height, p.unwritten)
            &&& spec_sum_runs(p.run_lengths@) == spec_leaf_span(p.height, p.unwritten)
            &&& forall|i: int| 0 <= i < p.run_lengths@.len() ==> p.run_lengths@[i] >= 1
            &&& proof.entries@.len() == spec_revealed_total(proof.first_hidden, proof.run_lengths@)
            &&& p.entries@.len() == spec_revealed_total(p.first_hidden, p.run_lengths@)
            &&& spec_proof_revealed_pairs(&p) == spec_proof_revealed_pairs(proof).filter(spec_keep_pair(keep))
            &&& (!redact ==> p.seeds@ == proof.seeds@)
            &&& (redact ==> {
                let blocks = spec_revealed_blocks(0, p.first_hidden, p.run_lengths@);
                &&& p.seeds@.len() == blocks.len()
                &&& forall|i: int| 0 <= i < blocks.len() ==> spec_derive_from_cover(
                    p.seq_id,
                    spec_seed_sources(proof).0,
                    spec_seed_sources(proof).1,
                    #[trigger] blocks[i],
                ) == Some(p.seeds@[i])
            })
            &&& forall|domain: Domain|
                #[trigger] spec_verify_resolved(domain, proof, resolved_digests(proof.entries@, resolver)) is Some
                ==> spec_verify_resolved(domain, &p, resolved_digests(p.entries@, resolver))
                    == spec_verify_resolved(domain, proof, resolved_digests(proof.entries@, resolver))
        }),
        spec_slice_ready(proof, redact)
            ==> (out is Ok || out->Err_0 == Error::EmptySlice || out->Err_0 == Error::UnresolvedEntry),
        spec_slice_ready(proof, redact) && entries_resolve(proof.entries@, resolver)
            ==> (out is Ok || out->Err_0 == Error::EmptySlice),
        out is Ok ==> entries_resolve(proof.entries@, resolver),
        spec_slice_ready(proof, redact) && out is Err && out->Err_0 == Error::EmptySlice
            ==> entries_resolve(proof.entries@, resolver),
        (!redact && spec_tree_bounds(proof.height, proof.unwritten) && (proof.pad is Some <==> proof.unwritten > 0)
            && !spec_carries_prefix_seeds(proof)) ==> (out is Err && out->Err_0 == Error::MissingPrefixSeeds),
        spec_slice_ready(proof, redact) && entries_resolve(proof.entries@, resolver)
            && spec_proof_revealed_pairs(proof).filter(spec_keep_pair(keep)).len() > 0 ==> out is Ok,
{
    let ghost ready = spec_slice_ready(proof, redact);
    proof {
        if ready {
            lemma_slice_ready_header(proof, redact);
        }
    }
    let n = match tree_leaf_span(proof.height, proof.unwritten) {
        Some(n) => n,
        None => return Err(Error::InvalidGeometry),
    };
    let pad_ok = match proof.pad {
        Some(_) => proof.unwritten > 0,
        None => proof.unwritten == 0,
    };
    if !pad_ok {
        return Err(Error::InvalidPad);
    }
    if !redact {
        let can_preserve = match proof.seed_mode {
            SeedMode::Prefix => true,
            SeedMode::LooseStep => n == 1,
            SeedMode::Revealed => false,
        };
        if !can_preserve {
            return Err(Error::MissingPrefixSeeds);
        }
    }
    if proof.run_lengths.is_empty() {
        return Err(Error::InvalidRuns);
    }

    proof {
        pow2_u64_shift(proof.height);
        pow2_64_eq();
        crate::block::pow2_mono(proof.height as nat, 63);
        lemma_stack_at_empty();
    }
    let tree_cap: u64 = 1u64 << proof.height;
    let out_cap: u64 = if redact { tree_cap } else { n };
    let ghost src = spec_seed_sources(proof);

    let mut cover_seeds: Vec<(Block, Seed)> = Vec::new();
    let mut covering_cursor: Option<CoveringSeedCursor> = match proof.seed_mode {
        SeedMode::Revealed => None,
        SeedMode::Prefix => {
            let blks = peaks(n);
            if proof.seeds.len() != blks.len() {
                return Err(Error::InvalidSeeds);
            }
            let p_len = blks.len();
            let mut pi: usize = 0;
            while pi < p_len
                invariant
                    pi <= p_len,
                    blks.valid(),
                    p_len as nat == blks.view().len(),
                    blks.view().len() == proof.seeds@.len(),
                    valid_tiling(0, n as nat, blks.view()),
                    forall|j: int| 0 <= j < cover_seeds@.len() ==> block_valid(cover_seeds@[j].0),
                    cover_seeds@.len() == pi,
                    forall|j: int| 0 <= j < pi ==> cover_seeds@[j] == (blks.view()[j], proof.seeds@[j]),
                decreases p_len - pi,
            {
                let b = blks.get(pi);
                proof {
                    crate::verify::verus_proofs::valid_tiling_bounds(0, n as nat, blks.view(), pi as int);
                }
                cover_seeds.push((b, proof.seeds[pi]));
                pi += 1;
            }
            proof {
                assert forall|j: int| 0 <= j < blks.view().len() implies block_valid(blks.view()[j]) by {
                    crate::verify::verus_proofs::valid_tiling_bounds(0, n as nat, blks.view(), j);
                };
                assert(spec_pair_blocks(cover_seeds@) =~= blks.view());
                assert(spec_pair_seeds(cover_seeds@) =~= proof.seeds@);
                crate::block::verus_proofs::valid_tiling_sorted(0, n as nat, blks.view());
                assert(spec_blocks_sorted(src.0));
            }
            Some(CoveringSeedCursor::new(proof.seq_id, blks, &proof.seeds))
        }
        SeedMode::LooseStep => {
            if proof.seeds.len() != 1 {
                return Err(Error::InvalidSeeds);
            }
            let sb = step_block(n);
            cover_seeds.push((sb, proof.seeds[0]));
            proof {
                assert(spec_pair_blocks(cover_seeds@) =~= seq![sb]);
                assert(spec_pair_seeds(cover_seeds@) =~= proof.seeds@);
                assert(seq![sb][0] == sb);
                assert(spec_blocks_sorted(src.0));
            }
            let blks = Blocks::singleton(sb);
            Some(CoveringSeedCursor::new(proof.seq_id, blks, &proof.seeds))
        }
    };

    let mut tracked = TrackedMerkleStack::new();
    let mut out: SliceOut<R> = SliceOut::new();

    let mut pos: u64 = 0;
    let mut in_sum: u64 = 0;
    let mut is_hidden = proof.first_hidden;
    let mut run_idx: usize = 0;
    let mut seed_idx: usize = 0;
    let mut hash_idx: usize = 0;
    let mut entry_idx: usize = 0;

    // Ghost progress: the input's revealed pairs and revealed blocks before `pos`.
    let ghost all_pairs = spec_proof_revealed_pairs(proof);
    let ghost all_blocks = spec_revealed_blocks(0, proof.first_hidden, proof.run_lengths@);
    let ghost mut in_done: Seq<(u64, R)> = Seq::empty();
    let ghost mut in_blocks: Seq<Block> = Seq::empty();
    // Ghost progress for the fold: the positioned blocks fed to `tracked` so far.
    let ghost fold_all = spec_slice_fold(
        proof.seq_id, src.0, src.1, resolver, 0, proof.first_hidden, proof.run_lengths@,
        proof.hashes@, proof.entries@,
    );
    let ghost all_hb = spec_hidden_run_blocks(0, proof.first_hidden, proof.run_lengths@);
    let ghost mut fed: Seq<(Block, NodeHash)> = Seq::empty();
    proof {
        assert(proof.hashes@.skip(0) =~= proof.hashes@);
        assert(fed + fold_all =~= fold_all);
        assert(spec_feed_tracked(Seq::empty(), Seq::empty(), fed) == (tracked.stack_view(), tracked.recorded_view()));
        assert(proof.run_lengths@.skip(0) =~= proof.run_lengths@);
        assert(proof.entries@.skip(0) =~= proof.entries@);
        assert(in_done + all_pairs =~= all_pairs);
        assert(in_blocks + all_blocks =~= all_blocks);
        reveal_with_fuel(Seq::filter, 1);
        assert(in_done.filter(spec_keep_pair(keep)) =~= Seq::empty());
        assert(proof.seeds@.take(0) =~= Seq::empty());
        assert(spec_pair_seeds(cover_seeds@) =~= Seq::empty() || proof.seed_mode != SeedMode::Revealed);
        assert(spec_pair_blocks(cover_seeds@) =~= Seq::empty() || proof.seed_mode != SeedMode::Revealed);
    }

    while run_idx < proof.run_lengths.len()
        invariant
            tracked.valid(),
            run_idx <= proof.run_lengths.len(),
            spec_tree_bounds(proof.height, proof.unwritten),
            n as nat == spec_leaf_span(proof.height, proof.unwritten),
            tree_cap as nat == pow2(proof.height as nat),
            (tree_cap as nat) < pow2(64),
            (n as nat) < pow2(64),
            out_cap == if redact { tree_cap } else { n },
            n <= out_cap,
            in_sum <= n,
            pos == in_sum,
            out.total == in_sum,
            out.wf(),
            forall|j: int| 0 <= j < cover_seeds@.len() ==> block_valid(cover_seeds@[j].0),
            (covering_cursor is None) == (proof.seed_mode == SeedMode::Revealed),
            match covering_cursor {
                Some(wc) => wc.inv(proof.seeds@, pos as nat),
                None => seed_idx <= proof.seeds.len(),
            },
            hash_idx <= proof.hashes.len(),
            entry_idx <= proof.entries.len(),
            all_pairs == spec_proof_revealed_pairs(proof),
            all_pairs == in_done + spec_revealed_pairs(
                pos as nat,
                is_hidden,
                proof.run_lengths@.skip(run_idx as int),
                proof.entries@.skip(entry_idx as int),
            ),
            in_done.len() == entry_idx,
            out.pairs() == in_done.filter(spec_keep_pair(keep)),
            src == spec_seed_sources(proof),
            all_blocks == spec_revealed_blocks(0, proof.first_hidden, proof.run_lengths@),
            all_blocks == in_blocks + spec_revealed_blocks(
                pos as nat,
                is_hidden,
                proof.run_lengths@.skip(run_idx as int),
            ),
            proof.seed_mode == SeedMode::Revealed ==> (spec_pair_blocks(cover_seeds@) == in_blocks
                && spec_pair_seeds(cover_seeds@) == proof.seeds@.take(seed_idx as int)),
            proof.seed_mode != SeedMode::Revealed ==> (spec_pair_blocks(cover_seeds@) == src.0
                && spec_pair_seeds(cover_seeds@) == src.1),
            src.1 == proof.seeds@,
            fold_all == spec_slice_fold(
                proof.seq_id, src.0, src.1, resolver, 0, proof.first_hidden, proof.run_lengths@,
                proof.hashes@, proof.entries@,
            ),
            fold_all == fed + spec_slice_fold(
                proof.seq_id, src.0, src.1, resolver, pos as nat, is_hidden,
                proof.run_lengths@.skip(run_idx as int), proof.hashes@.skip(hash_idx as int),
                proof.entries@.skip(entry_idx as int),
            ),
            (tracked.stack_view(), tracked.recorded_view()) == spec_feed_tracked(Seq::empty(), Seq::empty(), fed),
            all_hb == spec_hidden_run_blocks(0, proof.first_hidden, proof.run_lengths@),
            hash_idx as nat + spec_hidden_run_blocks(pos as nat, is_hidden, proof.run_lengths@.skip(run_idx as int)).len()
                == all_hb.len(),
            match covering_cursor {
                Some(wc) => wc.blocks_view() == src.0 && wc.seq_id_spec() == proof.seq_id
                    && spec_blocks_sorted(src.0),
                None => true,
            },
            proof.seed_mode != SeedMode::Revealed ==> forall|j: int| 0 <= j < in_blocks.len()
                ==> spec_derive_from_cover(proof.seq_id, src.0, src.1, #[trigger] in_blocks[j]) is Some,
            proof.seed_mode == SeedMode::Revealed ==> spec_blocks_sorted(in_blocks)
                && forall|i: int| 0 <= i < in_blocks.len() ==> block_end_excl(#[trigger] in_blocks[i]) <= pos as nat,
            (tree_cap as nat) <= pow2(63),
            spec_stack_at(tracked.stack_view(), pos as nat),
            ready == spec_slice_ready(proof, redact),
            forall|j: int| 0 <= j < entry_idx ==> (#[trigger] resolver.spec_resolve(proof.entries@[j])) is Some,
            !redact ==> spec_carries_prefix_seeds(proof),
            ready ==> spec_walk_ready(proof, pos as nat, is_hidden, run_idx as int, hash_idx as nat, seed_idx as nat,
                entry_idx as nat),
        decreases proof.run_lengths.len() - run_idx,
    {
        let c = proof.run_lengths[run_idx];
        proof {
            if ready {
                lemma_walk_ready_run(proof, pos as nat, is_hidden, run_idx as int, hash_idx as nat, seed_idx as nat,
                    entry_idx as nat);
            }
        }
        if c == 0 || c > n - in_sum {
            return Err(Error::InvalidRuns);
        }
        proof {
            spec_cover_valid_tiling(pos, c);
            lemma_revealed_blocks_unfold(pos as nat, is_hidden, proof.run_lengths@, run_idx as int);
        }
        let ghost rest_blocks = spec_revealed_blocks(
            (pos + c) as nat,
            !is_hidden,
            proof.run_lengths@.skip(run_idx + 1),
        );
        let ghost bseg = spec_cover(pos as nat, c as nat);
        proof {
            lemma_revealed_blocks_unfold(pos as nat, !is_hidden, proof.run_lengths@, run_idx as int);
            assert(!!is_hidden == is_hidden);
            crate::block::verus_proofs::valid_tiling_sorted(pos as nat, c as nat, bseg);
        }
        if is_hidden {
            let ghost h0 = hash_idx;
            match slice_hidden_run(&proof.hashes, pos, c, &mut hash_idx, &mut tracked) {
                Ok(()) => {},
                Err(e) => {
                    return Err(e);
                }
            }
            proof {
                if ready {
                    lemma_walk_ready_next(proof, pos as nat, true, run_idx as int, h0 as nat, seed_idx as nat,
                        entry_idx as nat, hash_idx as nat, seed_idx as nat, entry_idx as nat);
                }
                let hf = spec_hidden_frames(bseg, proof.hashes@.skip(h0 as int));
                lemma_slice_fold_unfold_hidden(
                    proof.seq_id, src.0, src.1, resolver, pos as nat, proof.run_lengths@, run_idx as int,
                    proof.hashes@, h0 as int, proof.entries@.skip(entry_idx as int),
                );
                let rest_f = spec_slice_fold(
                    proof.seq_id, src.0, src.1, resolver, (pos + c) as nat, false,
                    proof.run_lengths@.skip(run_idx + 1), proof.hashes@.skip(hash_idx as int),
                    proof.entries@.skip(entry_idx as int),
                );
                assert(fed + (hf + rest_f) =~= (fed + hf) + rest_f);
                crate::merkle::verus_proofs::lemma_feed_tracked_append(Seq::empty(), Seq::empty(), fed, hf);
                fed = fed + hf;
            }
            let ghost prev_pairs = out.pairs();
            if out.push_segment(true, c, out_cap).is_err() {
                return Err(Error::InvalidRuns);
            }
            proof {
                lemma_revealed_pairs_unfold_hidden(
                    pos as nat,
                    proof.run_lengths@,
                    run_idx as int,
                    proof.entries@.skip(entry_idx as int),
                );
                assert(prev_pairs + Seq::empty() =~= prev_pairs);
                assert(in_blocks + (Seq::<Block>::empty() + rest_blocks) =~= in_blocks + rest_blocks);
                if let Some(ref wc) = covering_cursor {
                    wc.weaken_pos(proof.seeds@, pos as nat, (pos as nat) + (c as nat));
                }
            }
        } else {
            let ghost e0 = entry_idx;
            let ghost s0 = seed_idx;
            proof {
                if proof.seed_mode == SeedMode::Revealed {
                    let k_end = cover_seeds@.len() + bseg.len();
                    assert(all_blocks == in_blocks + (bseg + rest_blocks));
                    assert(src.0.take(k_end as int) =~= in_blocks + bseg);
                    lemma_sorted_concat(in_blocks, bseg, pos as nat);
                }
            }
            match slice_revealed_run(
                proof,
                resolver,
                keep,
                pos,
                c,
                out_cap,
                &mut covering_cursor,
                &mut seed_idx,
                &mut cover_seeds,
                &mut entry_idx,
                &mut tracked,
                &mut out,
            ) {
                Ok(()) => {},
                Err(e) => {
                    return Err(e);
                }
            }
            proof {
                if ready {
                    lemma_walk_ready_next(proof, pos as nat, false, run_idx as int, hash_idx as nat, s0 as nat,
                        e0 as nat, hash_idx as nat, seed_idx as nat, entry_idx as nat);
                }
                lemma_revealed_pairs_unfold_revealed(
                    pos as nat,
                    proof.run_lengths@,
                    run_idx as int,
                    proof.entries@,
                    e0 as nat,
                );
                let seg = spec_leaf_pairs(pos as nat, c as nat, proof.entries@, e0 as nat);
                let rest = spec_revealed_pairs(
                    (pos + c) as nat,
                    true,
                    proof.run_lengths@.skip(run_idx + 1),
                    proof.entries@.skip(entry_idx as int),
                );
                assert(in_done + (seg + rest) =~= (in_done + seg) + rest);
                Seq::filter_distributes_over_add(in_done, seg, spec_keep_pair(keep));
                in_done = in_done + seg;
                assert(in_blocks + (bseg + rest_blocks) =~= (in_blocks + bseg) + rest_blocks);
                let prev_blocks = in_blocks;
                in_blocks = in_blocks + bseg;
                if proof.seed_mode != SeedMode::Revealed {
                    assert forall|j: int| 0 <= j < in_blocks.len()
                        implies spec_derive_from_cover(proof.seq_id, src.0, src.1, #[trigger] in_blocks[j]) is Some by {
                        if j < prev_blocks.len() {
                            assert(in_blocks[j] == prev_blocks[j]);
                        } else {
                            assert(in_blocks[j] == bseg[j - prev_blocks.len()]);
                        }
                    }
                } else {
                    assert forall|i: int| 0 <= i < in_blocks.len()
                        implies block_end_excl(#[trigger] in_blocks[i]) <= (pos + c) as nat by {
                        if i < prev_blocks.len() {
                            assert(in_blocks[i] == prev_blocks[i]);
                        } else {
                            assert(in_blocks[i] == bseg[i - prev_blocks.len()]);
                        }
                    }
                }
                lemma_slice_fold_unfold_revealed(
                    proof.seq_id, src.0, src.1, resolver, pos as nat, proof.run_lengths@, run_idx as int,
                    proof.hashes@.skip(hash_idx as int), proof.entries@, e0 as nat,
                );
                let lf = spec_leaf_run_frames(proof.seq_id, src.0, src.1, resolver, pos as nat, c as nat, proof.entries@, e0 as nat);
                let rest_f = spec_slice_fold(
                    proof.seq_id, src.0, src.1, resolver, (pos + c) as nat, true,
                    proof.run_lengths@.skip(run_idx + 1), proof.hashes@.skip(hash_idx as int),
                    proof.entries@.skip(entry_idx as int),
                );
                assert(fed + (lf + rest_f) =~= (fed + lf) + rest_f);
                crate::merkle::verus_proofs::lemma_feed_tracked_append(Seq::empty(), Seq::empty(), fed, lf);
                fed = fed + lf;
            }
        }
        in_sum += c;
        pos += c;
        is_hidden = !is_hidden;
        run_idx += 1;
    }

    proof {
        if ready {
            lemma_walk_ready_end(proof, pos as nat, is_hidden, run_idx as int, hash_idx as nat, seed_idx as nat,
                entry_idx as nat);
        }
        assert(out.run_lengths@.len() == 0 ==> spec_sum_runs(out.run_lengths@) == 0);
    }
    if in_sum != n || out.run_lengths.is_empty() {
        return Err(Error::InvalidRuns);
    }
    if hash_idx != proof.hashes.len() {
        return Err(Error::InvalidHashes);
    }
    if matches!(proof.seed_mode, SeedMode::Revealed) && seed_idx != proof.seeds.len() {
        return Err(Error::InvalidSeeds);
    }
    if entry_idx != proof.entries.len() {
        return Err(Error::InvalidEntries);
    }
    proof {
        assert(proof.run_lengths@.skip(run_idx as int) =~= Seq::<u64>::empty());
        assert(in_done + Seq::<(u64, R)>::empty() =~= in_done);
        assert(in_blocks + Seq::<Block>::empty() =~= in_blocks);
        lemma_revealed_pairs_len(0, proof.first_hidden, proof.run_lengths@, proof.entries@);
        if proof.seed_mode == SeedMode::Revealed {
            assert(proof.seeds@.take(seed_idx as int) =~= proof.seeds@);
        }
        assert(fed + Seq::<(Block, NodeHash)>::empty() =~= fed);
        assert(fed == fold_all);
    }

    // Replay the unwritten tail `[n, 2^height)` into `TrackedMerkleStack` so that any merged
    // hidden block spanning excised commits and unwritten leaves is recorded.
    if proof.unwritten > 0 {
        let pad = match proof.pad {
            Some(p) => p,
            None => {
                return Err(Error::InvalidPad);
            }
        };
        match replay_unwritten_tail(&pad, n, proof.unwritten, &mut tracked) {
            Ok(()) => {},
            Err(e) => {
                return Err(e);
            }
        }
        proof {
            let uwf = spec_unwritten_frames(proof.pad, spec_cover(n as nat, proof.unwritten as nat));
            crate::merkle::verus_proofs::lemma_feed_tracked_append(Seq::empty(), Seq::empty(), fed, uwf);
            fed = fed + uwf;
        }
        let ghost prev_pairs = out.pairs();
        if redact && out.push_segment(true, proof.unwritten, out_cap).is_err() {
            return Err(Error::InvalidRuns);
        }
        proof {
            assert(prev_pairs + Seq::empty() =~= prev_pairs);
        }
    }

    proof {
        lemma_stack_at_single(tracked.stack_view(), proof.height as nat);
    }
    if tracked.finish(proof.height).is_none() {
        return Err(Error::InvalidGeometry);
    }
    proof {
        lemma_revealed_pairs_len(0, out.first_hidden, out.run_lengths@, out.entries@);
    }
    if out.entries.is_empty() {
        return Err(Error::EmptySlice);
    }

    // Steps 3 & 4: Emit hidden hashes from Step 1 table and output seeds.
    let out_seed_mode = if !redact { SeedMode::Prefix } else { SeedMode::Revealed };
    let out_unwritten = if !redact { proof.unwritten } else { 0u64 };
    let out_pad = if !redact { proof.pad } else { None };
    proof {
        assert(out.total == out_cap);
    }
    let SliceOut {
        first_hidden: out_first_hidden,
        run_lengths: out_run_lengths,
        entries: out_entries,
        ..
    } = out;
    let mut out_hashes: Vec<NodeHash> = Vec::new();
    let mut out_seeds: Vec<Seed> = Vec::new();
    if !redact {
        let mut si: usize = 0;
        while si < proof.seeds.len()
            invariant
                si <= proof.seeds.len(),
                out_seeds@ == proof.seeds@.take(si as int),
            decreases proof.seeds.len() - si,
        {
            out_seeds.push(proof.seeds[si]);
            si += 1;
            proof {
                assert(out_seeds@ =~= proof.seeds@.take(si as int));
            }
        }
        proof {
            assert(out_seeds@ =~= proof.seeds@);
        }
    }
    proof {
        assert(fed == spec_input_fold(proof, resolver));
        if ready {
            lemma_slice_ready_emit(proof, resolver, keep, redact, out_first_hidden, out_run_lengths@, out_entries@);
        }
    }
    match emit_outputs(
        &proof.seq_id,
        &tracked,
        &cover_seeds,
        out_first_hidden,
        &out_run_lengths,
        redact,
        &mut out_hashes,
        &mut out_seeds,
    ) {
        Ok(()) => {},
        Err(e) => {
            return Err(e);
        }
    }

    let result = PeakProof {
        author: proof.author,
        seq_id: proof.seq_id,
        height: proof.height,
        unwritten: out_unwritten,
        pad: out_pad,
        first_hidden: out_first_hidden,
        run_lengths: out_run_lengths,
        seed_mode: out_seed_mode,
        seeds: out_seeds,
        hashes: out_hashes,
        entries: out_entries,
        signature: proof.signature,
    };
    proof {
        lemma_filter_elems(spec_proof_revealed_pairs(proof), spec_keep_pair(keep));
        assert(fed == spec_input_fold(proof, resolver));
        lemma_slice_accepts(proof, &result, resolver, redact);
    }
    Ok(result)
}

/// Every revealed pair of `p` whose pairs are `proof`'s filtered by `keep` is accepted by `keep`
/// and is a revealed pair of `proof`.
#[cfg(verus_keep_ghost)]
proof fn lemma_slice_kept<R, K: KeepPredicate<R>>(proof: &PeakProof<R>, p: &PeakProof<R>, keep: &K)
    requires
        spec_proof_revealed_pairs(p) == spec_proof_revealed_pairs(proof).filter(spec_keep_pair(keep)),
    ensures
        forall|j: int| 0 <= j < spec_proof_revealed_pairs(p).len() ==> {
            let x = #[trigger] spec_proof_revealed_pairs(p)[j];
            &&& keep.spec_keep(x.0, x.1)
            &&& spec_proof_revealed_pairs(proof).contains(x)
        },
{
    lemma_filter_elems(spec_proof_revealed_pairs(proof), spec_keep_pair(keep));
}

/// The completeness of `slice_impl` for an error result, restated over its hypotheses:
/// well-formedness and (for a boundary slice) prefix seeds, which the specification's acceptance of
/// `proof` under any domain implies (but for the seed mode), together with resolving entries.
#[cfg(verus_keep_ghost)]
proof fn lemma_slice_complete<R, Res: DigestResolver<R>, K: KeepPredicate<R>>(
    proof: &PeakProof<R>,
    resolver: &Res,
    keep: &K,
    redact: bool,
    out: Result<PeakProof<R>, Error>,
)
    requires
        out is Err,
        spec_slice_ready(proof, redact)
            ==> (out is Ok || out->Err_0 == Error::EmptySlice || out->Err_0 == Error::UnresolvedEntry),
        spec_slice_ready(proof, redact) && entries_resolve(proof.entries@, resolver)
            ==> (out is Ok || out->Err_0 == Error::EmptySlice),
        out is Ok ==> entries_resolve(proof.entries@, resolver),
        spec_slice_ready(proof, redact) && out is Err && out->Err_0 == Error::EmptySlice
            ==> entries_resolve(proof.entries@, resolver),
        spec_slice_ready(proof, redact) && entries_resolve(proof.entries@, resolver)
            && spec_proof_revealed_pairs(proof).filter(spec_keep_pair(keep)).len() > 0 ==> out is Ok,
    ensures
        spec_slice_well_formed(proof) && (redact || spec_carries_prefix_seeds(proof)) ==> ({
            &&& !(entries_resolve(proof.entries@, resolver)
                && spec_proof_revealed_pairs(proof).filter(spec_keep_pair(keep)).len() > 0)
            &&& out->Err_0 == (if entries_resolve(proof.entries@, resolver) { Error::EmptySlice } else {
                Error::UnresolvedEntry })
        }),
        !((exists|domain: Domain| spec_verify_resolved(domain, proof, resolved_digests(proof.entries@, resolver)) is Some)
            && (redact || spec_carries_prefix_seeds(proof))
            && spec_proof_revealed_pairs(proof).filter(spec_keep_pair(keep)).len() > 0),
{
    reveal(spec_slice_ready);
    if exists|domain: Domain| spec_verify_resolved(domain, proof, resolved_digests(proof.entries@, resolver)) is Some {
        let domain = choose|domain: Domain| spec_verify_resolved(domain, proof, resolved_digests(proof.entries@, resolver)) is Some;
        lemma_accepted_well_formed(domain, proof, resolver);
    }
}

/// Boundary slice: restrict `proof` to the non-empty subset of its revealed leaves accepted by
/// `keep`, preserving [`SeedMode::Prefix`], `proof.unwritten` and `proof.pad`.
///
/// `keep` is called once per revealed leaf with its index and entry (see [`KeepPredicate`]).
/// Newly hidden runs are replaced by the hashes of their covers. The result still carries the
/// prefix seeds and the pad, so it reveals the leaf count,
/// lets its holder derive the salt of every excised leaf, and remains eligible for
/// [`reunite_proof`](crate::reunite_proof). It is not a redaction; use [`redact_proof`] to discard
/// commits.
///
/// On success the result reveals exactly the leaves of `proof` that were revealed and that `keep`
/// accepted, in order, each at its original index with its original entry, and carries
/// `proof.seeds` unchanged. If the specification accepts `proof`, with its entries resolved by
/// `resolver`, under some [`Domain`](crate::Domain), it accepts the result under that domain with
/// the same root (proved in Verus; see `VERIFICATION.md`).
///
/// Conversely (also proved in Verus), `slice_proof` succeeds whenever the specification accepts
/// `proof` under some domain, `proof` carries prefix seeds, and `keep` accepts at least one of its
/// revealed leaves. Neither the author key nor the signature nor the minimal height matters: a
/// structurally well-formed proof (see [Errors](#errors)) whose entries all resolve is enough.
///
/// Cost: `O(proof.entries.len() + proof.hashes.len() + proof.height)` hashing work and memory,
/// without expanding existing hidden runs or unwritten padding, and the other work is linear in
/// the same quantities: the blocks recorded while replaying `proof` are in fold order, and the
/// result's hidden hashes are found with a forward cursor over them. `slice_proof` forwards
/// `proof.signature` without performing an Ed25519 check; verify untrusted inputs with
/// [`verify_proof`](crate::verify_proof) first.
///
/// # Errors
///
/// - [`Error::InvalidGeometry`] if `(proof.height, proof.unwritten)` violates tree bounds.
/// - [`Error::InvalidPad`] if `proof.pad` is absent while `proof.unwritten > 0`, or present while
///   `proof.unwritten == 0`.
/// - [`Error::MissingPrefixSeeds`] if `proof` does not carry prefix seeds
///   ([`SeedMode::Revealed`], or [`SeedMode::LooseStep`] with a span greater than 1), and its tree
///   bounds and pad are valid.
/// - [`Error::InvalidRuns`], [`Error::InvalidSeeds`], [`Error::InvalidHashes`], or
///   [`Error::InvalidEntries`] if `proof`'s structural counts are malformed.
/// - [`Error::UnresolvedEntry`] if `resolver` returns `None` for a revealed entry.
/// - [`Error::EmptySlice`] if `keep` returns `false` for every revealed leaf in `proof`.
///
/// On a well-formed `proof` that carries prefix seeds only the last two are possible, and exactly
/// as stated (proved in Verus): `UnresolvedEntry` when some revealed entry does not resolve, and
/// otherwise `EmptySlice` when `keep` rejects every revealed leaf. Well-formed means: valid tree
/// bounds, a pad exactly when `unwritten > 0`, positive run lengths summing to the span, one entry
/// per revealed leaf, one hash per block of the covers of the hidden runs, and the seeds its seed
/// mode needs (one per block of `peaks(span)` for [`SeedMode::Prefix`]). Every proof the
/// specification accepts is well formed, and its entries resolve.
pub fn slice_proof<R: Copy, Res: DigestResolver<R>, K: KeepPredicate<R>>(
    proof: &PeakProof<R>,
    resolver: &Res,
    keep: &K,
) -> (out: Result<PeakProof<R>, Error>)
    ensures
        out is Ok ==> ({
            let p = out->Ok_0;
            &&& p.author == proof.author
            &&& p.seq_id == proof.seq_id
            &&& p.height == proof.height
            &&& p.signature == proof.signature
            &&& p.seed_mode == SeedMode::Prefix
            &&& p.unwritten == proof.unwritten
            &&& p.pad == proof.pad
            &&& (p.pad is Some <==> p.unwritten > 0)
            &&& p.entries@.len() >= 1
            &&& p.run_lengths@.len() >= 1
            &&& spec_tree_bounds(p.height, p.unwritten)
            &&& spec_sum_runs(p.run_lengths@) == spec_leaf_span(p.height, p.unwritten)
            &&& forall|i: int| 0 <= i < p.run_lengths@.len() ==> p.run_lengths@[i] >= 1
            &&& proof.entries@.len() == spec_revealed_total(proof.first_hidden, proof.run_lengths@)
            &&& p.entries@.len() == spec_revealed_total(p.first_hidden, p.run_lengths@)
            &&& spec_proof_revealed_pairs(&p) == spec_proof_revealed_pairs(proof).filter(spec_keep_pair(keep))
            &&& forall|j: int| 0 <= j < spec_proof_revealed_pairs(&p).len() ==> {
                let x = #[trigger] spec_proof_revealed_pairs(&p)[j];
                &&& keep.spec_keep(x.0, x.1)
                &&& spec_proof_revealed_pairs(proof).contains(x)
            }
            &&& p.seeds@ == proof.seeds@
            &&& forall|domain: Domain|
                #[trigger] spec_verify_resolved(domain, proof, resolved_digests(proof.entries@, resolver)) is Some
                ==> spec_verify_resolved(domain, &p, resolved_digests(p.entries@, resolver))
                    == spec_verify_resolved(domain, proof, resolved_digests(proof.entries@, resolver))
        }),
        out is Ok ==> entries_resolve(proof.entries@, resolver),
        spec_slice_well_formed(proof) && spec_carries_prefix_seeds(proof) ==> ({
            &&& (out is Ok <==> entries_resolve(proof.entries@, resolver)
                && spec_proof_revealed_pairs(proof).filter(spec_keep_pair(keep)).len() > 0)
            &&& (out is Err ==> out->Err_0 == (if entries_resolve(proof.entries@, resolver) { Error::EmptySlice } else {
                Error::UnresolvedEntry }))
        }),
        (exists|domain: Domain| spec_verify_resolved(domain, proof, resolved_digests(proof.entries@, resolver)) is Some)
            && spec_carries_prefix_seeds(proof)
            && spec_proof_revealed_pairs(proof).filter(spec_keep_pair(keep)).len() > 0
            ==> out is Ok,
        (spec_tree_bounds(proof.height, proof.unwritten) && (proof.pad is Some <==> proof.unwritten > 0)
            && !spec_carries_prefix_seeds(proof)) ==> (out is Err && out->Err_0 == Error::MissingPrefixSeeds),
{
    let out = slice_impl(proof, resolver, keep, false);
    proof {
        if let Ok(ref p) = out {
            lemma_revealed_pairs_len(0, p.first_hidden, p.run_lengths@, p.entries@);
            lemma_slice_kept(proof, p, keep);
        } else {
            lemma_slice_complete(proof, resolver, keep, false, out);
        }
    }
    out
}

/// Redaction for a fork: restrict `proof` to the non-empty subset of its revealed leaves
/// accepted by `keep`, dropping the prefix seeds and the pad.
///
/// `keep` is called once per revealed leaf with its index and entry (see
/// [`KeepPredicate`]). The result is a [`SeedMode::Revealed`] proof with `unwritten == 0` and
/// `pad == None`: it carries seeds only for blocks of kept leaves, and any unwritten leaves are
/// merged into the trailing hidden run. Excised digests stay blinded by salts
/// whose ancestor seeds are absent from the output, no hidden hash is recognisable as padding, and
/// the pre-fork leaf count `n` is hidden within `(2^(height - 1), 2^height]` when the input tree
/// has the minimal height for `n`. A redacted proof can be redacted further, but [`slice_proof`]
/// and [`reunite_proof`](crate::reunite_proof) reject it.
///
/// On success the result reveals exactly the leaves of `proof` that were revealed and that `keep`
/// accepted, in order, each at its original index with its original entry. It has one seed per
/// block of the cover of each of its revealed runs, in order, and each is the seed of that block,
/// derived from the seed `proof` holds for a block containing it; so every seed covers only kept
/// leaves. If the specification accepts `proof`, with its entries resolved by `resolver`, under
/// some [`Domain`](crate::Domain), it accepts the result under that domain with the same root
/// (proved in Verus; see `VERIFICATION.md`).
///
/// Conversely (also proved in Verus), `redact_proof` succeeds whenever the specification accepts
/// `proof` under some domain and `keep` accepts at least one of its revealed leaves, in every seed
/// mode. Neither the author key nor the signature nor the minimal height matters: a structurally
/// well-formed proof (see [Errors](#errors)) whose entries all resolve is enough.
///
/// # Security
///
/// Redaction hides the excised leaves only once every unredacted copy is destroyed. The input
/// `proof` is only borrowed and still carries the wider seeds and the pad; the caller must
/// destroy it, any loose proofs of the discarded commits, and any tracker for the same
/// sequence ([`Tracker`](crate::Tracker) or [`FrontierTracker`](crate::FrontierTracker)) with
/// its stored leaf log, from memory and from storage.
///
/// Cost: `O(proof.entries.len() + proof.hashes.len() + proof.height)` hashing work and memory,
/// without expanding existing hidden runs or unwritten padding. The result's hidden hashes are
/// found with a forward cursor over the blocks recorded while replaying `proof`, and its seeds
/// with a forward cursor over the input's covering (or per-block) seeds that caches the GGM spine,
/// so the other work is linear too, apart from a walk of at most `proof.height` cached spine
/// levels (without hashing) per emitted seed. `redact_proof` forwards `proof.signature` without
/// performing an Ed25519 check; verify untrusted inputs with [`verify_proof`](crate::verify_proof)
/// first.
///
/// # Errors
///
/// - [`Error::InvalidGeometry`] if `(proof.height, proof.unwritten)` violates tree bounds.
/// - [`Error::InvalidPad`] if `proof.pad` is absent while `proof.unwritten > 0`, or present while
///   `proof.unwritten == 0`.
/// - [`Error::InvalidRuns`], [`Error::InvalidSeeds`], [`Error::InvalidHashes`], or
///   [`Error::InvalidEntries`] if `proof`'s structural counts are malformed, or (for
///   [`SeedMode::LooseStep`]) a revealed block lies outside the step block.
/// - [`Error::UnresolvedEntry`] if `resolver` returns `None` for a revealed entry.
/// - [`Error::EmptySlice`] if `keep` returns `false` for every revealed leaf in `proof`.
///
/// On a well-formed `proof` only the last two are possible, and exactly as stated (proved in
/// Verus): `UnresolvedEntry` when some revealed entry does not resolve, and otherwise `EmptySlice`
/// when `keep` rejects every revealed leaf. Well-formed means: valid tree bounds, a pad exactly
/// when `unwritten > 0`, positive run lengths summing to the span, one entry per revealed leaf,
/// one hash per block of the covers of the hidden runs, and the seeds its seed mode needs (one per
/// block of `peaks(span)` for [`SeedMode::Prefix`], one per block of the covers of the revealed
/// runs for [`SeedMode::Revealed`], one for [`SeedMode::LooseStep`], whose step block must contain
/// every revealed leaf). Every proof the specification accepts is well formed, and its entries
/// resolve.
pub fn redact_proof<R: Copy, Res: DigestResolver<R>, K: KeepPredicate<R>>(
    proof: &PeakProof<R>,
    resolver: &Res,
    keep: &K,
) -> (out: Result<PeakProof<R>, Error>)
    ensures
        out is Ok ==> ({
            let p = out->Ok_0;
            &&& p.author == proof.author
            &&& p.seq_id == proof.seq_id
            &&& p.height == proof.height
            &&& p.signature == proof.signature
            &&& p.seed_mode == SeedMode::Revealed
            &&& p.unwritten == 0
            &&& p.pad is None
            &&& (p.pad is Some <==> p.unwritten > 0)
            &&& p.entries@.len() >= 1
            &&& p.run_lengths@.len() >= 1
            &&& spec_tree_bounds(p.height, p.unwritten)
            &&& spec_sum_runs(p.run_lengths@) == spec_leaf_span(p.height, p.unwritten)
            &&& forall|i: int| 0 <= i < p.run_lengths@.len() ==> p.run_lengths@[i] >= 1
            &&& proof.entries@.len() == spec_revealed_total(proof.first_hidden, proof.run_lengths@)
            &&& p.entries@.len() == spec_revealed_total(p.first_hidden, p.run_lengths@)
            &&& spec_proof_revealed_pairs(&p) == spec_proof_revealed_pairs(proof).filter(spec_keep_pair(keep))
            &&& forall|j: int| 0 <= j < spec_proof_revealed_pairs(&p).len() ==> {
                let x = #[trigger] spec_proof_revealed_pairs(&p)[j];
                &&& keep.spec_keep(x.0, x.1)
                &&& spec_proof_revealed_pairs(proof).contains(x)
            }
            &&& ({
                let blocks = spec_revealed_blocks(0, p.first_hidden, p.run_lengths@);
                &&& p.seeds@.len() == blocks.len()
                &&& forall|i: int| 0 <= i < blocks.len() ==> spec_derive_from_cover(
                    p.seq_id,
                    spec_seed_sources(proof).0,
                    spec_seed_sources(proof).1,
                    #[trigger] blocks[i],
                ) == Some(p.seeds@[i])
                &&& forall|i: int, leaf: int|
                    #![trigger blocks[i], spec_reveals_leaf(spec_proof_revealed_pairs(&p), leaf)]
                    0 <= i < blocks.len() && blocks[i].start <= leaf && leaf < block_end_excl(blocks[i])
                    ==> spec_reveals_leaf(spec_proof_revealed_pairs(&p), leaf)
            })
            &&& forall|domain: Domain|
                #[trigger] spec_verify_resolved(domain, proof, resolved_digests(proof.entries@, resolver)) is Some
                ==> spec_verify_resolved(domain, &p, resolved_digests(p.entries@, resolver))
                    == spec_verify_resolved(domain, proof, resolved_digests(proof.entries@, resolver))
        }),
        out is Ok ==> entries_resolve(proof.entries@, resolver),
        spec_slice_well_formed(proof) ==> ({
            &&& (out is Ok <==> entries_resolve(proof.entries@, resolver)
                && spec_proof_revealed_pairs(proof).filter(spec_keep_pair(keep)).len() > 0)
            &&& (out is Err ==> out->Err_0 == (if entries_resolve(proof.entries@, resolver) { Error::EmptySlice } else {
                Error::UnresolvedEntry }))
        }),
        (exists|domain: Domain| spec_verify_resolved(domain, proof, resolved_digests(proof.entries@, resolver)) is Some)
            && spec_proof_revealed_pairs(proof).filter(spec_keep_pair(keep)).len() > 0
            ==> out is Ok,
{
    let out = slice_impl(proof, resolver, keep, true);
    proof {
        if let Ok(ref p) = out {
            lemma_revealed_pairs_len(0, p.first_hidden, p.run_lengths@, p.entries@);
            lemma_slice_kept(proof, p, keep);
            crate::block::verus_proofs::pow2_strict_mono(p.height as nat, 64);
            let blocks = spec_revealed_blocks(0, p.first_hidden, p.run_lengths@);
            assert forall|i: int, leaf: int|
                0 <= i < blocks.len() && blocks[i].start <= leaf && leaf < block_end_excl(blocks[i])
                implies spec_reveals_leaf(spec_proof_revealed_pairs(&p), leaf) by {
                lemma_revealed_blocks_revealed(0, p.first_hidden, p.run_lengths@, p.entries@, i, leaf);
            }
        } else {
            lemma_slice_complete(proof, resolver, keep, true, out);
        }
    }
    out
}

} // verus!

#[cfg(not(verus_keep_ghost))]
struct FnRes<F>(F);

#[cfg(not(verus_keep_ghost))]
impl<R, F: Fn(&R) -> Option<crate::types::Digest>> DigestResolver<R> for FnRes<F> {
    fn resolve(&self, r: &R) -> Option<crate::types::Digest> {
        (self.0)(r)
    }
}

#[cfg(not(verus_keep_ghost))]
struct FnKeep<P>(P);

#[cfg(not(verus_keep_ghost))]
impl<R, P: Fn(u64, &R) -> bool> KeepPredicate<R> for FnKeep<P> {
    fn keep(&self, leaf_index: u64, entry: &R) -> bool {
        (self.0)(leaf_index, entry)
    }
}

/// Closure form of [`slice_proof`]: `resolve` maps an entry to its digest (`None` if it has none,
/// which fails with [`Error::UnresolvedEntry`]) and `keep` receives each revealed leaf's index and
/// entry.
///
/// # Errors
///
/// Returns the same [`Error`] variants as [`slice_proof`].
#[cfg(not(verus_keep_ghost))]
pub fn slice_proof_with<
    R: Copy,
    F: Fn(&R) -> Option<crate::types::Digest>,
    P: Fn(u64, &R) -> bool,
>(
    proof: &PeakProof<R>,
    resolve: F,
    keep: P,
) -> Result<PeakProof<R>, Error> {
    slice_proof(proof, &FnRes(resolve), &FnKeep(keep))
}

/// Closure form of [`redact_proof`]: `resolve` maps an entry to its digest (`None` if it has none,
/// which fails with [`Error::UnresolvedEntry`]) and `keep` receives each revealed leaf's index and
/// entry.
///
/// # Security
///
/// As with [`redact_proof`], redaction hides the excised leaves only once every unredacted copy
/// (the source proof, loose proofs of discarded commits, any tracker and its leaf log) is
/// destroyed.
///
/// # Errors
///
/// Returns the same [`Error`] variants as [`redact_proof`].
#[cfg(not(verus_keep_ghost))]
pub fn redact_proof_with<
    R: Copy,
    F: Fn(&R) -> Option<crate::types::Digest>,
    P: Fn(u64, &R) -> bool,
>(
    proof: &PeakProof<R>,
    resolve: F,
    keep: P,
) -> Result<PeakProof<R>, Error> {
    redact_proof(proof, &FnRes(resolve), &FnKeep(keep))
}
