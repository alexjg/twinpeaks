//! Companion Verus lemmas for `tracker`: the Merkle tree a tracker advance rebuilds, and the
//! revealed-run proof that witnesses it under the specification of §5.
//!
//! When a [`FrontierTracker`](crate::FrontierTracker) at count `n` advances to `m > n`, it folds
//! its stored frontier roots (the blocks of `peaks(n)`), the leaf hashes of the new digests at
//! `[n, m)` and the unwritten tail into a root, and accepts only the token's signed root. The
//! positioned blocks of that fold are `spec_ext_fold`; every block of the new frontier
//! `peaks(m)` is a node of that tree, and the proof `spec_extension_proof` (hidden run `[0, n)`
//! with the stored roots, revealed run `[n, m)` with the new digests) parses to the same fold.
use crate::block::verus_proofs::{valid_tiling_concat, valid_tiling_sorted};
use crate::block::{
    Block, block_end_excl, block_size, block_subset, block_valid, peaks_extension, pow2,
    pow2_64_eq, pow2_mod_add, pow2_mod_weaken, pow2_mono, pow2_pos, pow2_strict_mono, spec_cover,
    spec_cover_valid_tiling, spec_peaks, spec_peaks_extension, spec_step_height,
    spec_step_height_maximal, spec_step_height_props, spec_tree_height, valid_tiling,
};
use crate::domain::{Domain, spec_hash_leaf, spec_hash_node, spec_hash_sign};
use crate::frontier_writer::verus_proofs::{
    lemma_hist_tree, lemma_root_salt, spec_ext_split, spec_hist_fold, spec_hist_leaves,
    spec_hist_pad, spec_hist_unwritten, spec_root_seeds,
};
use crate::ggm::spec_derive_subseed;
use crate::merkle::verus_proofs::{
    lemma_fold_self_nodes, lemma_node_feed, lemma_node_merge, lemma_node_root,
    lemma_node_stack_empty, lemma_node_stack_push, spec_above, spec_all_nodes, spec_feed_tracked,
    spec_fold_index, spec_frame_blocks, spec_in_fold, spec_is_node, spec_meets, spec_node_hash,
    spec_node_stack, spec_proj,
};
use crate::merkle::{
    lemma_push_aligned, spec_feed_blocks, spec_feed_blocks_append, spec_push_and_merge,
    spec_push_and_merge_ok, stack_span, strict_height_stack,
};
use crate::proof::{PeakProof, SeedMode, spec_is_full_tree, spec_leaf_span, spec_tree_bounds};
use crate::slice::verus_proofs::{
    lemma_cover_contains, lemma_derive_leaf_own, lemma_derive_own, lemma_derive_some_if_contained,
    lemma_leaf_tiling, lemma_parse_slice_fold, lemma_proj_add, lemma_slice_fold_tiling,
    lemma_sorted_take, lemma_unwritten_frames, spec_blocks_sorted, spec_hidden_frames,
    spec_leaf_frame, spec_leaf_run_blocks, spec_leaf_salt, spec_parse_ready, spec_seeds_derived,
    spec_slice_fold, spec_unwritten_frames,
};
use crate::spec::{
    AbstractPeakProof, abstract_peak_proof, spec_covering_seeds, spec_derive_from_cover,
    spec_header_valid, spec_parse_runs, spec_revealed_blocks, spec_revealed_pairs,
    spec_revealed_total, spec_sum_runs, spec_unwritten_blocks, spec_verify_proof,
};
use crate::trusted::ed25519_boundary::{valid_public_key, valid_signature};
use crate::types::{Digest, NodeHash, PublicKey, Seed, SequenceId, Signature};
use crate::verify::{IdentityResolver, resolved_digest_seq};
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_multiples_basic};
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------------------------
// Specifications used in the tracker's contracts.
// ---------------------------------------------------------------------------------------------

/// The runs of the extension witness from `n` to `m > n` leaves: `[0, n)` hidden (when `n > 0`),
/// then `[n, m)` revealed.
pub open spec fn spec_ext_runs(n: nat, m: nat) -> Seq<u64> {
    if n == 0 {
        seq![m as u64]
    } else {
        seq![n as u64, (m - n) as u64]
    }
}

/// The seeds of the revealed blocks `cover(n, m - n)`, each derived from the frontier blocks
/// `peaks(m)` and their `seeds`.
pub open spec fn spec_ext_seeds(seq_id: SequenceId, n: nat, m: nat, seeds: Seq<Seed>) -> Seq<Seed> {
    let rb = spec_cover(n, (m - n) as nat);
    Seq::new(rb.len(), |j: int| spec_derive_from_cover(seq_id, spec_peaks(m), seeds, rb[j])->Some_0)
}

/// The revealed-run proof witnessing an advance from `old_len` leaves by `digests`: the header
/// fields given, `[0, old_len)` hidden as the blocks of `peaks(old_len)` with `hashes`, and
/// `[old_len, old_len + digests.len())` revealed in [`SeedMode::Revealed`] with `digests` and
/// the seeds derived from the new frontier `peaks(old_len + digests.len())` and its `seeds`.
pub open spec fn spec_extension_proof(
    author: PublicKey,
    seq_id: SequenceId,
    height: u8,
    unwritten: u64,
    pad: Option<Seed>,
    signature: Signature,
    old_len: nat,
    hashes: Seq<NodeHash>,
    digests: Seq<Digest>,
    seeds: Seq<Seed>,
) -> AbstractPeakProof {
    let m = old_len + digests.len();
    AbstractPeakProof {
        author,
        seq_id,
        height,
        unwritten,
        pad,
        first_hidden: old_len > 0,
        run_lengths: spec_ext_runs(old_len, m),
        seed_mode: SeedMode::Revealed,
        seeds: spec_ext_seeds(seq_id, old_len, m, seeds),
        hashes,
        digests,
        signature,
    }
}

/// The specification (§5) accepts [`spec_extension_proof`] under `domain` with root `root`;
/// its revealed `(leaf index, digest)` pairs are exactly `digests` at
/// `old_len, old_len + 1, ...`; and each of its seeds is derived from `seeds`, the seeds of the
/// blocks of `peaks(old_len + digests.len())`.
pub open spec fn spec_extension_accepted<R>(
    domain: Domain,
    proof: &PeakProof<R>,
    root: NodeHash,
    old_len: nat,
    hashes: Seq<NodeHash>,
    digests: Seq<Digest>,
    seeds: Seq<Seed>,
) -> bool {
    let w = spec_extension_proof(
        proof.author, proof.seq_id, proof.height, proof.unwritten, proof.pad, proof.signature,
        old_len, hashes, digests, seeds,
    );
    &&& spec_verify_proof(domain, w) == Some(root)
    &&& spec_revealed_pairs(0, w.first_hidden, w.run_lengths, w.digests)
        == Seq::new(digests.len(), |i: int| ((old_len + i) as u64, digests[i]))
    &&& spec_seeds_derived(
        proof.seq_id, spec_peaks(old_len + digests.len()), seeds,
        spec_revealed_blocks(0, w.first_hidden, w.run_lengths), w.seeds,
    )
}

/// The positioned blocks folded for an advance from `n` to `m` leaves: the hidden frames of
/// `peaks(n)` with `roots`, the leaf frames of `digests` at `[n, m)` (salts derived from
/// `peaks(m)` and `seeds`), then the unwritten frames of `[m, m + unwritten)`.
pub open spec fn spec_ext_fold(
    seq_id: SequenceId,
    roots: Seq<NodeHash>,
    n: nat,
    m: nat,
    seeds: Seq<Seed>,
    digests: Seq<Digest>,
    pad: Option<Seed>,
    unwritten: u64,
) -> Seq<(Block, NodeHash)> {
    spec_slice_fold(
        seq_id, spec_peaks(m), seeds, &IdentityResolver, 0, n > 0, spec_ext_runs(n, m), roots, digests,
    ) + spec_unwritten_frames(pad, spec_cover(m, unwritten as nat))
}

/// The leaf frames of `digests` at `[n, m)` in [`spec_ext_fold`].
pub open spec fn spec_ext_leaves(
    seq_id: SequenceId,
    n: nat,
    m: nat,
    seeds: Seq<Seed>,
    digests: Seq<Digest>,
) -> Seq<(Block, NodeHash)> {
    Seq::new((m - n) as nat, |i: int| (
        Block { height: 0, start: (n + i) as u64 },
        spec_hash_leaf(digests[i], spec_leaf_salt(seq_id, spec_peaks(m), seeds, (n + i) as nat), seq_id),
    ))
}

/// A stored frame lies inside `[start, n)`.
pub open spec fn spec_inside_pred(start: nat, n: nat) -> spec_fn((Block, NodeHash)) -> bool {
    |f: (Block, NodeHash)| f.0.start as nat >= start && block_end_excl(f.0) <= n
}

/// The leaf frames `lo, ..., hi - 1` of block `blk` with seed `s`, for the digests `digests`
/// of the leaves from `n`.
pub open spec fn spec_leaf_range_frames(
    seq_id: SequenceId,
    blk: Block,
    s: Seed,
    lo: nat,
    hi: nat,
    n: nat,
    digests: Seq<Digest>,
) -> Seq<(Block, NodeHash)> {
    Seq::new((hi - lo) as nat, |i: int| (
        Block { height: 0, start: (lo + i) as u64 },
        spec_hash_leaf(
            digests[lo + i - n],
            spec_derive_subseed(seq_id, blk.height as nat, blk.start as nat, s, 0, (lo + i) as nat),
            seq_id,
        ),
    ))
}

/// The first leaf of `blk` at or after `n`.
pub open spec fn spec_leaf_lo(blk: Block, n: nat) -> nat {
    if blk.start as nat >= n { blk.start as nat } else { n }
}

/// What a tracker folds for one new frontier block `blk` with seed `s`: the stored frames inside
/// `[blk.start, n)`, then the leaf frames of `blk` from `max(blk.start, n)`.
pub open spec fn spec_block_fold(
    seq_id: SequenceId,
    old: Seq<(Block, NodeHash)>,
    blk: Block,
    s: Seed,
    n: nat,
    digests: Seq<Digest>,
) -> Seq<(Block, NodeHash)> {
    old.filter(spec_inside_pred(blk.start as nat, n))
        + spec_leaf_range_frames(seq_id, blk, s, spec_leaf_lo(blk, n), block_end_excl(blk), n, digests)
}

/// The frames of the blocks `ps[0..j]`, each with its node hash over `g`.
pub open spec fn spec_peak_nodes(g: Seq<(Block, NodeHash)>, ps: Seq<Block>, j: nat) -> Seq<(Block, NodeHash)> {
    Seq::new(j, |i: int| (ps[i], spec_node_hash(g, ps[i])))
}

// ---------------------------------------------------------------------------------------------
// Merkle stack and tiling lemmas.
// ---------------------------------------------------------------------------------------------

/// If `a` and `a + b` are multiples of `2^k`, so is `b`.
pub proof fn lemma_pow2_mod_sub(a: nat, b: nat, k: nat)
    requires
        a % pow2(k) == 0,
        (a + b) % pow2(k) == 0,
    ensures
        b % pow2(k) == 0,
{
    pow2_pos(k);
    let p = pow2(k);
    let qa = a / p;
    let qc = (a + b) / p;
    lemma_fundamental_div_mod(a as int, p as int);
    lemma_fundamental_div_mod((a + b) as int, p as int);
    assert(b as int == (qc as int - qa as int) * (p as int)) by (nonlinear_arith)
        requires a as int == (p as int) * (qa as int), (a + b) as int == (p as int) * (qc as int);
    lemma_mod_multiples_basic(qc as int - qa as int, p as int);
}

/// Pushing onto `k + t` only touches `t` when every frame the push leaves on top is lower than
/// the top of `k`.
pub proof fn lemma_push_above(k: Seq<(u8, NodeHash)>, t: Seq<(u8, NodeHash)>, h: u8, x: NodeHash)
    requires
        k.len() > 0 ==> k.last().0 > spec_push_and_merge(t, h, x).last().0,
    ensures
        spec_push_and_merge(k + t, h, x) == k + spec_push_and_merge(t, h, x),
    decreases t.len(),
{
    if k.len() == 0 {
        assert(k + t =~= t);
        assert(k + spec_push_and_merge(t, h, x) =~= spec_push_and_merge(t, h, x));
    } else if t.len() == 0 {
        assert(spec_push_and_merge(t, h, x) == seq![(h, x)]);
        assert(k + t =~= k);
        assert(k.push((h, x)) =~= k + seq![(h, x)]);
    } else {
        let top = t.last();
        assert((k + t).last() == top);
        if top.0 == h && h < 63 {
            assert((k + t).drop_last() =~= k + t.drop_last());
            lemma_push_above(k, t.drop_last(), (h + 1) as u8, spec_hash_node(top.1, x));
        } else {
            assert((k + t).push((h, x)) =~= k + t.push((h, x)));
        }
    }
}

/// Feeding a tiling of an aligned block of height `hb` onto `k + t` leaves `k` untouched when
/// the top of `k` is higher than `hb`.
pub proof fn lemma_feed_above(
    k: Seq<(u8, NodeHash)>,
    t: Seq<(u8, NodeHash)>,
    s: Seq<(Block, NodeHash)>,
    p: nat,
    hb: nat,
    m: nat,
)
    requires
        hb <= 63,
        k.len() > 0 ==> k.last().0 as nat > hb,
        strict_height_stack(t),
        p % pow2(hb) == 0,
        valid_tiling(p + stack_span(t), m, spec_frame_blocks(s)),
        stack_span(t) + m <= pow2(hb),
    ensures
        spec_feed_blocks(k + t, spec_proj(s)) == k + spec_feed_blocks(t, spec_proj(s)),
    decreases s.len(),
{
    let ps = spec_proj(s);
    if s.len() > 0 {
        let f = s[0];
        let fb = spec_frame_blocks(s);
        assert(fb[0] == f.0);
        let h = f.0.height;
        let sz = pow2(h as nat);
        pow2_pos(h as nat);
        if h as nat > hb {
            pow2_strict_mono(hb, h as nat);
            assert(false);
        }
        pow2_mod_weaken(p, hb, h as nat);
        lemma_pow2_mod_sub(p, stack_span(t), h as nat);
        pow2_mono(hb, 63);
        lemma_push_aligned(t, h, f.1);
        let t2 = spec_push_and_merge(t, h, f.1);
        if t2.len() == 0 {
            assert(stack_span(t2) == 0);
            assert(false);
        }
        let lh = t2.last().0;
        assert(stack_span(t2) == stack_span(t2.drop_last()) + pow2(lh as nat));
        if lh as nat > hb {
            pow2_strict_mono(hb, lh as nat);
            assert(false);
        }
        lemma_push_above(k, t, h, f.1);
        assert(ps[0] == (h, f.1));
        assert(ps.skip(1) =~= spec_proj(s.skip(1)));
        assert(fb.skip(1) =~= spec_frame_blocks(s.skip(1)));
        lemma_feed_above(k, t2, s.skip(1), p, hb, (m - sz) as nat);
    }
}

/// `feed(stack, a.push(x))` pushes `x` onto `feed(stack, a)`.
pub proof fn lemma_feed_push(stack: Seq<(u8, NodeHash)>, a: Seq<(u8, NodeHash)>, x: (u8, NodeHash))
    ensures
        spec_feed_blocks(stack, a.push(x)) == spec_push_and_merge(spec_feed_blocks(stack, a), x.0, x.1),
{
    spec_feed_blocks_append(stack, a, seq![x]);
    assert(a + seq![x] =~= a.push(x));
    let mid = spec_feed_blocks(stack, a);
    assert(seq![x].skip(1) =~= Seq::<(u8, NodeHash)>::empty());
    assert(spec_feed_blocks(mid, seq![x]) == spec_feed_blocks(spec_push_and_merge(mid, x.0, x.1), seq![x].skip(1)));
}

/// `proj(s.push(x)) == proj(s).push(...)`.
pub proof fn lemma_proj_push(s: Seq<(Block, NodeHash)>, x: (Block, NodeHash))
    ensures spec_proj(s.push(x)) == spec_proj(s).push((x.0.height, x.1)),
{
    assert(spec_proj(s.push(x)) =~= spec_proj(s).push((x.0.height, x.1)));
}

/// The blocks of `cover(pos, rem)` have strictly decreasing heights below `max_h` when
/// `rem < 2^max_h` and `pos` is a multiple of `2^max_h`.
pub proof fn lemma_cover_heights(pos: nat, rem: nat, max_h: nat)
    requires
        rem < pow2(max_h),
        pos % pow2(max_h) == 0,
        max_h <= 64,
    ensures
        forall|i: int| 0 <= i < spec_cover(pos, rem).len()
            ==> ((#[trigger] spec_cover(pos, rem)[i]).height as nat) < max_h,
        forall|i: int, j: int| 0 <= i < j < spec_cover(pos, rem).len()
            ==> (#[trigger] spec_cover(pos, rem)[i]).height > (#[trigger] spec_cover(pos, rem)[j]).height,
    decreases rem,
{
    if rem > 0 {
        spec_step_height_props(pos, rem);
        let h = spec_step_height(pos, rem);
        let step = pow2(h);
        pow2_pos(h);
        if h >= max_h {
            pow2_mono(max_h, h);
            assert(false);
        }
        if rem >= 2 * step {
            assert(pow2(h + 1) == 2 * step);
            pow2_mod_weaken(pos, max_h, h + 1);
            spec_step_height_maximal(pos, rem, h + 1);
            assert(false);
        }
        assert(step % pow2(h) == 0) by (nonlinear_arith) requires step >= 1, step == pow2(h);
        pow2_mod_add(pos, step, h);
        lemma_cover_heights(pos + step, (rem - step) as nat, h);
        let cv = spec_cover(pos, rem);
        let tl = spec_cover(pos + step, (rem - step) as nat);
        assert(cv == seq![Block { height: h as u8, start: pos as u64 }] + tl);
        assert forall|i: int| 0 <= i < cv.len() implies ((#[trigger] cv[i]).height as nat) < max_h by {
            if i > 0 {
                assert(cv[i] == tl[i - 1]);
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < cv.len() implies (#[trigger] cv[i]).height > (#[trigger] cv[j]).height by {
            assert(cv[j] == tl[j - 1]);
            if i > 0 {
                assert(cv[i] == tl[i - 1]);
            }
        }
    }
}

/// In a tiling each block starts where the previous one ends.
pub proof fn lemma_tiling_next(pos: nat, rem: nat, bs: Seq<Block>)
    requires valid_tiling(pos, rem, bs),
    ensures
        bs.len() > 0 ==> bs[0].start as nat == pos,
        forall|i: int| 0 < i < bs.len() ==> (#[trigger] bs[i]).start as nat == block_end_excl(bs[i - 1]),
        bs.len() > 0 ==> block_end_excl(bs[bs.len() - 1]) == pos + rem,
        bs.len() == 0 ==> rem == 0,
    decreases bs.len(),
{
    if bs.len() > 0 {
        let t = bs.skip(1);
        lemma_tiling_next(pos + block_size(bs[0]), (rem - block_size(bs[0])) as nat, t);
        assert forall|i: int| 0 < i < bs.len() implies (#[trigger] bs[i]).start as nat == block_end_excl(bs[i - 1]) by {
            assert(bs[i] == t[i - 1]);
            if i > 1 {
                assert(bs[i - 1] == t[i - 2]);
            }
        }
        if t.len() > 0 {
            assert(bs[bs.len() - 1] == t[t.len() - 1]);
        }
    }
}

/// The blocks of a tiling from block `k` on tile the rest of the range.
pub proof fn lemma_tiling_skip(pos: nat, rem: nat, bs: Seq<Block>, k: int)
    requires
        valid_tiling(pos, rem, bs),
        0 <= k <= bs.len(),
    ensures
        k < bs.len() ==> valid_tiling(bs[k].start as nat, (pos + rem - bs[k].start) as nat, bs.skip(k)),
        k < bs.len() ==> pos <= bs[k].start as nat <= pos + rem,
        k == bs.len() ==> bs.skip(k).len() == 0,
    decreases k,
{
    if k == 0 {
        assert(bs.skip(0) =~= bs);
        lemma_tiling_next(pos, rem, bs);
    } else {
        let t = bs.skip(1);
        let sz = block_size(bs[0]);
        lemma_tiling_skip(pos + sz, (rem - sz) as nat, t, k - 1);
        assert(t.skip(k - 1) =~= bs.skip(k));
        if k < bs.len() {
            assert(t[k - 1] == bs[k]);
        }
    }
}

/// The frames of `ps[0..j]` with their node hashes over `g` form a node stack spanning
/// `[0, ps[j].start)` (or `[0, m)` for `j == ps.len()`).
pub proof fn lemma_peak_nodes_stack(g: Seq<(Block, NodeHash)>, total: nat, ps: Seq<Block>, m: nat, j: nat)
    requires
        valid_tiling(0, m, ps),
        forall|i: int, i2: int| 0 <= i < i2 < ps.len() ==> (#[trigger] ps[i]).height > (#[trigger] ps[i2]).height,
        forall|i: int| 0 <= i < ps.len() ==> spec_above(g, total, #[trigger] ps[i]),
        j <= ps.len(),
    ensures
        spec_node_stack(g, total, spec_peak_nodes(g, ps, j)),
        stack_span(spec_proj(spec_peak_nodes(g, ps, j))) == if j < ps.len() { ps[j as int].start as nat } else { m },
    decreases j,
{
    if j == 0 {
        lemma_node_stack_empty(g, total);
        assert(spec_peak_nodes(g, ps, 0) =~= Seq::<(Block, NodeHash)>::empty());
        if ps.len() > 0 {
            lemma_tiling_next(0, m, ps);
        } else {
            lemma_tiling_next(0, m, ps);
        }
    } else {
        let jj = (j - 1) as nat;
        lemma_peak_nodes_stack(g, total, ps, m, jj);
        let prev = spec_peak_nodes(g, ps, jj);
        let b = ps[jj as int];
        let x = spec_node_hash(g, b);
        assert(spec_peak_nodes(g, ps, j) =~= prev.push((b, x)));
        let pp = spec_proj(prev).push((b.height, x));
        assert(strict_height_stack(pp)) by {
            assert forall|i: int| 0 <= i < pp.len() implies pp[i].0 < 64 by {
                valid_tiling_sorted(0, m, ps);
                assert(block_valid(ps[i]));
            }
            assert forall|i: int| 0 <= i < pp.len() - 1 implies (#[trigger] pp[i]).0 > pp[i + 1].0 by {
                assert(ps[i].height > ps[i + 1].height);
            }
        }
        assert(spec_is_node(g, total, (b, x)));
        lemma_node_stack_push(g, total, prev, b, x);
        let cur = spec_peak_nodes(g, ps, j);
        assert(spec_proj(cur).drop_last() =~= spec_proj(prev));
        assert(spec_proj(cur).last() == (b.height, x));
        assert(stack_span(spec_proj(cur)) == stack_span(spec_proj(prev)) + pow2(b.height as nat));
        assert(stack_span(spec_proj(cur)) == if j < ps.len() { ps[j as int].start as nat } else { m }) by {
            lemma_tiling_next(0, m, ps);
            if j < ps.len() {
                assert(ps[j as int].start as nat == block_end_excl(ps[j - 1]));
            }
        }
    }
}

/// The root of a fold of nodes tiling the frontier block `ps[j]` is the node hash of `ps[j]`.
pub proof fn lemma_block_root(
    g: Seq<(Block, NodeHash)>,
    total: nat,
    ps: Seq<Block>,
    m: nat,
    j: int,
    s: Seq<(Block, NodeHash)>,
    r: NodeHash,
)
    requires
        total <= pow2(63),
        m <= total,
        valid_tiling(0, m, ps),
        forall|i: int, i2: int| 0 <= i < i2 < ps.len() ==> (#[trigger] ps[i]).height > (#[trigger] ps[i2]).height,
        forall|i: int| 0 <= i < ps.len() ==> spec_above(g, total, #[trigger] ps[i]),
        0 <= j < ps.len(),
        spec_all_nodes(g, total, s),
        valid_tiling(ps[j].start as nat, block_size(ps[j]), spec_frame_blocks(s)),
        spec_feed_blocks(Seq::empty(), spec_proj(s)) == seq![(ps[j].height, r)],
    ensures
        r == spec_node_hash(g, ps[j]),
{
    let b = ps[j];
    let hb = b.height as nat;
    valid_tiling_sorted(0, m, ps);
    pow2_pos(hb);
    if hb > 63 {
        pow2_strict_mono(63, hb);
        assert(false);
    }
    lemma_peak_nodes_stack(g, total, ps, m, j as nat);
    let kk = spec_peak_nodes(g, ps, j as nat);
    let pk = spec_proj(kk);
    lemma_node_stack_empty(g, total);
    lemma_node_feed(g, total, kk, Seq::empty(), s, block_size(b));
    let nx = spec_feed_tracked(kk, Seq::empty(), s);
    let e: Seq<(u8, NodeHash)> = Seq::empty();
    assert(strict_height_stack(e));
    assert(stack_span(e) == 0);
    if j > 0 {
        assert(pk.last() == pk[j - 1]);
        assert(ps[j - 1].height > ps[j].height);
    }
    lemma_feed_above(pk, e, s, b.start as nat, hb, block_size(b));
    assert(pk + e =~= pk);
    assert(pk + seq![(b.height, r)] =~= pk.push((b.height, r)));
    let st = nx.0;
    let pst = spec_proj(st);
    assert(pst == pk.push((b.height, r)));
    assert(pst.take(j) =~= pk);
    assert(pst[j] == (b.height, r));
    assert(st[j].0.start as nat == stack_span(pst.take(j)));
    assert(spec_is_node(g, total, st[j]));
    assert(st[j].0 == b);
}

/// A filter that keeps exactly the elements from index `lo` on is `skip(lo)`.
pub proof fn lemma_filter_suffix<A>(s: Seq<A>, pred: spec_fn(A) -> bool, lo: int)
    requires
        0 <= lo <= s.len(),
        forall|j: int| 0 <= j < s.len() ==> (pred(#[trigger] s[j]) <==> j >= lo),
    ensures
        s.filter(pred) == s.skip(lo),
    decreases s.len(),
{
    reveal_with_fuel(Seq::filter, 1);
    if s.len() == 0 {
        assert(s.filter(pred) =~= Seq::<A>::empty());
        assert(s.skip(lo) =~= Seq::<A>::empty());
    } else {
        let init = s.drop_last();
        let lo2 = if lo < s.len() { lo } else { init.len() as int };
        assert forall|j: int| 0 <= j < init.len() implies (pred(#[trigger] init[j]) <==> j >= lo2) by {
            assert(init[j] == s[j]);
        }
        lemma_filter_suffix(init, pred, lo2);
        assert(s[s.len() - 1] == s.last());
        if lo < s.len() {
            assert(init.skip(lo).push(s.last()) =~= s.skip(lo));
        } else {
            assert(init.skip(lo2) =~= s.skip(lo));
        }
    }
}


// ---------------------------------------------------------------------------------------------
// The tree rebuilt by an advance from `n` to `m` leaves.
// ---------------------------------------------------------------------------------------------

/// Hypotheses shared by the lemmas about [`spec_ext_fold`].
pub open spec fn spec_ext_ready(
    roots: Seq<NodeHash>,
    n: nat,
    m: nat,
    digests: Seq<Digest>,
    pad: Option<Seed>,
    height: u8,
    unwritten: u64,
    split: int,
) -> bool {
    &&& n < m
    &&& spec_tree_bounds(height, unwritten)
    &&& spec_leaf_span(height, unwritten) == m
    &&& (pad is Some <==> unwritten > 0)
    &&& roots.len() == spec_peaks(n).len()
    &&& digests.len() == m - n
    &&& peaks_extension(spec_peaks(n), spec_peaks(m), n, split)
}

/// The run structure of the extension witness.
pub proof fn lemma_ext_runs(n: nat, m: nat)
    requires
        n < m,
        m < pow2(64),
    ensures
        ({
            let runs = spec_ext_runs(n, m);
            &&& runs.len() >= 1
            &&& forall|i: int| 0 <= i < runs.len() ==> runs[i] >= 1
            &&& spec_sum_runs(runs) == m
            &&& spec_revealed_total(n > 0, runs) == m - n
            &&& spec_revealed_blocks(0, n > 0, runs) == spec_cover(n, (m - n) as nat)
            &&& spec_revealed_blocks(0, !(n > 0), runs) == spec_peaks(n)
        }),
{
    pow2_64_eq();
    let runs = spec_ext_runs(n, m);
    let e: Seq<u64> = Seq::empty();
    let eb: Seq<Block> = Seq::empty();
    assert(spec_cover(0, 0) =~= eb);
    if n > 0 {
        let r1 = runs.skip(1);
        assert(r1 =~= seq![(m - n) as u64]);
        assert(r1.skip(1) =~= e);
        assert(spec_sum_runs(r1.skip(1)) == 0);
        assert(spec_sum_runs(r1) == m - n);
        assert(spec_revealed_total(true, r1.skip(1)) == 0);
        assert(spec_revealed_total(false, r1) == m - n);
        assert(spec_revealed_total(true, runs) == m - n);
        assert(spec_revealed_blocks(m, true, r1.skip(1)) =~= eb);
        assert(spec_revealed_blocks(m, false, r1.skip(1)) =~= eb);
        assert(spec_revealed_blocks(n, false, r1) =~= spec_cover(n, (m - n) as nat));
        assert(spec_revealed_blocks(n, true, r1) =~= eb);
        assert(spec_revealed_blocks(0, true, runs) =~= spec_cover(n, (m - n) as nat));
        assert(spec_revealed_blocks(0, false, runs) =~= spec_peaks(n));
    } else {
        assert(runs.skip(1) =~= e);
        assert(spec_sum_runs(runs.skip(1)) == 0);
        assert(spec_revealed_total(true, runs.skip(1)) == 0);
        assert(spec_revealed_blocks(m, true, runs.skip(1)) =~= eb);
        assert(spec_revealed_blocks(m, false, runs.skip(1)) =~= eb);
        assert(spec_revealed_blocks(0, false, runs) =~= spec_cover(0, m));
        assert(spec_revealed_blocks(0, true, runs) =~= eb);
    }
}

/// The revealed pairs of the extension witness are the digests at `n, n + 1, ...`.
pub proof fn lemma_ext_pairs(n: nat, m: nat, ds: Seq<Digest>)
    requires
        n < m,
        m < pow2(64),
        ds.len() == m - n,
    ensures
        spec_revealed_pairs(0, n > 0, spec_ext_runs(n, m), ds)
            == Seq::new(ds.len(), |i: int| ((n + i) as u64, ds[i])),
{
    pow2_64_eq();
    let runs = spec_ext_runs(n, m);
    let e: Seq<u64> = Seq::empty();
    let ep: Seq<(u64, Digest)> = Seq::empty();
    let want = Seq::new(ds.len(), |i: int| ((n + i) as u64, ds[i]));
    if n > 0 {
        let r1 = runs.skip(1);
        assert(r1 =~= seq![(m - n) as u64]);
        assert(r1.skip(1) =~= e);
        let tail = spec_revealed_pairs(m, true, r1.skip(1), ds.skip((m - n) as int));
        assert(tail =~= ep);
        let head = Seq::new((m - n) as nat, |i: int| ((n + i) as u64, ds[i]));
        assert(spec_revealed_pairs(n, false, r1, ds) == head + tail);
        assert(head + tail =~= want);
    } else {
        assert(runs.skip(1) =~= e);
        let tail = spec_revealed_pairs(m, true, runs.skip(1), ds.skip(m as int));
        assert(tail =~= ep);
        let head = Seq::new(m, |i: int| ((0 + i) as u64, ds[i]));
        assert(head + tail =~= want);
    }
}

/// The positioned fold of the extension runs (hidden `[0, n)`, revealed `[n, m)`) for any seed
/// source: the hidden frames of `peaks(n)` followed by the leaf frames of `[n, m)`.
pub proof fn lemma_run_fold_shape(
    seq_id: SequenceId,
    src_b: Seq<Block>,
    src_s: Seq<Seed>,
    roots: Seq<NodeHash>,
    n: nat,
    m: nat,
    ds: Seq<Digest>,
)
    requires
        n < m,
        m < pow2(64),
        roots.len() == spec_peaks(n).len(),
        ds.len() == m - n,
    ensures
        spec_slice_fold(seq_id, src_b, src_s, &IdentityResolver, 0, n > 0, spec_ext_runs(n, m), roots, ds)
            == spec_hidden_frames(spec_peaks(n), roots)
                + Seq::new((m - n) as nat, |i: int| spec_leaf_frame(seq_id, src_b, src_s, &IdentityResolver, (n + i) as nat, ds[i])),
{
    pow2_64_eq();
    let runs = spec_ext_runs(n, m);
    let e: Seq<u64> = Seq::empty();
    let ef: Seq<(Block, NodeHash)> = Seq::empty();
    let lv = Seq::new((m - n) as nat, |i: int| spec_leaf_frame(seq_id, src_b, src_s, &IdentityResolver, (n + i) as nat, ds[i]));
    if n > 0 {
        let r1 = runs.skip(1);
        assert(r1 =~= seq![(m - n) as u64]);
        assert(r1.skip(1) =~= e);
        let bs = spec_cover(0, n);
        let rh = roots.skip(bs.len() as int);
        let tail = spec_slice_fold(seq_id, src_b, src_s, &IdentityResolver, m, true, r1.skip(1), rh, ds.skip((m - n) as int));
        assert(tail =~= ef);
        let head = Seq::new((m - n) as nat, |i: int| spec_leaf_frame(seq_id, src_b, src_s, &IdentityResolver, (n + i) as nat, ds[i]));
        let sf2 = spec_slice_fold(seq_id, src_b, src_s, &IdentityResolver, n, false, r1, rh, ds);
        assert(sf2 == head + tail);
        assert(head + tail =~= lv);
        assert(spec_slice_fold(seq_id, src_b, src_s, &IdentityResolver, 0, true, runs, roots, ds)
            == spec_hidden_frames(bs, roots) + sf2);
    } else {
        assert(runs.skip(1) =~= e);
        let tail = spec_slice_fold(seq_id, src_b, src_s, &IdentityResolver, m, true, runs.skip(1), roots, ds.skip(m as int));
        assert(tail =~= ef);
        let head = Seq::new(m, |i: int| spec_leaf_frame(seq_id, src_b, src_s, &IdentityResolver, (0 + i) as nat, ds[i]));
        assert(head =~= lv);
        assert(spec_cover(0, 0) =~= Seq::<Block>::empty());
        assert(spec_hidden_frames(spec_peaks(n), roots) =~= ef);
        assert(head + tail =~= ef + lv);
    }
}

/// The run part of [`spec_ext_fold`] is the hidden frames of `peaks(n)` followed by the leaf
/// frames of `[n, m)`.
pub proof fn lemma_ext_fold_shape(
    seq_id: SequenceId,
    roots: Seq<NodeHash>,
    n: nat,
    m: nat,
    fs: Seq<Seed>,
    ds: Seq<Digest>,
)
    requires
        n < m,
        m < pow2(64),
        roots.len() == spec_peaks(n).len(),
        ds.len() == m - n,
    ensures
        spec_slice_fold(seq_id, spec_peaks(m), fs, &IdentityResolver, 0, n > 0, spec_ext_runs(n, m), roots, ds)
            == spec_hidden_frames(spec_peaks(n), roots) + spec_ext_leaves(seq_id, n, m, fs, ds),
{
    lemma_run_fold_shape(seq_id, spec_peaks(m), fs, roots, n, m, ds);
    let lv = Seq::new((m - n) as nat, |i: int| spec_leaf_frame(seq_id, spec_peaks(m), fs, &IdentityResolver, (n + i) as nat, ds[i]));
    assert(lv =~= spec_ext_leaves(seq_id, n, m, fs, ds));
}

/// Every block of `peaks(m)` is a union of blocks of the extension fold.
pub proof fn lemma_ext_peak_above(
    seq_id: SequenceId,
    roots: Seq<NodeHash>,
    n: nat,
    m: nat,
    fs: Seq<Seed>,
    ds: Seq<Digest>,
    pad: Option<Seed>,
    u: nat,
    split: int,
    i: int,
)
    requires
        n < m,
        m + u < pow2(64),
        pad is Some <==> u > 0,
        roots.len() == spec_peaks(n).len(),
        ds.len() == m - n,
        peaks_extension(spec_peaks(n), spec_peaks(m), n, split),
        0 <= i < spec_peaks(m).len(),
    ensures
        spec_above(
            spec_hidden_frames(spec_peaks(n), roots) + spec_ext_leaves(seq_id, n, m, fs, ds)
                + spec_unwritten_frames(pad, spec_cover(m, u)),
            m + u,
            spec_peaks(m)[i],
        ),
{
    let q = spec_peaks(n);
    let ps = spec_peaks(m);
    let a = spec_hidden_frames(q, roots);
    let l = spec_ext_leaves(seq_id, n, m, fs, ds);
    let uw = spec_unwritten_frames(pad, spec_cover(m, u));
    let al = a + l;
    let g = al + uw;
    pow2_64_eq();
    spec_cover_valid_tiling(0, n as u64);
    valid_tiling_sorted(0, n, q);
    spec_cover_valid_tiling(0, m as u64);
    valid_tiling_sorted(0, m, ps);
    lemma_unwritten_frames(pad, m, u);
    let fbu = spec_frame_blocks(uw);
    valid_tiling_sorted(m, u, fbu);
    let b = ps[i];
    assert(pow2(0) == 1);
    assert forall|t: int| 0 <= t < g.len() && spec_meets((#[trigger] g[t]).0, b) implies block_subset(g[t].0, b) by {
        if t < a.len() {
            assert(g[t] == al[t]);
            assert(al[t] == a[t]);
            let f = q[t];
            assert(a[t].0 == f);
            if t < split {
                assert(f == ps[t]);
                if t < i {
                    assert(block_end_excl(ps[t]) <= ps[i].start as nat);
                } else if t > i {
                    assert(block_end_excl(ps[i]) <= ps[t].start as nat);
                }
            } else {
                assert(f.start >= ps[split].start);
                if i < split {
                    assert(block_end_excl(ps[i]) <= ps[split].start as nat);
                } else if i > split {
                    assert(block_end_excl(ps[split]) <= ps[i].start as nat);
                }
            }
        } else if t < al.len() {
            assert(g[t] == al[t]);
            assert(al[t] == l[t - a.len()]);
        } else {
            let k = t - al.len();
            assert(g[t] == uw[k]);
            assert(fbu[k] == uw[k].0);
        }
    }
}

/// The extension fold tiles the tree, all its blocks and all blocks of `peaks(m)` are nodes of
/// it, and the stored roots of the kept blocks `peaks(m)[..split]` are their node hashes.
pub proof fn lemma_ext_tree(
    seq_id: SequenceId,
    roots: Seq<NodeHash>,
    n: nat,
    m: nat,
    fs: Seq<Seed>,
    ds: Seq<Digest>,
    pad: Option<Seed>,
    height: u8,
    u: u64,
    split: int,
)
    requires
        spec_ext_ready(roots, n, m, ds, pad, height, u, split),
    ensures
        ({
            let g = spec_ext_fold(seq_id, roots, n, m, fs, ds, pad, u);
            let total = pow2(height as nat);
            let ps = spec_peaks(m);
            &&& total <= pow2(63)
            &&& m + u == total
            &&& m < pow2(64)
            &&& g == spec_hidden_frames(spec_peaks(n), roots) + spec_ext_leaves(seq_id, n, m, fs, ds)
                + spec_unwritten_frames(pad, spec_cover(m, u as nat))
            &&& valid_tiling(0, total, spec_frame_blocks(g))
            &&& spec_all_nodes(g, total, g)
            &&& forall|i: int| 0 <= i < ps.len() ==> spec_above(g, total, #[trigger] ps[i])
            &&& valid_tiling(0, m, ps)
            &&& forall|i: int, i2: int| 0 <= i < i2 < ps.len() ==> (#[trigger] ps[i]).height > (#[trigger] ps[i2]).height
            &&& spec_blocks_sorted(ps)
            &&& forall|j: int| 0 <= j < split ==> roots[j] == spec_node_hash(g, #[trigger] ps[j])
        }),
{
    let g = spec_ext_fold(seq_id, roots, n, m, fs, ds, pad, u);
    let total = pow2(height as nat);
    let q = spec_peaks(n);
    let ps = spec_peaks(m);
    let runs = spec_ext_runs(n, m);
    pow2_64_eq();
    pow2_mono(height as nat, 63);
    pow2_strict_mono(63, 64);
    lemma_ext_runs(n, m);
    lemma_ext_fold_shape(seq_id, roots, n, m, fs, ds);
    let sf = spec_slice_fold(seq_id, ps, fs, &IdentityResolver, 0, n > 0, runs, roots, ds);
    let uw = spec_unwritten_frames(pad, spec_cover(m, u as nat));
    lemma_slice_fold_tiling(seq_id, ps, fs, &IdentityResolver, 0, n > 0, runs, roots, ds);
    lemma_unwritten_frames(pad, m, u as nat);
    lemma_proj_add(sf, uw);
    valid_tiling_concat(0, m, u as nat, spec_frame_blocks(sf), spec_frame_blocks(uw));
    lemma_fold_self_nodes(g, total);
    let a = spec_hidden_frames(q, roots);
    let l = spec_ext_leaves(seq_id, n, m, fs, ds);
    assert forall|i: int| 0 <= i < ps.len() implies spec_above(g, total, #[trigger] ps[i]) by {
        lemma_ext_peak_above(seq_id, roots, n, m, fs, ds, pad, u as nat, split, i);
    }
    spec_cover_valid_tiling(0, m as u64);
    valid_tiling_sorted(0, m, ps);
    lemma_cover_heights(0, m, 64);
    assert forall|j: int| 0 <= j < split implies roots[j] == spec_node_hash(g, #[trigger] ps[j]) by {
        assert(g[j] == (a + l)[j]);
        assert((a + l)[j] == a[j]);
        assert(a[j] == (q[j], roots[j]));
        assert(spec_is_node(g, total, g[j]));
    }
}

/// The leaf frames of new frontier block `peaks(m)[idx]` from `max(start, n)` tile the rest of
/// the block and are blocks of the extension fold, hence nodes of it.
pub proof fn lemma_block_leaves(
    seq_id: SequenceId,
    roots: Seq<NodeHash>,
    n: nat,
    m: nat,
    fs: Seq<Seed>,
    ds: Seq<Digest>,
    pad: Option<Seed>,
    height: u8,
    u: u64,
    split: int,
    idx: int,
)
    requires
        spec_ext_ready(roots, n, m, ds, pad, height, u, split),
        fs.len() == spec_peaks(m).len(),
        split <= idx < spec_peaks(m).len(),
    ensures
        ({
            let g = spec_ext_fold(seq_id, roots, n, m, fs, ds, pad, u);
            let b = spec_peaks(m)[idx];
            let lo = spec_leaf_lo(b, n);
            let lf = spec_leaf_range_frames(seq_id, b, fs[idx], lo, block_end_excl(b), n, ds);
            &&& valid_tiling(lo, (block_end_excl(b) - lo) as nat, spec_frame_blocks(lf))
            &&& spec_all_nodes(g, pow2(height as nat), lf)
        }),
{
    lemma_ext_tree(seq_id, roots, n, m, fs, ds, pad, height, u, split);
    let g = spec_ext_fold(seq_id, roots, n, m, fs, ds, pad, u);
    let total = pow2(height as nat);
    let ps = spec_peaks(m);
    let a = spec_hidden_frames(spec_peaks(n), roots);
    let l = spec_ext_leaves(seq_id, n, m, fs, ds);
    let b = ps[idx];
    let lo = spec_leaf_lo(b, n);
    let hi = block_end_excl(b);
    let lf = spec_leaf_range_frames(seq_id, b, fs[idx], lo, hi, n, ds);
    assert(b.start as nat <= lo <= hi && lo >= n && hi <= m) by {
        valid_tiling_sorted(0, m, ps);
        lemma_block_old_part(seq_id, roots, n, m, split, idx);
    }
    lemma_leaf_tiling(lo, (hi - lo) as nat);
    assert(spec_frame_blocks(lf) =~= spec_leaf_run_blocks(lo, (hi - lo) as nat));
    let pt = ps.take(idx + 1);
    assert(spec_blocks_sorted(pt)) by {
        assert forall|i: int, j: int| 0 <= i < j < pt.len()
            implies block_end_excl(#[trigger] pt[i]) <= (#[trigger] pt[j]).start as nat by {
            assert(pt[i] == ps[i] && pt[j] == ps[j]);
        }
        assert forall|i: int| 0 <= i < pt.len() implies block_valid(#[trigger] pt[i]) by {
            assert(pt[i] == ps[i]);
        }
    }
    assert forall|k: int| 0 <= k < lf.len() implies spec_is_node(g, total, #[trigger] lf[k]) by {
        let lv = (lo + k) as nat;
        lemma_derive_leaf_own(seq_id, ps, fs, idx, lv);
        let gi = a.len() + (lv - n);
        assert(l[lv - n] == lf[k]);
        assert(g[gi] == (a + l)[gi]);
        assert((a + l)[gi] == l[lv - n]);
    }
}

/// The root of the fold [`lemma_block_root`] applies to, for new frontier block `idx`, is its
/// node hash over the extension fold.
pub proof fn lemma_block_root_node(
    seq_id: SequenceId,
    roots: Seq<NodeHash>,
    n: nat,
    m: nat,
    fs: Seq<Seed>,
    ds: Seq<Digest>,
    pad: Option<Seed>,
    height: u8,
    u: u64,
    split: int,
    idx: int,
    r: NodeHash,
)
    requires
        spec_ext_ready(roots, n, m, ds, pad, height, u, split),
        fs.len() == spec_peaks(m).len(),
        split <= idx < spec_peaks(m).len(),
        spec_feed_blocks(Seq::empty(), spec_proj(spec_block_fold(
            seq_id, spec_hidden_frames(spec_peaks(n), roots), spec_peaks(m)[idx], fs[idx], n, ds,
        ))) == seq![(spec_peaks(m)[idx].height, r)],
    ensures
        r == spec_node_hash(spec_ext_fold(seq_id, roots, n, m, fs, ds, pad, u), spec_peaks(m)[idx]),
{
    lemma_ext_tree(seq_id, roots, n, m, fs, ds, pad, height, u, split);
    let g = spec_ext_fold(seq_id, roots, n, m, fs, ds, pad, u);
    let total = pow2(height as nat);
    let ps = spec_peaks(m);
    let a = spec_hidden_frames(spec_peaks(n), roots);
    let l = spec_ext_leaves(seq_id, n, m, fs, ds);
    let b = ps[idx];
    let lo = spec_leaf_lo(b, n);
    let hi = block_end_excl(b);
    lemma_block_old_part(seq_id, roots, n, m, split, idx);
    lemma_block_leaves(seq_id, roots, n, m, fs, ds, pad, height, u, split, idx);
    let filtered = a.filter(spec_inside_pred(b.start as nat, n));
    let lf = spec_leaf_range_frames(seq_id, b, fs[idx], lo, hi, n, ds);
    let sb = filtered + lf;
    lemma_proj_add(filtered, lf);
    valid_tiling_concat(b.start as nat, (lo - b.start) as nat, (hi - lo) as nat, spec_frame_blocks(filtered), spec_frame_blocks(lf));
    assert forall|t: int| 0 <= t < sb.len() implies spec_is_node(g, total, #[trigger] sb[t]) by {
        if t < filtered.len() {
            assert(sb[t] == filtered[t]);
            assert(filtered[t] == a[split + t]);
            assert(g[split + t] == (a + l)[split + t]);
            assert((a + l)[split + t] == a[split + t]);
        } else {
            assert(sb[t] == lf[t - filtered.len()]);
        }
    }
    lemma_block_root(g, total, ps, m, idx, sb, r);
}

/// The stored frames inside a new frontier block `peaks(m)[idx]`: the old blocks from `split`
/// on (tiling `[peaks(m)[split].start, n)`) for `idx == split`, and none after it.
pub proof fn lemma_block_old_part(
    seq_id: SequenceId,
    roots: Seq<NodeHash>,
    n: nat,
    m: nat,
    split: int,
    idx: int,
)
    requires
        n < m,
        m < pow2(64),
        roots.len() == spec_peaks(n).len(),
        peaks_extension(spec_peaks(n), spec_peaks(m), n, split),
        split <= idx < spec_peaks(m).len(),
    ensures
        ({
            let q = spec_peaks(n);
            let b = spec_peaks(m)[idx];
            let a = spec_hidden_frames(q, roots);
            let filtered = a.filter(spec_inside_pred(b.start as nat, n));
            let lo = spec_leaf_lo(b, n);
            &&& filtered == a.skip(if idx == split { split } else { a.len() as int })
            &&& filtered.len() == if idx == split { a.len() - split } else { 0 }
            &&& valid_tiling(b.start as nat, (lo - b.start) as nat, spec_frame_blocks(filtered))
            &&& b.start as nat <= lo <= block_end_excl(b)
            &&& lo >= n
        }),
{
    let q = spec_peaks(n);
    let ps = spec_peaks(m);
    let b = ps[idx];
    let a = spec_hidden_frames(q, roots);
    let pred = spec_inside_pred(b.start as nat, n);
    let lo = spec_leaf_lo(b, n);
    pow2_64_eq();
    spec_cover_valid_tiling(0, n as u64);
    valid_tiling_sorted(0, n, q);
    spec_cover_valid_tiling(0, m as u64);
    valid_tiling_sorted(0, m, ps);
    if idx == split {
        assert forall|j: int| 0 <= j < a.len() implies (pred(#[trigger] a[j]) <==> j >= split) by {
            assert(a[j].0 == q[j]);
            pow2_pos(q[j].height as nat);
            if j < split {
                assert(q[j] == ps[j]);
                assert(block_end_excl(ps[j]) <= ps[split].start as nat);
            }
        }
        lemma_filter_suffix(a, pred, split);
        let f = a.skip(split);
        lemma_tiling_skip(0, n, q, split);
        assert(spec_frame_blocks(f) =~= q.skip(split));
        if split == q.len() {
            assert(spec_frame_blocks(f) =~= Seq::<Block>::empty());
        }
    } else {
        assert(block_end_excl(ps[split]) <= b.start as nat);
        assert forall|j: int| 0 <= j < a.len() implies (pred(#[trigger] a[j]) <==> j >= a.len()) by {
            assert(a[j].0 == q[j]);
            pow2_pos(q[j].height as nat);
        }
        lemma_filter_suffix(a, pred, a.len() as int);
        assert(a.skip(a.len() as int) =~= Seq::<(Block, NodeHash)>::empty());
        assert(spec_frame_blocks(a.skip(a.len() as int)) =~= Seq::<Block>::empty());
    }
}

/// A token's acceptance gives the author key and signature over its root, and its header.
pub proof fn lemma_token_facts<R>(domain: Domain, proof: PeakProof<R>, root: NodeHash)
    requires
        exists|digests: Seq<Digest>|
            spec_verify_proof(domain, #[trigger] abstract_peak_proof(&proof, digests)) == Some(root),
    ensures
        valid_public_key(proof.author.0),
        valid_signature(proof.author.0, spec_hash_sign(domain, root, proof.seq_id, proof.height)@, proof.signature.0),
        spec_tree_bounds(proof.height, proof.unwritten),
        proof.height as nat == spec_tree_height(spec_leaf_span(proof.height, proof.unwritten)),
        proof.pad is Some <==> proof.unwritten > 0,
        proof.seed_mode == SeedMode::Prefix
            ==> proof.seeds@.len() == spec_peaks(spec_leaf_span(proof.height, proof.unwritten)).len(),
{
    let ds = choose|digests: Seq<Digest>|
        spec_verify_proof(domain, #[trigger] abstract_peak_proof(&proof, digests)) == Some(root);
    let abs = abstract_peak_proof(&proof, ds);
    assert(spec_verify_proof(domain, abs) == Some(root));
    assert(spec_header_valid(abs));
}

/// The root a tracker accepts, when its new frontier `peaks(m)` holds the node hashes of the
/// extension fold, is the root of the extension fold.
pub proof fn lemma_ext_root(
    seq_id: SequenceId,
    roots: Seq<NodeHash>,
    n: nat,
    m: nat,
    fs: Seq<Seed>,
    ds: Seq<Digest>,
    pad: Option<Seed>,
    height: u8,
    u: u64,
    split: int,
    root: NodeHash,
)
    requires
        spec_ext_ready(roots, n, m, ds, pad, height, u, split),
        spec_feed_blocks(Seq::empty(), Seq::new(spec_peaks(m).len(), |j: int| (
            spec_peaks(m)[j].height,
            spec_node_hash(spec_ext_fold(seq_id, roots, n, m, fs, ds, pad, u), spec_peaks(m)[j]),
        )) + spec_unwritten_blocks(pad, spec_cover(m, u as nat))) == seq![(height, root)],
    ensures
        spec_feed_blocks(Seq::empty(), spec_proj(spec_slice_fold(
            seq_id, spec_peaks(m), fs, &IdentityResolver, 0, n > 0, spec_ext_runs(n, m), roots, ds,
        )) + spec_unwritten_blocks(pad, spec_cover(m, u as nat))) == seq![(height, root)],
        root == spec_node_hash(spec_ext_fold(seq_id, roots, n, m, fs, ds, pad, u), Block { height, start: 0 }),
{
    lemma_ext_tree(seq_id, roots, n, m, fs, ds, pad, height, u, split);
    let g = spec_ext_fold(seq_id, roots, n, m, fs, ds, pad, u);
    let total = pow2(height as nat);
    let ps = spec_peaks(m);
    let runs = spec_ext_runs(n, m);
    let sf = spec_slice_fold(seq_id, ps, fs, &IdentityResolver, 0, n > 0, runs, roots, ds);
    let uw = spec_unwritten_frames(pad, spec_cover(m, u as nat));
    let e: Seq<(Block, NodeHash)> = Seq::empty();
    pow2_64_eq();
    lemma_unwritten_frames(pad, m, u as nat);
    lemma_proj_add(sf, uw);
    // The new frontier and the padding: a tiling of nodes of `g`.
    let pn = spec_peak_nodes(g, ps, ps.len());
    let kf = pn + uw;
    lemma_proj_add(pn, uw);
    assert(spec_frame_blocks(pn) =~= ps);
    valid_tiling_concat(0, m, u as nat, spec_frame_blocks(pn), spec_frame_blocks(uw));
    assert forall|t: int| 0 <= t < kf.len() implies spec_is_node(g, total, #[trigger] kf[t]) by {
        if t < pn.len() {
            assert(kf[t] == pn[t]);
            assert(spec_above(g, total, ps[t]));
        } else {
            let k = t - pn.len();
            assert(kf[t] == uw[k]);
            assert(g[sf.len() + k] == uw[k]);
        }
    }
    assert(spec_proj(pn) =~= Seq::new(ps.len(), |j: int| (ps[j].height, spec_node_hash(g, ps[j]))));
    lemma_node_stack_empty(g, total);
    assert(spec_proj(e) =~= Seq::<(u8, NodeHash)>::empty());
    lemma_node_feed(g, total, e, e, kf, total);
    let st = spec_feed_tracked(e, e, kf).0;
    lemma_node_root(g, total, st, height as nat);
    assert(st[0].0 == Block { height, start: 0 });
    assert(root == spec_node_hash(g, Block { height, start: 0 }));
    // The fold `g` itself.
    lemma_node_feed(g, total, e, e, g, total);
    let st2 = spec_feed_tracked(e, e, g).0;
    lemma_node_root(g, total, st2, height as nat);
    assert(st2[0].0 == Block { height, start: 0 });
}

/// The seeds of the extension witness are derived from the new frontier's seeds.
pub proof fn lemma_ext_seeds(seq_id: SequenceId, n: nat, m: nat, fs: Seq<Seed>)
    requires
        n < m,
        m < pow2(64),
        fs.len() == spec_peaks(m).len(),
    ensures
        spec_seeds_derived(seq_id, spec_peaks(m), fs, spec_cover(n, (m - n) as nat), spec_ext_seeds(seq_id, n, m, fs)),
{
    let ps = spec_peaks(m);
    let rb = spec_cover(n, (m - n) as nat);
    let ws = spec_ext_seeds(seq_id, n, m, fs);
    pow2_64_eq();
    spec_cover_valid_tiling(n as u64, (m - n) as u64);
    valid_tiling_sorted(n, (m - n) as nat, rb);
    assert forall|j: int| 0 <= j < rb.len() implies spec_derive_from_cover(seq_id, ps, fs, #[trigger] rb[j]) == Some(ws[j]) by {
        lemma_cover_contains(0, m, rb[j]);
        let k = choose|k: int| 0 <= k < spec_cover(0, m).len()
            && rb[j].height <= (#[trigger] spec_cover(0, m)[k]).height && block_subset(rb[j], spec_cover(0, m)[k]);
        lemma_derive_some_if_contained(seq_id, ps, fs, rb[j], k);
    }
}

/// §5 step 5 parses the extension witness's runs into the run part of the extension fold,
/// consuming every seed, hash and digest.
pub proof fn lemma_ext_parse(seq_id: SequenceId, roots: Seq<NodeHash>, n: nat, m: nat, fs: Seq<Seed>, ds: Seq<Digest>)
    requires
        n < m,
        m < pow2(64),
        fs.len() == spec_peaks(m).len(),
        roots.len() == spec_peaks(n).len(),
        ds.len() == m - n,
    ensures
        spec_parse_runs(seq_id, None, 0, n > 0, spec_ext_runs(n, m), spec_ext_seeds(seq_id, n, m, fs), roots, ds)
            == Some((
                spec_proj(spec_slice_fold(seq_id, spec_peaks(m), fs, &IdentityResolver, 0, n > 0, spec_ext_runs(n, m), roots, ds)),
                Seq::<Seed>::empty(),
                Seq::<NodeHash>::empty(),
                Seq::<Digest>::empty(),
            )),
{
    let ps = spec_peaks(m);
    let runs = spec_ext_runs(n, m);
    let rb = spec_cover(n, (m - n) as nat);
    let ws = spec_ext_seeds(seq_id, n, m, fs);
    lemma_ext_runs(n, m);
    lemma_ext_seeds(seq_id, n, m, fs);
    assert(spec_blocks_sorted(ps)) by {
        pow2_64_eq();
        spec_cover_valid_tiling(0, m as u64);
        valid_tiling_sorted(0, m, ps);
    }
    assert(spec_parse_ready(seq_id, ps, fs, None, 0, n > 0, runs, ws, roots, ds.len()));
    lemma_parse_slice_fold(seq_id, ps, fs, &IdentityResolver, None, 0, n > 0, runs, ws, roots, ds);
    assert(resolved_digest_seq(ds, &IdentityResolver) =~= ds);
    assert(ws.skip(rb.len() as int) =~= Seq::<Seed>::empty());
    assert(roots.skip(spec_peaks(n).len() as int) =~= Seq::<NodeHash>::empty());
    assert(ds.skip((m - n) as int) =~= Seq::<Digest>::empty());
}

/// The specification accepts the extension witness with the root the tracker accepted.
pub proof fn lemma_extension_accepted<R>(
    domain: Domain,
    proof: &PeakProof<R>,
    root: NodeHash,
    roots: Seq<NodeHash>,
    n: nat,
    m: nat,
    fs: Seq<Seed>,
    ds: Seq<Digest>,
    split: int,
)
    requires
        spec_ext_ready(roots, n, m, ds, proof.pad, proof.height, proof.unwritten, split),
        fs.len() == spec_peaks(m).len(),
        valid_public_key(proof.author.0),
        valid_signature(proof.author.0, spec_hash_sign(domain, root, proof.seq_id, proof.height)@, proof.signature.0),
        proof.height as nat == spec_tree_height(m),
        spec_feed_blocks(Seq::empty(), Seq::new(spec_peaks(m).len(), |j: int| (
            spec_peaks(m)[j].height,
            spec_node_hash(
                spec_ext_fold(proof.seq_id, roots, n, m, fs, ds, proof.pad, proof.unwritten),
                spec_peaks(m)[j],
            ),
        )) + spec_unwritten_blocks(proof.pad, spec_cover(m, proof.unwritten as nat))) == seq![(proof.height, root)],
    ensures
        spec_extension_accepted(domain, proof, root, n, roots, ds, fs),
{
    let seq_id = proof.seq_id;
    let runs = spec_ext_runs(n, m);
    pow2_64_eq();
    pow2_mono(proof.height as nat, 63);
    pow2_strict_mono(63, 64);
    lemma_ext_root(seq_id, roots, n, m, fs, ds, proof.pad, proof.height, proof.unwritten, split, root);
    lemma_ext_runs(n, m);
    lemma_ext_pairs(n, m, ds);
    lemma_ext_seeds(seq_id, n, m, fs);
    lemma_ext_parse(seq_id, roots, n, m, fs, ds);
    let w = spec_extension_proof(
        proof.author, seq_id, proof.height, proof.unwritten, proof.pad, proof.signature, n, roots, ds, fs,
    );
    assert(n + ds.len() == m);
    assert(w.run_lengths == runs);
    assert(spec_header_valid(w));
    assert(spec_covering_seeds(w) == None::<(Seq<Block>, Seq<Seed>)>);
    assert(spec_verify_proof(domain, w) == Some(root));
}


/// Some block of a tiling contains each point of the tiled range.
pub proof fn lemma_tiling_point(pos: nat, rem: nat, bs: Seq<Block>, x: nat)
    requires
        valid_tiling(pos, rem, bs),
        pos <= x < pos + rem,
    ensures
        exists|i: int| 0 <= i < bs.len() && (#[trigger] bs[i]).start as nat <= x && x < block_end_excl(bs[i]),
    decreases bs.len(),
{
    let b0 = bs[0];
    if x < pos + block_size(b0) {
        assert(bs[0].start as nat <= x && x < block_end_excl(bs[0]));
    } else {
        lemma_tiling_point(pos + block_size(b0), (rem - block_size(b0)) as nat, bs.skip(1), x);
        let i = choose|i: int| 0 <= i < bs.skip(1).len() && (#[trigger] bs.skip(1)[i]).start as nat <= x
            && x < block_end_excl(bs.skip(1)[i]);
        assert(bs.skip(1)[i] == bs[i + 1]);
    }
}

/// A block that is a union of blocks of a tiling `g` whose blocks are all nodes of `hf` is a
/// node of `hf` with the same node hash: two tilings of nodes fold to the same hashes.
pub proof fn lemma_node_transfer(g: Seq<(Block, NodeHash)>, hf: Seq<(Block, NodeHash)>, total: nat, b: Block)
    requires
        total <= pow2(63),
        valid_tiling(0, total, spec_frame_blocks(g)),
        spec_all_nodes(hf, total, g),
        spec_above(g, total, b),
    ensures
        spec_is_node(hf, total, (b, spec_node_hash(g, b))),
    decreases b.height,
{
    if spec_in_fold(g, b) {
        let i = spec_fold_index(g, b);
        assert(spec_is_node(hf, total, g[i]));
    } else {
        let fb = spec_frame_blocks(g);
        valid_tiling_sorted(0, total, fb);
        pow2_pos(b.height as nat);
        pow2_64_eq();
        lemma_tiling_point(0, total, fb, b.start as nat);
        let i = choose|i: int| 0 <= i < fb.len() && (#[trigger] fb[i]).start as nat <= b.start as nat
            && (b.start as nat) < block_end_excl(fb[i]);
        let f = g[i].0;
        assert(fb[i] == f);
        assert(spec_meets(f, b));
        assert(block_subset(f, b));
        if f.height >= b.height {
            pow2_mono(b.height as nat, f.height as nat);
            if f.height > b.height {
                pow2_strict_mono(b.height as nat, f.height as nat);
            }
            assert(f == b);
            assert(spec_in_fold(g, b));
            assert(false);
        }
        let c = (b.height - 1) as u8;
        let c1 = Block { height: c, start: b.start };
        let c2 = Block { height: c, start: (b.start as nat + pow2(c as nat)) as u64 };
        crate::ggm::split_valid_block_children(b);
        pow2_pos(c as nat);
        assert(pow2(b.height as nat) == 2 * pow2(c as nat));
        if b.height > 63 {
            pow2_strict_mono(63, b.height as nat);
            assert(false);
        }
        assert forall|t: int| 0 <= t < g.len() && spec_meets((#[trigger] g[t]).0, c1) implies block_subset(g[t].0, c1) by {
            lemma_half_above(g, total, b, c1, t);
        }
        assert forall|t: int| 0 <= t < g.len() && spec_meets((#[trigger] g[t]).0, c2) implies block_subset(g[t].0, c2) by {
            lemma_half_above(g, total, b, c2, t);
        }
        lemma_node_transfer(g, hf, total, c1);
        lemma_node_transfer(g, hf, total, c2);
        lemma_node_merge(hf, total, (c1, spec_node_hash(g, c1)), c2, spec_node_hash(g, c2));
        assert(Block { height: (c + 1) as u8, start: c1.start } == b);
    }
}

/// A block of `g` meeting a half `c` of a block `b` above `g` that is not itself a block of `g`
/// lies inside `c`.
pub proof fn lemma_half_above(g: Seq<(Block, NodeHash)>, total: nat, b: Block, c: Block, t: int)
    requires
        valid_tiling(0, total, spec_frame_blocks(g)),
        spec_above(g, total, b),
        !spec_in_fold(g, b),
        b.height > 0,
        block_valid(c),
        c.height == b.height - 1,
        block_subset(c, b),
        0 <= t < g.len(),
        spec_meets(g[t].0, c),
    ensures
        block_subset(g[t].0, c),
{
    let f = g[t].0;
    valid_tiling_sorted(0, total, spec_frame_blocks(g));
    assert(spec_frame_blocks(g)[t] == f);
    pow2_pos(c.height as nat);
    pow2_pos(f.height as nat);
    assert(spec_meets(f, b));
    assert(block_subset(f, b));
    if f.height >= b.height {
        pow2_mono(b.height as nat, f.height as nat);
        if f.height > b.height {
            pow2_strict_mono(b.height as nat, f.height as nat);
        }
        assert(f == b);
        assert(spec_in_fold(g, b));
    }
    crate::block::verus_proofs::aligned_blocks_nested(f, c);
}

/// The whole tree block is a union of the blocks of any tiling of it.
pub proof fn lemma_top_above(g: Seq<(Block, NodeHash)>, h: u8)
    requires
        h < 64,
        pow2(h as nat) <= pow2(63),
        valid_tiling(0, pow2(h as nat), spec_frame_blocks(g)),
    ensures
        spec_above(g, pow2(h as nat), Block { height: h, start: 0 }),
{
    let top = Block { height: h, start: 0 };
    let fbg = spec_frame_blocks(g);
    pow2_64_eq();
    pow2_strict_mono(63, 64);
    valid_tiling_sorted(0, pow2(h as nat), fbg);
    pow2_pos(h as nat);
    assert(0nat % pow2(h as nat) == 0);
    assert forall|t: int| 0 <= t < g.len() && spec_meets((#[trigger] g[t]).0, top) implies block_subset(g[t].0, top) by {
        assert(fbg[t] == g[t].0);
    }
}


// ---------------------------------------------------------------------------------------------
// The tree over a sequence of digests with given salts (a tracker's or a writer's history).
// ---------------------------------------------------------------------------------------------

/// The leaf frames of the digests `hist` at `[0, hist.len())` with the salts `salts`.
pub open spec fn spec_salt_leaves(seq_id: SequenceId, hist: Seq<Digest>, salts: Seq<Seed>) -> Seq<(Block, NodeHash)> {
    Seq::new(hist.len(), |i: int| (Block { height: 0, start: i as u64 }, spec_hash_leaf(hist[i], salts[i], seq_id)))
}

/// The positioned blocks of the tree over `hist` with `salts`: the leaf frames, then the padding
/// frames of `[hist.len(), hist.len() + u)` under `pad`.
pub open spec fn spec_salt_fold(
    seq_id: SequenceId,
    hist: Seq<Digest>,
    salts: Seq<Seed>,
    pad: Option<Seed>,
    u: nat,
) -> Seq<(Block, NodeHash)> {
    spec_salt_leaves(seq_id, hist, salts) + spec_unwritten_frames(pad, spec_cover(hist.len(), u))
}

/// The salts of the leaves `[0, n)` derived from the blocks of `peaks(n)` and their `seeds`.
pub open spec fn spec_tracked_salts(seq_id: SequenceId, n: nat, seeds: Seq<Seed>) -> Seq<Seed> {
    Seq::new(n, |i: int| spec_leaf_salt(seq_id, spec_peaks(n), seeds, i as nat))
}

/// The tree a tracker tracks: the digests `hist` salted from the seeds of `peaks(hist.len())`,
/// then the padding.
pub open spec fn spec_tracked_fold(
    seq_id: SequenceId,
    seeds: Seq<Seed>,
    hist: Seq<Digest>,
    pad: Option<Seed>,
    u: nat,
) -> Seq<(Block, NodeHash)> {
    spec_salt_fold(seq_id, hist, spec_tracked_salts(seq_id, hist.len(), seeds), pad, u)
}

/// A salt fold tiles `[0, n + u)` and its blocks are nodes of it.
pub proof fn lemma_salt_tree(seq_id: SequenceId, hist: Seq<Digest>, salts: Seq<Seed>, pad: Option<Seed>, u: nat)
    requires
        1 <= hist.len(),
        hist.len() + u <= pow2(63),
        pad is Some <==> u > 0,
    ensures
        ({
            let n = hist.len();
            let f = spec_salt_fold(seq_id, hist, salts, pad, u);
            &&& valid_tiling(0, n + u, spec_frame_blocks(f))
            &&& spec_all_nodes(f, n + u, f)
            &&& valid_tiling(n, u, spec_frame_blocks(spec_unwritten_frames(pad, spec_cover(n, u))))
        }),
{
    let n = hist.len();
    let lv = spec_salt_leaves(seq_id, hist, salts);
    let uw = spec_unwritten_frames(pad, spec_cover(n, u));
    pow2_64_eq();
    pow2_strict_mono(63, 64);
    lemma_leaf_tiling(0, n);
    assert(spec_frame_blocks(lv) =~= spec_leaf_run_blocks(0, n));
    lemma_unwritten_frames(pad, n, u);
    lemma_proj_add(lv, uw);
    valid_tiling_concat(0, n, u, spec_frame_blocks(lv), spec_frame_blocks(uw));
    lemma_fold_self_nodes(spec_salt_fold(seq_id, hist, salts, pad, u), n + u);
}

/// Inside `[0, n)` a salt fold has exactly one block per leaf and no other.
pub proof fn lemma_salt_frames(seq_id: SequenceId, hist: Seq<Digest>, salts: Seq<Seed>, pad: Option<Seed>, u: nat, b: Block)
    requires
        1 <= hist.len(),
        hist.len() + u <= pow2(63),
        pad is Some <==> u > 0,
        block_valid(b),
        block_end_excl(b) <= hist.len(),
    ensures
        ({
            let f = spec_salt_fold(seq_id, hist, salts, pad, u);
            &&& b.height == 0 ==> spec_in_fold(f, b) && f[spec_fold_index(f, b)].1
                == spec_hash_leaf(hist[b.start as int], salts[b.start as int], seq_id)
            &&& b.height > 0 ==> !spec_in_fold(f, b)
        }),
{
    let n = hist.len();
    let f = spec_salt_fold(seq_id, hist, salts, pad, u);
    let lv = spec_salt_leaves(seq_id, hist, salts);
    let uw = spec_unwritten_frames(pad, spec_cover(n, u));
    lemma_salt_tree(seq_id, hist, salts, pad, u);
    let fbu = spec_frame_blocks(uw);
    valid_tiling_sorted(n, u, fbu);
    pow2_pos(b.height as nat);
    pow2_64_eq();
    assert forall|i: int| 0 <= i < f.len() && (#[trigger] f[i]).0 == b implies i == b.start as int && b.height == 0 by {
        if i >= lv.len() {
            assert(f[i] == uw[i - lv.len()]);
            assert(fbu[i - lv.len()] == uw[i - lv.len()].0);
            assert(false);
        } else {
            assert(f[i] == lv[i]);
        }
    }
    if b.height == 0 {
        let l = b.start as int;
        assert(f[l] == lv[l]);
        assert(f[l].0 == b);
        assert(spec_in_fold(f, b));
    }
}

/// The node hash of a block inside `[0, n1)` is the same over two salt folds that agree on the
/// digests and salts of `[0, n1)`.
pub proof fn lemma_salt_local(
    seq_id: SequenceId,
    h1: Seq<Digest>, s1: Seq<Seed>, p1: Option<Seed>, u1: nat,
    h2: Seq<Digest>, s2: Seq<Seed>, p2: Option<Seed>, u2: nat,
    b: Block,
)
    requires
        1 <= h1.len() <= h2.len(),
        h1.len() + u1 <= pow2(63),
        h2.len() + u2 <= pow2(63),
        p1 is Some <==> u1 > 0,
        p2 is Some <==> u2 > 0,
        forall|i: int| 0 <= i < h1.len() ==> h1[i] == h2[i] && s1[i] == s2[i],
        block_valid(b),
        block_end_excl(b) <= h1.len(),
    ensures
        spec_node_hash(spec_salt_fold(seq_id, h1, s1, p1, u1), b) == spec_node_hash(spec_salt_fold(seq_id, h2, s2, p2, u2), b),
    decreases b.height,
{
    lemma_salt_frames(seq_id, h1, s1, p1, u1, b);
    lemma_salt_frames(seq_id, h2, s2, p2, u2, b);
    if b.height > 0 {
        crate::ggm::split_valid_block_children(b);
        let c = (b.height - 1) as u8;
        pow2_pos(c as nat);
        assert(pow2(b.height as nat) == 2 * pow2(c as nat));
        lemma_salt_local(seq_id, h1, s1, p1, u1, h2, s2, p2, u2, Block { height: c, start: b.start });
        lemma_salt_local(seq_id, h1, s1, p1, u1, h2, s2, p2, u2,
            Block { height: c, start: (b.start as nat + pow2(c as nat)) as u64 });
    }
}

/// A valid block inside `[0, n)` is a union of blocks of a salt fold.
pub proof fn lemma_salt_above(seq_id: SequenceId, hist: Seq<Digest>, salts: Seq<Seed>, pad: Option<Seed>, u: nat, b: Block)
    requires
        1 <= hist.len(),
        hist.len() + u <= pow2(63),
        pad is Some <==> u > 0,
        block_valid(b),
        block_end_excl(b) <= hist.len(),
    ensures
        spec_above(spec_salt_fold(seq_id, hist, salts, pad, u), hist.len() + u, b),
{
    let n = hist.len();
    let f = spec_salt_fold(seq_id, hist, salts, pad, u);
    let lv = spec_salt_leaves(seq_id, hist, salts);
    let uw = spec_unwritten_frames(pad, spec_cover(n, u));
    lemma_salt_tree(seq_id, hist, salts, pad, u);
    let fbu = spec_frame_blocks(uw);
    valid_tiling_sorted(n, u, fbu);
    assert(pow2(0) == 1);
    assert forall|i: int| 0 <= i < f.len() && spec_meets((#[trigger] f[i]).0, b) implies block_subset(f[i].0, b) by {
        if i >= lv.len() {
            assert(f[i] == uw[i - lv.len()]);
            assert(fbu[i - lv.len()] == uw[i - lv.len()].0);
        } else {
            assert(f[i] == lv[i]);
        }
    }
}


/// The stored seeds of the blocks of `q` inside `[mb.start, n)` are derived from the seed `ms`
/// of `mb` (what a tracker checks when it folds them into the new block `mb`).
pub open spec fn spec_inside_seeds_ok(seq_id: SequenceId, q: Seq<Block>, s_old: Seq<Seed>, mb: Block, ms: Seed, n: nat) -> bool {
    forall|j: int| 0 <= j < q.len() && (#[trigger] q[j]).start as nat >= mb.start as nat && block_end_excl(q[j]) <= n
        ==> s_old[j] == spec_derive_subseed(seq_id, mb.height as nat, mb.start as nat, ms, q[j].height as nat, q[j].start as nat)
}

/// The salt of a leaf below `n` is the same through the old frontier `peaks(n)` with its seeds
/// and through the new frontier `peaks(m)` with its seeds, when the kept blocks keep their seeds
/// and the old blocks merged into the first new block have seeds derived from its seed.
pub proof fn lemma_salts_preserved(
    seq_id: SequenceId,
    n: nat,
    m: nat,
    s_old: Seq<Seed>,
    fs: Seq<Seed>,
    split: int,
    i: nat,
)
    requires
        n < m,
        m < pow2(64),
        peaks_extension(spec_peaks(n), spec_peaks(m), n, split),
        s_old.len() == spec_peaks(n).len(),
        fs.len() == spec_peaks(m).len(),
        forall|j: int| 0 <= j < split ==> fs[j] == s_old[j],
        spec_inside_seeds_ok(seq_id, spec_peaks(n), s_old, spec_peaks(m)[split], fs[split], n),
        i < n,
    ensures
        spec_leaf_salt(seq_id, spec_peaks(n), s_old, i) == spec_leaf_salt(seq_id, spec_peaks(m), fs, i),
{
    let q = spec_peaks(n);
    let ps = spec_peaks(m);
    let leaf = Block { height: 0, start: i as u64 };
    pow2_64_eq();
    spec_cover_valid_tiling(0, n as u64);
    valid_tiling_sorted(0, n, q);
    spec_cover_valid_tiling(0, m as u64);
    valid_tiling_sorted(0, m, ps);
    assert(spec_blocks_sorted(q));
    assert(spec_blocks_sorted(ps));
    assert(pow2(0) == 1);
    assert(block_valid(leaf));
    lemma_cover_contains(0, n, leaf);
    let j = choose|j: int| 0 <= j < spec_cover(0, n).len()
        && leaf.height <= (#[trigger] spec_cover(0, n)[j]).height && block_subset(leaf, spec_cover(0, n)[j]);
    lemma_sorted_take(q, j + 1);
    lemma_derive_leaf_own(seq_id, q, s_old, j, i);
    if j < split {
        assert(q[j] == ps[j]);
        lemma_sorted_take(ps, j + 1);
        lemma_derive_leaf_own(seq_id, ps, fs, j, i);
    } else {
        let b = ps[split];
        let qj = q[j];
        assert(qj.start >= b.start);
        assert(block_end_excl(qj) <= n);
        assert(block_end_excl(b) > n);
        pow2_pos(qj.height as nat);
        if qj.height > b.height {
            pow2_strict_mono(b.height as nat, qj.height as nat);
            assert(false);
        }
        lemma_sorted_take(ps, split + 1);
        lemma_derive_leaf_own(seq_id, ps, fs, split, i);
        crate::ggm::spec_derive_subseed_trans(seq_id, b.height as nat, b.start as nat, fs[split], qj, leaf);
    }
}

/// A stored frontier block with its root (the node hash over the old tracked tree) is a node of
/// the new tracked tree.
proof fn lemma_trk_hidden_node(
    seq_id: SequenceId,
    hist: Seq<Digest>,
    roots: Seq<NodeHash>,
    n: nat,
    m: nat,
    ds: Seq<Digest>,
    s_old: Seq<Seed>,
    fs: Seq<Seed>,
    pad_o: Option<Seed>,
    u_o: nat,
    pad: Option<Seed>,
    u: nat,
    split: int,
    t: int,
)
    requires
        1 <= n < m,
        hist.len() == n,
        ds.len() == m - n,
        m + u <= pow2(63),
        n + u_o <= pow2(63),
        pad_o is Some <==> u_o > 0,
        pad is Some <==> u > 0,
        peaks_extension(spec_peaks(n), spec_peaks(m), n, split),
        s_old.len() == spec_peaks(n).len(),
        fs.len() == spec_peaks(m).len(),
        forall|j: int| 0 <= j < split ==> fs[j] == s_old[j],
        spec_inside_seeds_ok(seq_id, spec_peaks(n), s_old, spec_peaks(m)[split], fs[split], n),
        0 <= t < spec_peaks(n).len(),
        roots[t] == spec_node_hash(spec_tracked_fold(seq_id, s_old, hist, pad_o, u_o), spec_peaks(n)[t]),
    ensures
        spec_is_node(spec_tracked_fold(seq_id, fs, hist + ds, pad, u), m + u, (spec_peaks(n)[t], roots[t])),
{
    let q = spec_peaks(n);
    let hn = hist + ds;
    let s1 = spec_tracked_salts(seq_id, n, s_old);
    let s2 = spec_tracked_salts(seq_id, m, fs);
    pow2_64_eq();
    pow2_strict_mono(63, 64);
    spec_cover_valid_tiling(0, n as u64);
    valid_tiling_sorted(0, n, q);
    assert forall|i: int| 0 <= i < hist.len() implies hist[i] == hn[i] && s1[i] == s2[i] by {
        lemma_salts_preserved(seq_id, n, m, s_old, fs, split, i as nat);
    }
    lemma_salt_local(seq_id, hist, s1, pad_o, u_o, hn, s2, pad, u, q[t]);
    lemma_salt_above(seq_id, hn, s2, pad, u, q[t]);
}

/// For a tracker step from `n` to `m` leaves whose stored roots are node hashes of its tracked
/// tree, the extension fold and the new tracked tree give every block of `peaks(m)`, and the
/// whole tree, the same node hash.
pub proof fn lemma_tracker_hist_step(
    seq_id: SequenceId,
    hist: Seq<Digest>,
    roots: Seq<NodeHash>,
    n: nat,
    m: nat,
    ds: Seq<Digest>,
    s_old: Seq<Seed>,
    fs: Seq<Seed>,
    pad_o: Option<Seed>,
    u_o: nat,
    pad: Option<Seed>,
    h: u8,
    u: u64,
    split: int,
)
    requires
        spec_ext_ready(roots, n, m, ds, pad, h, u, split),
        hist.len() == n,
        s_old.len() == spec_peaks(n).len(),
        fs.len() == spec_peaks(m).len(),
        n > 0 ==> {
            &&& n + u_o <= pow2(63)
            &&& (pad_o is Some <==> u_o > 0)
            &&& forall|j: int| 0 <= j < spec_peaks(n).len()
                ==> roots[j] == spec_node_hash(spec_tracked_fold(seq_id, s_old, hist, pad_o, u_o), #[trigger] spec_peaks(n)[j])
        },
        forall|j: int| 0 <= j < split ==> fs[j] == s_old[j],
        spec_inside_seeds_ok(seq_id, spec_peaks(n), s_old, spec_peaks(m)[split], fs[split], n),
    ensures
        ({
            let g = spec_ext_fold(seq_id, roots, n, m, fs, ds, pad, u);
            let tf = spec_tracked_fold(seq_id, fs, hist + ds, pad, u as nat);
            &&& forall|j: int| 0 <= j < spec_peaks(m).len()
                ==> spec_node_hash(g, #[trigger] spec_peaks(m)[j]) == spec_node_hash(tf, spec_peaks(m)[j])
            &&& spec_node_hash(g, Block { height: h, start: 0 }) == spec_node_hash(tf, Block { height: h, start: 0 })
        }),
{
    let g = spec_ext_fold(seq_id, roots, n, m, fs, ds, pad, u);
    let hn = hist + ds;
    let s2 = spec_tracked_salts(seq_id, m, fs);
    let tf = spec_tracked_fold(seq_id, fs, hn, pad, u as nat);
    let q = spec_peaks(n);
    let ps = spec_peaks(m);
    lemma_ext_tree(seq_id, roots, n, m, fs, ds, pad, h, u, split);
    let total = pow2(h as nat);
    assert(hn.len() == m);
    lemma_salt_tree(seq_id, hn, s2, pad, u as nat);
    pow2_64_eq();
    let a = spec_hidden_frames(q, roots);
    let lv = spec_ext_leaves(seq_id, n, m, fs, ds);
    let uw = spec_unwritten_frames(pad, spec_cover(m, u as nat));
    let hl = spec_salt_leaves(seq_id, hn, s2);
    assert(tf == hl + uw);
    assert forall|t: int| 0 <= t < g.len() implies spec_is_node(tf, total, #[trigger] g[t]) by {
        if t < a.len() {
            assert(g[t] == (a + lv)[t]);
            assert((a + lv)[t] == a[t]);
            lemma_trk_hidden_node(seq_id, hist, roots, n, m, ds, s_old, fs, pad_o, u_o, pad, u as nat, split, t);
        } else if t < a.len() + lv.len() {
            let i = t - a.len();
            assert(g[t] == (a + lv)[t]);
            assert((a + lv)[t] == lv[i]);
            assert(hn[n + i] == ds[i]);
            assert(tf[n + i] == hl[n + i]);
            assert(hl[n + i] == lv[i]);
            assert(spec_is_node(tf, total, tf[n + i]));
        } else {
            let k = t - a.len() - lv.len();
            assert(g[t] == uw[k]);
            assert(tf[hl.len() + k] == uw[k]);
            assert(spec_is_node(tf, total, tf[hl.len() + k]));
        }
    }
    assert forall|j: int| 0 <= j < ps.len() implies spec_node_hash(g, #[trigger] ps[j]) == spec_node_hash(tf, ps[j]) by {
        lemma_node_transfer(g, tf, total, ps[j]);
    }
    lemma_top_above(g, h);
    lemma_node_transfer(g, tf, total, Block { height: h, start: 0 });
}


/// §5 step 5 parses the single revealed run of a full-tree proof with seeds `seeds` over `hist`
/// into the tracked tree's leaf frames, consuming every digest.
pub proof fn lemma_tracked_parse(seq_id: SequenceId, seeds: Seq<Seed>, hist: Seq<Digest>)
    requires
        1 <= hist.len() <= pow2(63),
        seeds.len() == spec_peaks(hist.len()).len(),
    ensures
        ({
            let n = hist.len();
            let ps = spec_peaks(n);
            spec_parse_runs(seq_id, Some((ps, seeds)), 0, false, seq![n as u64], Seq::empty(), Seq::empty(), hist)
                == Some((spec_proj(spec_salt_leaves(seq_id, hist, spec_tracked_salts(seq_id, n, seeds))),
                    Seq::<Seed>::empty(), Seq::<NodeHash>::empty(), Seq::<Digest>::empty()))
        }),
{
    let n = hist.len();
    let ps = spec_peaks(n);
    let runs = spec_ext_runs(0, n);
    let e: Seq<NodeHash> = Seq::empty();
    let es: Seq<Seed> = Seq::empty();
    pow2_64_eq();
    pow2_strict_mono(63, 64);
    lemma_ext_runs(0, n);
    assert(runs == seq![n as u64]);
    spec_cover_valid_tiling(0, n as u64);
    valid_tiling_sorted(0, n, ps);
    assert(spec_blocks_sorted(ps));
    assert forall|j: int| 0 <= j < ps.len() implies spec_derive_from_cover(seq_id, ps, seeds, #[trigger] ps[j]) is Some by {
        lemma_derive_own(seq_id, ps, seeds, j);
    }
    let cov = Some((ps, seeds));
    assert(spec_cover(0, 0) =~= Seq::<Block>::empty());
    assert(spec_parse_ready(seq_id, ps, seeds, cov, 0, false, runs, es, e, hist.len()));
    lemma_parse_slice_fold(seq_id, ps, seeds, &IdentityResolver, cov, 0, false, runs, es, e, hist);
    assert(resolved_digest_seq(hist, &IdentityResolver) =~= hist);
    assert(e.skip(0) =~= e);
    assert(hist.skip(n as int) =~= Seq::<Digest>::empty());
    lemma_run_fold_shape(seq_id, ps, seeds, e, 0, n, hist);
    let sf = spec_slice_fold(seq_id, ps, seeds, &IdentityResolver, 0, false, runs, e, hist);
    let hl = spec_salt_leaves(seq_id, hist, spec_tracked_salts(seq_id, n, seeds));
    assert(spec_hidden_frames(spec_peaks(0), e) =~= Seq::<(Block, NodeHash)>::empty());
    assert(sf =~= hl);
}

/// A salt fold's leaf frames and padding fold to its root at height `h` (`n + u == 2^h`).
pub proof fn lemma_salt_feed(seq_id: SequenceId, hist: Seq<Digest>, salts: Seq<Seed>, pad: Option<Seed>, u: nat, h: u8)
    requires
        1 <= hist.len(),
        hist.len() + u == pow2(h as nat),
        h <= 63,
        pad is Some <==> u > 0,
    ensures
        spec_feed_blocks(Seq::empty(), spec_proj(spec_salt_leaves(seq_id, hist, salts))
            + spec_unwritten_blocks(pad, spec_cover(hist.len(), u)))
            == seq![(h, spec_node_hash(spec_salt_fold(seq_id, hist, salts, pad, u), Block { height: h, start: 0 }))],
{
    let n = hist.len();
    let hl = spec_salt_leaves(seq_id, hist, salts);
    let hf = spec_salt_fold(seq_id, hist, salts, pad, u);
    let uw = spec_unwritten_frames(pad, spec_cover(n, u));
    let total = pow2(h as nat);
    pow2_64_eq();
    pow2_mono(h as nat, 63);
    lemma_salt_tree(seq_id, hist, salts, pad, u);
    lemma_unwritten_frames(pad, n, u);
    lemma_proj_add(hl, uw);
    let es2: Seq<(Block, NodeHash)> = Seq::empty();
    lemma_node_stack_empty(hf, total);
    assert(spec_proj(es2) =~= Seq::<(u8, NodeHash)>::empty());
    lemma_node_feed(hf, total, es2, es2, hf, total);
    let st = spec_feed_tracked(es2, es2, hf).0;
    lemma_node_root(hf, total, st, h as nat);
    assert(st[0].0 == Block { height: h, start: 0 });
}

/// A full-tree proof over `hist` with the tracked seeds `seeds` of `peaks(n)` is accepted by the
/// specification with the root of the tracked tree, when its signature is valid for that root.
pub proof fn lemma_tracked_full_accepted<R>(domain: Domain, p: &PeakProof<R>, seeds: Seq<Seed>, hist: Seq<Digest>)
    requires
        spec_is_full_tree(p, hist.len() as u64),
        hist.len() <= pow2(63),
        p.seeds@ == seeds,
        valid_public_key(p.author.0),
        valid_signature(p.author.0, spec_hash_sign(domain, spec_node_hash(
            spec_tracked_fold(p.seq_id, seeds, hist, p.pad, p.unwritten as nat), Block { height: p.height, start: 0 }),
            p.seq_id, p.height)@, p.signature.0),
    ensures
        spec_verify_proof(domain, abstract_peak_proof(p, hist)) == Some(spec_node_hash(
            spec_tracked_fold(p.seq_id, seeds, hist, p.pad, p.unwritten as nat), Block { height: p.height, start: 0 })),
{
    lemma_tracked_full_verdict(domain, p, seeds, hist);
}

/// The specification's verdict on a full-tree proof over `hist` with the seeds `seeds` of
/// `peaks(n)`: it accepts exactly when the signature is valid for the root of the tracked tree,
/// and then with that root.
pub proof fn lemma_tracked_full_verdict<R>(domain: Domain, p: &PeakProof<R>, seeds: Seq<Seed>, hist: Seq<Digest>)
    requires
        spec_is_full_tree(p, hist.len() as u64),
        hist.len() <= pow2(63),
        p.seeds@ == seeds,
        valid_public_key(p.author.0),
    ensures ({
        let root = spec_node_hash(spec_tracked_fold(p.seq_id, seeds, hist, p.pad, p.unwritten as nat),
            Block { height: p.height, start: 0 });
        spec_verify_proof(domain, abstract_peak_proof(p, hist))
            == if valid_signature(p.author.0, spec_hash_sign(domain, root, p.seq_id, p.height)@, p.signature.0) {
                Some(root)
            } else {
                None
            }
    }),
{
    let n = hist.len();
    pow2_64_eq();
    crate::block::pow2_u64_shift(63);
    pow2_mono(p.height as nat, 63);
    lemma_tracked_parse(p.seq_id, seeds, hist);
    lemma_salt_feed(p.seq_id, hist, spec_tracked_salts(p.seq_id, n, seeds), p.pad, p.unwritten as nat, p.height);
    lemma_ext_runs(0, n);
    assert(p.run_lengths@ == spec_ext_runs(0, n));
    assert(p.hashes@ =~= Seq::<NodeHash>::empty());
    let abs = abstract_peak_proof(p, hist);
    assert(spec_header_valid(abs));
    assert(spec_covering_seeds(abs) == Some((spec_peaks(n), p.seeds@)));
}


// ---------------------------------------------------------------------------------------------
// Completeness of an advance from empty over a full-tree proof.
// ---------------------------------------------------------------------------------------------

/// The revealed leaves of runs of positive length are at most all leaves, and all of them only
/// for a single revealed run.
pub proof fn lemma_revealed_total_le(is_hidden: bool, runs: Seq<u64>)
    requires
        forall|i: int| 0 <= i < runs.len() ==> runs[i] >= 1,
    ensures
        spec_revealed_total(is_hidden, runs) <= spec_sum_runs(runs),
        runs.len() >= 1 && spec_revealed_total(is_hidden, runs) == spec_sum_runs(runs)
            ==> !is_hidden && runs.len() == 1,
    decreases runs.len(),
{
    if runs.len() > 0 {
        let t = runs.skip(1);
        assert forall|i: int| 0 <= i < t.len() implies t[i] >= 1 by {
            assert(t[i] == runs[i + 1]);
        }
        lemma_revealed_total_le(!is_hidden, t);
    }
}

/// A `Prefix` proof that the specification accepts with root `root` over as many digests `ds` as
/// its leaf span is a full-tree proof (one revealed run, no hashes), and `root` is the root of
/// the tree over `ds` salted from its seeds.
pub proof fn lemma_full_digests_root<R>(domain: Domain, p: &PeakProof<R>, ds: Seq<Digest>, root: NodeHash)
    requires
        p.seed_mode == SeedMode::Prefix,
        ds.len() == spec_leaf_span(p.height, p.unwritten),
        spec_verify_proof(domain, abstract_peak_proof(p, ds)) == Some(root),
    ensures
        spec_tree_bounds(p.height, p.unwritten),
        p.height as nat == spec_tree_height(ds.len()),
        p.pad is Some <==> p.unwritten > 0,
        !p.first_hidden,
        p.run_lengths@ == seq![ds.len() as u64],
        p.hashes@.len() == 0,
        p.seeds@.len() == spec_peaks(ds.len()).len(),
        root == spec_node_hash(
            spec_tracked_fold(p.seq_id, p.seeds@, ds, p.pad, p.unwritten as nat),
            Block { height: p.height, start: 0 },
        ),
{
    let abs = abstract_peak_proof(p, ds);
    let n = ds.len();
    let runs = p.run_lengths@;
    assert(spec_header_valid(abs));
    pow2_64_eq();
    pow2_mono(p.height as nat, 63);
    pow2_strict_mono(63, 64);
    lemma_revealed_total_le(p.first_hidden, runs);
    assert(!p.first_hidden && runs.len() == 1);
    assert(runs.skip(1) =~= Seq::<u64>::empty());
    assert(spec_sum_runs(runs.skip(1)) == 0);
    assert(runs[0] as nat == n);
    assert(runs =~= seq![n as u64]);
    let cov = Some((spec_peaks(n), p.seeds@));
    assert(spec_covering_seeds(abs) == cov);
    reveal_with_fuel(spec_parse_runs, 2);
    assert(p.hashes@.len() == 0);
    assert(p.hashes@ =~= Seq::<NodeHash>::empty());
    lemma_tracked_parse(p.seq_id, p.seeds@, ds);
    lemma_salt_feed(p.seq_id, ds, spec_tracked_salts(p.seq_id, n, p.seeds@), p.pad, p.unwritten as nat, p.height);
}


// ---------------------------------------------------------------------------------------------
// Completeness of an advance from a non-empty tracker.
// ---------------------------------------------------------------------------------------------

/// Seed agreement between the seeds `s_old` of a tracker's frontier `peaks(n)` and the seeds `fs`
/// a `Prefix` proof gives the blocks of `peaks(m)` (`n < m`): what
/// [`FrontierTracker::advance_from_proof`](crate::FrontierTracker::advance_from_proof) checks. A
/// block of `peaks(m)` that ends by `n` is also block `j` of `peaks(n)` and keeps its seed; the
/// stored seed of every block of `peaks(n)` inside any other block of `peaks(m)` derives from that
/// block's seed. For `n == 0` it always holds.
pub open spec fn spec_seeds_agree(seq_id: SequenceId, n: nat, s_old: Seq<Seed>, m: nat, fs: Seq<Seed>) -> bool {
    forall|j: int| 0 <= j < spec_peaks(m).len() ==> if block_end_excl(#[trigger] spec_peaks(m)[j]) <= n {
        fs[j] == s_old[j]
    } else {
        spec_inside_seeds_ok(seq_id, spec_peaks(n), s_old, spec_peaks(m)[j], fs[j], n)
    }
}

/// The block `mb` ends at or after `n`, and starts at or after `n` or where a block of `q` starts:
/// how a block of `peaks(m)` that ends after `n` meets the stored frontier `q = peaks(n)`.
pub open spec fn spec_straddle_geom(q: Seq<Block>, n: nat, mb: Block) -> bool {
    &&& n <= block_end_excl(mb)
    &&& (n <= mb.start as nat || exists|k: int| 0 <= k < q.len() && (#[trigger] q[k]).start == mb.start)
}

/// The stored seeds inside `mb` derive from its seed `ms` and `mb` meets the stored frontier as
/// a block of a longer frontier does: the condition under which a tracker folds the stored
/// blocks inside `mb` (opaque, to keep callers' contexts small).
#[verifier::opaque]
pub open spec fn spec_inside_ready(seq_id: SequenceId, q: Seq<Block>, s_old: Seq<Seed>, mb: Block, ms: Seed, n: nat) -> bool {
    spec_inside_seeds_ok(seq_id, q, s_old, mb, ms, n) && spec_straddle_geom(q, n, mb)
}

/// Unfold [`spec_inside_ready`].
pub proof fn lemma_inside_ready(seq_id: SequenceId, q: Seq<Block>, s_old: Seq<Seed>, mb: Block, ms: Seed, n: nat)
    ensures
        spec_inside_ready(seq_id, q, s_old, mb, ms, n)
            == (spec_inside_seeds_ok(seq_id, q, s_old, mb, ms, n) && spec_straddle_geom(q, n, mb)),
{
    reveal(spec_inside_ready);
}

/// The seeds of a `Prefix` proof `p` are those a writer with root seed `kr` derives for the blocks
/// of `peaks(s)`, `s` the proof's span (as in the writer's full-tree proof).
pub open spec fn spec_prefix_seeds_from<R>(p: &PeakProof<R>, kr: Seed) -> bool {
    p.seeds@ == spec_root_seeds(p.seq_id, kr, spec_leaf_span(p.height, p.unwritten))
}

/// The tracker step from `n` to `m` leaves keeps the seeds of the first `split` blocks and takes
/// `extra.push(own)` for the rest: when the kept seeds and the new ones are derived from one root
/// seed, so are all the new frontier's seeds.
pub proof fn lemma_step_seeds_from(
    seq_id: SequenceId,
    n: nat,
    m: nat,
    s_old: Seq<Seed>,
    fs: Seq<Seed>,
    extra: Seq<Seed>,
    own: Seed,
    split: int,
)
    requires
        n < m,
        m < pow2(64),
        peaks_extension(spec_peaks(n), spec_peaks(m), n, split),
        fs.len() == spec_peaks(m).len(),
        extra.len() + 1 == fs.len() - split,
        forall|j: int| 0 <= j < split ==> fs[j] == s_old[j],
        forall|j: int| split <= j < fs.len() ==> fs[j] == (if j + 1 == fs.len() { own } else { extra[j - split] }),
    ensures
        forall|kr: Seed| s_old == spec_root_seeds(seq_id, kr, n)
            && extra.push(own) == spec_root_seeds(seq_id, kr, m).skip(spec_ext_split(n, m))
            ==> fs == #[trigger] spec_root_seeds(seq_id, kr, m),
{
    let ps = spec_peaks(m);
    let q = spec_peaks(n);
    pow2_64_eq();
    crate::frontier_writer::verus_proofs::lemma_ext_split(n as u64, m as u64);
    let s2 = spec_ext_split(n, m);
    assert forall|kr: Seed| s_old == spec_root_seeds(seq_id, kr, n)
        && extra.push(own) == spec_root_seeds(seq_id, kr, m).skip(s2)
        implies fs == #[trigger] spec_root_seeds(seq_id, kr, m) by {
        let rs = spec_root_seeds(seq_id, kr, m);
        let tl = extra.push(own);
        assert(tl.len() == rs.len() - s2);
        assert(s2 == split);
        assert forall|j: int| 0 <= j < fs.len() implies fs[j] == rs[j] by {
            if j < split {
                assert(q[j] == ps[j]);
            } else {
                assert(tl[j - split] == rs[j]);
            }
        }
        assert(fs =~= rs);
    }
}

/// [`spec_seeds_agree`] for the blocks `peaks(m)[..k]`.
pub open spec fn spec_seeds_agree_upto(seq_id: SequenceId, n: nat, s_old: Seq<Seed>, m: nat, fs: Seq<Seed>, k: int) -> bool {
    forall|j: int| 0 <= j < k ==> if block_end_excl(#[trigger] spec_peaks(m)[j]) <= n {
        fs[j] == s_old[j]
    } else {
        spec_inside_seeds_ok(seq_id, spec_peaks(n), s_old, spec_peaks(m)[j], fs[j], n)
    }
}

/// Extend [`spec_seeds_agree_upto`] by block `k`.
pub proof fn lemma_seeds_agree_upto_push(seq_id: SequenceId, n: nat, s_old: Seq<Seed>, m: nat, fs: Seq<Seed>, k: int)
    requires
        0 <= k,
        spec_seeds_agree_upto(seq_id, n, s_old, m, fs, k),
        if block_end_excl(spec_peaks(m)[k]) <= n {
            fs[k] == s_old[k]
        } else {
            spec_inside_seeds_ok(seq_id, spec_peaks(n), s_old, spec_peaks(m)[k], fs[k], n)
        },
    ensures
        spec_seeds_agree_upto(seq_id, n, s_old, m, fs, k + 1),
{
}

/// [`spec_seeds_agree_upto`] for all blocks is [`spec_seeds_agree`].
pub proof fn lemma_seeds_agree_upto_all(seq_id: SequenceId, n: nat, s_old: Seq<Seed>, m: nat, fs: Seq<Seed>)
    requires
        spec_seeds_agree_upto(seq_id, n, s_old, m, fs, spec_peaks(m).len() as int),
    ensures
        spec_seeds_agree(seq_id, n, s_old, m, fs),
{
}

/// A block of `peaks(m)` that ends after `n` meets the stored frontier `peaks(n)` as in
/// [`spec_straddle_geom`].
pub proof fn lemma_straddle_geom(n: nat, m: nat, split: int, i: int)
    requires
        n < m,
        m < pow2(64),
        peaks_extension(spec_peaks(n), spec_peaks(m), n, split),
        0 <= i < spec_peaks(m).len(),
        block_end_excl(spec_peaks(m)[i]) > n,
    ensures
        i >= split,
        spec_straddle_geom(spec_peaks(n), n, spec_peaks(m)[i]),
{
    let q = spec_peaks(n);
    let ps = spec_peaks(m);
    pow2_64_eq();
    spec_cover_valid_tiling(0, m as u64);
    valid_tiling_sorted(0, m, ps);
    if i < split {
        assert(block_end_excl(ps[i]) <= ps[split].start as nat);
    }
    if i == split {
        if split < q.len() {
            assert(q[split].start == ps[i].start);
        }
    } else {
        assert(block_end_excl(ps[split]) <= ps[i].start as nat);
    }
}

/// Seeds derived from one root seed agree in the sense of [`spec_seeds_agree`]: a writer's seeds
/// of `peaks(n)` and of `peaks(m)`.
pub proof fn lemma_root_seeds_agree(seq_id: SequenceId, kr: Seed, n: nat, m: nat)
    requires
        n < m,
        m < pow2(64),
    ensures
        spec_seeds_agree(seq_id, n, spec_root_seeds(seq_id, kr, n), m, spec_root_seeds(seq_id, kr, m)),
{
    let q = spec_peaks(n);
    let ps = spec_peaks(m);
    let so = spec_root_seeds(seq_id, kr, n);
    let fs = spec_root_seeds(seq_id, kr, m);
    pow2_64_eq();
    let split = spec_peaks_extension(n as u64, m as u64);
    spec_cover_valid_tiling(0, n as u64);
    valid_tiling_sorted(0, n, q);
    spec_cover_valid_tiling(0, m as u64);
    valid_tiling_sorted(0, m, ps);
    assert forall|j: int| 0 <= j < ps.len() implies (if block_end_excl(#[trigger] ps[j]) <= n {
        fs[j] == so[j]
    } else {
        spec_inside_seeds_ok(seq_id, q, so, ps[j], fs[j], n)
    }) by {
        if block_end_excl(ps[j]) <= n {
            if j >= split {
                assert(block_end_excl(ps[j]) > n);
            }
            assert(q[j] == ps[j]);
        } else {
            let b = ps[j];
            assert forall|i: int| 0 <= i < q.len() && (#[trigger] q[i]).start as nat >= b.start as nat
                && block_end_excl(q[i]) <= n
                implies so[i] == spec_derive_subseed(seq_id, b.height as nat, b.start as nat, fs[j],
                    q[i].height as nat, q[i].start as nat) by {
                let c = q[i];
                pow2_pos(c.height as nat);
                if c.height > b.height {
                    pow2_strict_mono(b.height as nat, c.height as nat);
                    assert(false);
                }
                crate::ggm::spec_derive_subseed_trans(seq_id, 64, 0, kr, b, c);
            }
        }
    }
}

/// With an empty frontier any seeds agree.
pub proof fn lemma_seeds_agree_empty(seq_id: SequenceId, s_old: Seq<Seed>, m: nat, fs: Seq<Seed>)
    ensures
        spec_seeds_agree(seq_id, 0, s_old, m, fs),
{
    assert(spec_peaks(0) =~= Seq::<Block>::empty());
    assert forall|j: int| 0 <= j < spec_peaks(m).len() implies block_end_excl(#[trigger] spec_peaks(m)[j]) > 0 by {
        pow2_pos(spec_peaks(m)[j].height as nat);
    }
}

/// Seed agreement gives the hypotheses of [`lemma_tracker_hist_step`]: the kept blocks keep their
/// seeds, and the stored blocks inside block `split` have seeds derived from its seed.
pub proof fn lemma_seeds_agree_split(seq_id: SequenceId, n: nat, s_old: Seq<Seed>, m: nat, fs: Seq<Seed>, split: int)
    requires
        peaks_extension(spec_peaks(n), spec_peaks(m), n, split),
        spec_seeds_agree(seq_id, n, s_old, m, fs),
    ensures
        forall|j: int| 0 <= j < split ==> fs[j] == s_old[j],
        spec_inside_seeds_ok(seq_id, spec_peaks(n), s_old, spec_peaks(m)[split], fs[split], n),
{
    let ps = spec_peaks(m);
    assert forall|j: int| 0 <= j < split implies fs[j] == s_old[j] by {
        assert(block_end_excl(ps[j]) <= ps[split].start as nat);
    }
    assert(block_end_excl(ps[split]) > n);
}

/// The leaf frames and padding of an extension fold fold to the node hash of the whole tree.
pub proof fn lemma_ext_fold_root(
    seq_id: SequenceId,
    roots: Seq<NodeHash>,
    n: nat,
    m: nat,
    fs: Seq<Seed>,
    ds: Seq<Digest>,
    pad: Option<Seed>,
    height: u8,
    u: u64,
    split: int,
)
    requires
        spec_ext_ready(roots, n, m, ds, pad, height, u, split),
    ensures
        spec_feed_blocks(Seq::empty(), spec_proj(spec_slice_fold(
            seq_id, spec_peaks(m), fs, &IdentityResolver, 0, n > 0, spec_ext_runs(n, m), roots, ds,
        )) + spec_unwritten_blocks(pad, spec_cover(m, u as nat))) == seq![(height, spec_node_hash(
            spec_ext_fold(seq_id, roots, n, m, fs, ds, pad, u), Block { height, start: 0 }))],
{
    lemma_ext_tree(seq_id, roots, n, m, fs, ds, pad, height, u, split);
    let g = spec_ext_fold(seq_id, roots, n, m, fs, ds, pad, u);
    let total = pow2(height as nat);
    let sf = spec_slice_fold(seq_id, spec_peaks(m), fs, &IdentityResolver, 0, n > 0, spec_ext_runs(n, m), roots, ds);
    let uw = spec_unwritten_frames(pad, spec_cover(m, u as nat));
    let e: Seq<(Block, NodeHash)> = Seq::empty();
    pow2_64_eq();
    lemma_unwritten_frames(pad, m, u as nat);
    lemma_proj_add(sf, uw);
    lemma_node_stack_empty(g, total);
    assert(spec_proj(e) =~= Seq::<(u8, NodeHash)>::empty());
    lemma_node_feed(g, total, e, e, g, total);
    let st = spec_feed_tracked(e, e, g).0;
    lemma_node_root(g, total, st, height as nat);
    assert(st[0].0 == Block { height, start: 0 });
}

/// A root with which the specification accepts the extension witness is the root of the
/// extension fold.
pub proof fn lemma_ext_accepted_root<R>(
    domain: Domain,
    p: &PeakProof<R>,
    root: NodeHash,
    roots: Seq<NodeHash>,
    n: nat,
    m: nat,
    fs: Seq<Seed>,
    ds: Seq<Digest>,
    split: int,
)
    requires
        spec_ext_ready(roots, n, m, ds, p.pad, p.height, p.unwritten, split),
        fs.len() == spec_peaks(m).len(),
        spec_extension_accepted(domain, p, root, n, roots, ds, fs),
    ensures
        root == spec_node_hash(spec_ext_fold(p.seq_id, roots, n, m, fs, ds, p.pad, p.unwritten),
            Block { height: p.height, start: 0 }),
{
    let seq_id = p.seq_id;
    pow2_64_eq();
    pow2_mono(p.height as nat, 63);
    pow2_strict_mono(63, 64);
    lemma_ext_parse(seq_id, roots, n, m, fs, ds);
    lemma_ext_fold_root(seq_id, roots, n, m, fs, ds, p.pad, p.height, p.unwritten, split);
    let w = spec_extension_proof(p.author, seq_id, p.height, p.unwritten, p.pad, p.signature, n, roots, ds, fs);
    assert(n + ds.len() == m);
    assert(spec_header_valid(w));
    assert(spec_covering_seeds(w) == None::<(Seq<Block>, Seq<Seed>)>);
}

/// The stored frontier `q = peaks(n)` meets the new block `mb` as in a tracker advance: the blocks
/// of `q` inside `[mb.start, n)` are `q[k0..]`, lie in `mb`, and tile `[mb.start, n)` left to
/// right (none if `k0 == q.len()`, when `mb` starts at or after `n`).
pub open spec fn spec_inside_suffix(q: Seq<Block>, n: nat, mb: Block, k0: int) -> bool {
    &&& 0 <= k0 <= q.len()
    &&& n <= block_end_excl(mb)
    &&& forall|j: int| 0 <= j < q.len() ==> block_valid(#[trigger] q[j]) && block_end_excl(q[j]) <= n
    &&& forall|j: int| 0 <= j < q.len() ==> (j >= k0 <==> (#[trigger] q[j]).start as nat >= mb.start as nat)
    &&& k0 < q.len() ==> q[k0].start == mb.start && (mb.start as nat) < n && block_end_excl(q[q.len() - 1]) == n
    &&& forall|j: int| k0 < j < q.len() ==> (#[trigger] q[j]).start as nat == block_end_excl(q[j - 1])
    &&& k0 == q.len() ==> n <= mb.start as nat
}

/// [`spec_straddle_geom`] gives [`spec_inside_suffix`] for the first block of `q` starting at
/// `mb.start` (or none when `mb` starts at or after `n`).
pub proof fn lemma_inside_suffix(q: Seq<Block>, n: nat, mb: Block, k0: int)
    requires
        q == spec_peaks(n),
        n < pow2(64),
        block_valid(mb),
        spec_straddle_geom(q, n, mb),
        (mb.start as nat) < n ==> 0 <= k0 < q.len() && q[k0].start == mb.start,
        (mb.start as nat) >= n ==> k0 == q.len(),
    ensures
        spec_inside_suffix(q, n, mb, k0),
{
    pow2_64_eq();
    spec_cover_valid_tiling(0, n as u64);
    valid_tiling_sorted(0, n, q);
    lemma_tiling_next(0, n, q);
    assert forall|j: int| 0 <= j < q.len() implies (j >= k0 <==> (#[trigger] q[j]).start as nat >= mb.start as nat) by {
        pow2_pos(q[j].height as nat);
        if k0 < q.len() {
            pow2_pos(q[k0].height as nat);
            if j < k0 {
                assert(block_end_excl(q[j]) <= q[k0].start as nat);
            } else if j > k0 {
                assert(block_end_excl(q[k0]) <= q[j].start as nat);
            }
        }
    }
}

/// Pushing the stored block `q[si]` inside `mb` onto a stack spanning `[mb.start, q[si].start)`
/// succeeds and spans `[mb.start, q[si].end)`.
pub proof fn lemma_inside_push(
    q: Seq<Block>,
    n: nat,
    mb: Block,
    k0: int,
    si: int,
    stack: Seq<(u8, NodeHash)>,
    x: NodeHash,
)
    requires
        spec_inside_suffix(q, n, mb, k0),
        block_valid(mb),
        0 <= si < q.len(),
        q[si].start as nat >= mb.start as nat,
        strict_height_stack(stack),
        mb.start as nat + stack_span(stack) == if si <= k0 { mb.start as nat } else { block_end_excl(q[si - 1]) },
    ensures
        si >= k0,
        q[si].height <= mb.height,
        block_subset(q[si], mb),
        spec_push_and_merge_ok(stack, q[si].height),
        strict_height_stack(spec_push_and_merge(stack, q[si].height, x)),
        mb.start as nat + stack_span(spec_push_and_merge(stack, q[si].height, x)) == block_end_excl(q[si]),
{
    let b = q[si];
    let h = b.height as nat;
    assert(si >= k0);
    pow2_pos(h);
    pow2_pos(mb.height as nat);
    if b.height > mb.height {
        pow2_strict_mono(mb.height as nat, h);
        assert(false);
    }
    pow2_mod_weaken(mb.start as nat, mb.height as nat, h);
    lemma_pow2_mod_sub(mb.start as nat, stack_span(stack), h);
    pow2_mono(mb.height as nat, 63);
    lemma_push_aligned(stack, b.height, x);
}

/// After the last stored block the stack ends at `max(mb.start, n)`.
pub proof fn lemma_inside_end(q: Seq<Block>, n: nat, mb: Block, k0: int)
    requires
        spec_inside_suffix(q, n, mb, k0),
    ensures
        (if q.len() <= k0 { mb.start as nat } else { block_end_excl(q[q.len() - 1]) }) == spec_leaf_lo(mb, n),
{
}


// ---------------------------------------------------------------------------------------------
// Completeness of a step.
// ---------------------------------------------------------------------------------------------

/// The node hashes of the blocks of `peaks(hist.len())` over the full tree of `hist` salted from
/// the root seed `kr`: the frontier roots of a writer with root seed `kr` that has written `hist`,
/// and of a tracker whose seeds derive from `kr` and that has taken in `hist`.
pub open spec fn spec_hist_roots(seq_id: SequenceId, kr: Seed, hist: Seq<Digest>) -> Seq<NodeHash> {
    Seq::new(spec_peaks(hist.len()).len(), |j: int| spec_node_hash(spec_hist_fold(seq_id, kr, hist), spec_peaks(hist.len())[j]))
}

/// The seeds a tracker at `n` leaves stores for the blocks of `peaks(m)` when a step takes it to
/// `m`: its stored seeds `s_old` for the blocks kept from `peaks(n)` (those before
/// `spec_ext_split(n, m)`), then `extra` for the new blocks before the last, then the step seed
/// `own` for the last block (`step_block(m)`).
pub open spec fn spec_step_seeds(n: nat, m: nat, s_old: Seq<Seed>, extra: Seq<Seed>, own: Seed) -> Seq<Seed> {
    Seq::new(spec_peaks(m).len(), |j: int|
        if j < spec_ext_split(n, m) {
            s_old[j]
        } else if j + 1 == spec_peaks(m).len() {
            own
        } else {
            extra[j - spec_ext_split(n, m)]
        })
}

/// What a tracker's step from `n` to `m` leaves checks of the seeds: `extra` has one seed for
/// each new block of `peaks(m)` but the last, and the resulting frontier seeds
/// ([`spec_step_seeds`]) agree with the stored ones `s_old` ([`spec_seeds_agree`]).
pub open spec fn spec_step_seeds_ok(seq_id: SequenceId, n: nat, s_old: Seq<Seed>, m: nat, extra: Seq<Seed>, own: Seed) -> bool {
    &&& extra.len() + 1 + spec_ext_split(n, m) == spec_peaks(m).len()
    &&& spec_seeds_agree(seq_id, n, s_old, m, spec_step_seeds(n, m, s_old, extra, own))
}

/// The converse of [`lemma_seeds_agree_split`]: seeds of `peaks(m)` that keep the seeds of the
/// first `split` blocks, and whose block `split` has a seed from which the stored seeds inside it
/// derive, agree with the stored ones (no stored block lies inside a later block of `peaks(m)`).
pub proof fn lemma_seeds_agree_join(seq_id: SequenceId, n: nat, s_old: Seq<Seed>, m: nat, fs: Seq<Seed>, split: int)
    requires
        n < m,
        m < pow2(64),
        peaks_extension(spec_peaks(n), spec_peaks(m), n, split),
        forall|j: int| 0 <= j < split ==> fs[j] == s_old[j],
        spec_inside_seeds_ok(seq_id, spec_peaks(n), s_old, spec_peaks(m)[split], fs[split], n),
    ensures
        spec_seeds_agree(seq_id, n, s_old, m, fs),
{
    let q = spec_peaks(n);
    let ps = spec_peaks(m);
    pow2_64_eq();
    spec_cover_valid_tiling(0, m as u64);
    valid_tiling_sorted(0, m, ps);
    assert forall|j: int| 0 <= j < ps.len() implies (if block_end_excl(#[trigger] ps[j]) <= n {
        fs[j] == s_old[j]
    } else {
        spec_inside_seeds_ok(seq_id, q, s_old, ps[j], fs[j], n)
    }) by {
        if j < split {
            assert(block_end_excl(ps[j]) <= ps[split].start as nat);
        } else if j > split {
            assert(block_end_excl(ps[split]) <= ps[j].start as nat);
            assert(block_end_excl(ps[split]) > n);
            assert forall|i: int| 0 <= i < q.len() && (#[trigger] q[i]).start as nat >= ps[j].start as nat
                && block_end_excl(q[i]) <= n
                implies s_old[i] == spec_derive_subseed(seq_id, ps[j].height as nat, ps[j].start as nat, fs[j],
                    q[i].height as nat, q[i].start as nat) by {
                pow2_pos(q[i].height as nat);
                assert(false);
            }
        }
    }
}

/// When the stored seeds of `peaks(n)` derive from the root seed `kr` and the step's extra seeds
/// and step seed are the root-derived seeds of the new blocks of `peaks(m)`, the step's frontier
/// seeds are the root-derived seeds of `peaks(m)` and pass the tracker's seed checks.
pub proof fn lemma_root_seeds_step(seq_id: SequenceId, kr: Seed, n: nat, m: nat, extra: Seq<Seed>, own: Seed)
    requires
        n < m,
        m < pow2(64),
        extra.push(own) == spec_root_seeds(seq_id, kr, m).skip(spec_ext_split(n, m)),
    ensures
        spec_step_seeds(n, m, spec_root_seeds(seq_id, kr, n), extra, own) == spec_root_seeds(seq_id, kr, m),
        spec_step_seeds_ok(seq_id, n, spec_root_seeds(seq_id, kr, n), m, extra, own),
{
    let q = spec_peaks(n);
    let ps = spec_peaks(m);
    pow2_64_eq();
    crate::frontier_writer::verus_proofs::lemma_ext_split(n as u64, m as u64);
    let split = spec_ext_split(n, m);
    let so = spec_root_seeds(seq_id, kr, n);
    let rs = spec_root_seeds(seq_id, kr, m);
    let tl = extra.push(own);
    let fs = spec_step_seeds(n, m, so, extra, own);
    assert(tl.len() == rs.len() - split);
    assert forall|j: int| 0 <= j < fs.len() implies fs[j] == rs[j] by {
        if j < split {
            assert(q[j] == ps[j]);
        } else {
            assert(tl[j - split] == rs[j]);
        }
    }
    assert(fs =~= rs);
    lemma_root_seeds_agree(seq_id, kr, n, m);
}

/// The node hash of a block inside `[0, hist.len())` over a tracked tree whose seeds derive from
/// the root seed `kr` is its node hash over the full tree of `hist` salted from `kr`, whatever the
/// tracked tree's padding.
pub proof fn lemma_tracked_hist_node(seq_id: SequenceId, kr: Seed, hist: Seq<Digest>, pad: Option<Seed>, u: nat, b: Block)
    requires
        1 <= hist.len(),
        hist.len() + u <= pow2(63),
        pad is Some <==> u > 0,
        block_valid(b),
        block_end_excl(b) <= hist.len(),
    ensures
        spec_node_hash(spec_tracked_fold(seq_id, spec_root_seeds(seq_id, kr, hist.len()), hist, pad, u), b)
            == spec_node_hash(spec_hist_fold(seq_id, kr, hist), b),
{
    let n = hist.len();
    let s1 = spec_tracked_salts(seq_id, n, spec_root_seeds(seq_id, kr, n));
    let s2 = Seq::new(n, |i: int| spec_derive_subseed(seq_id, 64, 0, kr, 0, i as nat));
    let hp = spec_hist_pad(kr, n);
    let hu = spec_hist_unwritten(n);
    pow2_64_eq();
    pow2_strict_mono(63, 64);
    lemma_hist_tree(seq_id, kr, hist);
    assert(spec_hist_leaves(seq_id, kr, hist) =~= spec_salt_leaves(seq_id, hist, s2));
    assert(spec_hist_fold(seq_id, kr, hist) =~= spec_salt_fold(seq_id, hist, s2, hp, hu));
    assert forall|i: int| 0 <= i < n implies hist[i] == hist[i] && s1[i] == s2[i] by {
        lemma_root_salt(seq_id, kr, n, i as nat);
    }
    lemma_salt_local(seq_id, hist, s1, pad, u, hist, s2, hp, hu, b);
}

} // verus!
