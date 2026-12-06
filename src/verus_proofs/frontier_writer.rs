//! Companion Verus lemmas for `writer`: the frontier a writer keeps is `peaks(n)`, its roots are
//! Merkle nodes of the tree the step signs, and the loose proof and the extension witness of a
//! step are accepted by the specification of §5.
use crate::block::verus_proofs::{valid_tiling_concat, valid_tiling_sorted};
use crate::block::{
    Block, block_end_excl, block_size, block_subset, block_valid, peaks_extension, pow2,
    pow2_64_eq, pow2_mono, pow2_pos, pow2_strict_mono, spec_cover, spec_cover_valid_tiling,
    spec_peaks, spec_peaks_extension, spec_step_block, spec_step_height, spec_step_height_maximal,
    spec_step_height_props, spec_tree_height, valid_tiling,
};
use crate::domain::{Domain, spec_hash_leaf, spec_hash_node, spec_hash_pad, spec_hash_sign};
use crate::frontier_tracker::verus_proofs::{
    lemma_cover_heights, lemma_ext_runs, lemma_ext_tree, lemma_node_transfer,
    lemma_peak_nodes_stack, lemma_run_fold_shape, lemma_tiling_point, lemma_top_above,
    spec_ext_fold, spec_ext_leaves, spec_ext_ready, spec_ext_runs, spec_peak_nodes,
};
use crate::ggm::spec_derive_subseed;
use crate::merkle::spec_feed_blocks;
use crate::merkle::spec_push_and_merge_tracked;
use crate::merkle::stack_span;
use crate::merkle::verus_proofs::{
    lemma_fold_self_nodes, lemma_node_feed, lemma_node_merge, lemma_node_push, lemma_node_root,
    lemma_node_stack_empty, spec_above, spec_all_nodes, spec_feed_tracked, spec_fold_index,
    spec_frame_blocks, spec_in_fold, spec_is_node, spec_meets, spec_node_hash, spec_node_stack,
    spec_proj,
};
use crate::proof::{PeakProof, SeedMode, spec_is_full_tree, spec_leaf_span, spec_tree_bounds};
use crate::slice::verus_proofs::{
    lemma_cover_contains, lemma_derive_leaf_own, lemma_derive_own, lemma_derive_some_if_contained,
    lemma_leaf_tiling, lemma_parse_slice_fold, lemma_proj_add, lemma_unwritten_frames,
    spec_blocks_sorted, spec_hidden_frames, spec_leaf_frame, spec_leaf_run_blocks, spec_leaf_salt,
    spec_parse_ready, spec_slice_fold, spec_unwritten_frames,
};
use crate::spec::{
    abstract_peak_proof, spec_covering_seeds, spec_derive_from_cover, spec_header_valid,
    spec_parse_runs, spec_revealed_blocks, spec_revealed_total, spec_sum_runs,
    spec_unwritten_blocks, spec_verify_proof,
};
use crate::trusted::ed25519_boundary::{valid_public_key, valid_signature};
use crate::types::{Digest, NodeHash, Seed, SequenceId};
use crate::verify::{IdentityResolver, resolved_digest_seq};
use vstd::prelude::*;

verus! {

/// Valid blocks, each starting where the previous one ends, the last ending at `n`, tile
/// `[bs[0].start, n)`.
pub proof fn lemma_links_tiling(bs: Seq<Block>, n: nat)
    requires
        bs.len() > 0,
        forall|i: int| 0 <= i < bs.len() ==> block_valid(#[trigger] bs[i]),
        forall|i: int| 0 < i < bs.len() ==> (#[trigger] bs[i]).start as nat == block_end_excl(bs[i - 1]),
        block_end_excl(bs[bs.len() - 1]) == n,
    ensures
        valid_tiling(bs[0].start as nat, (n - bs[0].start as nat) as nat, bs),
        block_end_excl(bs[0]) <= n,
    decreases bs.len(),
{
    let b = bs[0];
    let t = bs.skip(1);
    pow2_pos(b.height as nat);
    if t.len() > 0 {
        assert forall|i: int| 0 <= i < t.len() implies block_valid(#[trigger] t[i]) by {
            assert(t[i] == bs[i + 1]);
        }
        assert forall|i: int| 0 < i < t.len() implies (#[trigger] t[i]).start as nat == block_end_excl(t[i - 1]) by {
            assert(t[i] == bs[i + 1] && t[i - 1] == bs[i]);
        }
        assert(t[t.len() - 1] == bs[bs.len() - 1]);
        assert(t[0] == bs[1]);
        lemma_links_tiling(t, n);
        pow2_pos(bs[1].height as nat);
    } else {
        assert(valid_tiling(block_end_excl(b), 0, t));
    }
}

/// Valid blocks linked end to start from `0` to `n`, with strictly decreasing heights, are
/// `peaks(n)`.
pub proof fn lemma_seq_is_peaks(bs: Seq<Block>, n: nat)
    requires
        forall|i: int| 0 <= i < bs.len() ==> block_valid(#[trigger] bs[i]),
        forall|i: int| 0 < i < bs.len() ==> (#[trigger] bs[i]).start as nat == block_end_excl(bs[i - 1]),
        forall|i: int| 0 <= i < bs.len() - 1 ==> (#[trigger] bs[i]).height > bs[i + 1].height,
        bs.len() > 0 ==> bs[0].start == 0 && block_end_excl(bs[bs.len() - 1]) == n,
        bs.len() == 0 ==> n == 0,
    ensures
        bs == spec_peaks(n),
{
    if bs.len() > 0 {
        lemma_links_tiling(bs, n);
    } else {
        assert(valid_tiling(0, n, bs));
    }
    lemma_tiling_is_cover(0, n, bs);
}

/// A tiling with strictly decreasing heights is the minimal cover.
pub proof fn lemma_tiling_is_cover(pos: nat, rem: nat, bs: Seq<Block>)
    requires
        valid_tiling(pos, rem, bs),
        forall|i: int| 0 <= i < bs.len() - 1 ==> (#[trigger] bs[i]).height > bs[i + 1].height,
    ensures
        bs == spec_cover(pos, rem),
        bs.len() > 0 ==> rem < pow2(bs[0].height as nat + 1),
    decreases bs.len(),
{
    if bs.len() == 0 {
        assert(spec_cover(pos, 0) =~= bs);
    } else {
        let b0 = bs[0];
        let h0 = b0.height as nat;
        let sz = pow2(h0);
        let tail = bs.skip(1);
        pow2_pos(h0);
        assert forall|i: int| 0 <= i < tail.len() - 1 implies (#[trigger] tail[i]).height > tail[i + 1].height by {
            assert(tail[i] == bs[i + 1] && tail[i + 1] == bs[i + 2]);
        }
        assert(valid_tiling(pos + sz, (rem - sz) as nat, tail));
        lemma_tiling_is_cover(pos + sz, (rem - sz) as nat, tail);
        if tail.len() == 0 {
            assert(rem == sz);
        }
        if tail.len() > 0 {
            assert(tail[0] == bs[1]);
            pow2_mono(tail[0].height as nat + 1, h0);
        }
        assert(pow2(h0 + 1) == 2 * sz);
        assert(rem < pow2(h0 + 1));
        spec_step_height_maximal(pos, rem, h0);
        spec_step_height_props(pos, rem);
        let sh = spec_step_height(pos, rem);
        if sh > h0 {
            pow2_mono(h0 + 1, sh);
            assert(false);
        }
        assert(spec_cover(pos, rem) == seq![Block { height: sh as u8, start: pos as u64 }]
            + spec_cover(pos + sz, (rem - sz) as nat));
        assert(Block { height: sh as u8, start: pos as u64 } == b0);
        assert(bs =~= seq![b0] + tail);
    }
}


/// The seeds of the blocks of `peaks(m)`, each derived from the root seed `kr` (as a writer
/// derives them).
pub open spec fn spec_root_seeds(seq_id: SequenceId, kr: Seed, m: nat) -> Seq<Seed> {
    spec_peaks(m).map_values(|blk: Block| spec_derive_subseed(seq_id, 64, 0, kr, blk.height as nat, blk.start as nat))
}

/// The split index of [`peaks_extension`] from `n` to `m` leaves.
pub open spec fn spec_ext_split(n: nat, m: nat) -> int {
    choose|i: int| peaks_extension(spec_peaks(n), spec_peaks(m), n, i)
}

pub proof fn lemma_ext_split(n: u64, m: u64)
    requires n < m,
    ensures peaks_extension(spec_peaks(n as nat), spec_peaks(m as nat), n as nat, spec_ext_split(n as nat, m as nat)),
{
    let i = spec_peaks_extension(n, m);
    assert(peaks_extension(spec_peaks(n as nat), spec_peaks(m as nat), n as nat, i));
}

/// The salt of leaf `l < m` derived through the frontier `peaks(m)` and its root-derived seeds
/// is the salt derived directly from the root seed.
pub proof fn lemma_root_salt(seq_id: SequenceId, kr: Seed, m: nat, l: nat)
    requires
        l < m,
        m < pow2(64),
    ensures
        spec_leaf_salt(seq_id, spec_peaks(m), spec_root_seeds(seq_id, kr, m), l)
            == spec_derive_subseed(seq_id, 64, 0, kr, 0, l),
{
    let ps = spec_peaks(m);
    let fs = spec_root_seeds(seq_id, kr, m);
    let leaf = Block { height: 0, start: l as u64 };
    pow2_64_eq();
    spec_cover_valid_tiling(0, m as u64);
    valid_tiling_sorted(0, m, ps);
    assert(pow2(0) == 1);
    assert(block_valid(leaf));
    lemma_cover_contains(0, m, leaf);
    let j = choose|j: int| 0 <= j < spec_cover(0, m).len()
        && leaf.height <= (#[trigger] spec_cover(0, m)[j]).height && block_subset(leaf, spec_cover(0, m)[j]);
    let pt = ps.take(j + 1);
    assert(spec_blocks_sorted(pt)) by {
        assert forall|i: int, i2: int| 0 <= i < i2 < pt.len()
            implies block_end_excl(#[trigger] pt[i]) <= (#[trigger] pt[i2]).start as nat by {
            assert(pt[i] == ps[i] && pt[i2] == ps[i2]);
        }
        assert forall|i: int| 0 <= i < pt.len() implies block_valid(#[trigger] pt[i]) by {
            assert(pt[i] == ps[i]);
        }
    }
    lemma_derive_leaf_own(seq_id, ps, fs, j, l);
    crate::ggm::spec_derive_subseed_trans(seq_id, 64, 0, kr, ps[j], leaf);
}

/// A leaf the writer hashes at `l in [n, m)`, with its root-derived salt, is a block of the
/// extension fold, hence a node of it.
pub proof fn lemma_writer_leaf_node(
    seq_id: SequenceId,
    kr: Seed,
    roots: Seq<NodeHash>,
    n: nat,
    m: nat,
    ds: Seq<Digest>,
    pad: Option<Seed>,
    height: u8,
    u: u64,
    split: int,
    l: nat,
)
    requires
        spec_ext_ready(roots, n, m, ds, pad, height, u, split),
        n <= l < m,
    ensures
        spec_is_node(
            spec_ext_fold(seq_id, roots, n, m, spec_root_seeds(seq_id, kr, m), ds, pad, u),
            pow2(height as nat),
            (Block { height: 0, start: l as u64 }, spec_hash_leaf(ds[l - n], spec_derive_subseed(seq_id, 64, 0, kr, 0, l), seq_id)),
        ),
{
    let fs = spec_root_seeds(seq_id, kr, m);
    lemma_ext_tree(seq_id, roots, n, m, fs, ds, pad, height, u, split);
    let g = spec_ext_fold(seq_id, roots, n, m, fs, ds, pad, u);
    let a = spec_hidden_frames(spec_peaks(n), roots);
    let lv = spec_ext_leaves(seq_id, n, m, fs, ds);
    lemma_root_salt(seq_id, kr, m, l);
    let gi = a.len() + (l - n);
    assert(g[gi] == (a + lv)[gi]);
    assert((a + lv)[gi] == lv[l - n]);
    assert(spec_is_node(g, pow2(height as nat), g[gi]));
}

/// The stored frontier `peaks(n)` with its roots is a node stack of the extension fold.
pub proof fn lemma_writer_initial_stack(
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
            let st = spec_hidden_frames(spec_peaks(n), roots);
            &&& spec_node_stack(g, pow2(height as nat), st)
            &&& stack_span(spec_proj(st)) == n
        }),
{
    lemma_ext_tree(seq_id, roots, n, m, fs, ds, pad, height, u, split);
    let g = spec_ext_fold(seq_id, roots, n, m, fs, ds, pad, u);
    let total = pow2(height as nat);
    let q = spec_peaks(n);
    let a = spec_hidden_frames(q, roots);
    let lv = spec_ext_leaves(seq_id, n, m, fs, ds);
    pow2_64_eq();
    spec_cover_valid_tiling(0, n as u64);
    lemma_cover_heights(0, n, 64);
    assert forall|j: int| 0 <= j < q.len() implies spec_above(g, total, #[trigger] q[j]) && roots[j] == spec_node_hash(g, q[j]) by {
        assert(g[j] == (a + lv)[j]);
        assert((a + lv)[j] == a[j]);
        assert(spec_is_node(g, total, g[j]));
    }
    lemma_peak_nodes_stack(g, total, q, n, q.len());
    assert(spec_peak_nodes(g, q, q.len()) =~= a);
}

/// Pushing the writer's leaf `l` onto a node stack spanning `[0, l)` keeps a node stack.
pub proof fn lemma_writer_push_node(
    seq_id: SequenceId,
    kr: Seed,
    roots: Seq<NodeHash>,
    n: nat,
    m: nat,
    ds: Seq<Digest>,
    pad: Option<Seed>,
    height: u8,
    u: u64,
    split: int,
    stack: Seq<(Block, NodeHash)>,
    l: nat,
    lh: NodeHash,
)
    requires
        spec_ext_ready(roots, n, m, ds, pad, height, u, split),
        n <= l < m,
        spec_node_stack(spec_ext_fold(seq_id, roots, n, m, spec_root_seeds(seq_id, kr, m), ds, pad, u), pow2(height as nat), stack),
        stack_span(spec_proj(stack)) == l,
        lh == spec_hash_leaf(ds[l - n], spec_derive_subseed(seq_id, 64, 0, kr, 0, l), seq_id),
    ensures
        ({
            let g = spec_ext_fold(seq_id, roots, n, m, spec_root_seeds(seq_id, kr, m), ds, pad, u);
            let nx = spec_push_and_merge_tracked(stack, Seq::empty(), Block { height: 0, start: l as u64 }, lh).0;
            &&& spec_node_stack(g, pow2(height as nat), nx)
            &&& stack_span(spec_proj(nx)) == l + 1
        }),
{
    let fs = spec_root_seeds(seq_id, kr, m);
    let g = spec_ext_fold(seq_id, roots, n, m, fs, ds, pad, u);
    let total = pow2(height as nat);
    lemma_ext_tree(seq_id, roots, n, m, fs, ds, pad, height, u, split);
    lemma_writer_leaf_node(seq_id, kr, roots, n, m, ds, pad, height, u, split, l);
    lemma_node_stack_empty(g, total);
    let b = Block { height: 0, start: l as u64 };
    pow2_64_eq();
    assert(total <= pow2(63));
    assert(spec_is_node(g, total, (b, lh)));
    assert(b.start as nat == stack_span(spec_proj(stack)));
    assert(spec_all_nodes(g, total, Seq::<(Block, NodeHash)>::empty()));
    lemma_node_push(g, total, stack, Seq::empty(), b, lh);
    assert(pow2(0) == 1);
}


/// The fold of the loose-step runs (`[0, k)` hidden, leaf `k` revealed) with covering seed
/// `own_seed` of block `sb` containing leaf `k`, as positioned blocks.
pub open spec fn spec_loose_fold(
    seq_id: SequenceId,
    sb: Block,
    own_seed: Seed,
    hashes: Seq<NodeHash>,
    k: nat,
    entries: Seq<Digest>,
) -> Seq<(Block, NodeHash)> {
    spec_slice_fold(seq_id, seq![sb], seq![own_seed], &IdentityResolver, 0, k > 0, spec_ext_runs(k, k + 1), hashes, entries)
}

/// §5 step 5 parses the loose-step runs into [`spec_loose_fold`], consuming every hash and entry.
pub proof fn lemma_loose_parse(
    seq_id: SequenceId,
    sb: Block,
    own_seed: Seed,
    hashes: Seq<NodeHash>,
    k: nat,
    entries: Seq<Digest>,
)
    requires
        k + 1 < pow2(64),
        block_valid(sb),
        block_subset(Block { height: 0, start: k as u64 }, sb),
        hashes.len() == spec_peaks(k).len(),
        entries.len() == 1,
    ensures
        spec_parse_runs(seq_id, Some((seq![sb], seq![own_seed])), 0, k > 0, spec_ext_runs(k, k + 1), Seq::empty(), hashes, entries)
            == Some((spec_proj(spec_loose_fold(seq_id, sb, own_seed, hashes, k, entries)),
                Seq::<Seed>::empty(), Seq::<NodeHash>::empty(), Seq::<Digest>::empty())),
{
    let m = k + 1;
    let runs = spec_ext_runs(k, m);
    let src_b = seq![sb];
    let src_s = seq![own_seed];
    let leaf = Block { height: 0, start: k as u64 };
    pow2_64_eq();
    lemma_ext_runs(k, m);
    let rb = spec_cover(k, 1);
    assert(spec_step_height(k, 1) == 0);
    assert(pow2(0) == 1);
    assert(spec_cover(k + 1, 0) =~= Seq::<Block>::empty());
    assert(rb =~= seq![leaf]);
    assert(src_b[0] == sb);
    lemma_derive_some_if_contained(seq_id, src_b, src_s, leaf, 0);
    assert(spec_blocks_sorted(src_b));
    let cov = Some((src_b, src_s));
    assert(spec_parse_ready(seq_id, src_b, src_s, cov, 0, k > 0, runs, Seq::empty(), hashes, entries.len()));
    lemma_parse_slice_fold(seq_id, src_b, src_s, &IdentityResolver, cov, 0, k > 0, runs, Seq::empty(), hashes, entries);
    assert(resolved_digest_seq(entries, &IdentityResolver) =~= entries);
    assert(hashes.skip(spec_peaks(k).len() as int) =~= Seq::<NodeHash>::empty());
    assert(entries.skip(1) =~= Seq::<Digest>::empty());
}

/// The revealed leaf of the loose fold, salted from the step seed of `peaks(m)[last]`, is the
/// extension fold's leaf `m - 1`.
pub proof fn lemma_loose_leaf(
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
        fs.len() == spec_peaks(m).len(),
    ensures
        ({
            let ps = spec_peaks(m);
            let last = ps.len() - 1;
            let k = (m - 1) as nat;
            let g = spec_ext_fold(seq_id, roots, n, m, fs, ds, pad, u);
            let lfr = spec_leaf_frame(seq_id, seq![ps[last]], seq![fs[last]], &IdentityResolver, k, ds[m - n - 1]);
            &&& spec_is_node(g, pow2(height as nat), lfr)
            &&& g[spec_peaks(n).len() + (k - n)] == lfr
        }),
{
    let g = spec_ext_fold(seq_id, roots, n, m, fs, ds, pad, u);
    let total = pow2(height as nat);
    let ps = spec_peaks(m);
    let last = ps.len() - 1;
    let sb = ps[last];
    let k = (m - 1) as nat;
    let src_b = seq![sb];
    let src_s = seq![fs[last]];
    lemma_ext_tree(seq_id, roots, n, m, fs, ds, pad, height, u, split);
    pow2_64_eq();
    let a = spec_hidden_frames(spec_peaks(n), roots);
    let lv = spec_ext_leaves(seq_id, n, m, fs, ds);
    let gi = a.len() + (k - n);
    assert(g[gi] == (a + lv)[gi]);
    assert((a + lv)[gi] == lv[k - n]);
    valid_tiling_sorted(0, m, ps);
    lemma_tiling_next_end(m, ps);
    pow2_pos(sb.height as nat);
    let leaf = Block { height: 0, start: k as u64 };
    assert(pow2(0) == 1);
    assert(block_subset(leaf, sb));
    let pt = ps.take(last + 1);
    assert(spec_blocks_sorted(pt)) by {
        assert forall|i: int, i2: int| 0 <= i < i2 < pt.len()
            implies block_end_excl(#[trigger] pt[i]) <= (#[trigger] pt[i2]).start as nat by {
            assert(pt[i] == ps[i] && pt[i2] == ps[i2]);
        }
        assert forall|i: int| 0 <= i < pt.len() implies block_valid(#[trigger] pt[i]) by {
            assert(pt[i] == ps[i]);
        }
    }
    lemma_derive_leaf_own(seq_id, ps, fs, last, k);
    assert(src_b[0] == sb);
    assert(spec_derive_from_cover(seq_id, src_b, src_s, leaf)
        == Some(spec_derive_subseed(seq_id, sb.height as nat, sb.start as nat, fs[last], 0, k)));
    assert(spec_is_node(g, total, g[gi]));
}

/// The loose fold of a writer step, followed by the padding, folds to the step's root: its
/// hidden frames are nodes of the extension fold and its leaf is the extension fold's leaf.
pub proof fn lemma_loose_root(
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
    hashes: Seq<NodeHash>,
    root: NodeHash,
)
    requires
        spec_ext_ready(roots, n, m, ds, pad, height, u, split),
        fs.len() == spec_peaks(m).len(),
        root == spec_node_hash(spec_ext_fold(seq_id, roots, n, m, fs, ds, pad, u), Block { height, start: 0 }),
        hashes.len() == spec_peaks((m - 1) as nat).len(),
        forall|j: int| 0 <= j < spec_peaks((m - 1) as nat).len() ==> spec_is_node(
            spec_ext_fold(seq_id, roots, n, m, fs, ds, pad, u),
            pow2(height as nat),
            (spec_peaks((m - 1) as nat)[j], #[trigger] hashes[j]),
        ),
    ensures
        ({
            let ps = spec_peaks(m);
            let sb = ps[ps.len() - 1];
            let k = (m - 1) as nat;
            spec_feed_blocks(Seq::empty(), spec_proj(spec_loose_fold(seq_id, sb, fs[ps.len() - 1], hashes, k, seq![ds[m - n - 1]]))
                + spec_unwritten_blocks(pad, spec_cover(m, u as nat))) == seq![(height, root)]
        }),
{
    let g = spec_ext_fold(seq_id, roots, n, m, fs, ds, pad, u);
    let total = pow2(height as nat);
    let ps = spec_peaks(m);
    let last = ps.len() - 1;
    let sb = ps[last];
    let k = (m - 1) as nat;
    let src_b = seq![sb];
    let src_s = seq![fs[last]];
    let entries = seq![ds[m - n - 1]];
    lemma_ext_tree(seq_id, roots, n, m, fs, ds, pad, height, u, split);
    lemma_loose_leaf(seq_id, roots, n, m, fs, ds, pad, height, u, split);
    pow2_64_eq();
    lemma_run_fold_shape(seq_id, src_b, src_s, hashes, k, m, entries);
    let sfl = spec_loose_fold(seq_id, sb, fs[last], hashes, k, entries);
    let hf = spec_hidden_frames(spec_peaks(k), hashes);
    let lf = Seq::new(1, |i: int| spec_leaf_frame(seq_id, src_b, src_s, &IdentityResolver, (k + i) as nat, entries[i]));
    let uwf = spec_unwritten_frames(pad, spec_cover(m, u as nat));
    let lt = sfl + uwf;
    let a = spec_hidden_frames(spec_peaks(n), roots);
    let lv = spec_ext_leaves(seq_id, n, m, fs, ds);
    assert(lf[0] == spec_leaf_frame(seq_id, src_b, src_s, &IdentityResolver, k, ds[m - n - 1]));
    // The loose fold and the padding tile the tree with nodes of `g`.
    lemma_slice_fold_tiling_wrap(seq_id, src_b, src_s, hashes, k, m, entries);
    lemma_unwritten_frames(pad, m, u as nat);
    lemma_proj_add(sfl, uwf);
    valid_tiling_concat(0, m, u as nat, spec_frame_blocks(sfl), spec_frame_blocks(uwf));
    assert forall|t: int| 0 <= t < lt.len() implies spec_is_node(g, total, #[trigger] lt[t]) by {
        if t < hf.len() {
            assert(lt[t] == sfl[t]);
            assert(sfl[t] == hf[t]);
            assert(hf[t] == (spec_peaks(k)[t], hashes[t]));
        } else if t < sfl.len() {
            assert(lt[t] == sfl[t]);
            assert(sfl[t] == lf[t - hf.len()]);
        } else {
            let q = t - sfl.len();
            assert(lt[t] == uwf[q]);
            assert(g[(a + lv).len() + q] == uwf[q]);
        }
    }
    let e: Seq<(Block, NodeHash)> = Seq::empty();
    lemma_node_stack_empty(g, total);
    assert(spec_proj(e) =~= Seq::<(u8, NodeHash)>::empty());
    lemma_node_feed(g, total, e, e, lt, total);
    let st = spec_feed_tracked(e, e, lt).0;
    lemma_node_root(g, total, st, height as nat);
    assert(st[0].0 == Block { height, start: 0 });
}

/// The loose-step proof of a writer step is accepted by the specification with the step's root:
/// it hides `[0, m - 1)` under the roots of `peaks(m - 1)` (nodes of the extension fold) and
/// reveals the own digest at `m - 1`, salted from the step seed `fs[last]` of
/// `step_block(m) = peaks(m)[last]`.
pub proof fn lemma_loose_accepted(
    domain: Domain,
    proof: &PeakProof<Digest>,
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
        root == spec_node_hash(
            spec_ext_fold(proof.seq_id, roots, n, m, fs, ds, proof.pad, proof.unwritten),
            Block { height: proof.height, start: 0 },
        ),
        spec_peaks(m)[spec_peaks(m).len() - 1] == spec_step_block(m),
        proof.seed_mode == SeedMode::LooseStep,
        proof.seeds@ == seq![fs[spec_peaks(m).len() - 1]],
        proof.entries@ == seq![ds[m - n - 1]],
        proof.first_hidden == (m > 1),
        proof.run_lengths@ == spec_ext_runs((m - 1) as nat, m),
        proof.hashes@.len() == spec_peaks((m - 1) as nat).len(),
        forall|j: int| 0 <= j < spec_peaks((m - 1) as nat).len() ==> spec_is_node(
            spec_ext_fold(proof.seq_id, roots, n, m, fs, ds, proof.pad, proof.unwritten),
            pow2(proof.height as nat),
            (spec_peaks((m - 1) as nat)[j], #[trigger] proof.hashes@[j]),
        ),
    ensures
        spec_verify_proof(domain, abstract_peak_proof(proof, proof.entries@)) == Some(root),
{
    let seq_id = proof.seq_id;
    let ps = spec_peaks(m);
    let last = ps.len() - 1;
    let sb = ps[last];
    let k = (m - 1) as nat;
    lemma_ext_tree(seq_id, roots, n, m, fs, ds, proof.pad, proof.height, proof.unwritten, split);
    pow2_64_eq();
    lemma_ext_runs(k, m);
    valid_tiling_sorted(0, m, ps);
    lemma_tiling_next_end(m, ps);
    pow2_pos(sb.height as nat);
    assert(pow2(0) == 1);
    assert(block_subset(Block { height: 0, start: k as u64 }, sb));
    lemma_loose_parse(seq_id, sb, fs[last], proof.hashes@, k, proof.entries@);
    lemma_loose_root(seq_id, roots, n, m, fs, ds, proof.pad, proof.height, proof.unwritten, split, proof.hashes@, root);
    let abs = abstract_peak_proof(proof, proof.entries@);
    if m == 1 {
        assert(spec_cover(0, 0) =~= Seq::<Block>::empty());
    }
    assert(spec_header_valid(abs));
    assert(spec_covering_seeds(abs) == Some((seq![sb], proof.seeds@)));
}

/// The last block of `peaks(m)` ends at `m`.
pub proof fn lemma_tiling_next_end(m: nat, ps: Seq<Block>)
    requires
        ps == spec_peaks(m),
        m >= 1,
        m < pow2(64),
    ensures
        ps.len() > 0,
        block_end_excl(ps[ps.len() - 1]) == m,
{
    pow2_64_eq();
    spec_cover_valid_tiling(0, m as u64);
    crate::frontier_tracker::verus_proofs::lemma_tiling_next(0, m, ps);
}

/// The loose fold tiles `[0, m)`.
pub proof fn lemma_slice_fold_tiling_wrap(
    seq_id: SequenceId,
    src_b: Seq<Block>,
    src_s: Seq<Seed>,
    hashes: Seq<NodeHash>,
    k: nat,
    m: nat,
    entries: Seq<Digest>,
)
    requires
        k < m,
        m < pow2(64),
    ensures
        valid_tiling(0, m, spec_frame_blocks(spec_slice_fold(
            seq_id, src_b, src_s, &IdentityResolver, 0, k > 0, spec_ext_runs(k, m), hashes, entries,
        ))),
{
    lemma_ext_runs(k, m);
    crate::slice::verus_proofs::lemma_slice_fold_tiling(
        seq_id, src_b, src_s, &IdentityResolver, 0, k > 0, spec_ext_runs(k, m), hashes, entries,
    );
}


// ---------------------------------------------------------------------------------------------
// The tree over a writer's whole history.
// ---------------------------------------------------------------------------------------------

/// The leaf frames of the digests `hist` at `[0, hist.len())`, salted from the root seed `kr`.
pub open spec fn spec_hist_leaves(seq_id: SequenceId, kr: Seed, hist: Seq<Digest>) -> Seq<(Block, NodeHash)> {
    Seq::new(hist.len(), |i: int| (
        Block { height: 0, start: i as u64 },
        spec_hash_leaf(hist[i], spec_derive_subseed(seq_id, 64, 0, kr, 0, i as nat), seq_id),
    ))
}

/// The unwritten leaf count of the minimal tree over `n` leaves.
pub open spec fn spec_hist_unwritten(n: nat) -> nat {
    (pow2(spec_tree_height(n)) - n) as nat
}

/// The pad of the tree over `n` leaves, derived from the root seed `kr`.
pub open spec fn spec_hist_pad(kr: Seed, n: nat) -> Option<Seed> {
    if spec_hist_unwritten(n) > 0 { Some(spec_hash_pad(kr.0, n as u64)) } else { None }
}

/// The positioned blocks of the full tree over the digests `hist`: their leaf frames, then the
/// padding blocks of the minimal tree.
pub open spec fn spec_hist_fold(seq_id: SequenceId, kr: Seed, hist: Seq<Digest>) -> Seq<(Block, NodeHash)> {
    spec_hist_leaves(seq_id, kr, hist)
        + spec_unwritten_frames(spec_hist_pad(kr, hist.len()), spec_cover(hist.len(), spec_hist_unwritten(hist.len())))
}

/// The root of the full tree over the digests `hist`.
pub open spec fn spec_hist_root(seq_id: SequenceId, kr: Seed, hist: Seq<Digest>) -> NodeHash {
    spec_node_hash(
        spec_hist_fold(seq_id, kr, hist),
        Block { height: spec_tree_height(hist.len()) as u8, start: 0 },
    )
}

/// The history fold tiles its tree and its blocks are nodes of it.
pub proof fn lemma_hist_tree(seq_id: SequenceId, kr: Seed, hist: Seq<Digest>)
    requires
        1 <= hist.len() <= pow2(63),
    ensures
        ({
            let n = hist.len();
            let h = spec_tree_height(n);
            let f = spec_hist_fold(seq_id, kr, hist);
            &&& h < 64
            &&& pow2(h) <= pow2(63)
            &&& n + spec_hist_unwritten(n) == pow2(h)
            &&& valid_tiling(0, pow2(h), spec_frame_blocks(f))
            &&& spec_all_nodes(f, pow2(h), f)
            &&& valid_tiling(0, n, spec_frame_blocks(spec_hist_leaves(seq_id, kr, hist)))
            &&& valid_tiling(n, spec_hist_unwritten(n), spec_frame_blocks(
                spec_unwritten_frames(spec_hist_pad(kr, n), spec_cover(n, spec_hist_unwritten(n)))))
        }),
{
    let n = hist.len();
    let h = spec_tree_height(n);
    pow2_64_eq();
    crate::block::pow2_u64_shift(63);
    crate::block::spec_tree_height_props(n);
    crate::block::spec_tree_height_le_63(n as u64);
    pow2_mono(h, 63);
    pow2_strict_mono(63, 64);
    let u = spec_hist_unwritten(n);
    let lv = spec_hist_leaves(seq_id, kr, hist);
    let uw = spec_unwritten_frames(spec_hist_pad(kr, n), spec_cover(n, u));
    lemma_leaf_tiling(0, n);
    assert(spec_frame_blocks(lv) =~= spec_leaf_run_blocks(0, n));
    lemma_unwritten_frames(spec_hist_pad(kr, n), n, u);
    lemma_proj_add(lv, uw);
    valid_tiling_concat(0, n, u, spec_frame_blocks(lv), spec_frame_blocks(uw));
    lemma_fold_self_nodes(spec_hist_fold(seq_id, kr, hist), pow2(h));
}

/// The node hash of a block inside `[0, h1.len())` is the same over the history `h1` and over
/// any history `h2` that extends it.
pub proof fn lemma_hist_local(seq_id: SequenceId, kr: Seed, h1: Seq<Digest>, h2: Seq<Digest>, b: Block)
    requires
        1 <= h1.len() <= h2.len(),
        h2.len() <= pow2(63),
        forall|i: int| 0 <= i < h1.len() ==> h1[i] == h2[i],
        block_valid(b),
        block_end_excl(b) <= h1.len(),
    ensures
        spec_node_hash(spec_hist_fold(seq_id, kr, h1), b) == spec_node_hash(spec_hist_fold(seq_id, kr, h2), b),
    decreases b.height,
{
    let f1 = spec_hist_fold(seq_id, kr, h1);
    let f2 = spec_hist_fold(seq_id, kr, h2);
    lemma_hist_tree(seq_id, kr, h1);
    lemma_hist_tree(seq_id, kr, h2);
    lemma_hist_frames(seq_id, kr, h1, b);
    lemma_hist_frames(seq_id, kr, h2, b);
    if b.height > 0 {
        crate::ggm::split_valid_block_children(b);
        let c = (b.height - 1) as u8;
        pow2_pos(c as nat);
        assert(pow2(b.height as nat) == 2 * pow2(c as nat));
        lemma_hist_local(seq_id, kr, h1, h2, Block { height: c, start: b.start });
        lemma_hist_local(seq_id, kr, h1, h2, Block { height: c, start: (b.start as nat + pow2(c as nat)) as u64 });
    }
}

/// Inside `[0, hist.len())` the history fold has exactly one block for each leaf and no other.
pub proof fn lemma_hist_frames(seq_id: SequenceId, kr: Seed, hist: Seq<Digest>, b: Block)
    requires
        1 <= hist.len() <= pow2(63),
        block_valid(b),
        block_end_excl(b) <= hist.len(),
    ensures
        ({
            let f = spec_hist_fold(seq_id, kr, hist);
            &&& b.height == 0 ==> spec_in_fold(f, b) && f[spec_fold_index(f, b)].1
                == spec_hash_leaf(hist[b.start as int], spec_derive_subseed(seq_id, 64, 0, kr, 0, b.start as nat), seq_id)
            &&& b.height > 0 ==> !spec_in_fold(f, b)
        }),
{
    let n = hist.len();
    let f = spec_hist_fold(seq_id, kr, hist);
    let lv = spec_hist_leaves(seq_id, kr, hist);
    let u = spec_hist_unwritten(n);
    let uw = spec_unwritten_frames(spec_hist_pad(kr, n), spec_cover(n, u));
    lemma_hist_tree(seq_id, kr, hist);
    let fbu = spec_frame_blocks(uw);
    valid_tiling_sorted(n, u, fbu);
    pow2_pos(b.height as nat);
    pow2_64_eq();
    // Every block of `f` that is `b` is the leaf at `b.start`.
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





/// A valid block inside `[0, hist.len())` is a union of blocks of the history fold.
pub proof fn lemma_hist_above(seq_id: SequenceId, kr: Seed, hist: Seq<Digest>, b: Block)
    requires
        1 <= hist.len() <= pow2(63),
        block_valid(b),
        block_end_excl(b) <= hist.len(),
    ensures
        spec_above(spec_hist_fold(seq_id, kr, hist), pow2(spec_tree_height(hist.len())), b),
{
    let n = hist.len();
    let f = spec_hist_fold(seq_id, kr, hist);
    let lv = spec_hist_leaves(seq_id, kr, hist);
    let u = spec_hist_unwritten(n);
    let uw = spec_unwritten_frames(spec_hist_pad(kr, n), spec_cover(n, u));
    lemma_hist_tree(seq_id, kr, hist);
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

/// Every block of the extension fold of a step is a node of the history fold of `hist + ds`,
/// when the stored roots are the node hashes of the history `hist`.
pub proof fn lemma_ext_nodes_of_hist(
    seq_id: SequenceId,
    kr: Seed,
    hist: Seq<Digest>,
    roots: Seq<NodeHash>,
    n: nat,
    m: nat,
    ds: Seq<Digest>,
    split: int,
)
    requires
        hist.len() == n,
        spec_ext_ready(roots, n, m, ds, spec_hist_pad(kr, m), spec_tree_height(m) as u8, spec_hist_unwritten(m) as u64, split),
        n > 0 ==> forall|j: int| 0 <= j < spec_peaks(n).len()
            ==> roots[j] == spec_node_hash(spec_hist_fold(seq_id, kr, hist), #[trigger] spec_peaks(n)[j]),
    ensures
        spec_all_nodes(
            spec_hist_fold(seq_id, kr, hist + ds),
            pow2(spec_tree_height(m)),
            spec_ext_fold(seq_id, roots, n, m, spec_root_seeds(seq_id, kr, m), ds, spec_hist_pad(kr, m), spec_hist_unwritten(m) as u64),
        ),
{
    let h = spec_tree_height(m) as u8;
    let u = spec_hist_unwritten(m) as u64;
    let pad = spec_hist_pad(kr, m);
    let fs = spec_root_seeds(seq_id, kr, m);
    let g = spec_ext_fold(seq_id, roots, n, m, fs, ds, pad, u);
    let hn = hist + ds;
    let hf = spec_hist_fold(seq_id, kr, hn);
    let q = spec_peaks(n);
    lemma_ext_tree(seq_id, roots, n, m, fs, ds, pad, h, u, split);
    let total = pow2(h as nat);
    assert(hn.len() == m);
    lemma_hist_tree(seq_id, kr, hn);
    pow2_64_eq();
    let a = spec_hidden_frames(q, roots);
    let lv = spec_ext_leaves(seq_id, n, m, fs, ds);
    let uw = spec_unwritten_frames(pad, spec_cover(m, u as nat));
    let hl = spec_hist_leaves(seq_id, kr, hn);
    assert(hf == hl + uw);
    spec_cover_valid_tiling(0, n as u64);
    valid_tiling_sorted(0, n, q);
    assert forall|t: int| 0 <= t < g.len() implies spec_is_node(hf, total, #[trigger] g[t]) by {
        if t < a.len() {
            assert(g[t] == (a + lv)[t]);
            assert((a + lv)[t] == a[t]);
            lemma_hidden_hist_node(seq_id, kr, hist, roots, n, ds, t);
        } else if t < a.len() + lv.len() {
            let i = t - a.len();
            assert(g[t] == (a + lv)[t]);
            assert((a + lv)[t] == lv[i]);
            lemma_leaf_hist_node(seq_id, kr, hist, n, m, ds, i);
        } else {
            let k = t - a.len() - lv.len();
            assert(g[t] == uw[k]);
            assert(hf[hl.len() + k] == uw[k]);
            assert(spec_is_node(hf, total, hf[hl.len() + k]));
        }
    }
}

/// A stored frontier block with its root is a node of the history fold of `hist + ds`.
proof fn lemma_hidden_hist_node(seq_id: SequenceId, kr: Seed, hist: Seq<Digest>, roots: Seq<NodeHash>, n: nat, ds: Seq<Digest>, t: int)
    requires
        hist.len() == n,
        1 <= n,
        n + ds.len() <= pow2(63),
        0 <= t < spec_peaks(n).len(),
        roots[t] == spec_node_hash(spec_hist_fold(seq_id, kr, hist), spec_peaks(n)[t]),
    ensures
        spec_is_node(spec_hist_fold(seq_id, kr, hist + ds), pow2(spec_tree_height(n + ds.len())), (spec_peaks(n)[t], roots[t])),
{
    let q = spec_peaks(n);
    let hn = hist + ds;
    pow2_64_eq();
    pow2_strict_mono(63, 64);
    spec_cover_valid_tiling(0, n as u64);
    valid_tiling_sorted(0, n, q);
    assert forall|i: int| 0 <= i < hist.len() implies hist[i] == hn[i] by {}
    lemma_hist_local(seq_id, kr, hist, hn, q[t]);
    lemma_hist_above(seq_id, kr, hn, q[t]);
}

/// A new leaf of a step, with its salt derived through the new frontier, is a node of the
/// history fold of `hist + ds`.
proof fn lemma_leaf_hist_node(seq_id: SequenceId, kr: Seed, hist: Seq<Digest>, n: nat, m: nat, ds: Seq<Digest>, i: int)
    requires
        hist.len() == n,
        n < m <= pow2(63),
        ds.len() == m - n,
        0 <= i < ds.len(),
    ensures
        spec_is_node(
            spec_hist_fold(seq_id, kr, hist + ds),
            pow2(spec_tree_height(m)),
            spec_ext_leaves(seq_id, n, m, spec_root_seeds(seq_id, kr, m), ds)[i],
        ),
{
    let hn = hist + ds;
    let hf = spec_hist_fold(seq_id, kr, hn);
    let hl = spec_hist_leaves(seq_id, kr, hn);
    let lv = spec_ext_leaves(seq_id, n, m, spec_root_seeds(seq_id, kr, m), ds);
    pow2_64_eq();
    pow2_strict_mono(63, 64);
    lemma_hist_tree(seq_id, kr, hn);
    lemma_root_salt(seq_id, kr, m, (n + i) as nat);
    assert(hn[n + i] == ds[i]);
    assert(hf[n + i] == hl[n + i]);
    assert(hl[n + i] == lv[i]);
    assert(spec_is_node(hf, pow2(spec_tree_height(m)), hf[n + i]));
}


/// For a step from `n` to `m` leaves whose stored roots are the node hashes of the history
/// `hist`, the extension fold and the history fold of `hist + ds` give every block of the new
/// frontier `peaks(m)`, and the whole tree, the same node hash.
pub proof fn lemma_step_history(
    seq_id: SequenceId,
    kr: Seed,
    hist: Seq<Digest>,
    roots: Seq<NodeHash>,
    n: nat,
    m: nat,
    ds: Seq<Digest>,
    split: int,
)
    requires
        hist.len() == n,
        spec_ext_ready(roots, n, m, ds, spec_hist_pad(kr, m), spec_tree_height(m) as u8, spec_hist_unwritten(m) as u64, split),
        n > 0 ==> forall|j: int| 0 <= j < spec_peaks(n).len()
            ==> roots[j] == spec_node_hash(spec_hist_fold(seq_id, kr, hist), #[trigger] spec_peaks(n)[j]),
    ensures
        ({
            let g = spec_ext_fold(seq_id, roots, n, m, spec_root_seeds(seq_id, kr, m), ds,
                spec_hist_pad(kr, m), spec_hist_unwritten(m) as u64);
            let hn = hist + ds;
            &&& forall|j: int| 0 <= j < spec_peaks(m).len() ==> spec_node_hash(g, #[trigger] spec_peaks(m)[j])
                == spec_node_hash(spec_hist_fold(seq_id, kr, hn), spec_peaks(m)[j])
            &&& spec_node_hash(g, Block { height: spec_tree_height(m) as u8, start: 0 }) == spec_hist_root(seq_id, kr, hn)
        }),
{
    let h = spec_tree_height(m) as u8;
    let u = spec_hist_unwritten(m) as u64;
    let pad = spec_hist_pad(kr, m);
    let fs = spec_root_seeds(seq_id, kr, m);
    let g = spec_ext_fold(seq_id, roots, n, m, fs, ds, pad, u);
    let hn = hist + ds;
    let hf = spec_hist_fold(seq_id, kr, hn);
    let ps = spec_peaks(m);
    lemma_ext_tree(seq_id, roots, n, m, fs, ds, pad, h, u, split);
    let total = pow2(h as nat);
    lemma_ext_nodes_of_hist(seq_id, kr, hist, roots, n, m, ds, split);
    assert forall|j: int| 0 <= j < ps.len() implies spec_node_hash(g, #[trigger] ps[j]) == spec_node_hash(hf, ps[j]) by {
        lemma_node_transfer(g, hf, total, ps[j]);
    }
    lemma_top_above(g, h);
    lemma_node_transfer(g, hf, total, Block { height: h, start: 0 });
}

/// §5 step 5 parses the single revealed run of a full-tree proof over `hist` into the history's
/// leaf frames, consuming every digest.
pub proof fn lemma_full_parse(seq_id: SequenceId, kr: Seed, hist: Seq<Digest>)
    requires
        1 <= hist.len() <= pow2(63),
    ensures
        ({
            let n = hist.len();
            let ps = spec_peaks(n);
            let fs = spec_root_seeds(seq_id, kr, n);
            spec_parse_runs(seq_id, Some((ps, fs)), 0, false, seq![n as u64], Seq::empty(), Seq::empty(), hist)
                == Some((spec_proj(spec_hist_leaves(seq_id, kr, hist)), Seq::<Seed>::empty(), Seq::<NodeHash>::empty(), Seq::<Digest>::empty()))
        }),
{
    let n = hist.len();
    let ps = spec_peaks(n);
    let fs = spec_root_seeds(seq_id, kr, n);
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
    assert forall|j: int| 0 <= j < ps.len() implies spec_derive_from_cover(seq_id, ps, fs, #[trigger] ps[j]) is Some by {
        lemma_derive_own(seq_id, ps, fs, j);
    }
    let cov = Some((ps, fs));
    assert(spec_cover(0, 0) =~= Seq::<Block>::empty());
    assert(spec_parse_ready(seq_id, ps, fs, cov, 0, false, runs, es, e, hist.len()));
    lemma_parse_slice_fold(seq_id, ps, fs, &IdentityResolver, cov, 0, false, runs, es, e, hist);
    assert(resolved_digest_seq(hist, &IdentityResolver) =~= hist);
    assert(e.skip(0) =~= e);
    assert(hist.skip(n as int) =~= Seq::<Digest>::empty());
    lemma_run_fold_shape(seq_id, ps, fs, e, 0, n, hist);
    let sf = spec_slice_fold(seq_id, ps, fs, &IdentityResolver, 0, false, runs, e, hist);
    let hl = spec_hist_leaves(seq_id, kr, hist);
    assert(spec_hidden_frames(spec_peaks(0), e) =~= Seq::<(Block, NodeHash)>::empty());
    assert forall|i: int| 0 <= i < n implies #[trigger] sf[i] == hl[i] by {
        lemma_root_salt(seq_id, kr, n, i as nat);
    }
    assert(sf =~= hl);
}

/// The history's leaf frames and padding fold to the history root.
pub proof fn lemma_hist_feed(seq_id: SequenceId, kr: Seed, hist: Seq<Digest>)
    requires
        1 <= hist.len() <= pow2(63),
    ensures
        ({
            let n = hist.len();
            spec_feed_blocks(Seq::empty(), spec_proj(spec_hist_leaves(seq_id, kr, hist))
                + spec_unwritten_blocks(spec_hist_pad(kr, n), spec_cover(n, spec_hist_unwritten(n))))
                == seq![(spec_tree_height(n) as u8, spec_hist_root(seq_id, kr, hist))]
        }),
{
    let n = hist.len();
    let hl = spec_hist_leaves(seq_id, kr, hist);
    let hf = spec_hist_fold(seq_id, kr, hist);
    let uw = spec_unwritten_frames(spec_hist_pad(kr, n), spec_cover(n, spec_hist_unwritten(n)));
    let total = pow2(spec_tree_height(n));
    pow2_64_eq();
    lemma_hist_tree(seq_id, kr, hist);
    lemma_unwritten_frames(spec_hist_pad(kr, n), n, spec_hist_unwritten(n));
    lemma_proj_add(hl, uw);
    let es2: Seq<(Block, NodeHash)> = Seq::empty();
    lemma_node_stack_empty(hf, total);
    assert(spec_proj(es2) =~= Seq::<(u8, NodeHash)>::empty());
    lemma_node_feed(hf, total, es2, es2, hf, total);
    let st = spec_feed_tracked(es2, es2, hf).0;
    lemma_node_root(hf, total, st, spec_tree_height(n));
    assert(st[0].0 == Block { height: spec_tree_height(n) as u8, start: 0 });
}

/// A full-tree proof (`Prefix`, one revealed run, no hashes) over the digests `hist`, with the
/// seeds of `peaks(n)` and the pad derived from the root seed `kr`, is accepted by the
/// specification with the history root, when its signature is valid for that root.
pub proof fn lemma_full_accepted<R>(domain: Domain, p: &PeakProof<R>, seq_id: SequenceId, kr: Seed, hist: Seq<Digest>)
    requires
        spec_is_full_tree(p, hist.len() as u64),
        hist.len() <= pow2(63),
        p.seq_id == seq_id,
        p.seeds@ == spec_root_seeds(seq_id, kr, hist.len()),
        p.pad == spec_hist_pad(kr, hist.len()),
        valid_public_key(p.author.0),
        valid_signature(p.author.0, spec_hash_sign(domain, spec_hist_root(seq_id, kr, hist), seq_id, p.height)@, p.signature.0),
    ensures
        spec_verify_proof(domain, abstract_peak_proof(p, hist)) == Some(spec_hist_root(seq_id, kr, hist)),
{
    let n = hist.len();
    pow2_64_eq();
    crate::block::pow2_u64_shift(63);
    lemma_hist_tree(seq_id, kr, hist);
    lemma_full_parse(seq_id, kr, hist);
    lemma_hist_feed(seq_id, kr, hist);
    lemma_ext_runs(0, n);
    assert(p.run_lengths@ == spec_ext_runs(0, n));
    assert(p.hashes@ =~= Seq::<NodeHash>::empty());
    assert(spec_leaf_span(p.height, p.unwritten) == n);
    assert(p.unwritten as nat == spec_hist_unwritten(n));
    assert(p.height == spec_tree_height(n) as u8);
    let abs = abstract_peak_proof(p, hist);
    assert(spec_header_valid(abs));
    assert(spec_covering_seeds(abs) == Some((spec_peaks(n), p.seeds@)));
}

} // verus!
