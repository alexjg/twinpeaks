//! Companion Verus lemmas for `slice`: revealed pairs and revealed blocks of run lists under the
//! edits the slicer makes (appending or extending a run, appending an entry), and the
//! bookkeeping helpers its loop invariants are stated with.
use crate::block::{
    Block, block_end_excl, block_size, block_subset, block_valid, pow2, pow2_64_eq, pow2_pos,
    spec_cover, spec_cover_valid_tiling, spec_step_height, spec_step_height_lt_64,
    spec_step_height_maximal, spec_step_height_props, valid_tiling,
};
use crate::domain::{Domain, spec_hash_sign};
use crate::domain::{spec_hash_leaf, spec_hash_unwritten};
use crate::ggm::{spec_derive_subseed, spec_stream_block_salts};
use crate::merkle::spec_feed_blocks;
use crate::merkle::verus_proofs::{
    lemma_fold_self_nodes, lemma_node_feed, lemma_node_root, lemma_node_stack_empty,
    lemma_records_all, spec_above, spec_all_nodes, spec_feed_tracked, spec_frame_blocks,
    spec_has_block, spec_is_node, spec_meets, spec_node_hash, spec_proj,
};
use crate::proof::{PeakProof, SeedMode, spec_leaf_span, spec_tree_bounds};
use crate::spec::{
    abstract_peak_proof, spec_covering_seeds, spec_header_valid, spec_verify_proof,
    spec_verify_resolved,
};
use crate::spec::{
    spec_block_salts_for_cover, spec_hidden_blocks, spec_leaf_blocks, spec_parse_runs,
    spec_unwritten_blocks,
};
use crate::spec::{
    spec_derive_from_cover, spec_revealed_blocks, spec_revealed_pairs, spec_revealed_total,
    spec_sum_runs,
};
use crate::types::{Digest, NodeHash};
use crate::types::{Seed, SequenceId};
use crate::verify::{DigestResolver, resolved_digest_seq};
use crate::verify::{entries_resolve, resolved_digests};
use vstd::prelude::*;

verus! {

/// Some pair of `pairs` has leaf index `leaf`.
pub open spec fn spec_reveals_leaf<R>(pairs: Seq<(u64, R)>, leaf: int) -> bool {
    exists|j: int| 0 <= j < pairs.len() && pairs[j].0 as int == leaf
}

/// Whether run `k` of a run list whose first run is hidden iff `first_hidden` is hidden.
pub open spec fn spec_run_hidden(first_hidden: bool, k: nat) -> bool {
    if k % 2 == 0 { first_hidden } else { !first_hidden }
}

/// The `len` consecutive leaves from `start`, paired with `entries[off..off + len]`.
pub open spec fn spec_leaf_pairs<R>(start: nat, len: nat, entries: Seq<R>, off: nat) -> Seq<(u64, R)> {
    Seq::new(len, |i: int| ((start + i) as u64, entries[off + i]))
}

/// The blocks of a `(block, seed)` list.
pub open spec fn spec_pair_blocks(s: Seq<(Block, Seed)>) -> Seq<Block> {
    Seq::new(s.len(), |i: int| s[i].0)
}

/// The seeds of a `(block, seed)` list.
pub open spec fn spec_pair_seeds(s: Seq<(Block, Seed)>) -> Seq<Seed> {
    Seq::new(s.len(), |i: int| s[i].1)
}

/// `seeds[i]` is the seed of `blocks[i]` derived from the source pairs `(src_blocks, src_seeds)`,
/// for every `i`.
pub open spec fn spec_seeds_derived(
    seq_id: SequenceId,
    src_blocks: Seq<Block>,
    src_seeds: Seq<Seed>,
    blocks: Seq<Block>,
    seeds: Seq<Seed>,
) -> bool {
    &&& seeds.len() == blocks.len()
    &&& forall|i: int| 0 <= i < blocks.len()
        ==> spec_derive_from_cover(seq_id, src_blocks, src_seeds, #[trigger] blocks[i]) == Some(seeds[i])
}

pub proof fn lemma_pair_push(s: Seq<(Block, Seed)>, x: (Block, Seed))
    ensures
        spec_pair_blocks(s.push(x)) == spec_pair_blocks(s).push(x.0),
        spec_pair_seeds(s.push(x)) == spec_pair_seeds(s).push(x.1),
{
    assert(spec_pair_blocks(s.push(x)) =~= spec_pair_blocks(s).push(x.0));
    assert(spec_pair_seeds(s.push(x)) =~= spec_pair_seeds(s).push(x.1));
}

/// Filtering distributes over `push`.
pub proof fn lemma_filter_push<A>(s: Seq<A>, x: A, pred: spec_fn(A) -> bool)
    ensures s.push(x).filter(pred) == (if pred(x) { s.filter(pred).push(x) } else { s.filter(pred) }),
{
    reveal_with_fuel(Seq::filter, 1);
    assert(s.push(x).drop_last() =~= s);
}

/// Every element of a filtered sequence satisfies the predicate and is an element of the
/// original sequence.
pub proof fn lemma_filter_elems<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    ensures
        forall|j: int| 0 <= j < s.filter(pred).len()
            ==> pred(#[trigger] s.filter(pred)[j]) && s.contains(s.filter(pred)[j]),
    decreases s.len(),
{
    reveal_with_fuel(Seq::filter, 1);
    if s.len() > 0 {
        let init = s.drop_last();
        lemma_filter_elems(init, pred);
        let sub = init.filter(pred);
        let f = s.filter(pred);
        assert forall|j: int| 0 <= j < f.len() implies pred(#[trigger] f[j]) && s.contains(f[j]) by {
            if j < sub.len() {
                assert(f[j] == sub[j]);
                let k = choose|k: int| 0 <= k < init.len() && init[k] == sub[j];
                assert(s[k] == init[k]);
            } else {
                assert(f[j] == s.last());
                assert(s[s.len() - 1] == s.last());
            }
        }
    }
}

pub proof fn lemma_filter_empty<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    requires s.len() == 0,
    ensures s.filter(pred) == Seq::<A>::empty(),
{
    reveal_with_fuel(Seq::filter, 1);
    assert(s.filter(pred) =~= Seq::<A>::empty());
}

/// Seeds derived for `bs1` followed by seeds derived for `bs2` are seeds derived for `bs1 + bs2`.
pub proof fn lemma_seeds_derived_concat(
    seq_id: SequenceId,
    src_blocks: Seq<Block>,
    src_seeds: Seq<Seed>,
    bs1: Seq<Block>,
    bs2: Seq<Block>,
    s1: Seq<Seed>,
    s: Seq<Seed>,
)
    requires
        spec_seeds_derived(seq_id, src_blocks, src_seeds, bs1, s1),
        s.len() >= s1.len(),
        s.take(s1.len() as int) == s1,
        spec_seeds_derived(seq_id, src_blocks, src_seeds, bs2, s.skip(s1.len() as int)),
    ensures
        spec_seeds_derived(seq_id, src_blocks, src_seeds, bs1 + bs2, s),
{
    let bs = bs1 + bs2;
    assert forall|i: int| 0 <= i < bs.len()
        implies spec_derive_from_cover(seq_id, src_blocks, src_seeds, #[trigger] bs[i]) == Some(s[i]) by {
        if i < bs1.len() {
            assert(bs[i] == bs1[i]);
            assert(s[i] == s.take(s1.len() as int)[i]);
        } else {
            assert(bs[i] == bs2[i - bs1.len()]);
            assert(s[i] == s.skip(s1.len() as int)[i - s1.len()]);
        }
    }
}

pub proof fn lemma_run_hidden_next(h: bool, k: nat)
    ensures
        spec_run_hidden(!h, k) == spec_run_hidden(h, k + 1),
        spec_run_hidden(h, k + 1) == !spec_run_hidden(h, k),
{
}

/// The number of revealed pairs is the revealed total.
pub proof fn lemma_revealed_pairs_len<R>(pos: nat, h: bool, runs: Seq<u64>, entries: Seq<R>)
    ensures spec_revealed_pairs(pos, h, runs, entries).len() == spec_revealed_total(h, runs),
    decreases runs.len(),
{
    if runs.len() > 0 {
        let c = runs[0] as nat;
        if h {
            lemma_revealed_pairs_len(pos + c, !h, runs.skip(1), entries);
        } else {
            lemma_revealed_pairs_len(pos + c, !h, runs.skip(1), entries.skip(c as int));
        }
    }
}

/// Appending a run adds its length to the revealed total when it is revealed.
pub proof fn lemma_revealed_total_push(h: bool, runs: Seq<u64>, c: u64)
    ensures
        spec_revealed_total(h, runs.push(c)) == spec_revealed_total(h, runs)
            + (if spec_run_hidden(h, runs.len()) { 0nat } else { c as nat }),
    decreases runs.len(),
{
    let r1 = runs.push(c);
    if runs.len() == 0 {
        assert(r1.skip(1) =~= Seq::<u64>::empty());
    } else {
        assert(r1[0] == runs[0]);
        assert(r1.skip(1) =~= runs.skip(1).push(c));
        lemma_revealed_total_push(!h, runs.skip(1), c);
        lemma_run_hidden_next(h, (runs.len() - 1) as nat);
    }
}

/// Appending a run `c` appends its leaf pairs when it is revealed.
pub proof fn lemma_revealed_pairs_push<R>(pos: nat, h: bool, runs: Seq<u64>, c: u64, entries: Seq<R>)
    requires entries.len() >= spec_revealed_total(h, runs.push(c)),
    ensures
        spec_revealed_pairs(pos, h, runs.push(c), entries) == spec_revealed_pairs(pos, h, runs, entries)
            + (if spec_run_hidden(h, runs.len()) {
                Seq::empty()
            } else {
                spec_leaf_pairs(pos + spec_sum_runs(runs), c as nat, entries, spec_revealed_total(h, runs))
            }),
    decreases runs.len(),
{
    lemma_revealed_total_push(h, runs, c);
    let r1 = runs.push(c);
    if runs.len() == 0 {
        assert(r1[0] == c);
        assert(r1.skip(1) =~= Seq::<u64>::empty());
        if !h {
            let es = entries.skip(c as int);
            assert(spec_revealed_pairs(pos + c as nat, !h, r1.skip(1), es) =~= Seq::empty());
            assert(spec_revealed_pairs(pos, h, r1, entries) =~= spec_leaf_pairs(pos, c as nat, entries, 0));
        } else {
            assert(spec_revealed_pairs(pos + c as nat, !h, r1.skip(1), entries) =~= Seq::empty());
            assert(spec_revealed_pairs(pos, h, r1, entries) =~= Seq::empty());
        }
        assert(spec_revealed_pairs(pos, h, runs, entries) =~= Seq::empty());
    } else {
        let c0 = runs[0] as nat;
        let tail = runs.skip(1);
        assert(r1[0] == runs[0]);
        assert(r1.skip(1) =~= tail.push(c));
        lemma_run_hidden_next(h, tail.len());
        lemma_revealed_total_push(!h, tail, c);
        if h {
            lemma_revealed_pairs_push(pos + c0, !h, tail, c, entries);
            assert(pos + c0 + spec_sum_runs(tail) == pos + spec_sum_runs(runs));
        } else {
            let es = entries.skip(c0 as int);
            lemma_revealed_pairs_push(pos + c0, !h, tail, c, es);
            let head = Seq::new(c0, |i: int| ((pos + i) as u64, entries[i]));
            let rest = spec_revealed_pairs(pos + c0, !h, tail, es);
            if spec_run_hidden(!h, tail.len()) {
                assert(head + (rest + Seq::empty()) =~= (head + rest) + Seq::empty());
            } else {
                let seg = spec_leaf_pairs(pos + c0 + spec_sum_runs(tail), c as nat, es, spec_revealed_total(!h, tail));
                assert(seg =~= spec_leaf_pairs(pos + spec_sum_runs(runs), c as nat, entries, spec_revealed_total(h, runs)));
                assert(head + (rest + seg) =~= (head + rest) + seg);
            }
        }
    }
}

/// Lengthening the last run by `d` appends `d` leaf pairs when that run is revealed.
pub proof fn lemma_revealed_pairs_extend_last<R>(pos: nat, h: bool, runs: Seq<u64>, d: u64, entries: Seq<R>)
    requires
        runs.len() >= 1,
        runs.last() + d <= u64::MAX,
        entries.len() >= spec_revealed_total(h, runs)
            + (if spec_run_hidden(h, (runs.len() - 1) as nat) { 0nat } else { d as nat }),
    ensures
        ({
            let ext = runs.update(runs.len() - 1, (runs.last() + d) as u64);
            let last_hidden = spec_run_hidden(h, (runs.len() - 1) as nat);
            &&& spec_revealed_total(h, ext) == spec_revealed_total(h, runs)
                + (if last_hidden { 0nat } else { d as nat })
            &&& spec_revealed_pairs(pos, h, ext, entries) == spec_revealed_pairs(pos, h, runs, entries)
                + (if last_hidden {
                    Seq::empty()
                } else {
                    spec_leaf_pairs(pos + spec_sum_runs(runs), d as nat, entries, spec_revealed_total(h, runs))
                })
        }),
{
    let ext = runs.update(runs.len() - 1, (runs.last() + d) as u64);
    let r0 = runs.drop_last();
    let l = runs.last();
    let l2 = (l + d) as u64;
    assert(runs =~= r0.push(l));
    assert(ext =~= r0.push(l2));
    lemma_revealed_total_push(h, r0, l);
    lemma_revealed_total_push(h, r0, l2);
    lemma_revealed_pairs_push(pos, h, r0, l, entries);
    lemma_revealed_pairs_push(pos, h, r0, l2, entries);
    crate::slice::lemma_sum_runs_push(r0, l);
    if !spec_run_hidden(h, r0.len()) {
        let base = spec_revealed_pairs(pos, h, r0, entries);
        let st = pos + spec_sum_runs(r0);
        let rt = spec_revealed_total(h, r0);
        let a = spec_leaf_pairs(st, l as nat, entries, rt);
        let b = spec_leaf_pairs(st + l as nat, d as nat, entries, rt + l as nat);
        assert(spec_leaf_pairs(st, l2 as nat, entries, rt) =~= a + b);
        assert(base + (a + b) =~= (base + a) + b);
    } else {
        assert(spec_revealed_pairs(pos, h, r0, entries) + Seq::empty()
            =~= (spec_revealed_pairs(pos, h, r0, entries) + Seq::empty()) + Seq::empty());
    }
}

/// Entries past the revealed total do not change the revealed pairs.
pub proof fn lemma_revealed_pairs_entries_push<R>(pos: nat, h: bool, runs: Seq<u64>, entries: Seq<R>, x: R)
    requires entries.len() >= spec_revealed_total(h, runs),
    ensures spec_revealed_pairs(pos, h, runs, entries.push(x)) == spec_revealed_pairs(pos, h, runs, entries),
    decreases runs.len(),
{
    if runs.len() > 0 {
        let c = runs[0] as nat;
        if h {
            lemma_revealed_pairs_entries_push(pos + c, !h, runs.skip(1), entries, x);
        } else {
            assert(entries.push(x).skip(c as int) =~= entries.skip(c as int).push(x));
            lemma_revealed_pairs_entries_push(pos + c, !h, runs.skip(1), entries.skip(c as int), x);
            assert(spec_revealed_pairs(pos, h, runs, entries.push(x)) =~= spec_revealed_pairs(pos, h, runs, entries));
        }
    }
}

/// Unfold the revealed pairs of `runs.skip(k)` at a revealed run `k`.
pub proof fn lemma_revealed_pairs_unfold_revealed<R>(pos: nat, runs: Seq<u64>, k: int, entries: Seq<R>, off: nat)
    requires
        0 <= k < runs.len(),
        off + runs[k] <= entries.len(),
    ensures
        spec_revealed_pairs(pos, false, runs.skip(k), entries.skip(off as int))
            == spec_leaf_pairs(pos, runs[k] as nat, entries, off)
                + spec_revealed_pairs(pos + runs[k] as nat, true, runs.skip(k + 1), entries.skip(off + runs[k] as int)),
{
    let rs = runs.skip(k);
    let c = runs[k] as nat;
    assert(rs[0] == runs[k]);
    assert(rs.skip(1) =~= runs.skip(k + 1));
    assert(entries.skip(off as int).skip(c as int) =~= entries.skip(off + c as int));
    assert(Seq::new(c, |i: int| ((pos + i) as u64, entries.skip(off as int)[i]))
        =~= spec_leaf_pairs(pos, c, entries, off));
}

/// Unfold the revealed pairs of `runs.skip(k)` at a hidden run `k`.
pub proof fn lemma_revealed_pairs_unfold_hidden<R>(pos: nat, runs: Seq<u64>, k: int, entries: Seq<R>)
    requires 0 <= k < runs.len(),
    ensures
        spec_revealed_pairs(pos, true, runs.skip(k), entries)
            == spec_revealed_pairs(pos + runs[k] as nat, false, runs.skip(k + 1), entries),
{
    let rs = runs.skip(k);
    assert(rs[0] == runs[k]);
    assert(rs.skip(1) =~= runs.skip(k + 1));
}

/// Unfold the revealed blocks of `runs.skip(k)` at run `k`.
pub proof fn lemma_revealed_blocks_unfold(pos: nat, h: bool, runs: Seq<u64>, k: int)
    requires 0 <= k < runs.len(),
    ensures
        spec_revealed_blocks(pos, h, runs.skip(k))
            == (if h { Seq::empty() } else { spec_cover(pos, runs[k] as nat) })
                + spec_revealed_blocks(pos + runs[k] as nat, !h, runs.skip(k + 1)),
{
    let rs = runs.skip(k);
    assert(rs[0] == runs[k]);
    assert(rs.skip(1) =~= runs.skip(k + 1));
}

/// Every leaf of every revealed block lies in a revealed run, so it is the index of a revealed
/// pair.
pub proof fn lemma_revealed_blocks_revealed<R>(
    pos: nat,
    h: bool,
    runs: Seq<u64>,
    entries: Seq<R>,
    i: int,
    leaf: int,
)
    requires
        pos + spec_sum_runs(runs) < pow2(64),
        0 <= i < spec_revealed_blocks(pos, h, runs).len(),
        spec_revealed_blocks(pos, h, runs)[i].start <= leaf,
        leaf < block_end_excl(spec_revealed_blocks(pos, h, runs)[i]),
    ensures
        spec_reveals_leaf(spec_revealed_pairs(pos, h, runs, entries), leaf),
    decreases runs.len(),
{
    let c = runs[0] as nat;
    let cur: Seq<Block> = if h { Seq::empty() } else { spec_cover(pos, c) };
    let rest_b = spec_revealed_blocks(pos + c, !h, runs.skip(1));
    let es = if h { entries } else { entries.skip(c as int) };
    let rest_p = spec_revealed_pairs(pos + c, !h, runs.skip(1), es);
    let all_p = spec_revealed_pairs(pos, h, runs, entries);
    let head_len: int = if h { 0 } else { c as int };
    assert(spec_revealed_blocks(pos, h, runs) == cur + rest_b);
    assert(all_p.len() == head_len + rest_p.len());
    assert forall|j: int| 0 <= j < rest_p.len() implies all_p[head_len + j] == rest_p[j] by {}
    if i < cur.len() {
        pow2_64_eq();
        spec_cover_valid_tiling(pos as u64, c as u64);
        crate::verify::verus_proofs::valid_tiling_bounds(pos, c, cur, i);
        let j = leaf - pos;
        assert(all_p[j].0 == (pos + j) as u64);
        assert(all_p[j].0 as int == leaf);
    } else {
        assert(spec_revealed_blocks(pos, h, runs)[i] == rest_b[i - cur.len()]);
        lemma_revealed_blocks_revealed(pos + c, !h, runs.skip(1), es, i - cur.len(), leaf);
        let j0 = choose|j: int| 0 <= j < rest_p.len() && rest_p[j].0 as int == leaf;
        assert(all_p[head_len + j0] == rest_p[j0]);
    }
}

/// Valid blocks in strictly increasing, non-overlapping order.
pub open spec fn spec_blocks_sorted(bs: Seq<Block>) -> bool {
    &&& forall|i: int| 0 <= i < bs.len() ==> block_valid(#[trigger] bs[i])
    &&& forall|i: int, j: int| 0 <= i < j < bs.len()
        ==> block_end_excl(#[trigger] bs[i]) <= (#[trigger] bs[j]).start as nat
}

/// The salt of leaf `l` derived from the `(blocks, seeds)` source pairs.
pub open spec fn spec_leaf_salt(seq_id: SequenceId, src_b: Seq<Block>, src_s: Seq<Seed>, l: nat) -> Seed {
    spec_derive_from_cover(seq_id, src_b, src_s, Block { height: 0, start: l as u64 })->Some_0
}

/// A derivation that succeeds found a source block containing the target.
pub proof fn lemma_derive_some_subset(seq_id: SequenceId, bs: Seq<Block>, ss: Seq<Seed>, t: Block)
    requires spec_derive_from_cover(seq_id, bs, ss, t) is Some,
    ensures exists|j: int| 0 <= j < bs.len() && block_subset(t, #[trigger] bs[j]),
    decreases bs.len(),
{
    if !(t.height <= bs[0].height && block_subset(t, bs[0])) {
        lemma_derive_some_subset(seq_id, bs.skip(1), ss.skip(1), t);
        let j = choose|j: int| 0 <= j < bs.skip(1).len() && block_subset(t, #[trigger] bs.skip(1)[j]);
        assert(bs.skip(1)[j] == bs[j + 1]);
    } else {
        assert(block_subset(t, bs[0]));
    }
}

/// A derivation succeeds when some source block contains the target and is at least as high.
pub proof fn lemma_derive_some_if_contained(seq_id: SequenceId, bs: Seq<Block>, ss: Seq<Seed>, t: Block, j: int)
    requires
        0 <= j < bs.len(),
        bs.len() <= ss.len(),
        t.height <= bs[j].height,
        block_subset(t, bs[j]),
    ensures spec_derive_from_cover(seq_id, bs, ss, t) is Some,
    decreases j,
{
    if j > 0 && !(t.height <= bs[0].height && block_subset(t, bs[0])) {
        assert(bs.skip(1)[j - 1] == bs[j]);
        lemma_derive_some_if_contained(seq_id, bs.skip(1), ss.skip(1), t, j - 1);
    }
}

/// The salt of a leaf inside a derived block is the leaf's own derived salt: deriving through an
/// intermediate block gives the same seed (sorted, non-overlapping source blocks).
pub proof fn lemma_derive_leaf(seq_id: SequenceId, bs: Seq<Block>, ss: Seq<Seed>, b: Block, s_b: Seed, l: nat)
    requires
        spec_blocks_sorted(bs),
        block_valid(b),
        spec_derive_from_cover(seq_id, bs, ss, b) == Some(s_b),
        b.start as nat <= l,
        l < block_end_excl(b),
    ensures
        spec_derive_from_cover(seq_id, bs, ss, Block { height: 0, start: l as u64 })
            == Some(spec_derive_subseed(seq_id, b.height as nat, b.start as nat, s_b, 0, l)),
    decreases bs.len(),
{
    let leaf = Block { height: 0, start: l as u64 };
    let a = bs[0];
    pow2_64_eq();
    assert(pow2(0) == 1);
    assert(block_valid(leaf));
    if b.height <= a.height && block_subset(b, a) {
        assert(block_valid(a));
        crate::ggm::spec_derive_subseed_trans(seq_id, a.height as nat, a.start as nat, ss[0], b, leaf);
    } else {
        let t1 = bs.skip(1);
        assert forall|i: int, j: int| 0 <= i < j < t1.len()
            implies block_end_excl(#[trigger] t1[i]) <= (#[trigger] t1[j]).start as nat by {
            assert(t1[i] == bs[i + 1] && t1[j] == bs[j + 1]);
        }
        assert forall|i: int| 0 <= i < t1.len() implies block_valid(#[trigger] t1[i]) by {
            assert(t1[i] == bs[i + 1]);
        }
        lemma_derive_some_subset(seq_id, t1, ss.skip(1), b);
        let j = choose|j: int| 0 <= j < t1.len() && block_subset(b, #[trigger] t1[j]);
        assert(t1[j] == bs[j + 1]);
        assert(block_end_excl(bs[0]) <= bs[j + 1].start as nat);
        assert(!block_subset(leaf, a));
        lemma_derive_leaf(seq_id, t1, ss.skip(1), b, s_b, l);
    }
}

/// A source block derives its own seed (sorted, non-overlapping source blocks).
pub proof fn lemma_derive_own(seq_id: SequenceId, bs: Seq<Block>, ss: Seq<Seed>, k: int)
    requires
        spec_blocks_sorted(bs),
        bs.len() == ss.len(),
        0 <= k < bs.len(),
    ensures spec_derive_from_cover(seq_id, bs, ss, bs[k]) == Some(ss[k]),
{
    let t = bs[k];
    assert forall|j: int| 0 <= j < k implies block_end_excl(bs[j]) <= t.start as nat by {}
    assert(block_valid(t));
    crate::verify::verus_proofs::spec_derive_from_cover_skip(seq_id, bs, ss, t, k);
    assert(bs.skip(k)[0] == t);
    assert(ss.skip(k)[0] == ss[k]);
}

/// Every valid block inside `[pos, pos + rem)` lies inside a block of `cover(pos, rem)` that is
/// at least as high.
pub proof fn lemma_cover_contains(pos: nat, rem: nat, b: Block)
    requires
        block_valid(b),
        pos <= b.start as nat,
        block_end_excl(b) <= pos + rem,
        pos + rem < pow2(64),
    ensures
        exists|j: int| 0 <= j < spec_cover(pos, rem).len()
            && b.height <= (#[trigger] spec_cover(pos, rem)[j]).height
            && block_subset(b, spec_cover(pos, rem)[j]),
    decreases rem,
{
    pow2_pos(b.height as nat);
    pow2_64_eq();
    spec_step_height_props(pos, rem);
    spec_step_height_lt_64(pos as u64, rem as u64);
    let h = spec_step_height(pos, rem);
    let step = pow2(h);
    pow2_pos(h);
    let f0 = Block { height: h as u8, start: pos as u64 };
    let cv = spec_cover(pos, rem);
    let rest = spec_cover(pos + step, (rem - step) as nat);
    assert(cv == seq![f0] + rest);
    assert(cv[0] == f0);
    assert(block_valid(f0));
    if (b.start as nat) < pos + step {
        if b.height as nat <= h {
            crate::block::verus_proofs::aligned_blocks_nested(b, f0);
            assert(b.height <= cv[0].height && block_subset(b, cv[0]));
        } else {
            crate::block::verus_proofs::aligned_blocks_nested(f0, b);
            assert(b.start as nat == pos);
            spec_step_height_maximal(pos, rem, b.height as nat);
            assert(false);
        }
    } else {
        lemma_cover_contains(pos + step, (rem - step) as nat, b);
        let j = choose|j: int| 0 <= j < rest.len()
            && b.height <= (#[trigger] rest[j]).height && block_subset(b, rest[j]);
        assert(cv[j + 1] == rest[j]);
    }
}

/// The blocks of the revealed runs lie in order inside `[pos, pos + sum)`.
pub proof fn lemma_revealed_blocks_sorted(pos: nat, h: bool, runs: Seq<u64>)
    requires pos + spec_sum_runs(runs) < pow2(64),
    ensures
        spec_blocks_sorted(spec_revealed_blocks(pos, h, runs)),
        forall|i: int| 0 <= i < spec_revealed_blocks(pos, h, runs).len() ==> {
            &&& pos <= (#[trigger] spec_revealed_blocks(pos, h, runs)[i]).start as nat
            &&& block_end_excl(spec_revealed_blocks(pos, h, runs)[i]) <= pos + spec_sum_runs(runs)
        },
    decreases runs.len(),
{
    if runs.len() > 0 {
        let c = runs[0] as nat;
        let cur: Seq<Block> = if h { Seq::empty() } else { spec_cover(pos, c) };
        let rest = spec_revealed_blocks(pos + c, !h, runs.skip(1));
        let all = spec_revealed_blocks(pos, h, runs);
        assert(all == cur + rest);
        lemma_revealed_blocks_sorted(pos + c, !h, runs.skip(1));
        pow2_64_eq();
        spec_cover_valid_tiling(pos as u64, c as u64);
        crate::block::verus_proofs::valid_tiling_sorted(pos, c, spec_cover(pos, c));
        assert forall|i: int| 0 <= i < all.len() implies {
            &&& block_valid(#[trigger] all[i])
            &&& pos <= all[i].start as nat
            &&& block_end_excl(all[i]) <= pos + spec_sum_runs(runs)
        } by {
            if i >= cur.len() {
                assert(all[i] == rest[i - cur.len()]);
            } else {
                assert(all[i] == cur[i]);
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < all.len()
            implies block_end_excl(#[trigger] all[i]) <= (#[trigger] all[j]).start as nat by {
            if i >= cur.len() {
                assert(all[i] == rest[i - cur.len()] && all[j] == rest[j - cur.len()]);
            } else if j >= cur.len() {
                assert(all[i] == cur[i] && all[j] == rest[j - cur.len()]);
            } else {
                assert(all[i] == cur[i] && all[j] == cur[j]);
            }
        }
    }
}

/// The positioned frame of revealed leaf `l` with entry `e`: its leaf hash under the digest
/// `resolver` gives `e` and the salt derived for `l` from `(src_b, src_s)`.
pub open spec fn spec_leaf_frame<R, Res: DigestResolver<R>>(
    seq_id: SequenceId,
    src_b: Seq<Block>,
    src_s: Seq<Seed>,
    resolver: &Res,
    l: nat,
    e: R,
) -> (Block, NodeHash) {
    (
        Block { height: 0, start: l as u64 },
        spec_hash_leaf(resolver.spec_resolve(e)->Some_0, spec_leaf_salt(seq_id, src_b, src_s, l), seq_id),
    )
}

/// Hidden cover blocks paired with their hashes.
pub open spec fn spec_hidden_frames(bs: Seq<Block>, hashes: Seq<NodeHash>) -> Seq<(Block, NodeHash)> {
    Seq::new(bs.len(), |i: int| (bs[i], hashes[i]))
}

/// The padding blocks paired with their blinded hashes (empty without a pad).
pub open spec fn spec_unwritten_frames(pad: Option<Seed>, bs: Seq<Block>) -> Seq<(Block, NodeHash)> {
    match pad {
        Some(p) => Seq::new(bs.len(), |i: int| (bs[i], spec_hash_unwritten(p, bs[i].height, bs[i].start))),
        None => Seq::empty(),
    }
}

/// The positioned blocks §5 step 5 feeds for the runs from `pos`: each hidden run's cover
/// blocks with the next hashes, and each revealed leaf's frame (`spec_leaf_frame`).
pub open spec fn spec_slice_fold<R, Res: DigestResolver<R>>(
    seq_id: SequenceId,
    src_b: Seq<Block>,
    src_s: Seq<Seed>,
    resolver: &Res,
    pos: nat,
    is_hidden: bool,
    runs: Seq<u64>,
    hashes: Seq<NodeHash>,
    entries: Seq<R>,
) -> Seq<(Block, NodeHash)>
    decreases runs.len(),
{
    if runs.len() == 0 {
        Seq::empty()
    } else {
        let c = runs[0] as nat;
        if is_hidden {
            let bs = spec_cover(pos, c);
            spec_hidden_frames(bs, hashes) + spec_slice_fold(
                seq_id, src_b, src_s, resolver, pos + c, !is_hidden, runs.skip(1),
                hashes.skip(bs.len() as int), entries,
            )
        } else {
            Seq::new(c, |i: int| spec_leaf_frame(seq_id, src_b, src_s, resolver, (pos + i) as nat, entries[i]))
                + spec_slice_fold(
                seq_id, src_b, src_s, resolver, pos + c, !is_hidden, runs.skip(1), hashes,
                entries.skip(c as int),
            )
        }
    }
}

/// Under derivable source pairs, the salts streamed over a tiling of `[pos, pos + c)` are the
/// leaves' derived salts.
pub proof fn lemma_block_salts(
    seq_id: SequenceId,
    src_b: Seq<Block>,
    src_s: Seq<Seed>,
    cov: Option<(Seq<Block>, Seq<Seed>)>,
    pos: nat,
    c: nat,
    bs: Seq<Block>,
    seeds: Seq<Seed>,
)
    requires
        valid_tiling(pos, c, bs),
        spec_blocks_sorted(src_b),
        match cov {
            Some(cs) => cs == (src_b, src_s)
                && forall|j: int| 0 <= j < bs.len()
                    ==> spec_derive_from_cover(seq_id, src_b, src_s, #[trigger] bs[j]) is Some,
            None => bs.len() <= seeds.len()
                && forall|j: int| 0 <= j < bs.len()
                    ==> spec_derive_from_cover(seq_id, src_b, src_s, #[trigger] bs[j]) == Some(seeds[j]),
        },
    ensures
        match spec_block_salts_for_cover(seq_id, cov, bs, seeds) {
            Some((salts, rem)) => {
                &&& salts.len() == c
                &&& forall|i: int| 0 <= i < c ==> salts[i] == spec_leaf_salt(seq_id, src_b, src_s, (pos + i) as nat)
                &&& rem == (if cov is Some { seeds } else { seeds.skip(bs.len() as int) })
            },
            None => false,
        },
    decreases bs.len(),
{
    if bs.len() == 0 {
        assert(seeds.skip(0) =~= seeds);
    } else {
        let b = bs[0];
        let sz = block_size(b);
        let s_b = match cov {
            Some(_) => spec_derive_from_cover(seq_id, src_b, src_s, b)->Some_0,
            None => seeds[0],
        };
        assert(spec_derive_from_cover(seq_id, src_b, src_s, b) == Some(s_b));
        let tail_seeds = if cov is Some { seeds } else { seeds.skip(1) };
        let tb = bs.skip(1);
        assert forall|j: int| 0 <= j < tb.len() implies tb[j] == bs[j + 1] by {}
        if cov is None {
            assert forall|j: int| 0 <= j < tb.len() implies spec_derive_from_cover(seq_id, src_b, src_s, #[trigger] tb[j]) == Some(tail_seeds[j]) by {
                assert(tb[j] == bs[j + 1]);
            }
        } else {
            assert forall|j: int| 0 <= j < tb.len() implies spec_derive_from_cover(seq_id, src_b, src_s, #[trigger] tb[j]) is Some by {
                assert(tb[j] == bs[j + 1]);
            }
        }
        lemma_block_salts(seq_id, src_b, src_s, cov, pos + sz, (c - sz) as nat, tb, tail_seeds);
        let b_salts = spec_stream_block_salts(seq_id, b.height as nat, b.start as nat, s_b);
        crate::ggm::spec_stream_block_salts_len(seq_id, b.height as nat, b.start as nat, s_b);
        let (tail_salts, rem) = spec_block_salts_for_cover(seq_id, cov, tb, tail_seeds)->Some_0;
        assert(spec_block_salts_for_cover(seq_id, cov, bs, seeds) == Some((b_salts + tail_salts, rem)));
        let all = b_salts + tail_salts;
        assert forall|i: int| 0 <= i < c implies all[i] == spec_leaf_salt(seq_id, src_b, src_s, (pos + i) as nat) by {
            if i < sz {
                crate::ggm::spec_stream_block_salts_index(seq_id, b.height as nat, b.start as nat, s_b, i as nat);
                lemma_derive_leaf(seq_id, src_b, src_s, b, s_b, (pos + i) as nat);
            } else {
                assert(all[i] == tail_salts[i - sz]);
                assert((pos + sz + (i - sz)) as nat == (pos + i) as nat);
            }
        }
        if cov is None {
            assert(seeds.skip(1).skip(tb.len() as int) =~= seeds.skip(bs.len() as int));
        }
    }
}

/// The cover blocks of the hidden runs of the runs from `pos` (first run hidden iff
/// `is_hidden`), in order.
pub open spec fn spec_hidden_run_blocks(pos: nat, is_hidden: bool, runs: Seq<u64>) -> Seq<Block> {
    spec_revealed_blocks(pos, !is_hidden, runs)
}

/// Hypotheses under which `spec_parse_runs` over the runs from `pos` succeeds: enough hashes and
/// entries, and every revealed block's seed derivable from the source pairs (`cov` is the
/// source itself) or given in order by `seeds` (`cov` is `None`).
pub open spec fn spec_parse_ready(
    seq_id: SequenceId,
    src_b: Seq<Block>,
    src_s: Seq<Seed>,
    cov: Option<(Seq<Block>, Seq<Seed>)>,
    pos: nat,
    is_hidden: bool,
    runs: Seq<u64>,
    seeds: Seq<Seed>,
    hashes: Seq<NodeHash>,
    n_entries: nat,
) -> bool {
    let rb = spec_revealed_blocks(pos, is_hidden, runs);
    &&& pos + spec_sum_runs(runs) < pow2(64)
    &&& spec_revealed_blocks(pos, !is_hidden, runs).len() <= hashes.len()
    &&& spec_revealed_total(is_hidden, runs) <= n_entries
    &&& match cov {
        Some(cs) => cs == (src_b, src_s)
            && forall|j: int| 0 <= j < rb.len()
                ==> spec_derive_from_cover(seq_id, src_b, src_s, #[trigger] rb[j]) is Some,
        None => rb.len() <= seeds.len()
            && forall|j: int| 0 <= j < rb.len()
                ==> spec_derive_from_cover(seq_id, src_b, src_s, #[trigger] rb[j]) == Some(seeds[j]),
    }
}

/// §5 step 5 run parsing yields the projection of `spec_slice_fold`, consuming one hash per
/// hidden cover block, one entry per revealed leaf, and (without covering seeds) one seed per
/// revealed cover block.
pub proof fn lemma_parse_slice_fold<R, Res: DigestResolver<R>>(
    seq_id: SequenceId,
    src_b: Seq<Block>,
    src_s: Seq<Seed>,
    resolver: &Res,
    cov: Option<(Seq<Block>, Seq<Seed>)>,
    pos: nat,
    is_hidden: bool,
    runs: Seq<u64>,
    seeds: Seq<Seed>,
    hashes: Seq<NodeHash>,
    entries: Seq<R>,
)
    requires
        spec_blocks_sorted(src_b),
        spec_parse_ready(seq_id, src_b, src_s, cov, pos, is_hidden, runs, seeds, hashes, entries.len()),
    ensures
        spec_parse_runs(seq_id, cov, pos, is_hidden, runs, seeds, hashes, resolved_digest_seq(entries, resolver))
            == Some((
                spec_proj(spec_slice_fold(seq_id, src_b, src_s, resolver, pos, is_hidden, runs, hashes, entries)),
                if cov is Some { seeds } else { seeds.skip(spec_revealed_blocks(pos, is_hidden, runs).len() as int) },
                hashes.skip(spec_revealed_blocks(pos, !is_hidden, runs).len() as int),
                resolved_digest_seq(entries, resolver).skip(spec_revealed_total(is_hidden, runs) as int),
            )),
    decreases runs.len(),
{
    let ds = resolved_digest_seq(entries, resolver);
    if runs.len() == 0 {
        assert(seeds.skip(0) =~= seeds);
        assert(hashes.skip(0) =~= hashes);
        assert(ds.skip(0) =~= ds);
        assert(spec_proj(Seq::<(Block, NodeHash)>::empty()) =~= Seq::<(u8, NodeHash)>::empty());
    } else {
        let c = runs[0] as nat;
        let bs = spec_cover(pos, c);
        let tail = runs.skip(1);
        pow2_64_eq();
        spec_cover_valid_tiling(pos as u64, c as u64);
        let rb = spec_revealed_blocks(pos, is_hidden, runs);
        let rb_t = spec_revealed_blocks(pos + c, !is_hidden, tail);
        let hb = spec_revealed_blocks(pos, !is_hidden, runs);
        let hb_t = spec_revealed_blocks(pos + c, is_hidden, tail);
        assert(!!is_hidden == is_hidden);
        if is_hidden {
            assert(rb == rb_t);
            assert(hb == bs + hb_t);
            let rest_h = hashes.skip(bs.len() as int);
            assert(spec_parse_ready(seq_id, src_b, src_s, cov, pos + c, !is_hidden, tail, seeds, rest_h, entries.len()));
            lemma_parse_slice_fold(seq_id, src_b, src_s, resolver, cov, pos + c, !is_hidden, tail, seeds, rest_h, entries);
            let cur = spec_hidden_frames(bs, hashes);
            let tf = spec_slice_fold(seq_id, src_b, src_s, resolver, pos + c, !is_hidden, tail, rest_h, entries);
            assert(spec_proj(cur) =~= spec_hidden_blocks(bs, hashes.take(bs.len() as int)));
            assert(spec_proj(cur + tf) =~= spec_proj(cur) + spec_proj(tf));
            assert(rest_h.skip(hb_t.len() as int) =~= hashes.skip(hb.len() as int));
        } else {
            assert(rb == bs + rb_t);
            assert(hb == hb_t);
            let rest_s = if cov is Some { seeds } else { seeds.skip(bs.len() as int) };
            assert forall|j: int| 0 <= j < bs.len() implies #[trigger] bs[j] == rb[j] by {}
            assert forall|j: int| 0 <= j < rb_t.len() implies #[trigger] rb_t[j] == rb[j + bs.len()] by {}
            lemma_block_salts(seq_id, src_b, src_s, cov, pos, c, bs, seeds);
            let (salts, rem_s) = spec_block_salts_for_cover(seq_id, cov, bs, seeds)->Some_0;
            assert(rem_s == rest_s);
            let ents_t = entries.skip(c as int);
            assert(resolved_digest_seq(ents_t, resolver) =~= ds.skip(c as int));
            if cov is None {
                assert forall|j: int| 0 <= j < rb_t.len() implies spec_derive_from_cover(seq_id, src_b, src_s, #[trigger] rb_t[j]) == Some(rest_s[j]) by {
                    assert(rb_t[j] == rb[j + bs.len()]);
                }
            } else {
                assert forall|j: int| 0 <= j < rb_t.len() implies spec_derive_from_cover(seq_id, src_b, src_s, #[trigger] rb_t[j]) is Some by {
                    assert(rb_t[j] == rb[j + bs.len()]);
                }
            }
            assert(spec_parse_ready(seq_id, src_b, src_s, cov, pos + c, !is_hidden, tail, rest_s, hashes, ents_t.len()));
            lemma_parse_slice_fold(seq_id, src_b, src_s, resolver, cov, pos + c, !is_hidden, tail, rest_s, hashes, ents_t);
            let cur = Seq::new(c, |i: int| spec_leaf_frame(seq_id, src_b, src_s, resolver, (pos + i) as nat, entries[i]));
            let tf = spec_slice_fold(seq_id, src_b, src_s, resolver, pos + c, !is_hidden, tail, hashes, ents_t);
            assert(spec_proj(cur) =~= spec_leaf_blocks(seq_id, ds.take(c as int), salts));
            assert(spec_proj(cur + tf) =~= spec_proj(cur) + spec_proj(tf));
            assert(ds.skip(c as int).skip(spec_revealed_total(!is_hidden, tail) as int)
                =~= ds.skip(spec_revealed_total(is_hidden, runs) as int));
            if cov is None {
                assert(seeds.skip(bs.len() as int).skip(rb_t.len() as int) =~= seeds.skip(rb.len() as int));
            }
        }
    }
}

/// The height-0 leaf blocks `pos, pos + 1, ..., pos + c - 1`.
pub open spec fn spec_leaf_run_blocks(pos: nat, c: nat) -> Seq<Block> {
    Seq::new(c, |i: int| Block { height: 0, start: (pos + i) as u64 })
}

/// Consecutive height-0 leaf blocks tile `[pos, pos + c)`.
pub proof fn lemma_leaf_tiling(pos: nat, c: nat)
    requires pos + c < pow2(64),
    ensures valid_tiling(pos, c, spec_leaf_run_blocks(pos, c)),
    decreases c,
{
    let bs = spec_leaf_run_blocks(pos, c);
    if c > 0 {
        lemma_leaf_tiling(pos + 1, (c - 1) as nat);
        assert(bs.skip(1) =~= spec_leaf_run_blocks(pos + 1, (c - 1) as nat));
        pow2_64_eq();
        assert(pow2(0) == 1);
        assert(bs[0].start as nat == pos);
        assert(block_size(bs[0]) == 1);
        assert(block_valid(bs[0]));
    }
}

/// The positioned fold of the runs from `pos` tiles `[pos, pos + sum)`.
pub proof fn lemma_slice_fold_tiling<R, Res: DigestResolver<R>>(
    seq_id: SequenceId,
    src_b: Seq<Block>,
    src_s: Seq<Seed>,
    resolver: &Res,
    pos: nat,
    is_hidden: bool,
    runs: Seq<u64>,
    hashes: Seq<NodeHash>,
    entries: Seq<R>,
)
    requires pos + spec_sum_runs(runs) < pow2(64),
    ensures
        valid_tiling(pos, spec_sum_runs(runs), spec_frame_blocks(
            spec_slice_fold(seq_id, src_b, src_s, resolver, pos, is_hidden, runs, hashes, entries),
        )),
    decreases runs.len(),
{
    if runs.len() == 0 {
        assert(spec_frame_blocks(Seq::<(Block, NodeHash)>::empty()) =~= Seq::<Block>::empty());
    } else {
        let c = runs[0] as nat;
        let tail = runs.skip(1);
        pow2_64_eq();
        let all = spec_slice_fold(seq_id, src_b, src_s, resolver, pos, is_hidden, runs, hashes, entries);
        if is_hidden {
            let bs = spec_cover(pos, c);
            let rest_h = hashes.skip(bs.len() as int);
            let tf = spec_slice_fold(seq_id, src_b, src_s, resolver, pos + c, !is_hidden, tail, rest_h, entries);
            lemma_slice_fold_tiling(seq_id, src_b, src_s, resolver, pos + c, !is_hidden, tail, rest_h, entries);
            spec_cover_valid_tiling(pos as u64, c as u64);
            assert(spec_frame_blocks(all) =~= bs + spec_frame_blocks(tf));
            crate::block::verus_proofs::valid_tiling_concat(pos, c, spec_sum_runs(tail), bs, spec_frame_blocks(tf));
        } else {
            let ents_t = entries.skip(c as int);
            let tf = spec_slice_fold(seq_id, src_b, src_s, resolver, pos + c, !is_hidden, tail, hashes, ents_t);
            lemma_slice_fold_tiling(seq_id, src_b, src_s, resolver, pos + c, !is_hidden, tail, hashes, ents_t);
            lemma_leaf_tiling(pos, c);
            let lb = spec_leaf_run_blocks(pos, c);
            assert(spec_frame_blocks(all) =~= lb + spec_frame_blocks(tf));
            crate::block::verus_proofs::valid_tiling_concat(pos, c, spec_sum_runs(tail), lb, spec_frame_blocks(tf));
        }
    }
}

/// Every revealed pair's leaf frame appears in the positioned fold.
pub proof fn lemma_pairs_in_slice_fold<R, Res: DigestResolver<R>>(
    seq_id: SequenceId,
    src_b: Seq<Block>,
    src_s: Seq<Seed>,
    resolver: &Res,
    pos: nat,
    is_hidden: bool,
    runs: Seq<u64>,
    hashes: Seq<NodeHash>,
    entries: Seq<R>,
)
    requires
        pos + spec_sum_runs(runs) < pow2(64),
        spec_revealed_total(is_hidden, runs) <= entries.len(),
    ensures
        ({
            let pairs = spec_revealed_pairs(pos, is_hidden, runs, entries);
            let fold = spec_slice_fold(seq_id, src_b, src_s, resolver, pos, is_hidden, runs, hashes, entries);
            forall|j: int| 0 <= j < pairs.len()
                ==> fold.contains(spec_leaf_frame(seq_id, src_b, src_s, resolver, (#[trigger] pairs[j]).0 as nat, pairs[j].1))
        }),
    decreases runs.len(),
{
    if runs.len() > 0 {
        let c = runs[0] as nat;
        let tail = runs.skip(1);
        let pairs = spec_revealed_pairs(pos, is_hidden, runs, entries);
        let fold = spec_slice_fold(seq_id, src_b, src_s, resolver, pos, is_hidden, runs, hashes, entries);
        pow2_64_eq();
        if is_hidden {
            let bs = spec_cover(pos, c);
            let rest_h = hashes.skip(bs.len() as int);
            lemma_pairs_in_slice_fold(seq_id, src_b, src_s, resolver, pos + c, !is_hidden, tail, rest_h, entries);
            let cur = spec_hidden_frames(bs, hashes);
            let tf = spec_slice_fold(seq_id, src_b, src_s, resolver, pos + c, !is_hidden, tail, rest_h, entries);
            assert(fold =~= cur + tf);
            let tp = spec_revealed_pairs(pos + c, !is_hidden, tail, entries);
            assert(pairs == tp);
            assert forall|j: int| 0 <= j < pairs.len() implies fold.contains(spec_leaf_frame(
                seq_id, src_b, src_s, resolver, (#[trigger] pairs[j]).0 as nat, pairs[j].1)) by {
                let e = spec_leaf_frame(seq_id, src_b, src_s, resolver, pairs[j].0 as nat, pairs[j].1);
                assert(tp[j] == pairs[j]);
                assert(tf.contains(e));
                let k = choose|k: int| 0 <= k < tf.len() && tf[k] == e;
                assert(fold[cur.len() + k] == tf[k]);
            }
        } else {
            let ents_t = entries.skip(c as int);
            lemma_pairs_in_slice_fold(seq_id, src_b, src_s, resolver, pos + c, !is_hidden, tail, hashes, ents_t);
            let cur = Seq::new(c, |i: int| spec_leaf_frame(seq_id, src_b, src_s, resolver, (pos + i) as nat, entries[i]));
            let tf = spec_slice_fold(seq_id, src_b, src_s, resolver, pos + c, !is_hidden, tail, hashes, ents_t);
            let hp = Seq::new(c, |i: int| ((pos + i) as u64, entries[i]));
            let tp = spec_revealed_pairs(pos + c, !is_hidden, tail, ents_t);
            assert(pairs == hp + tp);
            assert(fold =~= cur + tf);
            assert forall|j: int| 0 <= j < pairs.len() implies fold.contains(spec_leaf_frame(
                seq_id, src_b, src_s, resolver, (#[trigger] pairs[j]).0 as nat, pairs[j].1)) by {
                let e = spec_leaf_frame(seq_id, src_b, src_s, resolver, pairs[j].0 as nat, pairs[j].1);
                if j < c {
                    assert(pairs[j] == hp[j]);
                    assert(fold[j] == cur[j]);
                    assert(fold[j] == e);
                } else {
                    assert(pairs[j] == tp[j - c]);
                    let k = choose|k: int| 0 <= k < tf.len() && tf[k] == e;
                    assert(fold[c + k] == tf[k]);
                }
            }
        }
    }
}

/// The positioned fold consists of nodes of the tree over `tree` when its hidden frames and the
/// leaf frames of its revealed pairs are nodes.
pub proof fn lemma_slice_fold_nodes<R, Res: DigestResolver<R>>(
    tree: Seq<(Block, NodeHash)>,
    total: nat,
    seq_id: SequenceId,
    src_b: Seq<Block>,
    src_s: Seq<Seed>,
    resolver: &Res,
    pos: nat,
    is_hidden: bool,
    runs: Seq<u64>,
    hashes: Seq<NodeHash>,
    entries: Seq<R>,
)
    requires
        pos + spec_sum_runs(runs) < pow2(64),
        spec_revealed_total(is_hidden, runs) <= entries.len(),
        ({
            let hb = spec_hidden_run_blocks(pos, is_hidden, runs);
            &&& hb.len() <= hashes.len()
            &&& forall|j: int| 0 <= j < hb.len() ==> spec_is_node(tree, total, (#[trigger] hb[j], hashes[j]))
        }),
        ({
            let pairs = spec_revealed_pairs(pos, is_hidden, runs, entries);
            forall|j: int| 0 <= j < pairs.len() ==> spec_is_node(
                tree, total, spec_leaf_frame(seq_id, src_b, src_s, resolver, (#[trigger] pairs[j]).0 as nat, pairs[j].1))
        }),
    ensures
        spec_all_nodes(tree, total, spec_slice_fold(seq_id, src_b, src_s, resolver, pos, is_hidden, runs, hashes, entries)),
    decreases runs.len(),
{
    if runs.len() > 0 {
        let c = runs[0] as nat;
        let tail = runs.skip(1);
        let fold = spec_slice_fold(seq_id, src_b, src_s, resolver, pos, is_hidden, runs, hashes, entries);
        let hb = spec_hidden_run_blocks(pos, is_hidden, runs);
        let pairs = spec_revealed_pairs(pos, is_hidden, runs, entries);
        pow2_64_eq();
        assert(!!is_hidden == is_hidden);
        if is_hidden {
            let bs = spec_cover(pos, c);
            let rest_h = hashes.skip(bs.len() as int);
            let hb_t = spec_hidden_run_blocks(pos + c, !is_hidden, tail);
            assert(hb == bs + hb_t);
            assert forall|j: int| 0 <= j < hb_t.len() implies spec_is_node(tree, total, (#[trigger] hb_t[j], rest_h[j])) by {
                assert(hb[j + bs.len()] == hb_t[j]);
                assert(rest_h[j] == hashes[j + bs.len()]);
            }
            lemma_slice_fold_nodes(tree, total, seq_id, src_b, src_s, resolver, pos + c, !is_hidden, tail, rest_h, entries);
            let cur = spec_hidden_frames(bs, hashes);
            let tf = spec_slice_fold(seq_id, src_b, src_s, resolver, pos + c, !is_hidden, tail, rest_h, entries);
            assert(fold =~= cur + tf);
            assert forall|i: int| 0 <= i < fold.len() implies spec_is_node(tree, total, #[trigger] fold[i]) by {
                if i < cur.len() {
                    assert(hb[i] == bs[i]);
                    assert(fold[i] == (hb[i], hashes[i]));
                } else {
                    assert(fold[i] == tf[i - cur.len()]);
                }
            }
        } else {
            let ents_t = entries.skip(c as int);
            let hb_t = spec_hidden_run_blocks(pos + c, !is_hidden, tail);
            assert(hb == hb_t);
            let hp = Seq::new(c, |i: int| ((pos + i) as u64, entries[i]));
            let tp = spec_revealed_pairs(pos + c, !is_hidden, tail, ents_t);
            assert(pairs == hp + tp);
            assert forall|j: int| 0 <= j < tp.len() implies spec_is_node(
                tree, total, spec_leaf_frame(seq_id, src_b, src_s, resolver, (#[trigger] tp[j]).0 as nat, tp[j].1)) by {
                assert(pairs[j + c] == tp[j]);
            }
            lemma_slice_fold_nodes(tree, total, seq_id, src_b, src_s, resolver, pos + c, !is_hidden, tail, hashes, ents_t);
            let tf = spec_slice_fold(seq_id, src_b, src_s, resolver, pos + c, !is_hidden, tail, hashes, ents_t);
            assert forall|i: int| 0 <= i < fold.len() implies spec_is_node(tree, total, #[trigger] fold[i]) by {
                if i < c {
                    assert(pairs[i] == hp[i]);
                    assert(fold[i] == spec_leaf_frame(seq_id, src_b, src_s, resolver, pairs[i].0 as nat, pairs[i].1));
                } else {
                    assert(fold[i] == tf[i - c]);
                }
            }
        }
    }
}

/// The minimal height for `2^h` leaves is `h`.
pub proof fn lemma_tree_height_pow2(h: nat)
    ensures crate::block::spec_tree_height(pow2(h)) == h,
{
    pow2_pos(h);
    if h > 0 {
        crate::block::pow2_strict_mono((h - 1) as nat, h);
    }
    crate::block::spec_tree_height_unique(pow2(h), h);
}

/// `peaks(1)` is the single step block of `1`.
pub proof fn lemma_peaks_one()
    ensures crate::block::spec_peaks(1) == seq![crate::block::spec_step_block(1)],
{
    assert(spec_step_height(0, 1) == 0);
    assert(spec_step_height(1, 1) == 0);
    assert(pow2(0) == 1);
    let cv = spec_cover(0, 1);
    assert(spec_cover(1, 0) =~= Seq::<Block>::empty());
    assert(cv =~= seq![Block { height: 0, start: 0 }]);
}

/// The salt of a leaf inside source block `k` derives from that block's seed, when the source
/// blocks up to `k` are sorted.
pub proof fn lemma_derive_leaf_own(seq_id: SequenceId, bs: Seq<Block>, ss: Seq<Seed>, k: int, l: nat)
    requires
        0 <= k < bs.len(),
        k < ss.len(),
        spec_blocks_sorted(bs.take(k + 1)),
        bs[k].start as nat <= l,
        l < block_end_excl(bs[k]),
    ensures
        spec_derive_from_cover(seq_id, bs, ss, Block { height: 0, start: l as u64 })
            == Some(spec_derive_subseed(seq_id, bs[k].height as nat, bs[k].start as nat, ss[k], 0, l)),
    decreases k,
{
    let leaf = Block { height: 0, start: l as u64 };
    let tk = bs.take(k + 1);
    assert(tk[k] == bs[k]);
    assert(block_valid(bs[k]));
    pow2_64_eq();
    if k == 0 {
        assert(bs[0].start as nat <= l);
        crate::ggm::spec_derive_subseed_trans(seq_id, bs[0].height as nat, bs[0].start as nat, ss[0], bs[0], leaf);
        assert(spec_derive_subseed(seq_id, bs[0].height as nat, bs[0].start as nat, ss[0], bs[0].height as nat, bs[0].start as nat) == ss[0]);
    } else {
        assert(tk[0] == bs[0]);
        assert(block_end_excl(tk[0]) <= tk[k].start as nat);
        assert(!block_subset(leaf, bs[0]));
        let t1 = bs.skip(1);
        assert(t1.take(k) =~= tk.skip(1));
        assert forall|i: int, j: int| 0 <= i < j < t1.take(k).len()
            implies block_end_excl(#[trigger] t1.take(k)[i]) <= (#[trigger] t1.take(k)[j]).start as nat by {
            assert(t1.take(k)[i] == tk[i + 1] && t1.take(k)[j] == tk[j + 1]);
        }
        assert forall|i: int| 0 <= i < t1.take(k).len() implies block_valid(#[trigger] t1.take(k)[i]) by {
            assert(t1.take(k)[i] == tk[i + 1]);
        }
        assert(t1[k - 1] == bs[k]);
        assert(ss.skip(1)[k - 1] == ss[k]);
        lemma_derive_leaf_own(seq_id, t1, ss.skip(1), k - 1, l);
    }
}

/// The positioned blocks the slicer feeds for `proof`: its runs (`spec_slice_fold`, with salts
/// derived from `spec_seed_sources(proof)`) followed by its padding blocks.
pub open spec fn spec_input_fold<R, Res: DigestResolver<R>>(proof: &PeakProof<R>, resolver: &Res) -> Seq<(Block, NodeHash)> {
    let src = crate::slice::spec_seed_sources(proof);
    let n = spec_leaf_span(proof.height, proof.unwritten);
    spec_slice_fold(
        proof.seq_id, src.0, src.1, resolver, 0, proof.first_hidden, proof.run_lengths@,
        proof.hashes@, proof.entries@,
    ) + spec_unwritten_frames(proof.pad, spec_cover(n, proof.unwritten as nat))
}

/// Counts the slicer establishes while walking `proof`: one hash per hidden cover block, every
/// revealed block's seed derivable from the covering seeds, and under `Revealed` one seed per
/// revealed block.
pub open spec fn spec_input_walk_facts<R>(proof: &PeakProof<R>) -> bool {
    let src = crate::slice::spec_seed_sources(proof);
    let rb = spec_revealed_blocks(0, proof.first_hidden, proof.run_lengths@);
    &&& proof.hashes@.len() == spec_hidden_run_blocks(0, proof.first_hidden, proof.run_lengths@).len()
    &&& (proof.seed_mode != SeedMode::Revealed ==> forall|j: int| 0 <= j < rb.len()
        ==> spec_derive_from_cover(proof.seq_id, src.0, src.1, #[trigger] rb[j]) is Some)
    &&& (proof.seed_mode == SeedMode::Revealed ==> proof.seeds@.len() == rb.len())
}

pub proof fn lemma_proj_add(a: Seq<(Block, NodeHash)>, b: Seq<(Block, NodeHash)>)
    ensures
        spec_proj(a + b) == spec_proj(a) + spec_proj(b),
        spec_frame_blocks(a + b) == spec_frame_blocks(a) + spec_frame_blocks(b),
{
    assert(spec_proj(a + b) =~= spec_proj(a) + spec_proj(b));
    assert(spec_frame_blocks(a + b) =~= spec_frame_blocks(a) + spec_frame_blocks(b));
}

/// The padding frames tile `[n, n + unwritten)` and project to `spec_unwritten_blocks`.
pub proof fn lemma_unwritten_frames(pad: Option<Seed>, n: nat, unwritten: nat)
    requires
        n + unwritten < pow2(64),
        pad is Some <==> unwritten > 0,
    ensures
        valid_tiling(n, unwritten, spec_frame_blocks(spec_unwritten_frames(pad, spec_cover(n, unwritten)))),
        spec_proj(spec_unwritten_frames(pad, spec_cover(n, unwritten)))
            == spec_unwritten_blocks(pad, spec_cover(n, unwritten)),
{
    let bs = spec_cover(n, unwritten);
    let fr = spec_unwritten_frames(pad, bs);
    pow2_64_eq();
    assert(spec_proj(fr) =~= spec_unwritten_blocks(pad, bs));
    if unwritten > 0 {
        spec_cover_valid_tiling(n as u64, unwritten as u64);
        assert(spec_frame_blocks(fr) =~= bs);
    } else {
        assert(spec_frame_blocks(fr) =~= Seq::<Block>::empty());
    }
}

/// The seed sources of a proof are sorted when its runs fit its span.
pub proof fn lemma_seed_sources_sorted<R>(proof: &PeakProof<R>)
    requires
        spec_tree_bounds(proof.height, proof.unwritten),
        spec_sum_runs(proof.run_lengths@) == spec_leaf_span(proof.height, proof.unwritten),
        spec_leaf_span(proof.height, proof.unwritten) >= 1,
    ensures spec_blocks_sorted(crate::slice::spec_seed_sources(proof).0),
{
    let n = spec_leaf_span(proof.height, proof.unwritten);
    pow2_64_eq();
    crate::block::pow2_mono(proof.height as nat, 63);
    crate::block::pow2_strict_mono(63, 64);
    crate::block::pow2_u64_shift(63);
    match proof.seed_mode {
        SeedMode::Revealed => {
            lemma_revealed_blocks_sorted(0, proof.first_hidden, proof.run_lengths@);
        },
        SeedMode::Prefix => {
            spec_cover_valid_tiling(0, n as u64);
            crate::block::verus_proofs::valid_tiling_sorted(0, n, spec_cover(0, n));
        },
        SeedMode::LooseStep => {
            crate::block::spec_step_block_valid(n as u64);
            let bs = seq![crate::block::spec_step_block(n)];
            assert(bs[0] == crate::block::spec_step_block(n));
        },
    }
}

/// An input the specification accepts has the root `spec_node_hash(fold, (height, 0))` over the
/// slicer's positioned fold, and every block the slicer records is a node of that tree.
pub proof fn lemma_input_accepted<R, Res: DigestResolver<R>>(domain: Domain, proof: &PeakProof<R>, resolver: &Res)
    requires
        spec_verify_resolved(domain, proof, resolved_digests(proof.entries@, resolver)) is Some,
        spec_input_walk_facts(proof),
    ensures
        ({
            let fold = spec_input_fold(proof, resolver);
            let total = pow2(proof.height as nat);
            let root = spec_node_hash(fold, Block { height: proof.height, start: 0 });
            &&& entries_resolve(proof.entries@, resolver)
            &&& spec_header_valid(abstract_peak_proof(proof, resolved_digest_seq(proof.entries@, resolver)))
            &&& spec_blocks_sorted(crate::slice::spec_seed_sources(proof).0)
            &&& total <= pow2(63)
            &&& spec_all_nodes(fold, total, fold)
            &&& spec_all_nodes(fold, total, spec_feed_tracked(Seq::empty(), Seq::empty(), fold).1)
            &&& spec_verify_resolved(domain, proof, resolved_digests(proof.entries@, resolver)) == Some(root)
            &&& crate::trusted::ed25519_boundary::valid_signature(
                proof.author.0, spec_hash_sign(domain, root, proof.seq_id, proof.height)@, proof.signature.0)
        }),
{
    let ds = resolved_digest_seq(proof.entries@, resolver);
    let abs = abstract_peak_proof(proof, ds);
    assert(entries_resolve(proof.entries@, resolver));
    assert(spec_verify_proof(domain, abs) is Some);
    assert(spec_header_valid(abs));
    let n = spec_leaf_span(proof.height, proof.unwritten);
    let total = pow2(proof.height as nat);
    let src = crate::slice::spec_seed_sources(proof);
    let runs = proof.run_lengths@;
    let fh = proof.first_hidden;
    pow2_64_eq();
    crate::block::pow2_mono(proof.height as nat, 63);
    crate::block::pow2_strict_mono(63, 64);
    assert(n + proof.unwritten as nat == total);
    lemma_seed_sources_sorted(proof);
    let cov = spec_covering_seeds(abs);
    let init_seeds: Seq<Seed> = match proof.seed_mode {
        SeedMode::Revealed => proof.seeds@,
        SeedMode::Prefix | SeedMode::LooseStep => Seq::empty(),
    };
    let rb = spec_revealed_blocks(0, fh, runs);
    lemma_revealed_pairs_len(0, fh, runs, proof.entries@);
    if proof.seed_mode == SeedMode::Revealed {
        assert forall|j: int| 0 <= j < rb.len() implies spec_derive_from_cover(proof.seq_id, src.0, src.1, #[trigger] rb[j]) == Some(init_seeds[j]) by {
            lemma_derive_own(proof.seq_id, rb, proof.seeds@, j);
        }
    }
    assert(spec_parse_ready(proof.seq_id, src.0, src.1, cov, 0, fh, runs, init_seeds, proof.hashes@, proof.entries@.len()));
    lemma_parse_slice_fold(proof.seq_id, src.0, src.1, resolver, cov, 0, fh, runs, init_seeds, proof.hashes@, proof.entries@);
    let pf = spec_slice_fold(proof.seq_id, src.0, src.1, resolver, 0, fh, runs, proof.hashes@, proof.entries@);
    let uwf = spec_unwritten_frames(proof.pad, spec_cover(n, proof.unwritten as nat));
    let fold = pf + uwf;
    assert(fold == spec_input_fold(proof, resolver));
    lemma_unwritten_frames(proof.pad, n, proof.unwritten as nat);
    lemma_slice_fold_tiling(proof.seq_id, src.0, src.1, resolver, 0, fh, runs, proof.hashes@, proof.entries@);
    lemma_proj_add(pf, uwf);
    crate::block::verus_proofs::valid_tiling_concat(0, n, proof.unwritten as nat, spec_frame_blocks(pf), spec_frame_blocks(uwf));
    lemma_fold_self_nodes(fold, total);
    lemma_node_stack_empty(fold, total);
    lemma_node_feed(fold, total, Seq::empty(), Seq::empty(), fold, total);
    let st = spec_feed_tracked(Seq::empty(), Seq::empty(), fold);
    lemma_node_root(fold, total, st.0, proof.height as nat);
    assert(spec_proj(Seq::<(Block, NodeHash)>::empty()) =~= Seq::<(u8, NodeHash)>::empty());
    assert(st.0[0].0 == Block { height: proof.height, start: 0 });
}

/// The `j`-th revealed pair carries the `j`-th entry.
pub proof fn lemma_revealed_pairs_entries<R>(pos: nat, h: bool, runs: Seq<u64>, entries: Seq<R>)
    requires spec_revealed_total(h, runs) <= entries.len(),
    ensures
        forall|j: int| 0 <= j < spec_revealed_pairs(pos, h, runs, entries).len()
            ==> (#[trigger] spec_revealed_pairs(pos, h, runs, entries)[j]).1 == entries[j],
    decreases runs.len(),
{
    if runs.len() > 0 {
        let c = runs[0] as nat;
        let pairs = spec_revealed_pairs(pos, h, runs, entries);
        lemma_revealed_pairs_len(pos, h, runs, entries);
        if h {
            lemma_revealed_pairs_entries(pos + c, !h, runs.skip(1), entries);
            assert(pairs == spec_revealed_pairs(pos + c, !h, runs.skip(1), entries));
        } else {
            let et = entries.skip(c as int);
            lemma_revealed_pairs_entries(pos + c, !h, runs.skip(1), et);
            let hp = Seq::new(c, |i: int| ((pos + i) as u64, entries[i]));
            let tp = spec_revealed_pairs(pos + c, !h, runs.skip(1), et);
            assert(pairs == hp + tp);
            assert forall|j: int| 0 <= j < pairs.len() implies (#[trigger] pairs[j]).1 == entries[j] by {
                if j >= c {
                    assert(pairs[j] == tp[j - c]);
                    assert(et[j - c] == entries[j]);
                } else {
                    assert(pairs[j] == hp[j]);
                }
            }
        }
    }
}

/// What the slicer establishes about its output `p` of `proof`, besides the input walk.
pub open spec fn spec_output_facts<R, Res: DigestResolver<R>>(
    proof: &PeakProof<R>,
    p: &PeakProof<R>,
    resolver: &Res,
    redact: bool,
    recorded: Seq<(Block, NodeHash)>,
) -> bool {
    let src = crate::slice::spec_seed_sources(proof);
    let hb = spec_hidden_run_blocks(0, p.first_hidden, p.run_lengths@);
    let out_pairs = spec_revealed_pairs(0, p.first_hidden, p.run_lengths@, p.entries@);
    let in_pairs = spec_revealed_pairs(0, proof.first_hidden, proof.run_lengths@, proof.entries@);
    &&& p.author == proof.author
    &&& p.seq_id == proof.seq_id
    &&& p.height == proof.height
    &&& p.signature == proof.signature
    &&& (redact ==> (p.seed_mode == SeedMode::Revealed && p.unwritten == 0 && p.pad is None))
    &&& (!redact ==> (p.seed_mode == SeedMode::Prefix && p.unwritten == proof.unwritten && p.pad == proof.pad
        && p.seeds@ == proof.seeds@))
    &&& (!redact ==> (proof.seed_mode == SeedMode::Prefix
        || (proof.seed_mode == SeedMode::LooseStep && spec_leaf_span(proof.height, proof.unwritten) == 1)))
    &&& (p.pad is Some <==> p.unwritten > 0)
    &&& p.entries@.len() >= 1
    &&& p.run_lengths@.len() >= 1
    &&& spec_tree_bounds(p.height, p.unwritten)
    &&& spec_sum_runs(p.run_lengths@) == spec_leaf_span(p.height, p.unwritten)
    &&& (forall|i: int| 0 <= i < p.run_lengths@.len() ==> p.run_lengths@[i] >= 1)
    &&& p.entries@.len() == spec_revealed_total(p.first_hidden, p.run_lengths@)
    &&& (forall|j: int| 0 <= j < out_pairs.len() ==> in_pairs.contains(#[trigger] out_pairs[j]))
    &&& (redact ==> spec_seeds_derived(
        p.seq_id, src.0, src.1, spec_revealed_blocks(0, p.first_hidden, p.run_lengths@), p.seeds@))
    &&& p.hashes@.len() == hb.len()
    &&& (forall|i: int| 0 <= i < hb.len() ==> recorded.contains((#[trigger] hb[i], p.hashes@[i])))
}

/// Every entry of the output resolves: each is an input entry.
proof fn lemma_output_entries_resolve<R, Res: DigestResolver<R>>(
    proof: &PeakProof<R>,
    p: &PeakProof<R>,
    resolver: &Res,
    redact: bool,
    recorded: Seq<(Block, NodeHash)>,
)
    requires
        entries_resolve(proof.entries@, resolver),
        proof.entries@.len() == spec_revealed_total(proof.first_hidden, proof.run_lengths@),
        spec_output_facts(proof, p, resolver, redact, recorded),
    ensures
        entries_resolve(p.entries@, resolver),
{
    let in_pairs = spec_revealed_pairs(0, proof.first_hidden, proof.run_lengths@, proof.entries@);
    let out_pairs = spec_revealed_pairs(0, p.first_hidden, p.run_lengths@, p.entries@);
    lemma_revealed_pairs_len(0, p.first_hidden, p.run_lengths@, p.entries@);
    lemma_revealed_pairs_len(0, proof.first_hidden, proof.run_lengths@, proof.entries@);
    lemma_revealed_pairs_entries(0, p.first_hidden, p.run_lengths@, p.entries@);
    lemma_revealed_pairs_entries(0, proof.first_hidden, proof.run_lengths@, proof.entries@);
    assert forall|k: int| 0 <= k < p.entries@.len() implies (#[trigger] resolver.spec_resolve(p.entries@[k])) is Some by {
        assert(out_pairs[k].1 == p.entries@[k]);
        assert(in_pairs.contains(out_pairs[k]));
        let j = choose|j: int| 0 <= j < in_pairs.len() && in_pairs[j] == out_pairs[k];
        assert(in_pairs[j].1 == proof.entries@[j]);
    }
}

/// The output's runs parse to the projection of its positioned fold, consuming everything.
proof fn lemma_output_parse<R, Res: DigestResolver<R>>(
    domain: Domain,
    proof: &PeakProof<R>,
    p: &PeakProof<R>,
    resolver: &Res,
    redact: bool,
    recorded: Seq<(Block, NodeHash)>,
)
    requires
        spec_header_valid(abstract_peak_proof(proof, resolved_digest_seq(proof.entries@, resolver))),
        spec_blocks_sorted(crate::slice::spec_seed_sources(proof).0),
        spec_output_facts(proof, p, resolver, redact, recorded),
    ensures
        ({
            let src = crate::slice::spec_seed_sources(proof);
            let abs = abstract_peak_proof(p, resolved_digest_seq(p.entries@, resolver));
            let init_seeds: Seq<Seed> = match p.seed_mode {
                SeedMode::Revealed => p.seeds@,
                SeedMode::Prefix | SeedMode::LooseStep => Seq::empty(),
            };
            &&& spec_header_valid(abs)
            &&& spec_parse_runs(p.seq_id, spec_covering_seeds(abs), 0, p.first_hidden, p.run_lengths@,
                init_seeds, p.hashes@, resolved_digest_seq(p.entries@, resolver))
                == Some((spec_proj(spec_slice_fold(p.seq_id, src.0, src.1, resolver, 0, p.first_hidden,
                    p.run_lengths@, p.hashes@, p.entries@)), Seq::<Seed>::empty(), Seq::<NodeHash>::empty(),
                    Seq::<Digest>::empty()))
        }),
{
    let src = crate::slice::spec_seed_sources(proof);
    let n = spec_leaf_span(p.height, p.unwritten);
    let runs = p.run_lengths@;
    let fh = p.first_hidden;
    let ds = resolved_digest_seq(p.entries@, resolver);
    let abs = abstract_peak_proof(p, ds);
    pow2_64_eq();
    crate::block::pow2_mono(proof.height as nat, 63);
    crate::block::pow2_strict_mono(63, 64);
    if redact {
        lemma_tree_height_pow2(p.height as nat);
    } else if proof.seed_mode == SeedMode::LooseStep {
        lemma_peaks_one();
    }
    assert(spec_header_valid(abs));
    let cov = spec_covering_seeds(abs);
    let init_seeds: Seq<Seed> = if redact { p.seeds@ } else { Seq::empty() };
    let rb = spec_revealed_blocks(0, fh, runs);
    if !redact {
        assert(cov == Some((src.0, src.1)));
        lemma_revealed_blocks_sorted(0, fh, runs);
        assert forall|j: int| 0 <= j < rb.len() implies spec_derive_from_cover(p.seq_id, src.0, src.1, #[trigger] rb[j]) is Some by {
            lemma_cover_contains(0, n, rb[j]);
            let k = choose|k: int| 0 <= k < spec_cover(0, n).len()
                && rb[j].height <= (#[trigger] spec_cover(0, n)[k]).height && block_subset(rb[j], spec_cover(0, n)[k]);
            lemma_derive_some_if_contained(p.seq_id, src.0, src.1, rb[j], k);
        }
    }
    assert(spec_parse_ready(p.seq_id, src.0, src.1, cov, 0, fh, runs, init_seeds, p.hashes@, p.entries@.len()));
    lemma_parse_slice_fold(p.seq_id, src.0, src.1, resolver, cov, 0, fh, runs, init_seeds, p.hashes@, p.entries@);
    assert(p.hashes@.skip(spec_hidden_run_blocks(0, fh, runs).len() as int) =~= Seq::<NodeHash>::empty());
    assert(ds.skip(spec_revealed_total(fh, runs) as int) =~= Seq::<Digest>::empty());
    if redact {
        assert(init_seeds.skip(rb.len() as int) =~= Seq::<Seed>::empty());
    }
}

/// The output's positioned blocks are nodes of the input's tree.
proof fn lemma_output_nodes<R, Res: DigestResolver<R>>(
    proof: &PeakProof<R>,
    p: &PeakProof<R>,
    resolver: &Res,
    redact: bool,
)
    requires
        ({
            let fold = spec_input_fold(proof, resolver);
            let total = pow2(proof.height as nat);
            &&& spec_all_nodes(fold, total, fold)
            &&& spec_all_nodes(fold, total, spec_feed_tracked(Seq::empty(), Seq::empty(), fold).1)
        }),
        spec_tree_bounds(proof.height, proof.unwritten),
        spec_sum_runs(proof.run_lengths@) == spec_leaf_span(proof.height, proof.unwritten),
        proof.entries@.len() == spec_revealed_total(proof.first_hidden, proof.run_lengths@),
        spec_output_facts(proof, p, resolver, redact,
            spec_feed_tracked(Seq::empty(), Seq::empty(), spec_input_fold(proof, resolver)).1),
    ensures
        ({
            let fold = spec_input_fold(proof, resolver);
            let src = crate::slice::spec_seed_sources(proof);
            let n = spec_leaf_span(p.height, p.unwritten);
            spec_all_nodes(fold, pow2(proof.height as nat),
                spec_slice_fold(p.seq_id, src.0, src.1, resolver, 0, p.first_hidden, p.run_lengths@, p.hashes@, p.entries@)
                    + spec_unwritten_frames(p.pad, spec_cover(n, p.unwritten as nat)))
        }),
{
    let fold = spec_input_fold(proof, resolver);
    let total = pow2(proof.height as nat);
    let recorded = spec_feed_tracked(Seq::empty(), Seq::empty(), fold).1;
    let src = crate::slice::spec_seed_sources(proof);
    let n_in = spec_leaf_span(proof.height, proof.unwritten);
    let n = spec_leaf_span(p.height, p.unwritten);
    let runs = p.run_lengths@;
    let fh = p.first_hidden;
    let in_pairs = spec_revealed_pairs(0, proof.first_hidden, proof.run_lengths@, proof.entries@);
    let out_pairs = spec_revealed_pairs(0, fh, runs, p.entries@);
    pow2_64_eq();
    crate::block::pow2_mono(proof.height as nat, 63);
    crate::block::pow2_strict_mono(63, 64);
    let in_pf = spec_slice_fold(proof.seq_id, src.0, src.1, resolver, 0, proof.first_hidden,
        proof.run_lengths@, proof.hashes@, proof.entries@);
    let uwf_in = spec_unwritten_frames(proof.pad, spec_cover(n_in, proof.unwritten as nat));
    assert(fold == in_pf + uwf_in);
    lemma_pairs_in_slice_fold(proof.seq_id, src.0, src.1, resolver, 0, proof.first_hidden,
        proof.run_lengths@, proof.hashes@, proof.entries@);
    let hb = spec_hidden_run_blocks(0, fh, runs);
    assert forall|j: int| 0 <= j < hb.len() implies spec_is_node(fold, total, (#[trigger] hb[j], p.hashes@[j])) by {
        assert(recorded.contains((hb[j], p.hashes@[j])));
        let k = choose|k: int| 0 <= k < recorded.len() && recorded[k] == (hb[j], p.hashes@[j]);
        assert(spec_is_node(fold, total, recorded[k]));
    }
    assert forall|j: int| 0 <= j < out_pairs.len() implies spec_is_node(
        fold, total, spec_leaf_frame(p.seq_id, src.0, src.1, resolver, (#[trigger] out_pairs[j]).0 as nat, out_pairs[j].1)) by {
        let e = spec_leaf_frame(p.seq_id, src.0, src.1, resolver, out_pairs[j].0 as nat, out_pairs[j].1);
        assert(in_pairs.contains(out_pairs[j]));
        let k = choose|k: int| 0 <= k < in_pairs.len() && in_pairs[k] == out_pairs[j];
        assert(in_pf.contains(spec_leaf_frame(proof.seq_id, src.0, src.1, resolver, in_pairs[k].0 as nat, in_pairs[k].1)));
        let i = choose|i: int| 0 <= i < in_pf.len() && in_pf[i] == e;
        assert(fold[i] == e);
    }
    lemma_slice_fold_nodes(fold, total, p.seq_id, src.0, src.1, resolver, 0, fh, runs, p.hashes@, p.entries@);
    let pf = spec_slice_fold(p.seq_id, src.0, src.1, resolver, 0, fh, runs, p.hashes@, p.entries@);
    let uwf = spec_unwritten_frames(p.pad, spec_cover(n, p.unwritten as nat));
    assert forall|i: int| 0 <= i < uwf.len() implies spec_is_node(fold, total, #[trigger] uwf[i]) by {
        assert(!redact);
        assert(uwf == uwf_in);
        assert(fold[in_pf.len() + i] == uwf[i]);
    }
    let g = pf + uwf;
    assert forall|i: int| 0 <= i < g.len() implies spec_is_node(fold, total, #[trigger] g[i]) by {
        if i < pf.len() {
            assert(g[i] == pf[i]);
        } else {
            assert(g[i] == uwf[i - pf.len()]);
        }
    }
}

/// If the specification accepts `proof` under `domain`, it accepts the slicer's output `p` with
/// the same root.
pub proof fn lemma_output_accepted<R, Res: DigestResolver<R>>(
    domain: Domain,
    proof: &PeakProof<R>,
    p: &PeakProof<R>,
    resolver: &Res,
    redact: bool,
)
    requires
        spec_verify_resolved(domain, proof, resolved_digests(proof.entries@, resolver)) is Some,
        spec_input_walk_facts(proof),
        spec_output_facts(proof, p, resolver, redact,
            spec_feed_tracked(Seq::empty(), Seq::empty(), spec_input_fold(proof, resolver)).1),
    ensures
        spec_verify_resolved(domain, p, resolved_digests(p.entries@, resolver))
            == spec_verify_resolved(domain, proof, resolved_digests(proof.entries@, resolver)),
{
    lemma_input_accepted(domain, proof, resolver);
    let fold = spec_input_fold(proof, resolver);
    let total = pow2(proof.height as nat);
    let recorded = spec_feed_tracked(Seq::empty(), Seq::empty(), fold).1;
    let src = crate::slice::spec_seed_sources(proof);
    let n = spec_leaf_span(p.height, p.unwritten);
    let runs = p.run_lengths@;
    let fh = p.first_hidden;
    pow2_64_eq();
    crate::block::pow2_mono(proof.height as nat, 63);
    crate::block::pow2_strict_mono(63, 64);
    assert(n + p.unwritten as nat == total);
    lemma_output_entries_resolve(proof, p, resolver, redact, recorded);
    let ds = resolved_digest_seq(p.entries@, resolver);
    assert(resolved_digests(p.entries@, resolver) == Some(ds));
    lemma_output_parse(domain, proof, p, resolver, redact, recorded);
    lemma_output_nodes(proof, p, resolver, redact);
    let pf = spec_slice_fold(p.seq_id, src.0, src.1, resolver, 0, fh, runs, p.hashes@, p.entries@);
    let uwf = spec_unwritten_frames(p.pad, spec_cover(n, p.unwritten as nat));
    let g = pf + uwf;
    lemma_unwritten_frames(p.pad, n, p.unwritten as nat);
    lemma_slice_fold_tiling(p.seq_id, src.0, src.1, resolver, 0, fh, runs, p.hashes@, p.entries@);
    lemma_proj_add(pf, uwf);
    crate::block::verus_proofs::valid_tiling_concat(0, n, p.unwritten as nat, spec_frame_blocks(pf), spec_frame_blocks(uwf));
    lemma_node_stack_empty(fold, total);
    lemma_node_feed(fold, total, Seq::empty(), Seq::empty(), g, total);
    let st = spec_feed_tracked(Seq::empty(), Seq::empty(), g);
    lemma_node_root(fold, total, st.0, p.height as nat);
    assert(spec_proj(Seq::<(Block, NodeHash)>::empty()) =~= Seq::<(u8, NodeHash)>::empty());
    assert(st.0[0].0 == Block { height: proof.height, start: 0 });
    let abs = abstract_peak_proof(p, ds);
    assert(spec_verify_proof(domain, abs) == spec_verify_resolved(domain, proof, resolved_digests(proof.entries@, resolver)));
}

/// The leaf frames of `len` consecutive revealed leaves from `start` with entries
/// `entries[off..off + len]`.
pub open spec fn spec_leaf_run_frames<R, Res: DigestResolver<R>>(
    seq_id: SequenceId,
    src_b: Seq<Block>,
    src_s: Seq<Seed>,
    resolver: &Res,
    start: nat,
    len: nat,
    entries: Seq<R>,
    off: nat,
) -> Seq<(Block, NodeHash)> {
    Seq::new(len, |i: int| spec_leaf_frame(seq_id, src_b, src_s, resolver, (start + i) as nat, entries[off + i]))
}

pub proof fn lemma_leaf_run_frames_split<R, Res: DigestResolver<R>>(
    seq_id: SequenceId,
    src_b: Seq<Block>,
    src_s: Seq<Seed>,
    resolver: &Res,
    start: nat,
    a: nat,
    b: nat,
    entries: Seq<R>,
    off: nat,
)
    ensures
        spec_leaf_run_frames(seq_id, src_b, src_s, resolver, start, a, entries, off)
            + spec_leaf_run_frames(seq_id, src_b, src_s, resolver, start + a, b, entries, off + a)
            == spec_leaf_run_frames(seq_id, src_b, src_s, resolver, start, a + b, entries, off),
{
    let x = spec_leaf_run_frames(seq_id, src_b, src_s, resolver, start, a, entries, off);
    let y = spec_leaf_run_frames(seq_id, src_b, src_s, resolver, start + a, b, entries, off + a);
    let z = spec_leaf_run_frames(seq_id, src_b, src_s, resolver, start, a + b, entries, off);
    assert forall|i: int| 0 <= i < z.len() implies (x + y)[i] == z[i] by {
        if i >= a {
            assert((start + a + (i - a)) as nat == (start + i) as nat);
            assert(off + a + (i - a) == off + i);
        }
    }
    assert(x + y =~= z);
}

/// Sorted sequences whose blocks lie on either side of `mid` concatenate to a sorted sequence.
pub proof fn lemma_sorted_concat(a: Seq<Block>, b: Seq<Block>, mid: nat)
    requires
        spec_blocks_sorted(a),
        spec_blocks_sorted(b),
        forall|i: int| 0 <= i < a.len() ==> block_end_excl(#[trigger] a[i]) <= mid,
        forall|j: int| 0 <= j < b.len() ==> mid <= (#[trigger] b[j]).start as nat,
    ensures spec_blocks_sorted(a + b),
{
    let s = a + b;
    assert forall|i: int| 0 <= i < s.len() implies block_valid(#[trigger] s[i]) by {
        if i < a.len() { assert(s[i] == a[i]); } else { assert(s[i] == b[i - a.len()]); }
    }
    assert forall|i: int, j: int| 0 <= i < j < s.len()
        implies block_end_excl(#[trigger] s[i]) <= (#[trigger] s[j]).start as nat by {
        if j < a.len() {
            assert(s[i] == a[i] && s[j] == a[j]);
        } else if i < a.len() {
            assert(s[i] == a[i] && s[j] == b[j - a.len()]);
        } else {
            assert(s[i] == b[i - a.len()] && s[j] == b[j - a.len()]);
        }
    }
}

pub proof fn lemma_sorted_take(a: Seq<Block>, m: int)
    requires
        spec_blocks_sorted(a),
        0 <= m <= a.len(),
    ensures spec_blocks_sorted(a.take(m)),
{
    let t = a.take(m);
    assert forall|i: int| 0 <= i < t.len() implies block_valid(#[trigger] t[i]) by {
        assert(t[i] == a[i]);
    }
    assert forall|i: int, j: int| 0 <= i < j < t.len()
        implies block_end_excl(#[trigger] t[i]) <= (#[trigger] t[j]).start as nat by {
        assert(t[i] == a[i] && t[j] == a[j]);
    }
}

/// Unfold the positioned fold of `runs.skip(k)` at a hidden run `k`.
pub proof fn lemma_slice_fold_unfold_hidden<R, Res: DigestResolver<R>>(
    seq_id: SequenceId,
    src_b: Seq<Block>,
    src_s: Seq<Seed>,
    resolver: &Res,
    pos: nat,
    runs: Seq<u64>,
    k: int,
    hashes: Seq<NodeHash>,
    h0: int,
    entries: Seq<R>,
)
    requires
        0 <= k < runs.len(),
        0 <= h0,
        h0 + spec_cover(pos, runs[k] as nat).len() <= hashes.len(),
    ensures
        spec_slice_fold(seq_id, src_b, src_s, resolver, pos, true, runs.skip(k), hashes.skip(h0), entries)
            == spec_hidden_frames(spec_cover(pos, runs[k] as nat), hashes.skip(h0))
                + spec_slice_fold(seq_id, src_b, src_s, resolver, pos + runs[k] as nat, false, runs.skip(k + 1),
                    hashes.skip(h0 + spec_cover(pos, runs[k] as nat).len()), entries),
{
    let rs = runs.skip(k);
    assert(rs[0] == runs[k]);
    assert(rs.skip(1) =~= runs.skip(k + 1));
    assert(hashes.skip(h0).skip(spec_cover(pos, runs[k] as nat).len() as int)
        =~= hashes.skip(h0 + spec_cover(pos, runs[k] as nat).len()));
}

/// Unfold the positioned fold of `runs.skip(k)` at a revealed run `k`.
pub proof fn lemma_slice_fold_unfold_revealed<R, Res: DigestResolver<R>>(
    seq_id: SequenceId,
    src_b: Seq<Block>,
    src_s: Seq<Seed>,
    resolver: &Res,
    pos: nat,
    runs: Seq<u64>,
    k: int,
    hashes: Seq<NodeHash>,
    entries: Seq<R>,
    off: nat,
)
    requires
        0 <= k < runs.len(),
        off + runs[k] <= entries.len(),
    ensures
        spec_slice_fold(seq_id, src_b, src_s, resolver, pos, false, runs.skip(k), hashes, entries.skip(off as int))
            == spec_leaf_run_frames(seq_id, src_b, src_s, resolver, pos, runs[k] as nat, entries, off)
                + spec_slice_fold(seq_id, src_b, src_s, resolver, pos + runs[k] as nat, true, runs.skip(k + 1),
                    hashes, entries.skip(off + runs[k] as int)),
{
    let rs = runs.skip(k);
    let c = runs[k] as nat;
    assert(rs[0] == runs[k]);
    assert(rs.skip(1) =~= runs.skip(k + 1));
    assert(entries.skip(off as int).skip(c as int) =~= entries.skip(off + c as int));
    assert(Seq::new(c, |i: int| spec_leaf_frame(seq_id, src_b, src_s, resolver, (pos + i) as nat, entries.skip(off as int)[i]))
        =~= spec_leaf_run_frames(seq_id, src_b, src_s, resolver, pos, c, entries, off));
}

/// The slicer's output is accepted, with the input's root, under every domain that accepts its
/// input.
pub proof fn lemma_slice_accepts<R, Res: DigestResolver<R>>(
    proof: &PeakProof<R>,
    p: &PeakProof<R>,
    resolver: &Res,
    redact: bool,
)
    requires
        spec_input_walk_facts(proof),
        spec_output_facts(proof, p, resolver, redact,
            spec_feed_tracked(Seq::empty(), Seq::empty(), spec_input_fold(proof, resolver)).1),
    ensures
        forall|domain: Domain| #[trigger] spec_verify_resolved(domain, proof, resolved_digests(proof.entries@, resolver)) is Some
            ==> spec_verify_resolved(domain, p, resolved_digests(p.entries@, resolver))
                == spec_verify_resolved(domain, proof, resolved_digests(proof.entries@, resolver)),
{
    assert forall|domain: Domain| #[trigger] spec_verify_resolved(domain, proof, resolved_digests(proof.entries@, resolver)) is Some
        implies spec_verify_resolved(domain, p, resolved_digests(p.entries@, resolver))
            == spec_verify_resolved(domain, proof, resolved_digests(proof.entries@, resolver)) by {
        lemma_output_accepted(domain, proof, p, resolver, redact);
    }
}


/// A valid block inside another valid block is no higher.
pub proof fn lemma_subset_height(c: Block, b: Block)
    requires
        block_valid(c),
        block_valid(b),
        block_subset(c, b),
    ensures c.height <= b.height,
{
    if c.height > b.height {
        crate::block::pow2_strict_mono(b.height as nat, c.height as nat);
    }
}

/// Under covering seeds, every revealed block of a well-formed proof derives from them.
pub proof fn lemma_wf_derivable<R>(proof: &PeakProof<R>)
    requires
        crate::slice::spec_slice_well_formed(proof),
        proof.seed_mode != SeedMode::Revealed,
    ensures
        ({
            let src = crate::slice::spec_seed_sources(proof);
            let rb = spec_revealed_blocks(0, proof.first_hidden, proof.run_lengths@);
            &&& src.0.len() <= src.1.len()
            &&& forall|j: int| 0 <= j < rb.len()
                ==> spec_derive_from_cover(proof.seq_id, src.0, src.1, #[trigger] rb[j]) is Some
        }),
{
    let n = spec_leaf_span(proof.height, proof.unwritten);
    let src = crate::slice::spec_seed_sources(proof);
    let rb = spec_revealed_blocks(0, proof.first_hidden, proof.run_lengths@);
    pow2_64_eq();
    crate::block::pow2_mono(proof.height as nat, 63);
    crate::block::pow2_strict_mono(63, 64);
    lemma_revealed_blocks_sorted(0, proof.first_hidden, proof.run_lengths@);
    if proof.seed_mode == SeedMode::LooseStep {
        crate::block::pow2_u64_shift(63);
        crate::block::spec_step_block_valid(n as u64);
        assert(src.0[0] == crate::block::spec_step_block(n));
    }
    assert forall|j: int| 0 <= j < rb.len()
        implies spec_derive_from_cover(proof.seq_id, src.0, src.1, #[trigger] rb[j]) is Some by {
        if proof.seed_mode == SeedMode::Prefix {
            lemma_cover_contains(0, n, rb[j]);
            let k = choose|k: int| 0 <= k < spec_cover(0, n).len()
                && rb[j].height <= (#[trigger] spec_cover(0, n)[k]).height && block_subset(rb[j], spec_cover(0, n)[k]);
            lemma_derive_some_if_contained(proof.seq_id, src.0, src.1, rb[j], k);
        } else {
            lemma_subset_height(rb[j], src.0[0]);
            lemma_derive_some_if_contained(proof.seq_id, src.0, src.1, rb[j], 0);
        }
    }
}

/// What remains of the slicer's walk over `proof` from run `k` at leaf `pos` (run `k` hidden iff
/// `is_hidden`), after consuming `hi` hashes, `si` seeds and `ei` entries, is well formed: the
/// remaining runs are positive and end at the span, the remaining hashes, entries and (under
/// `Revealed`) seeds are exactly what they consume, and under covering seeds every remaining
/// revealed block is derivable (opaque, to keep the slicer's loop small).
#[verifier::opaque]
pub open spec fn spec_walk_ready<R>(proof: &PeakProof<R>, pos: nat, is_hidden: bool, k: int, hi: nat, si: nat, ei: nat) -> bool {
    let runs = proof.run_lengths@.skip(k);
    let src = crate::slice::spec_seed_sources(proof);
    let rb = spec_revealed_blocks(pos, is_hidden, runs);
    &&& 0 <= k <= proof.run_lengths@.len()
    &&& spec_tree_bounds(proof.height, proof.unwritten)
    &&& (forall|i: int| 0 <= i < runs.len() ==> runs[i] >= 1)
    &&& pos + spec_sum_runs(runs) == spec_leaf_span(proof.height, proof.unwritten)
    &&& hi + spec_revealed_blocks(pos, !is_hidden, runs).len() == proof.hashes@.len()
    &&& ei + spec_revealed_total(is_hidden, runs) == proof.entries@.len()
    &&& (proof.seed_mode == SeedMode::Revealed ==> si + rb.len() == proof.seeds@.len())
    &&& (proof.seed_mode != SeedMode::Revealed ==> forall|j: int| 0 <= j < rb.len()
        ==> spec_derive_from_cover(proof.seq_id, src.0, src.1, #[trigger] rb[j]) is Some)
}

/// A well-formed proof is ready to walk from its start.
pub proof fn lemma_walk_ready_init<R>(proof: &PeakProof<R>)
    requires crate::slice::spec_slice_well_formed(proof),
    ensures spec_walk_ready(proof, 0, proof.first_hidden, 0, 0, 0, 0),
{
    reveal(spec_walk_ready);
    assert(proof.run_lengths@.skip(0) =~= proof.run_lengths@);
    if proof.seed_mode != SeedMode::Revealed {
        lemma_wf_derivable(proof);
    }
}

/// The next run of a walk that is ready fits: it is positive and within the span, and its hashes,
/// entries, and seeds or seed derivations are available.
pub proof fn lemma_walk_ready_run<R>(proof: &PeakProof<R>, pos: nat, is_hidden: bool, k: int, hi: nat, si: nat, ei: nat)
    requires
        spec_walk_ready(proof, pos, is_hidden, k, hi, si, ei),
        k < proof.run_lengths@.len(),
    ensures
        ({
            let c = proof.run_lengths@[k];
            let cv = spec_cover(pos, c as nat);
            let src = crate::slice::spec_seed_sources(proof);
            &&& c >= 1
            &&& pos + c <= spec_leaf_span(proof.height, proof.unwritten)
            &&& (is_hidden ==> hi + cv.len() <= proof.hashes@.len())
            &&& (!is_hidden ==> ei + c <= proof.entries@.len())
            &&& (!is_hidden && proof.seed_mode == SeedMode::Revealed ==> si + cv.len() <= proof.seeds@.len())
            &&& (!is_hidden && proof.seed_mode != SeedMode::Revealed ==> forall|j: int| 0 <= j < cv.len()
                ==> spec_derive_from_cover(proof.seq_id, src.0, src.1, #[trigger] cv[j]) is Some)
        }),
{
    reveal(spec_walk_ready);
    let runs = proof.run_lengths@;
    let rs = runs.skip(k);
    let c = runs[k];
    let cv = spec_cover(pos, c as nat);
    assert(rs[0] == c);
    lemma_revealed_blocks_unfold(pos, is_hidden, runs, k);
    lemma_revealed_blocks_unfold(pos, !is_hidden, runs, k);
    assert(!!is_hidden == is_hidden);
    let rb = spec_revealed_blocks(pos, is_hidden, rs);
    if !is_hidden {
        assert forall|j: int| 0 <= j < cv.len() implies #[trigger] cv[j] == rb[j] by {}
    }
}

/// After the next run, the walk is ready from the run after it.
pub proof fn lemma_walk_ready_next<R>(
    proof: &PeakProof<R>,
    pos: nat,
    is_hidden: bool,
    k: int,
    hi: nat,
    si: nat,
    ei: nat,
    hi2: nat,
    si2: nat,
    ei2: nat,
)
    requires
        spec_walk_ready(proof, pos, is_hidden, k, hi, si, ei),
        k < proof.run_lengths@.len(),
        hi2 == hi + (if is_hidden { spec_cover(pos, proof.run_lengths@[k] as nat).len() } else { 0 }),
        ei2 == ei + (if is_hidden { 0 } else { proof.run_lengths@[k] as nat }),
        proof.seed_mode == SeedMode::Revealed ==> si2 == si
            + (if is_hidden { 0 } else { spec_cover(pos, proof.run_lengths@[k] as nat).len() }),
    ensures
        spec_walk_ready(proof, pos + proof.run_lengths@[k] as nat, !is_hidden, k + 1, hi2, si2, ei2),
{
    reveal(spec_walk_ready);
    let runs = proof.run_lengths@;
    let rs = runs.skip(k);
    let c = runs[k];
    assert(rs[0] == c);
    assert(rs.skip(1) =~= runs.skip(k + 1));
    lemma_revealed_blocks_unfold(pos, is_hidden, runs, k);
    lemma_revealed_blocks_unfold(pos, !is_hidden, runs, k);
    assert(!!is_hidden == is_hidden);
    let rb = spec_revealed_blocks(pos, is_hidden, rs);
    let rb2 = spec_revealed_blocks(pos + c as nat, !is_hidden, runs.skip(k + 1));
    let head: Seq<Block> = if is_hidden { Seq::empty() } else { spec_cover(pos, c as nat) };
    assert(rb == head + rb2);
    let rs1 = runs.skip(k + 1);
    assert forall|i: int| 0 <= i < rs1.len() implies #[trigger] rs1[i] >= 1 by {
        assert(rs1[i] == rs[i + 1]);
    }
    if proof.seed_mode != SeedMode::Revealed {
        let src = crate::slice::spec_seed_sources(proof);
        assert forall|j: int| 0 <= j < rb2.len()
            implies spec_derive_from_cover(proof.seq_id, src.0, src.1, #[trigger] rb2[j]) is Some by {
            assert(rb2[j] == rb[head.len() + j]);
        }
    }
}

/// A walk that is ready past its last run has consumed everything.
pub proof fn lemma_walk_ready_end<R>(proof: &PeakProof<R>, pos: nat, is_hidden: bool, k: int, hi: nat, si: nat, ei: nat)
    requires
        spec_walk_ready(proof, pos, is_hidden, k, hi, si, ei),
        k == proof.run_lengths@.len(),
    ensures
        pos == spec_leaf_span(proof.height, proof.unwritten),
        hi == proof.hashes@.len(),
        ei == proof.entries@.len(),
        proof.seed_mode == SeedMode::Revealed ==> si == proof.seeds@.len(),
{
    reveal(spec_walk_ready);
    assert(proof.run_lengths@.skip(k).len() == 0);
}

/// Leaf `l` is the block of some frame of `fold`.
pub open spec fn spec_fold_leaf(fold: Seq<(Block, NodeHash)>, l: int) -> bool {
    exists|j: int| 0 <= j < fold.len() && (#[trigger] fold[j]).0 == Block { height: 0, start: l as u64 }
}

/// A block of `cover(a, c)` is above a tiling `fold` of `[0, total)` (every frame of `fold` that
/// meets it lies inside it) when no frame of height above 0 contains the leaves just outside
/// `[a, a + c)` and no frame crosses `out_total`.
proof fn lemma_cover_block_above(fold: Seq<(Block, NodeHash)>, total: nat, out_total: nat, a: nat, c: nat, k: int)
    requires
        valid_tiling(0, total, spec_frame_blocks(fold)),
        total <= pow2(63),
        out_total <= total,
        forall|i: int| 0 <= i < fold.len() ==> block_end_excl((#[trigger] fold[i]).0) <= out_total
            || out_total <= fold[i].0.start as nat,
        a + c <= out_total,
        0 <= k < spec_cover(a, c).len(),
        a > 0 ==> spec_fold_leaf(fold, a - 1),
        a + c < out_total ==> spec_fold_leaf(fold, (a + c) as int),
    ensures spec_above(fold, total, spec_cover(a, c)[k]),
{
    let fb = spec_frame_blocks(fold);
    let cv = spec_cover(a, c);
    let bk = cv[k];
    pow2_64_eq();
    crate::block::pow2_strict_mono(63, 64);
    spec_cover_valid_tiling(a as u64, c as u64);
    crate::block::verus_proofs::valid_tiling_sorted(a, c, cv);
    crate::block::verus_proofs::valid_tiling_sorted(0, total, fb);
    assert(pow2(0) == 1);
    assert forall|i: int| 0 <= i < fold.len() && spec_meets((#[trigger] fold[i]).0, bk)
        implies block_subset(fold[i].0, bk) by {
        let f = fold[i].0;
        assert(fb[i] == f);
        pow2_pos(f.height as nat);
        if f.height != 0 {
            if (f.start as nat) < a {
                let j = choose|j: int| 0 <= j < fold.len() && (#[trigger] fold[j]).0 == Block { height: 0, start: (a - 1) as u64 };
                assert(fb[j] == fold[j].0);
                if j < i {
                    assert(block_end_excl(fb[j]) <= fb[i].start as nat);
                } else if j > i {
                    assert(block_end_excl(fb[i]) <= fb[j].start as nat);
                }
                assert(false);
            } else if block_end_excl(f) > a + c {
                let j = choose|j: int| 0 <= j < fold.len() && (#[trigger] fold[j]).0 == Block { height: 0, start: (a + c) as u64 };
                assert(fb[j] == fold[j].0);
                if j < i {
                    assert(block_end_excl(fb[j]) <= fb[i].start as nat);
                } else if j > i {
                    assert(block_end_excl(fb[i]) <= fb[j].start as nat);
                }
                assert(false);
            } else {
                lemma_cover_contains(a, c, f);
                let j = choose|j: int| 0 <= j < cv.len()
                    && f.height <= (#[trigger] cv[j]).height && block_subset(f, cv[j]);
                if j < k {
                    assert(block_end_excl(cv[j]) <= cv[k].start as nat);
                } else if j > k {
                    assert(block_end_excl(cv[k]) <= cv[j].start as nat);
                }
            }
        }
    }
}

/// The blocks of the covers of the hidden runs laid out from `pos` are above a tiling `fold` of
/// `[0, total)` when every leaf they reveal is a frame of `fold`, no frame crosses `out_total`
/// (where the runs end), and, if the first run is hidden, the leaf before `pos` is a frame of
/// `fold`.
proof fn lemma_hidden_blocks_above<R>(
    fold: Seq<(Block, NodeHash)>,
    total: nat,
    out_total: nat,
    pos: nat,
    h: bool,
    runs: Seq<u64>,
    entries: Seq<R>,
)
    requires
        valid_tiling(0, total, spec_frame_blocks(fold)),
        total <= pow2(63),
        out_total <= total,
        forall|i: int| 0 <= i < fold.len() ==> block_end_excl((#[trigger] fold[i]).0) <= out_total
            || out_total <= fold[i].0.start as nat,
        pos + spec_sum_runs(runs) == out_total,
        forall|i: int| 0 <= i < runs.len() ==> runs[i] >= 1,
        forall|l: int| #[trigger] spec_reveals_leaf(spec_revealed_pairs(pos, h, runs, entries), l)
            ==> spec_fold_leaf(fold, l),
        h && pos > 0 ==> spec_fold_leaf(fold, pos - 1),
    ensures
        forall|i: int| 0 <= i < spec_hidden_run_blocks(pos, h, runs).len()
            ==> spec_above(fold, total, #[trigger] spec_hidden_run_blocks(pos, h, runs)[i]),
    decreases runs.len(),
{
    if runs.len() > 0 {
        let c = runs[0] as nat;
        let tail = runs.skip(1);
        let pairs = spec_revealed_pairs(pos, h, runs, entries);
        let hb = spec_hidden_run_blocks(pos, h, runs);
        let hb_t = spec_hidden_run_blocks(pos + c, !h, tail);
        pow2_64_eq();
        crate::block::pow2_strict_mono(63, 64);
        assert(!!h == h);
        assert forall|i: int| 0 <= i < tail.len() implies #[trigger] tail[i] >= 1 by {
            assert(tail[i] == runs[i + 1]);
        }
        if h {
            let cv = spec_cover(pos, c);
            assert(hb == cv + hb_t);
            let tp = spec_revealed_pairs(pos + c, false, tail, entries);
            assert(pairs == tp);
            if pos + c < out_total {
                if tail.len() == 0 {
                    assert(spec_sum_runs(tail) == 0);
                }
                assert(tail[0] >= 1);
                let c2 = tail[0] as nat;
                let hp2 = Seq::new(c2, |i: int| ((pos + c + i) as u64, entries[i]));
                let tp2 = spec_revealed_pairs(pos + c + c2, true, tail.skip(1), entries.skip(c2 as int));
                assert(tp == hp2 + tp2);
                assert(tp[0] == hp2[0]);
                assert(tp[0].0 as int == pos + c);
                assert(spec_reveals_leaf(pairs, (pos + c) as int));
            }
            assert forall|j: int| 0 <= j < cv.len() implies spec_above(fold, total, #[trigger] cv[j]) by {
                lemma_cover_block_above(fold, total, out_total, pos, c, j);
            }
            lemma_hidden_blocks_above(fold, total, out_total, pos + c, false, tail, entries);
            assert forall|i: int| 0 <= i < hb.len() implies spec_above(fold, total, #[trigger] hb[i]) by {
                if i < cv.len() {
                    assert(hb[i] == cv[i]);
                } else {
                    assert(hb[i] == hb_t[i - cv.len()]);
                }
            }
        } else {
            let es = entries.skip(c as int);
            let tp = spec_revealed_pairs(pos + c, true, tail, es);
            let hp = Seq::new(c, |i: int| ((pos + i) as u64, entries[i]));
            assert(pairs == hp + tp);
            assert(hb == hb_t);
            assert forall|l: int| #[trigger] spec_reveals_leaf(tp, l) implies spec_fold_leaf(fold, l) by {
                let j = choose|j: int| 0 <= j < tp.len() && tp[j].0 as int == l;
                assert(pairs[c + j] == tp[j]);
                assert(spec_reveals_leaf(pairs, l));
            }
            assert(pairs[c - 1].0 as int == pos + c - 1);
            assert(spec_reveals_leaf(pairs, pos + c - 1));
            lemma_hidden_blocks_above(fold, total, out_total, pos + c, true, tail, es);
        }
    }
}

/// The leaf indices of the revealed pairs of runs laid out from `pos` lie in `[pos, pos + sum)`,
/// past the first run when it is hidden.
proof fn lemma_pairs_range<R>(pos: nat, h: bool, runs: Seq<u64>, entries: Seq<R>)
    requires pos + spec_sum_runs(runs) < pow2(64),
    ensures
        forall|j: int| 0 <= j < spec_revealed_pairs(pos, h, runs, entries).len() ==> {
            &&& pos + (if h && runs.len() > 0 { runs[0] as nat } else { 0 })
                <= (#[trigger] spec_revealed_pairs(pos, h, runs, entries)[j]).0 as nat
            &&& (spec_revealed_pairs(pos, h, runs, entries)[j].0 as nat) < pos + spec_sum_runs(runs)
        },
    decreases runs.len(),
{
    if runs.len() > 0 {
        let c = runs[0] as nat;
        let tail = runs.skip(1);
        let pairs = spec_revealed_pairs(pos, h, runs, entries);
        pow2_64_eq();
        if h {
            lemma_pairs_range(pos + c, !h, tail, entries);
            assert(pairs == spec_revealed_pairs(pos + c, !h, tail, entries));
        } else {
            let es = entries.skip(c as int);
            lemma_pairs_range(pos + c, !h, tail, es);
            let tp = spec_revealed_pairs(pos + c, !h, tail, es);
            let hp = Seq::new(c, |i: int| ((pos + i) as u64, entries[i]));
            assert(pairs == hp + tp);
            assert forall|j: int| 0 <= j < pairs.len() implies {
                &&& pos <= (#[trigger] pairs[j]).0 as nat
                &&& (pairs[j].0 as nat) < pos + spec_sum_runs(runs)
            } by {
                if j >= c {
                    assert(pairs[j] == tp[j - c]);
                } else {
                    assert(pairs[j] == hp[j]);
                }
            }
        }
    }
}

/// A valid block whose leaves are all revealed lies inside a block of the covers of the revealed
/// runs that is at least as high.
proof fn lemma_revealed_within<R>(pos: nat, h: bool, runs: Seq<u64>, entries: Seq<R>, b: Block)
    requires
        block_valid(b),
        pos + spec_sum_runs(runs) < pow2(64),
        forall|i: int| 0 <= i < runs.len() ==> runs[i] >= 1,
        forall|l: int| (b.start as nat) <= l < block_end_excl(b)
            ==> #[trigger] spec_reveals_leaf(spec_revealed_pairs(pos, h, runs, entries), l),
    ensures
        exists|j: int| 0 <= j < spec_revealed_blocks(pos, h, runs).len()
            && b.height <= (#[trigger] spec_revealed_blocks(pos, h, runs)[j]).height
            && block_subset(b, spec_revealed_blocks(pos, h, runs)[j]),
    decreases runs.len(),
{
    pow2_pos(b.height as nat);
    pow2_64_eq();
    let pairs = spec_revealed_pairs(pos, h, runs, entries);
    let rb = spec_revealed_blocks(pos, h, runs);
    assert(spec_reveals_leaf(pairs, b.start as int));
    if runs.len() == 0 {
        assert(pairs.len() == 0);
        assert(false);
    } else {
        let c = runs[0] as nat;
        let tail = runs.skip(1);
        assert forall|i: int| 0 <= i < tail.len() implies #[trigger] tail[i] >= 1 by {
            assert(tail[i] == runs[i + 1]);
        }
        lemma_pairs_range(pos, h, runs, entries);
        if h {
            assert(pairs == spec_revealed_pairs(pos + c, false, tail, entries));
            assert(rb == spec_revealed_blocks(pos + c, false, tail));
            lemma_revealed_within(pos + c, false, tail, entries, b);
        } else {
            let es = entries.skip(c as int);
            let tp = spec_revealed_pairs(pos + c, true, tail, es);
            let hp = Seq::new(c, |i: int| ((pos + i) as u64, entries[i]));
            let cv = spec_cover(pos, c);
            let rb_t = spec_revealed_blocks(pos + c, true, tail);
            assert(pairs == hp + tp);
            assert(rb == cv + rb_t);
            lemma_pairs_range(pos + c, true, tail, es);
            if (b.start as nat) < pos + c {
                if block_end_excl(b) > pos + c {
                    assert(spec_reveals_leaf(pairs, (pos + c) as int));
                    let j = choose|j: int| 0 <= j < pairs.len() && pairs[j].0 as int == pos + c;
                    if j >= c {
                        assert(pairs[j] == tp[j - c]);
                    }
                    assert(false);
                }
                let j0 = choose|j: int| 0 <= j < pairs.len() && pairs[j].0 as int == b.start as int;
                lemma_cover_contains(pos, c, b);
                let k = choose|k: int| 0 <= k < cv.len()
                    && b.height <= (#[trigger] cv[k]).height && block_subset(b, cv[k]);
                assert(rb[k] == cv[k]);
            } else {
                assert forall|l: int| (b.start as nat) <= l < block_end_excl(b)
                    implies #[trigger] spec_reveals_leaf(tp, l) by {
                    assert(spec_reveals_leaf(pairs, l));
                    let j = choose|j: int| 0 <= j < pairs.len() && pairs[j].0 as int == l;
                    assert(j >= c);
                    assert(pairs[j] == tp[j - c]);
                }
                lemma_revealed_within(pos + c, true, tail, es, b);
                let k = choose|k: int| 0 <= k < rb_t.len()
                    && b.height <= (#[trigger] rb_t[k]).height && block_subset(b, rb_t[k]);
                assert(rb[cv.len() + k] == rb_t[k]);
            }
        }
    }
}

/// The slicer's fold of a well-formed `proof` tiles `[0, 2^height)`, and no frame crosses the
/// span `n`.
proof fn lemma_input_fold_tiling<R, Res: DigestResolver<R>>(proof: &PeakProof<R>, resolver: &Res)
    requires crate::slice::spec_slice_well_formed(proof),
    ensures
        ({
            let fold = spec_input_fold(proof, resolver);
            let n = spec_leaf_span(proof.height, proof.unwritten);
            &&& proof.height <= 63
            &&& pow2(proof.height as nat) <= pow2(63)
            &&& valid_tiling(0, pow2(proof.height as nat), spec_frame_blocks(fold))
            &&& forall|i: int| 0 <= i < fold.len() ==> block_end_excl((#[trigger] fold[i]).0) <= n
                || n <= fold[i].0.start as nat
        }),
{
    let n = spec_leaf_span(proof.height, proof.unwritten);
    let fold = spec_input_fold(proof, resolver);
    let src = crate::slice::spec_seed_sources(proof);
    pow2_64_eq();
    crate::block::pow2_mono(proof.height as nat, 63);
    crate::block::pow2_strict_mono(63, 64);
    let pf = spec_slice_fold(proof.seq_id, src.0, src.1, resolver, 0, proof.first_hidden, proof.run_lengths@,
        proof.hashes@, proof.entries@);
    let uwf = spec_unwritten_frames(proof.pad, spec_cover(n, proof.unwritten as nat));
    assert(fold == pf + uwf);
    lemma_slice_fold_tiling(proof.seq_id, src.0, src.1, resolver, 0, proof.first_hidden, proof.run_lengths@,
        proof.hashes@, proof.entries@);
    lemma_unwritten_frames(proof.pad, n, proof.unwritten as nat);
    lemma_proj_add(pf, uwf);
    crate::block::verus_proofs::valid_tiling_concat(0, n, proof.unwritten as nat, spec_frame_blocks(pf), spec_frame_blocks(uwf));
    crate::block::verus_proofs::valid_tiling_sorted(0, n, spec_frame_blocks(pf));
    crate::block::verus_proofs::valid_tiling_sorted(n, proof.unwritten as nat, spec_frame_blocks(uwf));
    assert forall|i: int| 0 <= i < fold.len() implies block_end_excl((#[trigger] fold[i]).0) <= n
        || n <= fold[i].0.start as nat by {
        if i < pf.len() {
            assert(fold[i] == pf[i]);
            assert(spec_frame_blocks(pf)[i] == pf[i].0);
        } else {
            assert(fold[i] == uwf[i - pf.len()]);
            assert(spec_frame_blocks(uwf)[i - pf.len()] == uwf[i - pf.len()].0);
        }
    }
}

/// Every leaf that output runs revealing `proof`'s revealed pairs filtered by `keep` reveal is
/// revealed by `proof` and is a frame of the slicer's fold of `proof`.
proof fn lemma_output_leaves<R, Res: DigestResolver<R>, K: crate::slice::KeepPredicate<R>>(
    proof: &PeakProof<R>,
    resolver: &Res,
    keep: &K,
    fh: bool,
    runs: Seq<u64>,
    entries: Seq<R>,
)
    requires
        crate::slice::spec_slice_well_formed(proof),
        spec_revealed_pairs(0, fh, runs, entries)
            == crate::spec::spec_proof_revealed_pairs(proof).filter(crate::slice::spec_keep_pair(keep)),
    ensures
        forall|l: int| #[trigger] spec_reveals_leaf(spec_revealed_pairs(0, fh, runs, entries), l) ==> {
            &&& spec_reveals_leaf(crate::spec::spec_proof_revealed_pairs(proof), l)
            &&& spec_fold_leaf(spec_input_fold(proof, resolver), l)
        },
{
    let n = spec_leaf_span(proof.height, proof.unwritten);
    let fold = spec_input_fold(proof, resolver);
    let src = crate::slice::spec_seed_sources(proof);
    let in_pairs = crate::spec::spec_proof_revealed_pairs(proof);
    let out_pairs = spec_revealed_pairs(0, fh, runs, entries);
    let pf = spec_slice_fold(proof.seq_id, src.0, src.1, resolver, 0, proof.first_hidden, proof.run_lengths@,
        proof.hashes@, proof.entries@);
    let uwf = spec_unwritten_frames(proof.pad, spec_cover(n, proof.unwritten as nat));
    assert(fold == pf + uwf);
    pow2_64_eq();
    crate::block::pow2_mono(proof.height as nat, 63);
    crate::block::pow2_strict_mono(63, 64);
    lemma_filter_elems(in_pairs, crate::slice::spec_keep_pair(keep));
    lemma_pairs_in_slice_fold(proof.seq_id, src.0, src.1, resolver, 0, proof.first_hidden, proof.run_lengths@,
        proof.hashes@, proof.entries@);
    assert forall|l: int| #[trigger] spec_reveals_leaf(out_pairs, l) implies {
        &&& spec_reveals_leaf(in_pairs, l)
        &&& spec_fold_leaf(fold, l)
    } by {
        let j = choose|j: int| 0 <= j < out_pairs.len() && out_pairs[j].0 as int == l;
        assert(in_pairs.contains(out_pairs[j]));
        let k = choose|k: int| 0 <= k < in_pairs.len() && in_pairs[k] == out_pairs[j];
        let fr = spec_leaf_frame(proof.seq_id, src.0, src.1, resolver, in_pairs[k].0 as nat, in_pairs[k].1);
        assert(pf.contains(fr));
        let i = choose|i: int| 0 <= i < pf.len() && pf[i] == fr;
        assert(fold[i] == pf[i]);
    }
}

/// For output runs as in `lemma_emit_ready`, every block of the covers of their revealed runs
/// derives from `proof`'s sorted seed sources.
proof fn lemma_output_seeds_derivable<R, Res: DigestResolver<R>, K: crate::slice::KeepPredicate<R>>(
    proof: &PeakProof<R>,
    resolver: &Res,
    keep: &K,
    fh: bool,
    runs: Seq<u64>,
    entries: Seq<R>,
)
    requires
        crate::slice::spec_slice_well_formed(proof),
        spec_sum_runs(runs) <= pow2(proof.height as nat),
        spec_revealed_pairs(0, fh, runs, entries)
            == crate::spec::spec_proof_revealed_pairs(proof).filter(crate::slice::spec_keep_pair(keep)),
    ensures
        ({
            let src = crate::slice::spec_seed_sources(proof);
            &&& spec_blocks_sorted(src.0)
            &&& forall|i: int| 0 <= i < spec_revealed_blocks(0, fh, runs).len() ==> spec_derive_from_cover(
                proof.seq_id, src.0, src.1, #[trigger] spec_revealed_blocks(0, fh, runs)[i]) is Some
        }),
{
    let src = crate::slice::spec_seed_sources(proof);
    let in_pairs = crate::spec::spec_proof_revealed_pairs(proof);
    let rb = spec_revealed_blocks(0, fh, runs);
    let rb_in = spec_revealed_blocks(0, proof.first_hidden, proof.run_lengths@);
    pow2_64_eq();
    crate::block::pow2_mono(proof.height as nat, 63);
    crate::block::pow2_strict_mono(63, 64);
    lemma_seed_sources_sorted(proof);
    lemma_output_leaves(proof, resolver, keep, fh, runs, entries);
    if proof.seed_mode != SeedMode::Revealed {
        lemma_wf_derivable(proof);
    }
    lemma_revealed_blocks_sorted(0, proof.first_hidden, proof.run_lengths@);
    assert forall|i: int| 0 <= i < rb.len()
        implies spec_derive_from_cover(proof.seq_id, src.0, src.1, #[trigger] rb[i]) is Some by {
        let b = rb[i];
        lemma_revealed_blocks_sorted(0, fh, runs);
        assert forall|l: int| (b.start as nat) <= l < block_end_excl(b)
            implies #[trigger] spec_reveals_leaf(in_pairs, l) by {
            lemma_revealed_blocks_revealed(0, fh, runs, entries, i, l);
        }
        lemma_revealed_within(0, proof.first_hidden, proof.run_lengths@, proof.entries@, b);
        let jj = choose|j: int| 0 <= j < rb_in.len()
            && b.height <= (#[trigger] rb_in[j]).height && block_subset(b, rb_in[j]);
        if proof.seed_mode == SeedMode::Revealed {
            lemma_derive_some_if_contained(proof.seq_id, src.0, src.1, b, jj);
        } else {
            let c = rb_in[jj];
            lemma_derive_some_subset(proof.seq_id, src.0, src.1, c);
            let kk = choose|k: int| 0 <= k < src.0.len() && block_subset(c, #[trigger] src.0[k]);
            lemma_subset_height(c, src.0[kk]);
            lemma_derive_some_if_contained(proof.seq_id, src.0, src.1, b, kk);
        }
    }
}

/// What `emit_outputs` needs to succeed, for output runs `runs` (first hidden iff `fh`) with
/// entries `entries` that reveal `proof`'s revealed pairs filtered by `keep` and end at the
/// output's span: every block of the covers of the output's hidden runs is recorded by the
/// slicer's fold of `proof`, and (for a redaction) every block of the covers of its revealed runs
/// derives from `proof`'s sorted seed sources.
pub proof fn lemma_emit_ready<R, Res: DigestResolver<R>, K: crate::slice::KeepPredicate<R>>(
    proof: &PeakProof<R>,
    resolver: &Res,
    keep: &K,
    redact: bool,
    fh: bool,
    runs: Seq<u64>,
    entries: Seq<R>,
)
    requires
        crate::slice::spec_slice_well_formed(proof),
        spec_sum_runs(runs) == (if redact { pow2(proof.height as nat) } else {
            spec_leaf_span(proof.height, proof.unwritten) }),
        forall|i: int| 0 <= i < runs.len() ==> runs[i] >= 1,
        spec_revealed_pairs(0, fh, runs, entries)
            == crate::spec::spec_proof_revealed_pairs(proof).filter(crate::slice::spec_keep_pair(keep)),
    ensures
        forall|i: int| 0 <= i < spec_hidden_run_blocks(0, fh, runs).len() ==> spec_has_block(
            spec_feed_tracked(Seq::empty(), Seq::empty(), spec_input_fold(proof, resolver)).1,
            #[trigger] spec_hidden_run_blocks(0, fh, runs)[i]),
        redact ==> ({
            let src = crate::slice::spec_seed_sources(proof);
            &&& spec_blocks_sorted(src.0)
            &&& forall|i: int| 0 <= i < spec_revealed_blocks(0, fh, runs).len() ==> spec_derive_from_cover(
                proof.seq_id, src.0, src.1, #[trigger] spec_revealed_blocks(0, fh, runs)[i]) is Some
        }),
{
    let n = spec_leaf_span(proof.height, proof.unwritten);
    let hh = proof.height as nat;
    let total = pow2(hh);
    let fold = spec_input_fold(proof, resolver);
    lemma_input_fold_tiling(proof, resolver);
    lemma_records_all(fold, hh);
    lemma_output_leaves(proof, resolver, keep, fh, runs, entries);
    let out_total = if redact { total } else { n };
    crate::block::verus_proofs::valid_tiling_sorted(0, total, spec_frame_blocks(fold));
    assert forall|i: int| 0 <= i < fold.len() implies block_end_excl((#[trigger] fold[i]).0) <= out_total
        || out_total <= fold[i].0.start as nat by {
        assert(spec_frame_blocks(fold)[i] == fold[i].0);
    }
    lemma_hidden_blocks_above(fold, total, out_total, 0, fh, runs, entries);
    if redact {
        lemma_output_seeds_derivable(proof, resolver, keep, fh, runs, entries);
    }
}

/// The seeds a successful §5 block-salt stream consumes: under covering seeds none, and every
/// block derives from them; otherwise one per block.
proof fn lemma_block_salts_counts(
    seq_id: SequenceId,
    cov: Option<(Seq<Block>, Seq<Seed>)>,
    bs: Seq<Block>,
    seeds: Seq<Seed>,
)
    requires spec_block_salts_for_cover(seq_id, cov, bs, seeds) is Some,
    ensures
        match cov {
            Some((cb, cs)) => {
                &&& spec_block_salts_for_cover(seq_id, cov, bs, seeds)->Some_0.1 == seeds
                &&& forall|j: int| 0 <= j < bs.len() ==> spec_derive_from_cover(seq_id, cb, cs, #[trigger] bs[j]) is Some
            },
            None => {
                &&& bs.len() <= seeds.len()
                &&& spec_block_salts_for_cover(seq_id, cov, bs, seeds)->Some_0.1 == seeds.skip(bs.len() as int)
            },
        },
    decreases bs.len(),
{
    if bs.len() == 0 {
        assert(seeds.skip(0) =~= seeds);
    } else {
        let tb = bs.skip(1);
        match cov {
            Some((cb, cs)) => {
                lemma_block_salts_counts(seq_id, cov, tb, seeds);
                assert forall|j: int| 0 <= j < bs.len() implies spec_derive_from_cover(seq_id, cb, cs, #[trigger] bs[j]) is Some by {
                    if j > 0 {
                        assert(bs[j] == tb[j - 1]);
                    }
                }
            },
            None => {
                lemma_block_salts_counts(seq_id, cov, tb, seeds.skip(1));
                assert(seeds.skip(1).skip(tb.len() as int) =~= seeds.skip(bs.len() as int));
            },
        }
    }
}

/// What a successful §5 run parse consumes: one hash per block of the covers of the hidden runs,
/// and per block of the covers of the revealed runs one seed (without covering seeds) or a
/// derivation from the covering seeds.
proof fn lemma_parse_counts(
    seq_id: SequenceId,
    cov: Option<(Seq<Block>, Seq<Seed>)>,
    pos: nat,
    h: bool,
    runs: Seq<u64>,
    seeds: Seq<Seed>,
    hashes: Seq<NodeHash>,
    digests: Seq<Digest>,
)
    requires spec_parse_runs(seq_id, cov, pos, h, runs, seeds, hashes, digests) is Some,
    ensures
        ({
            let r = spec_parse_runs(seq_id, cov, pos, h, runs, seeds, hashes, digests)->Some_0;
            let hb = spec_revealed_blocks(pos, !h, runs);
            let rb = spec_revealed_blocks(pos, h, runs);
            &&& hb.len() <= hashes.len()
            &&& r.2 == hashes.skip(hb.len() as int)
            &&& match cov {
                Some((cb, cs)) => forall|j: int| 0 <= j < rb.len()
                    ==> spec_derive_from_cover(seq_id, cb, cs, #[trigger] rb[j]) is Some,
                None => rb.len() <= seeds.len() && r.1 == seeds.skip(rb.len() as int),
            }
        }),
    decreases runs.len(),
{
    if runs.len() == 0 {
        assert(seeds.skip(0) =~= seeds);
        assert(hashes.skip(0) =~= hashes);
    } else {
        let c = runs[0] as nat;
        let tail = runs.skip(1);
        let cv = spec_cover(pos, c);
        let hb = spec_revealed_blocks(pos, !h, runs);
        let rb = spec_revealed_blocks(pos, h, runs);
        let hb_t = spec_revealed_blocks(pos + c, h, tail);
        let rb_t = spec_revealed_blocks(pos + c, !h, tail);
        assert(!!h == h);
        if h {
            let hs = hashes.skip(cv.len() as int);
            lemma_parse_counts(seq_id, cov, pos + c, !h, tail, seeds, hs, digests);
            assert(hb == cv + hb_t);
            assert(rb == rb_t);
            assert(hs.skip(hb_t.len() as int) =~= hashes.skip(hb.len() as int));
        } else {
            lemma_block_salts_counts(seq_id, cov, cv, seeds);
            let rem = spec_block_salts_for_cover(seq_id, cov, cv, seeds)->Some_0.1;
            let ds = digests.skip(c as int);
            lemma_parse_counts(seq_id, cov, pos + c, !h, tail, rem, hashes, ds);
            assert(hb == hb_t);
            assert(rb == cv + rb_t);
            match cov {
                Some((cb, cs)) => {
                    assert forall|j: int| 0 <= j < rb.len()
                        implies spec_derive_from_cover(seq_id, cb, cs, #[trigger] rb[j]) is Some by {
                        if j < cv.len() {
                            assert(rb[j] == cv[j]);
                        } else {
                            assert(rb[j] == rb_t[j - cv.len()]);
                        }
                    }
                },
                None => {
                    assert(seeds.skip(cv.len() as int).skip(rb_t.len() as int) =~= seeds.skip(rb.len() as int));
                },
            }
        }
    }
}

/// If the specification accepts `proof` under some domain with its entries resolved by
/// `resolver`, every entry resolves and `proof` is well formed for the slicers.
pub proof fn lemma_accepted_well_formed<R, Res: DigestResolver<R>>(domain: Domain, proof: &PeakProof<R>, resolver: &Res)
    requires
        spec_verify_resolved(domain, proof, resolved_digests(proof.entries@, resolver)) is Some,
    ensures
        entries_resolve(proof.entries@, resolver),
        crate::slice::spec_slice_well_formed(proof),
{
    let ds = resolved_digest_seq(proof.entries@, resolver);
    let abs = abstract_peak_proof(proof, ds);
    assert(entries_resolve(proof.entries@, resolver));
    crate::verify::verus_proofs::lemma_accepted_parts(domain, abs);
    let cov = spec_covering_seeds(abs);
    let init_seeds: Seq<Seed> = match proof.seed_mode {
        SeedMode::Revealed => proof.seeds@,
        SeedMode::Prefix | SeedMode::LooseStep => Seq::empty(),
    };
    lemma_parse_counts(proof.seq_id, cov, 0, proof.first_hidden, proof.run_lengths@, init_seeds, proof.hashes@, ds);
    let n = spec_leaf_span(proof.height, proof.unwritten);
    let rb = spec_revealed_blocks(0, proof.first_hidden, proof.run_lengths@);
    if proof.seed_mode == SeedMode::LooseStep {
        let sb = seq![crate::block::spec_step_block(n)];
        assert forall|j: int| 0 <= j < rb.len()
            implies block_subset(#[trigger] rb[j], crate::block::spec_step_block(n)) by {
            lemma_derive_some_subset(proof.seq_id, sb, proof.seeds@, rb[j]);
            let k = choose|k: int| 0 <= k < sb.len() && block_subset(rb[j], #[trigger] sb[k]);
        }
    }
}

} // verus!
