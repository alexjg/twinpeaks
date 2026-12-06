//! Pure specifications and proofs for the §5 `push_and_merge` stack machine and §8.1 tracked recording.
use crate::block::{
    Block, block_end_excl, block_size, block_subset, block_valid, pow2, pow2_64_eq, pow2_divides,
    pow2_mod_add, pow2_mod_odd_multiple, pow2_mod_weaken, pow2_mono, pow2_pos, pow2_strict_mono,
    valid_tiling,
};
use crate::domain::spec_hash_node;
use crate::types::NodeHash;
use vstd::prelude::*;

verus! {

/// Pure specification of `push_and_merge` (§5): stack top is at `stack.last()`.
pub open spec fn spec_push_and_merge(
    stack: Seq<(u8, NodeHash)>,
    h: u8,
    x: NodeHash,
) -> Seq<(u8, NodeHash)>
    decreases stack.len(),
{
    if stack.len() == 0 {
        seq![(h, x)]
    } else {
        let top = stack.last();
        if top.0 == h && h < 63 {
            spec_push_and_merge(stack.drop_last(), (h + 1) as u8, spec_hash_node(top.1, x))
        } else {
            stack.push((h, x))
        }
    }
}

/// Feed a left-to-right sequence of `(height, hash)` blocks into `spec_push_and_merge`.
pub open spec fn spec_feed_blocks(
    stack: Seq<(u8, NodeHash)>,
    blocks: Seq<(u8, NodeHash)>,
) -> Seq<(u8, NodeHash)>
    decreases blocks.len(),
{
    if blocks.len() == 0 {
        stack
    } else {
        spec_feed_blocks(
            spec_push_and_merge(stack, blocks[0].0, blocks[0].1),
            blocks.skip(1),
        )
    }
}

/// Strictly decreasing heights from bottom (`index 0`) to top (`last`), bounded by `<= 63`.
pub open spec fn strict_height_stack(stack: Seq<(u8, NodeHash)>) -> bool {
    &&& forall|i: int| 0 <= i < stack.len() ==> stack[i].0 < 64
    &&& forall|i: int| 0 <= i < stack.len() - 1 ==> (#[trigger] stack[i]).0 > stack[i + 1].0
}

pub proof fn strict_height_stack_len_bound(stack: Seq<(u8, NodeHash)>)
    requires strict_height_stack(stack),
    ensures
        stack.len() <= 64,
        stack.len() > 0 ==> stack.len() <= (64 - stack.last().0) as nat,
    decreases stack.len(),
{
    if stack.len() <= 1 {
    } else {
        let prefix = stack.drop_last();
        strict_height_stack_len_bound(prefix);
        assert(prefix.last() == stack[stack.len() - 2]);
        assert(stack[stack.len() - 2].0 > stack[stack.len() - 1].0);
    }
}

pub proof fn spec_feed_blocks_append(
    stack: Seq<(u8, NodeHash)>,
    bs1: Seq<(u8, NodeHash)>,
    bs2: Seq<(u8, NodeHash)>,
)
    ensures
        spec_feed_blocks(stack, bs1 + bs2) == spec_feed_blocks(spec_feed_blocks(stack, bs1), bs2),
    decreases bs1.len(),
{
    if bs1.len() == 0 {
        assert(bs1 + bs2 =~= bs2);
    } else {
        let next = spec_push_and_merge(stack, bs1[0].0, bs1[0].1);
        assert((bs1 + bs2)[0] == bs1[0]);
        assert((bs1 + bs2).skip(1) =~= bs1.skip(1) + bs2);
        spec_feed_blocks_append(next, bs1.skip(1), bs2);
    }
}

/// Whether `push_and_merge` of a frame at height `h` onto `stack` succeeds: it fails when a merge
/// would exceed height 63 or the 64-frame capacity is full.
pub open spec fn spec_push_and_merge_ok(stack: Seq<(u8, NodeHash)>, h: u8) -> bool
    decreases stack.len(),
{
    if stack.len() == 0 {
        true
    } else if stack.last().0 == h {
        if h < 63 {
            spec_push_and_merge_ok(stack.drop_last(), (h + 1) as u8)
        } else {
            false
        }
    } else {
        stack.len() < 64
    }
}

/// Number of leaves spanned by the frames of a Merkle stack: the sum of `2^height`.
pub open spec fn stack_span(stack: Seq<(u8, NodeHash)>) -> nat
    decreases stack.len(),
{
    if stack.len() == 0 {
        0
    } else {
        stack_span(stack.drop_last()) + pow2(stack.last().0 as nat)
    }
}

/// A strictly decreasing stack spans a multiple of `2^h` for the height `h` of its top frame.
pub proof fn stack_span_aligned(stack: Seq<(u8, NodeHash)>)
    requires
        strict_height_stack(stack),
        stack.len() > 0,
    ensures
        stack_span(stack) % pow2(stack.last().0 as nat) == 0,
    decreases stack.len(),
{
    let rest = stack.drop_last();
    let h = stack.last().0 as nat;
    pow2_pos(h);
    if rest.len() == 0 {
        assert(stack_span(rest) == 0);
        assert(pow2(h) % pow2(h) == 0) by (nonlinear_arith) requires pow2(h) >= 1;
    } else {
        assert(stack[stack.len() - 2].0 > stack[stack.len() - 1].0);
        assert(rest.last() == stack[stack.len() - 2]);
        stack_span_aligned(rest);
        pow2_mod_weaken(stack_span(rest), rest.last().0 as nat, h);
        assert(pow2(h) % pow2(h) == 0) by (nonlinear_arith) requires pow2(h) >= 1;
        pow2_mod_add(stack_span(rest), pow2(h), h);
    }
}

/// A strictly decreasing stack below frames of height `> k` spans a multiple of `2^(k + 1)`.
proof fn stack_span_below_aligned(rest: Seq<(u8, NodeHash)>, k: nat)
    requires
        strict_height_stack(rest),
        rest.len() > 0 ==> rest.last().0 as nat > k,
    ensures
        stack_span(rest) % pow2(k + 1) == 0,
{
    pow2_pos(k + 1);
    if rest.len() == 0 {
        assert(0nat % pow2(k + 1) == 0);
    } else {
        stack_span_aligned(rest);
        pow2_mod_weaken(stack_span(rest), rest.last().0 as nat, k + 1);
    }
}

/// Pushing a frame of height `h` onto a strictly decreasing stack whose span is a multiple of
/// `2^h` (an aligned block placed right after the stack's span) succeeds and leaves a strictly
/// decreasing stack spanning `2^h` more leaves.
pub proof fn lemma_push_aligned(stack: Seq<(u8, NodeHash)>, h: u8, x: NodeHash)
    requires
        strict_height_stack(stack),
        h < 64,
        stack_span(stack) % pow2(h as nat) == 0,
        stack_span(stack) + pow2(h as nat) <= pow2(63),
    ensures
        spec_push_and_merge_ok(stack, h),
        strict_height_stack(spec_push_and_merge(stack, h, x)),
        stack_span(spec_push_and_merge(stack, h, x)) == stack_span(stack) + pow2(h as nat),
    decreases stack.len(),
{
    pow2_pos(h as nat);
    if stack.len() == 0 {
        let out = seq![(h, x)];
        assert(out.drop_last() =~= Seq::<(u8, NodeHash)>::empty());
        assert(stack_span(out.drop_last()) == 0);
        assert(out.last() == (h, x));
        assert(stack_span(out) == pow2(h as nat));
    } else {
        let rest = stack.drop_last();
        let top = stack.last();
        if rest.len() > 0 {
            assert(stack[stack.len() - 2].0 > stack[stack.len() - 1].0);
            assert(rest.last() == stack[stack.len() - 2]);
        }
        assert(strict_height_stack(rest));
        if top.0 == h {
            if h >= 63 {
                pow2_mono(63, h as nat);
                assert(false);
            }
            let nh = (h + 1) as u8;
            stack_span_below_aligned(rest, h as nat);
            assert(pow2(nh as nat) == 2 * pow2(h as nat));
            lemma_push_aligned(rest, nh, spec_hash_node(top.1, x));
        } else {
            if top.0 < h {
                stack_span_below_aligned(rest, top.0 as nat);
                pow2_mod_odd_multiple(stack_span(rest), top.0 as nat);
                pow2_mod_weaken(stack_span(stack), h as nat, (top.0 + 1) as nat);
                assert(false);
            }
            strict_height_stack_len_bound(stack);
            let out = stack.push((h, x));
            assert(out.drop_last() =~= stack);
            assert(out.last() == (h, x));
            assert forall|i: int| 0 <= i < out.len() - 1 implies (#[trigger] out[i]).0 > out[i + 1].0 by {
                if i < stack.len() - 1 {
                    assert(out[i] == stack[i] && out[i + 1] == stack[i + 1]);
                } else {
                    assert(out[i] == top);
                }
            };
        }
    }
}

/// `stack_span` of a non-empty strictly decreasing stack is at least `2^height` of its bottom frame,
/// and adding `2^height` of its top frame stays within `2^(bottom height + 1)`.
proof fn stack_span_bounds(stack: Seq<(u8, NodeHash)>)
    requires
        strict_height_stack(stack),
        stack.len() > 0,
    ensures
        stack_span(stack) >= pow2(stack[0].0 as nat),
        stack_span(stack) + pow2(stack.last().0 as nat) <= pow2(stack[0].0 as nat + 1),
    decreases stack.len(),
{
    let rest = stack.drop_last();
    let h = stack.last().0 as nat;
    if rest.len() == 0 {
        assert(stack_span(rest) == 0);
    } else {
        assert(stack[stack.len() - 2].0 > stack[stack.len() - 1].0);
        assert(rest.last() == stack[stack.len() - 2]);
        assert(rest[0] == stack[0]);
        stack_span_bounds(rest);
        pow2_mono(h + 1, rest.last().0 as nat);
    }
}

/// A strictly decreasing stack spanning exactly `2^H` leaves is the single frame of height `H`.
pub proof fn lemma_stack_single(stack: Seq<(u8, NodeHash)>, big_h: nat)
    requires
        strict_height_stack(stack),
        stack_span(stack) == pow2(big_h),
    ensures
        stack.len() == 1,
        stack[0].0 as nat == big_h,
{
    pow2_pos(big_h);
    if stack.len() == 0 {
        assert(false);
    }
    stack_span_bounds(stack);
    let h0 = stack[0].0 as nat;
    pow2_pos(stack.last().0 as nat);
    if stack.len() > 1 {
        let rest = stack.drop_last();
        assert(rest[0] == stack[0]);
        assert(stack[stack.len() - 2].0 > stack[stack.len() - 1].0);
        assert(rest.last() == stack[stack.len() - 2]);
        stack_span_bounds(rest);
        // 2^h0 < span = 2^H < 2^(h0 + 1).
        if big_h <= h0 {
            pow2_mono(big_h, h0);
        } else {
            pow2_mono(h0 + 1, big_h);
        }
        assert(false);
    }
    assert(stack.drop_last().len() == 0);
    if big_h < h0 {
        pow2_strict_mono(big_h, h0);
    } else if h0 < big_h {
        pow2_strict_mono(h0, big_h);
    }
}

/// Some frame of `stack` below the top can never be popped again: its height is at least 63, or
/// the frame directly above it is at least as high.
spec fn spec_stack_blocked(stack: Seq<(u8, NodeHash)>) -> bool {
    exists|i: int|
        0 <= i < stack.len() - 1 && ((#[trigger] stack[i]).0 >= 63 || stack[i].0 <= stack[i + 1].0)
}

/// A stack with strictly decreasing heights has at most `bottom - top + 1` frames.
proof fn lemma_decreasing_len(stack: Seq<(u8, NodeHash)>)
    requires
        stack.len() > 0,
        forall|i: int| 0 <= i < stack.len() - 1 ==> (#[trigger] stack[i]).0 > stack[i + 1].0,
    ensures
        stack.len() <= stack[0].0 - stack.last().0 + 1,
    decreases stack.len(),
{
    if stack.len() > 1 {
        let rest = stack.drop_last();
        assert forall|i: int| 0 <= i < rest.len() - 1 implies (#[trigger] rest[i]).0 > rest[i + 1].0 by {
            assert(rest[i] == stack[i] && rest[i + 1] == stack[i + 1]);
        };
        lemma_decreasing_len(rest);
        assert(rest[0] == stack[0]);
        assert(rest.last() == stack[stack.len() - 2]);
        assert(stack[stack.len() - 2].0 > stack[stack.len() - 1].0);
    }
}

/// A blocked stack stays blocked under `spec_push_and_merge`, and a push that fails a §3.5
/// `require` (`spec_push_and_merge_ok` false) leaves a blocked stack.
proof fn lemma_push_blocked(stack: Seq<(u8, NodeHash)>, h: u8, x: NodeHash)
    ensures
        spec_stack_blocked(stack) || !spec_push_and_merge_ok(stack, h)
            ==> spec_stack_blocked(spec_push_and_merge(stack, h, x)),
    decreases stack.len(),
{
    let n = stack.len() as int;
    if n > 0 {
        let top = stack.last();
        let rest = stack.drop_last();
        if top.0 == h && h < 63 {
            let nh = (h + 1) as u8;
            let nx = spec_hash_node(top.1, x);
            lemma_push_blocked(rest, nh, nx);
            if spec_stack_blocked(stack) {
                let i = choose|i: int|
                    0 <= i < n - 1 && ((#[trigger] stack[i]).0 >= 63 || stack[i].0 <= stack[i + 1].0);
                if i < n - 2 {
                    assert(rest[i] == stack[i] && rest[i + 1] == stack[i + 1]);
                    assert(spec_stack_blocked(rest));
                } else {
                    // The frame below `top` does not merge with the merged frame of height `h + 1`.
                    assert(rest.last() == stack[n - 2]);
                    let out = rest.push((nh, nx));
                    assert(spec_push_and_merge(rest, nh, nx) == out);
                    assert(out[n - 2] == stack[n - 2] && out[n - 1] == (nh, nx));
                    assert(spec_stack_blocked(out));
                }
            }
        } else {
            let out = stack.push((h, x));
            assert(spec_push_and_merge(stack, h, x) == out);
            assert(out[n - 1] == top && out[n] == (h, x));
            if spec_stack_blocked(stack) {
                let i = choose|i: int|
                    0 <= i < n - 1 && ((#[trigger] stack[i]).0 >= 63 || stack[i].0 <= stack[i + 1].0);
                assert(out[i] == stack[i] && out[i + 1] == stack[i + 1]);
                assert(spec_stack_blocked(out));
            } else if top.0 == h {
                assert(spec_stack_blocked(out));
            } else if !spec_push_and_merge_ok(stack, h) {
                // An unblocked stack has strictly decreasing heights below 63, so fewer than 64 frames.
                assert(n >= 64);
                assert forall|i: int| 0 <= i < n - 1 implies (#[trigger] stack[i]).0 > stack[i + 1].0 by {
                    assert(!(stack[i].0 >= 63 || stack[i].0 <= stack[i + 1].0));
                };
                assert(!(stack[0].0 >= 63 || stack[0].0 <= stack[1].0));
                lemma_decreasing_len(stack);
                assert(false);
            }
        }
    }
}

/// A blocked stack folds to at least two frames, whatever is fed to it.
proof fn lemma_feed_blocked(stack: Seq<(u8, NodeHash)>, blocks: Seq<(u8, NodeHash)>)
    requires
        spec_stack_blocked(stack),
    ensures
        spec_feed_blocks(stack, blocks).len() >= 2,
    decreases blocks.len(),
{
    if blocks.len() == 0 {
        let i = choose|i: int|
            0 <= i < stack.len() - 1 && ((#[trigger] stack[i]).0 >= 63 || stack[i].0 <= stack[i + 1].0);
    } else {
        lemma_push_blocked(stack, blocks[0].0, blocks[0].1);
        lemma_feed_blocked(spec_push_and_merge(stack, blocks[0].0, blocks[0].1), blocks.skip(1));
    }
}

/// Aborting on a failed `require` of `design/spec.md` §3.5 (as the prose and the exec
/// `MerkleStack::push_and_merge` do) and folding with the total `spec_push_and_merge` and then
/// demanding a single frame (as `spec_verify_proof` does) accept exactly the same block sequences
/// with the same root: whenever the total fold ends as exactly one frame, every push along it
/// satisfied `spec_push_and_merge_ok` (from any start stack, for any block heights, with no bound
/// on the final height). A stated theorem about the specification; nothing calls it.
pub proof fn lemma_feed_single_ok(stack: Seq<(u8, NodeHash)>, blocks: Seq<(u8, NodeHash)>)
    requires
        spec_feed_blocks(stack, blocks).len() == 1,
    ensures
        forall|i: int| 0 <= i < blocks.len() ==> #[trigger] spec_push_and_merge_ok(
            spec_feed_blocks(stack, blocks.take(i)),
            blocks[i].0,
        ),
{
    assert forall|i: int| 0 <= i < blocks.len() implies #[trigger] spec_push_and_merge_ok(
        spec_feed_blocks(stack, blocks.take(i)),
        blocks[i].0,
    ) by {
        let pre = blocks.take(i);
        let post = blocks.skip(i);
        assert(blocks =~= pre + post);
        spec_feed_blocks_append(stack, pre, post);
        let mid = spec_feed_blocks(stack, pre);
        assert(post[0] == blocks[i]);
        if !spec_push_and_merge_ok(mid, blocks[i].0) {
            lemma_push_blocked(mid, blocks[i].0, blocks[i].1);
            lemma_feed_blocked(spec_push_and_merge(mid, blocks[i].0, blocks[i].1), post.skip(1));
            assert(false);
        }
    };
}

/// Instrumented `push_and_merge` recording every pushed and merged `(Block, NodeHash)` (§8.1 Step 1).
pub open spec fn spec_push_and_merge_tracked(
    stack: Seq<(Block, NodeHash)>,
    recorded: Seq<(Block, NodeHash)>,
    blk: Block,
    x: NodeHash,
) -> (Seq<(Block, NodeHash)>, Seq<(Block, NodeHash)>)
    decreases stack.len(),
{
    let rec1 = recorded.push((blk, x));
    if stack.len() == 0 {
        (seq![(blk, x)], rec1)
    } else {
        let top = stack.last();
        if top.0.height == blk.height && blk.height < 63 {
            let merged_blk = Block { height: (blk.height + 1) as u8, start: top.0.start };
            spec_push_and_merge_tracked(
                stack.drop_last(),
                rec1,
                merged_blk,
                spec_hash_node(top.1, x),
            )
        } else {
            (stack.push((blk, x)), rec1)
        }
    }
}

/// Project positioned `(Block, hash)` frames to `(height, hash)` frames.
pub open spec fn spec_proj(s: Seq<(Block, NodeHash)>) -> Seq<(u8, NodeHash)> {
    Seq::new(s.len(), |i: int| (s[i].0.height, s[i].1))
}

/// The blocks of positioned `(Block, hash)` frames.
pub open spec fn spec_frame_blocks(s: Seq<(Block, NodeHash)>) -> Seq<Block> {
    Seq::new(s.len(), |i: int| s[i].0)
}

/// Blocks `a` and `b` share a leaf.
pub open spec fn spec_meets(a: Block, b: Block) -> bool {
    (a.start as nat) < block_end_excl(b) && (b.start as nat) < block_end_excl(a)
}

/// Block `b` lies in `[0, total)` and is a union of blocks of `fold`: every block of `fold` that
/// shares a leaf with `b` lies inside `b`.
pub open spec fn spec_above(fold: Seq<(Block, NodeHash)>, total: nat, b: Block) -> bool {
    &&& block_valid(b)
    &&& block_end_excl(b) <= total
    &&& forall|i: int| 0 <= i < fold.len() && spec_meets((#[trigger] fold[i]).0, b)
        ==> block_subset(fold[i].0, b)
}

/// `b` is one of the blocks of `fold`.
pub open spec fn spec_in_fold(fold: Seq<(Block, NodeHash)>, b: Block) -> bool {
    exists|i: int| 0 <= i < fold.len() && (#[trigger] fold[i]).0 == b
}

/// An index of `fold` holding block `b` (when `spec_in_fold(fold, b)`).
pub open spec fn spec_fold_index(fold: Seq<(Block, NodeHash)>, b: Block) -> int {
    choose|i: int| 0 <= i < fold.len() && (#[trigger] fold[i]).0 == b
}

/// The Merkle node hash of block `b` over the positioned blocks `fold`: the hash `fold` gives
/// `b` if `b` is one of its blocks, and otherwise the node hash of `b`'s two halves.
pub open spec fn spec_node_hash(fold: Seq<(Block, NodeHash)>, b: Block) -> NodeHash
    decreases b.height,
{
    if spec_in_fold(fold, b) {
        fold[spec_fold_index(fold, b)].1
    } else if b.height == 0 {
        arbitrary()
    } else {
        let c = (b.height - 1) as u8;
        spec_hash_node(
            spec_node_hash(fold, Block { height: c, start: b.start }),
            spec_node_hash(fold, Block { height: c, start: (b.start as nat + pow2(c as nat)) as u64 }),
        )
    }
}

/// `e` is a node of the tree over `fold`: its block is a union of blocks of `fold` and its hash is
/// that block's node hash.
pub open spec fn spec_is_node(fold: Seq<(Block, NodeHash)>, total: nat, e: (Block, NodeHash)) -> bool {
    spec_above(fold, total, e.0) && e.1 == spec_node_hash(fold, e.0)
}

pub open spec fn spec_all_nodes(fold: Seq<(Block, NodeHash)>, total: nat, s: Seq<(Block, NodeHash)>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> spec_is_node(fold, total, #[trigger] s[i])
}

/// A positioned Merkle stack whose frames tile `[0, span)` left to right with strictly
/// decreasing heights, each frame a node of the tree over `fold`.
pub open spec fn spec_node_stack(fold: Seq<(Block, NodeHash)>, total: nat, s: Seq<(Block, NodeHash)>) -> bool {
    &&& strict_height_stack(spec_proj(s))
    &&& forall|i: int| 0 <= i < s.len() ==> {
        &&& (#[trigger] s[i]).0.start as nat == stack_span(spec_proj(s).take(i))
        &&& spec_is_node(fold, total, s[i])
    }
}

/// Feed positioned blocks into `spec_push_and_merge_tracked`.
pub open spec fn spec_feed_tracked(
    stack: Seq<(Block, NodeHash)>,
    recorded: Seq<(Block, NodeHash)>,
    blocks: Seq<(Block, NodeHash)>,
) -> (Seq<(Block, NodeHash)>, Seq<(Block, NodeHash)>)
    decreases blocks.len(),
{
    if blocks.len() == 0 {
        (stack, recorded)
    } else {
        let nx = spec_push_and_merge_tracked(stack, recorded, blocks[0].0, blocks[0].1);
        spec_feed_tracked(nx.0, nx.1, blocks.skip(1))
    }
}

pub proof fn lemma_feed_tracked_append(
    stack: Seq<(Block, NodeHash)>,
    recorded: Seq<(Block, NodeHash)>,
    bs1: Seq<(Block, NodeHash)>,
    bs2: Seq<(Block, NodeHash)>,
)
    ensures
        spec_feed_tracked(stack, recorded, bs1 + bs2) == ({
            let mid = spec_feed_tracked(stack, recorded, bs1);
            spec_feed_tracked(mid.0, mid.1, bs2)
        }),
    decreases bs1.len(),
{
    if bs1.len() == 0 {
        assert(bs1 + bs2 =~= bs2);
    } else {
        let nx = spec_push_and_merge_tracked(stack, recorded, bs1[0].0, bs1[0].1);
        assert((bs1 + bs2)[0] == bs1[0]);
        assert((bs1 + bs2).skip(1) =~= bs1.skip(1) + bs2);
        lemma_feed_tracked_append(nx.0, nx.1, bs1.skip(1), bs2);
    }
}

pub proof fn lemma_feed_tracked_push(
    stack: Seq<(Block, NodeHash)>,
    recorded: Seq<(Block, NodeHash)>,
    bs: Seq<(Block, NodeHash)>,
    b: (Block, NodeHash),
)
    ensures
        spec_feed_tracked(stack, recorded, bs.push(b)) == ({
            let mid = spec_feed_tracked(stack, recorded, bs);
            spec_push_and_merge_tracked(mid.0, mid.1, b.0, b.1)
        }),
{
    lemma_feed_tracked_append(stack, recorded, bs, seq![b]);
    assert(bs + seq![b] =~= bs.push(b));
    let mid = spec_feed_tracked(stack, recorded, bs);
    let nx = spec_push_and_merge_tracked(mid.0, mid.1, b.0, b.1);
    assert(seq![b].skip(1) =~= Seq::<(Block, NodeHash)>::empty());
    assert(spec_feed_tracked(nx.0, nx.1, seq![b].skip(1)) == nx);
}

/// Popping the top frame of a node stack leaves a node stack below it.
pub proof fn lemma_node_stack_pop(fold: Seq<(Block, NodeHash)>, total: nat, stack: Seq<(Block, NodeHash)>)
    requires
        spec_node_stack(fold, total, stack),
        stack.len() > 0,
    ensures
        ({
            let top = stack.last();
            let rest = stack.drop_last();
            &&& spec_node_stack(fold, total, rest)
            &&& spec_is_node(fold, total, top)
            &&& spec_proj(stack).drop_last() == spec_proj(rest)
            &&& spec_proj(stack).last() == (top.0.height, top.1)
            &&& top.0.start as nat == stack_span(spec_proj(rest))
            &&& stack_span(spec_proj(stack)) == stack_span(spec_proj(rest)) + pow2(top.0.height as nat)
            &&& (rest.len() > 0 ==> spec_proj(rest).last().0 > top.0.height)
        }),
{
    let ps = spec_proj(stack);
    let top = stack.last();
    let rest = stack.drop_last();
    let pr = spec_proj(rest);
    assert(ps.drop_last() =~= pr);
    assert(ps.take(stack.len() - 1) =~= pr);
    assert(stack[stack.len() - 1] == top);
    if rest.len() > 0 {
        assert(ps[stack.len() - 2].0 > ps[stack.len() - 1].0);
        assert(pr.last() == ps[stack.len() - 2]);
    }
    assert forall|i: int| 0 <= i < pr.len() - 1 implies (#[trigger] pr[i]).0 > pr[i + 1].0 by {
        assert(pr[i] == ps[i] && pr[i + 1] == ps[i + 1]);
    }
    assert forall|i: int| 0 <= i < rest.len() implies {
        &&& (#[trigger] rest[i]).0.start as nat == stack_span(pr.take(i))
        &&& spec_is_node(fold, total, rest[i])
    } by {
        assert(rest[i] == stack[i]);
        assert(pr.take(i) =~= ps.take(i));
    }
}

/// Merging two sibling nodes gives the node of their parent block.
pub proof fn lemma_node_merge(
    fold: Seq<(Block, NodeHash)>,
    total: nat,
    top: (Block, NodeHash),
    b: Block,
    x: NodeHash,
)
    requires
        spec_is_node(fold, total, top),
        spec_is_node(fold, total, (b, x)),
        top.0.height == b.height,
        b.height < 63,
        b.start as nat == top.0.start as nat + pow2(b.height as nat),
        (top.0.start as nat) % pow2((b.height + 1) as nat) == 0,
    ensures
        spec_is_node(
            fold,
            total,
            (Block { height: (b.height + 1) as u8, start: top.0.start }, spec_hash_node(top.1, x)),
        ),
{
    let h = b.height;
    let m = Block { height: (h + 1) as u8, start: top.0.start };
    pow2_pos(h as nat);
    pow2_64_eq();
    assert(pow2((h + 1) as nat) == 2 * pow2(h as nat));
    assert(block_valid(m));
    assert forall|i: int| 0 <= i < fold.len() && spec_meets((#[trigger] fold[i]).0, m)
        implies block_subset(fold[i].0, m) by {
        let f = fold[i].0;
        pow2_pos(f.height as nat);
        if (f.start as nat) < block_end_excl(top.0) {
            assert(spec_meets(f, top.0));
        } else {
            assert(spec_meets(f, b));
        }
    }
    if spec_in_fold(fold, m) {
        let i = spec_fold_index(fold, m);
        assert(spec_meets(fold[i].0, top.0));
        assert(false);
    }
    assert(Block { height: h, start: m.start } == top.0);
    assert(Block { height: h, start: (m.start as nat + pow2(h as nat)) as u64 } == b);
}

/// Pushing a node at the stack's span onto a node stack keeps it a node stack, records only
/// nodes, and agrees with the untracked `spec_push_and_merge`.
pub proof fn lemma_node_push(
    fold: Seq<(Block, NodeHash)>,
    total: nat,
    stack: Seq<(Block, NodeHash)>,
    recorded: Seq<(Block, NodeHash)>,
    b: Block,
    x: NodeHash,
)
    requires
        total <= pow2(63),
        spec_node_stack(fold, total, stack),
        spec_all_nodes(fold, total, recorded),
        spec_is_node(fold, total, (b, x)),
        b.start as nat == stack_span(spec_proj(stack)),
    ensures
        ({
            let nx = spec_push_and_merge_tracked(stack, recorded, b, x);
            &&& spec_node_stack(fold, total, nx.0)
            &&& spec_all_nodes(fold, total, nx.1)
            &&& spec_proj(nx.0) == spec_push_and_merge(spec_proj(stack), b.height, x)
            &&& stack_span(spec_proj(nx.0)) == stack_span(spec_proj(stack)) + pow2(b.height as nat)
        }),
    decreases stack.len(),
{
    let h = b.height;
    let ps = spec_proj(stack);
    let rec1 = recorded.push((b, x));
    assert forall|i: int| 0 <= i < rec1.len() implies spec_is_node(fold, total, #[trigger] rec1[i]) by {
        if i < recorded.len() {
            assert(rec1[i] == recorded[i]);
        }
    }
    pow2_pos(h as nat);
    pow2_64_eq();
    pow2_strict_mono(63, 64);
    lemma_push_aligned(ps, h, x);
    if stack.len() == 0 {
        let out = seq![(b, x)];
        assert(spec_proj(out) =~= seq![(h, x)]);
        assert(spec_proj(out).take(0) =~= Seq::<(u8, NodeHash)>::empty());
        assert(out[0] == (b, x));
    } else {
        let top = stack.last();
        let rest = stack.drop_last();
        lemma_node_stack_pop(fold, total, stack);
        if top.0.height == h && h < 63 {
            stack_span_below_aligned(spec_proj(rest), h as nat);
            lemma_node_merge(fold, total, top, b, x);
            let m = Block { height: (h + 1) as u8, start: top.0.start };
            assert(pow2((h + 1) as nat) == 2 * pow2(h as nat));
            lemma_node_push(fold, total, rest, rec1, m, spec_hash_node(top.1, x));
        } else {
            lemma_node_stack_push(fold, total, stack, b, x);
        }
    }
}

/// Pushing a node at the stack's span, without merging, keeps a node stack.
pub proof fn lemma_node_stack_push(fold: Seq<(Block, NodeHash)>, total: nat, stack: Seq<(Block, NodeHash)>, b: Block, x: NodeHash)
    requires
        spec_node_stack(fold, total, stack),
        spec_is_node(fold, total, (b, x)),
        b.start as nat == stack_span(spec_proj(stack)),
        strict_height_stack(spec_proj(stack).push((b.height, x))),
    ensures
        spec_node_stack(fold, total, stack.push((b, x))),
        spec_proj(stack.push((b, x))) == spec_proj(stack).push((b.height, x)),
{
    let ps = spec_proj(stack);
    let out = stack.push((b, x));
    let po = spec_proj(out);
    assert(po =~= ps.push((b.height, x)));
    assert forall|i: int| 0 <= i < out.len() implies {
        &&& (#[trigger] out[i]).0.start as nat == stack_span(po.take(i))
        &&& spec_is_node(fold, total, out[i])
    } by {
        if i < stack.len() {
            assert(out[i] == stack[i]);
            assert(po.take(i) =~= ps.take(i));
        } else {
            assert(po.take(i) =~= ps);
        }
    }
}

/// Feeding a tiling of nodes that starts at the stack's span onto a node stack.
pub proof fn lemma_node_feed(
    fold: Seq<(Block, NodeHash)>,
    total: nat,
    stack: Seq<(Block, NodeHash)>,
    recorded: Seq<(Block, NodeHash)>,
    blocks: Seq<(Block, NodeHash)>,
    m: nat,
)
    requires
        total <= pow2(63),
        spec_node_stack(fold, total, stack),
        spec_all_nodes(fold, total, recorded),
        spec_all_nodes(fold, total, blocks),
        valid_tiling(stack_span(spec_proj(stack)), m, spec_frame_blocks(blocks)),
    ensures
        ({
            let nx = spec_feed_tracked(stack, recorded, blocks);
            &&& spec_node_stack(fold, total, nx.0)
            &&& spec_all_nodes(fold, total, nx.1)
            &&& spec_proj(nx.0) == spec_feed_blocks(spec_proj(stack), spec_proj(blocks))
            &&& stack_span(spec_proj(nx.0)) == stack_span(spec_proj(stack)) + m
        }),
    decreases blocks.len(),
{
    if blocks.len() > 0 {
        let b0 = blocks[0];
        let tail = blocks.skip(1);
        lemma_node_feed_step(fold, total, stack, recorded, blocks, m);
        let nx = spec_push_and_merge_tracked(stack, recorded, b0.0, b0.1);
        lemma_node_feed(fold, total, nx.0, nx.1, tail, (m - block_size(b0.0)) as nat);
        assert(spec_feed_tracked(stack, recorded, blocks) == spec_feed_tracked(nx.0, nx.1, tail));
        assert(spec_proj(blocks)[0] == (b0.0.height, b0.1));
        assert(spec_proj(blocks).skip(1) =~= spec_proj(tail));
    } else {
        assert(spec_proj(blocks).len() == 0);
    }
}

proof fn lemma_node_feed_step(
    fold: Seq<(Block, NodeHash)>,
    total: nat,
    stack: Seq<(Block, NodeHash)>,
    recorded: Seq<(Block, NodeHash)>,
    blocks: Seq<(Block, NodeHash)>,
    m: nat,
)
    requires
        total <= pow2(63),
        blocks.len() > 0,
        spec_node_stack(fold, total, stack),
        spec_all_nodes(fold, total, recorded),
        spec_all_nodes(fold, total, blocks),
        valid_tiling(stack_span(spec_proj(stack)), m, spec_frame_blocks(blocks)),
    ensures
        ({
            let b0 = blocks[0];
            let nx = spec_push_and_merge_tracked(stack, recorded, b0.0, b0.1);
            &&& spec_node_stack(fold, total, nx.0)
            &&& spec_all_nodes(fold, total, nx.1)
            &&& spec_proj(nx.0) == spec_push_and_merge(spec_proj(stack), b0.0.height, b0.1)
            &&& stack_span(spec_proj(nx.0)) == stack_span(spec_proj(stack)) + block_size(b0.0)
            &&& block_size(b0.0) <= m
            &&& spec_all_nodes(fold, total, blocks.skip(1))
            &&& valid_tiling(stack_span(spec_proj(nx.0)), (m - block_size(b0.0)) as nat, spec_frame_blocks(blocks.skip(1)))
        }),
{
    let fb = spec_frame_blocks(blocks);
    let b0 = blocks[0];
    assert(fb[0] == b0.0);
    assert(spec_is_node(fold, total, blocks[0]));
    lemma_node_push(fold, total, stack, recorded, b0.0, b0.1);
    assert(fb.skip(1) =~= spec_frame_blocks(blocks.skip(1)));
    assert forall|i: int| 0 <= i < blocks.skip(1).len() implies spec_is_node(fold, total, #[trigger] blocks.skip(1)[i]) by {
        assert(blocks.skip(1)[i] == blocks[i + 1]);
    }
}

/// A node stack spanning `2^h` leaves is the single root node `(h, 0)`.
pub proof fn lemma_node_root(fold: Seq<(Block, NodeHash)>, total: nat, stack: Seq<(Block, NodeHash)>, h: nat)
    requires
        spec_node_stack(fold, total, stack),
        stack_span(spec_proj(stack)) == pow2(h),
    ensures
        stack.len() == 1,
        stack[0].0.height as nat == h,
        stack[0].0.start == 0,
        stack[0].1 == spec_node_hash(fold, stack[0].0),
        spec_proj(stack) == seq![(stack[0].0.height, stack[0].1)],
{
    lemma_stack_single(spec_proj(stack), h);
    assert(spec_proj(stack)[0] == (stack[0].0.height, stack[0].1));
    assert(spec_proj(stack).take(0) =~= Seq::<(u8, NodeHash)>::empty());
    assert(spec_proj(stack) =~= seq![(stack[0].0.height, stack[0].1)]);
}

/// Every block of a tiling of `[0, total)` is a node of the tree over that tiling.
pub proof fn lemma_fold_self_nodes(fold: Seq<(Block, NodeHash)>, total: nat)
    requires valid_tiling(0, total, spec_frame_blocks(fold)),
    ensures spec_all_nodes(fold, total, fold),
{
    let fb = spec_frame_blocks(fold);
    crate::block::verus_proofs::valid_tiling_sorted(0, total, fb);
    assert forall|i: int| 0 <= i < fold.len() implies spec_is_node(fold, total, #[trigger] fold[i]) by {
        let b = fold[i].0;
        assert(fb[i] == b);
        assert forall|j: int| 0 <= j < fold.len() && spec_meets((#[trigger] fold[j]).0, b)
            implies block_subset(fold[j].0, b) by {
            assert(fb[j] == fold[j].0);
            if j < i {
                assert(block_end_excl(fb[j]) <= fb[i].start as nat);
            } else if j > i {
                assert(block_end_excl(fb[i]) <= fb[j].start as nat);
            }
        }
        assert(spec_in_fold(fold, b));
        let k = spec_fold_index(fold, b);
        assert(fb[k] == b);
        pow2_pos(b.height as nat);
        if k < i {
            assert(block_end_excl(fb[k]) <= fb[i].start as nat);
        } else if k > i {
            assert(block_end_excl(fb[i]) <= fb[k].start as nat);
        }
        assert(k == i);
        assert(spec_node_hash(fold, b) == fold[k].1);
        assert(block_valid(b));
        assert(spec_above(fold, total, b));
    }
}

/// Projecting the tracked `push_and_merge` gives the untracked one.
proof fn lemma_tracked_proj(
    stack: Seq<(Block, NodeHash)>,
    recorded: Seq<(Block, NodeHash)>,
    b: Block,
    x: NodeHash,
)
    ensures
        spec_proj(spec_push_and_merge_tracked(stack, recorded, b, x).0)
            == spec_push_and_merge(spec_proj(stack), b.height, x),
    decreases stack.len(),
{
    let ps = spec_proj(stack);
    if stack.len() == 0 {
        assert(spec_proj(seq![(b, x)]) =~= seq![(b.height, x)]);
    } else {
        let top = stack.last();
        assert(ps.last() == (top.0.height, top.1));
        assert(ps.drop_last() =~= spec_proj(stack.drop_last()));
        if top.0.height == b.height && b.height < 63 {
            let m = Block { height: (b.height + 1) as u8, start: top.0.start };
            lemma_tracked_proj(stack.drop_last(), recorded.push((b, x)), m, spec_hash_node(top.1, x));
        } else {
            assert(spec_proj(stack.push((b, x))) =~= ps.push((b.height, x)));
        }
    }
}

/// The frames of `stack` have strictly decreasing heights and span `[0, pos)` (opaque, to keep
/// the slicer's loops small).
#[verifier::opaque]
pub open spec fn spec_stack_at(stack: Seq<(Block, NodeHash)>, pos: nat) -> bool {
    strict_height_stack(spec_proj(stack)) && stack_span(spec_proj(stack)) == pos
}

/// The empty stack spans `[0, 0)`.
pub proof fn lemma_stack_at_empty()
    ensures spec_stack_at(Seq::empty(), 0),
{
    reveal(spec_stack_at);
    assert(spec_proj(Seq::<(Block, NodeHash)>::empty()) =~= Seq::<(u8, NodeHash)>::empty());
}

/// Pushing an aligned block at the span of a strictly decreasing stack succeeds and extends the
/// span by the block.
pub proof fn lemma_stack_at_push(stack: Seq<(Block, NodeHash)>, recorded: Seq<(Block, NodeHash)>, b: Block, x: NodeHash)
    requires
        spec_stack_at(stack, b.start as nat),
        block_valid(b),
        block_end_excl(b) <= pow2(63),
    ensures
        spec_push_and_merge_ok(spec_proj(stack), b.height),
        spec_stack_at(spec_push_and_merge_tracked(stack, recorded, b, x).0, block_end_excl(b)),
{
    reveal(spec_stack_at);
    lemma_tracked_proj(stack, recorded, b, x);
    lemma_push_aligned(spec_proj(stack), b.height, x);
}

/// A strictly decreasing stack spanning `[0, 2^h)` is one frame of height `h`.
pub proof fn lemma_stack_at_single(stack: Seq<(Block, NodeHash)>, h: nat)
    requires spec_stack_at(stack, pow2(h)),
    ensures
        stack.len() == 1,
        stack[0].0.height as nat == h,
{
    reveal(spec_stack_at);
    lemma_stack_single(spec_proj(stack), h);
    assert(spec_proj(stack)[0] == (stack[0].0.height, stack[0].1));
}

/// Some frame of `rec` has block `b`.
pub open spec fn spec_has_block(rec: Seq<(Block, NodeHash)>, b: Block) -> bool {
    exists|k: int| 0 <= k < rec.len() && (#[trigger] rec[k]).0 == b
}

/// Every block above `fold` inside a frame of `stack` is the block of a frame of `rec`.
spec fn spec_stack_records(
    fold: Seq<(Block, NodeHash)>,
    total: nat,
    stack: Seq<(Block, NodeHash)>,
    rec: Seq<(Block, NodeHash)>,
) -> bool {
    forall|i: int, c: Block|
        0 <= i < stack.len() && block_subset(c, (#[trigger] stack[i]).0) && #[trigger] spec_above(fold, total, c)
        ==> spec_has_block(rec, c)
}

/// Two valid blocks, one inside the other and at least as high, are equal.
proof fn lemma_subset_height_eq(c: Block, b: Block)
    requires
        block_valid(c),
        block_valid(b),
        block_subset(c, b),
        c.height >= b.height,
    ensures c == b,
{
    if c.height > b.height {
        pow2_strict_mono(b.height as nat, c.height as nat);
    }
}

/// Pushing a node at the span of a node stack keeps every block above `fold` inside a frame
/// recorded, when the blocks above `fold` strictly inside the pushed block already are.
proof fn lemma_record_push(
    fold: Seq<(Block, NodeHash)>,
    total: nat,
    stack: Seq<(Block, NodeHash)>,
    rec: Seq<(Block, NodeHash)>,
    b: Block,
    x: NodeHash,
)
    requires
        total <= pow2(63),
        spec_node_stack(fold, total, stack),
        spec_is_node(fold, total, (b, x)),
        b.start as nat == stack_span(spec_proj(stack)),
        spec_stack_records(fold, total, stack, rec),
        forall|c: Block| block_subset(c, b) && c != b && #[trigger] spec_above(fold, total, c)
            ==> spec_has_block(rec, c),
    ensures
        ({
            let nx = spec_push_and_merge_tracked(stack, rec, b, x);
            spec_stack_records(fold, total, nx.0, nx.1)
        }),
    decreases stack.len(),
{
    let h = b.height;
    let rec1 = rec.push((b, x));
    assert(rec1[rec.len() as int] == (b, x));
    assert forall|c: Block| #[trigger] spec_has_block(rec, c) implies spec_has_block(rec1, c) by {
        let k = choose|k: int| 0 <= k < rec.len() && (#[trigger] rec[k]).0 == c;
        assert(rec1[k] == rec[k]);
    }
    assert forall|c: Block| block_subset(c, b) && #[trigger] spec_above(fold, total, c)
        implies spec_has_block(rec1, c) by {
        if c != b {
            assert(spec_has_block(rec, c));
        }
    }
    pow2_pos(h as nat);
    if stack.len() == 0 {
        let s1 = seq![(b, x)];
        assert forall|i: int, c: Block|
            0 <= i < s1.len() && block_subset(c, (#[trigger] s1[i]).0) && #[trigger] spec_above(fold, total, c)
            implies spec_has_block(rec1, c) by {
            assert(s1[i] == (b, x));
        }
    } else {
        let top = stack.last();
        let rest = stack.drop_last();
        lemma_node_stack_pop(fold, total, stack);
        if top.0.height == h && h < 63 {
            stack_span_below_aligned(spec_proj(rest), h as nat);
            lemma_node_merge(fold, total, top, b, x);
            let m = Block { height: (h + 1) as u8, start: top.0.start };
            assert(pow2((h + 1) as nat) == 2 * pow2(h as nat));
            assert(stack[stack.len() - 1] == top);
            assert forall|i: int, c: Block|
                0 <= i < rest.len() && block_subset(c, (#[trigger] rest[i]).0) && #[trigger] spec_above(fold, total, c)
                implies spec_has_block(rec1, c) by {
                assert(rest[i] == stack[i]);
                assert(spec_has_block(rec, c));
            }
            assert forall|c: Block| block_subset(c, m) && c != m && #[trigger] spec_above(fold, total, c)
                implies spec_has_block(rec1, c) by {
                assert(block_valid(m));
                if c.height > h {
                    lemma_subset_height_eq(c, m);
                }
                pow2_pos(c.height as nat);
                if (c.start as nat) < (b.start as nat) {
                    crate::block::verus_proofs::aligned_blocks_nested(c, top.0);
                    assert(spec_has_block(rec, c));
                } else {
                    assert(block_subset(c, b));
                }
            }
            lemma_record_push(fold, total, rest, rec1, m, spec_hash_node(top.1, x));
        } else {
            let s1 = stack.push((b, x));
            assert forall|i: int, c: Block|
                0 <= i < s1.len() && block_subset(c, (#[trigger] s1[i]).0) && #[trigger] spec_above(fold, total, c)
                implies spec_has_block(rec1, c) by {
                if i < stack.len() {
                    assert(s1[i] == stack[i]);
                    assert(spec_has_block(rec, c));
                } else {
                    assert(s1[i] == (b, x));
                }
            }
        }
    }
}

/// Feeding the blocks of `fold` from index `s` on keeps every block above `fold` inside a frame
/// recorded.
proof fn lemma_record_feed(
    fold: Seq<(Block, NodeHash)>,
    total: nat,
    stack: Seq<(Block, NodeHash)>,
    rec: Seq<(Block, NodeHash)>,
    s: int,
    m: nat,
)
    requires
        total <= pow2(63),
        0 <= s <= fold.len(),
        spec_all_nodes(fold, total, fold),
        spec_node_stack(fold, total, stack),
        spec_all_nodes(fold, total, rec),
        valid_tiling(stack_span(spec_proj(stack)), m, spec_frame_blocks(fold.skip(s))),
        spec_stack_records(fold, total, stack, rec),
    ensures
        ({
            let nx = spec_feed_tracked(stack, rec, fold.skip(s));
            spec_stack_records(fold, total, nx.0, nx.1)
        }),
    decreases fold.len() - s,
{
    let blocks = fold.skip(s);
    if s < fold.len() {
        assert forall|i: int| 0 <= i < blocks.len() implies spec_is_node(fold, total, #[trigger] blocks[i]) by {
            assert(blocks[i] == fold[s + i]);
        }
        lemma_node_feed_step(fold, total, stack, rec, blocks, m);
        let b0 = blocks[0];
        assert(b0 == fold[s]);
        assert forall|c: Block| block_subset(c, b0.0) && c != b0.0 && #[trigger] spec_above(fold, total, c)
            implies spec_has_block(rec, c) by {
            pow2_pos(c.height as nat);
            assert(spec_meets(fold[s].0, c));
            assert(block_subset(fold[s].0, c));
            assert(spec_is_node(fold, total, fold[s]));
            if c.height >= b0.0.height {
                lemma_subset_height_eq(c, b0.0);
            } else {
                lemma_subset_height_eq(b0.0, c);
            }
        }
        lemma_record_push(fold, total, stack, rec, b0.0, b0.1);
        let nx = spec_push_and_merge_tracked(stack, rec, b0.0, b0.1);
        assert(blocks.skip(1) =~= fold.skip(s + 1));
        lemma_record_feed(fold, total, nx.0, nx.1, s + 1, (m - block_size(b0.0)) as nat);
    }
}

/// Folding a tiling of `[0, 2^h)` records every block above it (every aligned block that is a
/// union of its blocks).
pub proof fn lemma_records_all(fold: Seq<(Block, NodeHash)>, h: nat)
    requires
        valid_tiling(0, pow2(h), spec_frame_blocks(fold)),
        h <= 63,
    ensures
        forall|c: Block| #[trigger] spec_above(fold, pow2(h), c)
            ==> spec_has_block(spec_feed_tracked(Seq::empty(), Seq::empty(), fold).1, c),
{
    let total = pow2(h);
    pow2_mono(h, 63);
    lemma_fold_self_nodes(fold, total);
    lemma_node_stack_empty(fold, total);
    assert(fold.skip(0) =~= fold);
    lemma_record_feed(fold, total, Seq::empty(), Seq::empty(), 0, total);
    lemma_node_feed(fold, total, Seq::empty(), Seq::empty(), fold, total);
    let st = spec_feed_tracked(Seq::empty(), Seq::empty(), fold);
    lemma_node_root(fold, total, st.0, h);
    assert forall|c: Block| #[trigger] spec_above(fold, total, c) implies spec_has_block(st.1, c) by {
        assert(block_subset(c, st.0[0].0));
    }
}

/// The empty stack is a node stack spanning nothing.
pub proof fn lemma_node_stack_empty(fold: Seq<(Block, NodeHash)>, total: nat)
    ensures
        spec_node_stack(fold, total, Seq::empty()),
        stack_span(spec_proj(Seq::empty())) == 0,
        spec_all_nodes(fold, total, Seq::empty()),
{
    assert(spec_proj(Seq::empty()) =~= Seq::<(u8, NodeHash)>::empty());
}

} // verus!
