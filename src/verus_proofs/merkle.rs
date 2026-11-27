//! Pure specifications and proofs for the §5 `push_and_merge` stack machine and §8.1 tracked recording.
use crate::block::Peak;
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

/// Instrumented `push_and_merge` recording every pushed and merged `(Peak, NodeHash)` (§8.1 Step 1).
pub open spec fn spec_push_and_merge_tracked(
    stack: Seq<(Peak, NodeHash)>,
    recorded: Seq<(Peak, NodeHash)>,
    pk: Peak,
    x: NodeHash,
) -> (Seq<(Peak, NodeHash)>, Seq<(Peak, NodeHash)>)
    decreases stack.len(),
{
    let rec1 = recorded.push((pk, x));
    if stack.len() == 0 {
        (seq![(pk, x)], rec1)
    } else {
        let top = stack.last();
        if top.0.height == pk.height && pk.height < 63 {
            let merged_pk = Peak { height: (pk.height + 1) as u8, start: top.0.start };
            spec_push_and_merge_tracked(
                stack.drop_last(),
                rec1,
                merged_pk,
                spec_hash_node(top.1, x),
            )
        } else {
            (stack.push((pk, x)), rec1)
        }
    }
}

} // verus!
