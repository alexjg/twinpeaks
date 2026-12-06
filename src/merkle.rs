//! Left-to-right dyadic Merkle stack machines (`MerkleStack` and `TrackedMerkleStack`).
//!
//! Twin Peaks folds aligned dyadic subtree hashes left-to-right into a single tree root using a
//! bounded stack of at most 64 frames: whenever a newly pushed `(height, hash)` matches the height
//! at the top of the stack, the two sibling subtrees are immediately combined via
//! [`hash_node`] at `height + 1`, repeating until heights on the stack
//! are strictly decreasing.
//!
//! - [`MerkleStack`] is a fixed-size, zero-heap-allocation stack (`< 2.1 KiB`) used during signing,
//!   stateless verification, and frontier tracking.
//! - [`TrackedMerkleStack`] extends the same folding loop by recording every pushed and merged
//!   `(Block, NodeHash)` pair so [`slice_proof`](crate::slice_proof) and
//!   [`redact_proof`](crate::redact_proof) can later emit hidden cover hashes for newly excised
//!   leaf runs.
use crate::block::Block;
use crate::domain::hash_node;
use crate::types::{Error, NodeHash};
use alloc::vec::Vec;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/merkle.rs"]
pub mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub use verus_proofs::{
    lemma_push_aligned, lemma_stack_single, spec_feed_blocks, spec_feed_blocks_append, spec_proj,
    spec_push_and_merge, spec_push_and_merge_ok, spec_push_and_merge_tracked, stack_span,
    stack_span_aligned, strict_height_stack, strict_height_stack_len_bound,
};

verus! {

/// Zero-allocation bounded Merkle accumulator (`<= 64` frames, `< 2.1 KiB` on the stack).
///
/// Feeds aligned dyadic subtree hashes in left-to-right leaf order via
/// [`MerkleStack::push_and_merge`] and extracts the final tree root via [`MerkleStack::finish`].
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct MerkleStack {
    heights: [u8; 64],
    hashes: [NodeHash; 64],
    len: usize,
}

impl MerkleStack {
    pub closed spec fn view(&self) -> Seq<(u8, NodeHash)> {
        Seq::new(self.len as nat, |i: int| (self.heights[i], self.hashes[i]))
    }

    pub closed spec fn valid(&self) -> bool {
        self.len <= 64
    }

    /// Construct an empty `MerkleStack`.
    pub fn new() -> (out: Self)
        ensures
            out.valid(),
            out.view() == Seq::<(u8, NodeHash)>::empty(),
            strict_height_stack(out.view()),
    {
        let out = Self {
            heights: [0u8; 64],
            hashes: [NodeHash([0u8; 32]); 64],
            len: 0,
        };
        proof { assert(out.view() =~= Seq::empty()); }
        out
    }

    /// Push a subtree `(height, hash)` and iteratively merge equal-height left siblings via
    /// [`hash_node`].
    ///
    /// # Errors
    ///
    /// Returns [`Error::InvalidGeometry`] if merging would exceed height 63 or overflow the 64-frame
    /// stack capacity (which only happens if blocks are fed out of valid dyadic tiling order).
    pub fn push_and_merge(&mut self, height: u8, hash: NodeHash) -> (out: Result<(), Error>)
        requires
            old(self).valid(),
            height < 64,
        ensures
            final(self).valid(),
            out is Ok <==> spec_push_and_merge_ok(old(self).view(), height),
            match out {
                Ok(()) => final(self).view() == spec_push_and_merge(old(self).view(), height, hash),
                Err(_) => true,
            },
    {
        let mut h = height;
        let mut x = hash;
        while self.len > 0 && self.heights[self.len - 1] == h
            invariant
                self.valid(),
                h < 64,
                spec_push_and_merge(self.view(), h, x)
                    == spec_push_and_merge(old(self).view(), height, hash),
                spec_push_and_merge_ok(self.view(), h)
                    == spec_push_and_merge_ok(old(self).view(), height),
            decreases self.len,
        {
            proof { assert(self.view().last().0 == h); }
            if h >= 63 {
                return Err(Error::InvalidGeometry);
            }
            let top_idx = self.len - 1;
            let left = self.hashes[top_idx];
            let ghost prev_view = self.view();
            self.len = top_idx;
            x = hash_node(&left, &x);
            h += 1;
            proof {
                assert(self.view() =~= prev_view.drop_last());
                assert(prev_view.last() == ((h - 1) as u8, left));
            }
        }
        proof {
            if self.len > 0 {
                assert(self.view().last().0 != h);
            }
        }
        if self.len >= 64 {
            return Err(Error::InvalidGeometry);
        }
        let ghost before_push = self.view();
        let idx = self.len;
        self.heights[idx] = h;
        self.hashes[idx] = x;
        self.len = idx + 1;
        proof {
            assert(self.view() =~= before_push.push((h, x)));
            if before_push.len() == 0 {
                assert(self.view() =~= seq![(h, x)]);
            } else {
                assert(before_push.last().0 != h);
            }
        }
        Ok(())
    }

    /// Return `Some(root)` iff the stack has collapsed to a single frame at `expected_height`.
    pub fn finish(&self, expected_height: u8) -> (out: Option<NodeHash>)
        requires self.valid(),
        ensures
            match out {
                Some(root) => self.view() == seq![(expected_height, root)],
                None => !(self.view().len() == 1 && self.view()[0].0 == expected_height),
            },
    {
        if self.len == 1 && self.heights[0] == expected_height {
            let root = self.hashes[0];
            proof { assert(self.view() =~= seq![(expected_height, root)]); }
            Some(root)
        } else {
            None
        }
    }
}

/// Instrumented Merkle stack recording every pushed and merged `(Block, NodeHash)` pair.
///
/// Used by [`slice_proof`](crate::slice_proof) and [`redact_proof`](crate::redact_proof) to
/// materialize aligned hidden subtree hashes over newly excised runs without re-traversing the
/// tree.
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct TrackedMerkleStack {
    blocks: [Block; 64],
    hashes: [NodeHash; 64],
    len: usize,
    recorded: Vec<(Block, NodeHash)>,
}

impl TrackedMerkleStack {
    pub closed spec fn stack_view(&self) -> Seq<(Block, NodeHash)> {
        Seq::new(self.len as nat, |i: int| (self.blocks[i], self.hashes[i]))
    }

    pub closed spec fn recorded_view(&self) -> Seq<(Block, NodeHash)> {
        self.recorded@
    }

    pub closed spec fn valid(&self) -> bool {
        self.len <= 64
    }

    /// Construct an empty `TrackedMerkleStack`.
    pub fn new() -> (out: Self)
        ensures
            out.valid(),
            out.stack_view() == Seq::<(Block, NodeHash)>::empty(),
            out.recorded_view() == Seq::<(Block, NodeHash)>::empty(),
    {
        let out = Self {
            blocks: [Block { height: 0, start: 0 }; 64],
            hashes: [NodeHash([0u8; 32]); 64],
            len: 0,
            recorded: Vec::new(),
        };
        proof { assert(out.stack_view() =~= Seq::empty()); }
        out
    }

    /// Push `(block, hash)`, recording it and every merged ancestor `(Block, NodeHash)` produced
    /// along the upward merge chain.
    ///
    /// # Errors
    ///
    /// Returns [`Error::InvalidGeometry`] if merging exceeds height 63 or stack capacity 64,
    /// exactly when the untracked [`MerkleStack::push_and_merge`] would fail on the same heights.
    pub fn push_and_merge(&mut self, block: Block, hash: NodeHash) -> (out: Result<(), Error>)
        requires
            old(self).valid(),
            block.height < 64,
        ensures
            final(self).valid(),
            match out {
                Ok(()) => (final(self).stack_view(), final(self).recorded_view())
                    == spec_push_and_merge_tracked(old(self).stack_view(), old(self).recorded_view(), block, hash),
                Err(_) => true,
            },
            spec_push_and_merge_ok(spec_proj(old(self).stack_view()), block.height) ==> out is Ok,
    {
        let mut cur_blk = block;
        let mut cur_x = hash;
        loop
            invariant_except_break
                cur_blk.height < 64,
                spec_push_and_merge_tracked(self.stack_view(), self.recorded_view(), cur_blk, cur_x)
                    == spec_push_and_merge_tracked(old(self).stack_view(), old(self).recorded_view(), block, hash),
                spec_push_and_merge_ok(spec_proj(self.stack_view()), cur_blk.height)
                    == spec_push_and_merge_ok(spec_proj(old(self).stack_view()), block.height),
            invariant
                self.valid(),
            ensures
                self.valid(),
                (self.stack_view(), self.recorded_view())
                    == spec_push_and_merge_tracked(old(self).stack_view(), old(self).recorded_view(), block, hash),
            decreases self.len,
        {
            let ghost prev_stack = self.stack_view();
            let ghost prev_rec = self.recorded_view();
            proof {
                let ps = spec_proj(prev_stack);
                if prev_stack.len() > 0 {
                    assert(ps.last() == (prev_stack.last().0.height, prev_stack.last().1));
                    assert(ps.drop_last() =~= spec_proj(prev_stack.drop_last()));
                }
            }
            self.recorded.push((cur_blk, cur_x));
            if self.len > 0 && self.blocks[self.len - 1].height == cur_blk.height {
                if cur_blk.height >= 63 {
                    return Err(Error::InvalidGeometry);
                }
                let top_idx = self.len - 1;
                let top_blk = self.blocks[top_idx];
                let left = self.hashes[top_idx];
                self.len = top_idx;
                cur_blk = Block { height: cur_blk.height + 1, start: top_blk.start };
                cur_x = hash_node(&left, &cur_x);
                proof {
                    assert(self.stack_view() =~= prev_stack.drop_last());
                    assert(prev_stack.last() == (top_blk, left));
                    assert(self.recorded_view() =~= prev_rec.push((Block { height: top_blk.height, start: cur_blk.start }, cur_x))
                        || self.recorded_view() == prev_rec.push((Block { height: (cur_blk.height - 1) as u8, start: self.recorded_view().last().0.start }, self.recorded_view().last().1)));
                }
            } else {
                if self.len >= 64 {
                    return Err(Error::InvalidGeometry);
                }
                let idx = self.len;
                self.blocks[idx] = cur_blk;
                self.hashes[idx] = cur_x;
                self.len = idx + 1;
                proof {
                    assert(self.stack_view() =~= prev_stack.push((cur_blk, cur_x)));
                    if prev_stack.len() == 0 {
                        assert(self.stack_view() =~= seq![(cur_blk, cur_x)]);
                    }
                }
                break;
            }
        }
        Ok(())
    }

    /// Look up the [`NodeHash`] recorded for aligned block `target`, if any, with its index.
    ///
    /// The search starts at index `hint` and wraps around to the start. Blocks are recorded in
    /// fold order (increasing end position), so a caller asking for blocks left to right finds
    /// each one by passing the index after the previous match, in amortised constant time.
    pub fn lookup_from(&self, target: Block, hint: usize) -> (out: Option<(NodeHash, usize)>)
        ensures
            match out {
                Some((h, i)) => i < self.recorded_view().len() && i < usize::MAX
                    && self.recorded_view()[i as int] == (target, h),
                None => forall|i: int| 0 <= i < self.recorded_view().len()
                    ==> self.recorded_view()[i].0 != target,
            },
    {
        let len = self.recorded.len();
        let start = if hint <= len { hint } else { len };
        let mut i: usize = start;
        while i < len
            invariant
                start <= i <= len,
                len == self.recorded@.len(),
                forall|j: int| start <= j < i ==> self.recorded@[j].0 != target,
            decreases len - i,
        {
            let rec_blk = self.recorded[i].0;
            if rec_blk.height == target.height && rec_blk.start == target.start {
                let h = self.recorded[i].1;
                proof {
                    assert(rec_blk == target);
                }
                return Some((h, i));
            }
            i += 1;
        }
        let mut j: usize = 0;
        while j < start
            invariant
                j <= start <= len,
                len == self.recorded@.len(),
                forall|k: int| start <= k < len ==> self.recorded@[k].0 != target,
                forall|k: int| 0 <= k < j ==> self.recorded@[k].0 != target,
            decreases start - j,
        {
            let rec_blk = self.recorded[j].0;
            if rec_blk.height == target.height && rec_blk.start == target.start {
                let h = self.recorded[j].1;
                proof {
                    assert(rec_blk == target);
                }
                return Some((h, j));
            }
            j += 1;
        }
        None
    }

    /// Return `Some(root)` iff the stack has collapsed to a single frame at `expected_height`.
    pub fn finish(&self, expected_height: u8) -> (out: Option<NodeHash>)
        requires self.valid(),
        ensures
            match out {
                Some(root) => self.stack_view().len() == 1
                    && self.stack_view()[0].0.height == expected_height
                    && self.stack_view()[0].1 == root,
                None => !(self.stack_view().len() == 1 && self.stack_view()[0].0.height == expected_height),
            },
    {
        if self.len == 1 && self.blocks[0].height == expected_height {
            Some(self.hashes[0])
        } else {
            None
        }
    }
}

} // verus!
