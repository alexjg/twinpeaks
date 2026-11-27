//! Zero-allocation §5 `MerkleStack` (`<= 64` frames) and §8.1 `TrackedMerkleStack`.
use crate::block::Peak;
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
    spec_feed_blocks, spec_feed_blocks_append, spec_push_and_merge, spec_push_and_merge_tracked,
    strict_height_stack, strict_height_stack_len_bound,
};

verus! {

/// Zero-allocation bounded Merkle stack (`<= 64` frames, `< 2.1 KiB`) (§5, §10).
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

    pub fn len(&self) -> (out: usize)
        requires self.valid(),
        ensures out as nat == self.view().len(),
    {
        self.len
    }

    pub fn is_empty(&self) -> (out: bool)
        requires self.valid(),
        ensures out == (self.view().len() == 0),
    {
        self.len == 0
    }

    /// Exact §5 `push_and_merge(stack, h, x)`.
    ///
    /// Returns `Err(Error::InvalidPeak)` only if a malformed proof attempts to merge past
    /// height 63 or push beyond capacity 64.
    pub fn push_and_merge(&mut self, height: u8, hash: NodeHash) -> (out: Result<(), Error>)
        requires
            old(self).valid(),
            height < 64,
        ensures
            final(self).valid(),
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
            decreases self.len,
        {
            if h >= 63 {
                return Err(Error::InvalidPeak);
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
        if self.len >= 64 {
            return Err(Error::InvalidPeak);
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

    /// Extract the sole `(height, root)` entry at the end of §5 verification (Step 7).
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

/// Instrumented §8.1 Step 1 stack machine recording every pushed and merged `(Peak, NodeHash)`.
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct TrackedMerkleStack {
    peaks: [Peak; 64],
    hashes: [NodeHash; 64],
    len: usize,
    recorded: Vec<(Peak, NodeHash)>,
}

impl TrackedMerkleStack {
    pub closed spec fn stack_view(&self) -> Seq<(Peak, NodeHash)> {
        Seq::new(self.len as nat, |i: int| (self.peaks[i], self.hashes[i]))
    }

    pub closed spec fn recorded_view(&self) -> Seq<(Peak, NodeHash)> {
        self.recorded@
    }

    pub closed spec fn valid(&self) -> bool {
        self.len <= 64
    }

    pub fn new() -> (out: Self)
        ensures
            out.valid(),
            out.stack_view() == Seq::<(Peak, NodeHash)>::empty(),
            out.recorded_view() == Seq::<(Peak, NodeHash)>::empty(),
    {
        let out = Self {
            peaks: [Peak { height: 0, start: 0 }; 64],
            hashes: [NodeHash([0u8; 32]); 64],
            len: 0,
            recorded: Vec::new(),
        };
        proof { assert(out.stack_view() =~= Seq::empty()); }
        out
    }

    pub fn push_and_merge(&mut self, peak: Peak, hash: NodeHash) -> (out: Result<(), Error>)
        requires
            old(self).valid(),
            peak.height < 64,
        ensures
            final(self).valid(),
            match out {
                Ok(()) => (final(self).stack_view(), final(self).recorded_view())
                    == spec_push_and_merge_tracked(old(self).stack_view(), old(self).recorded_view(), peak, hash),
                Err(_) => true,
            },
    {
        let mut cur_pk = peak;
        let mut cur_x = hash;
        loop
            invariant_except_break
                cur_pk.height < 64,
                spec_push_and_merge_tracked(self.stack_view(), self.recorded_view(), cur_pk, cur_x)
                    == spec_push_and_merge_tracked(old(self).stack_view(), old(self).recorded_view(), peak, hash),
            invariant
                self.valid(),
            ensures
                self.valid(),
                (self.stack_view(), self.recorded_view())
                    == spec_push_and_merge_tracked(old(self).stack_view(), old(self).recorded_view(), peak, hash),
            decreases self.len,
        {
            let ghost prev_stack = self.stack_view();
            let ghost prev_rec = self.recorded_view();
            self.recorded.push((cur_pk, cur_x));
            if self.len > 0 && self.peaks[self.len - 1].height == cur_pk.height {
                if cur_pk.height >= 63 {
                    return Err(Error::InvalidPeak);
                }
                let top_idx = self.len - 1;
                let top_pk = self.peaks[top_idx];
                let left = self.hashes[top_idx];
                self.len = top_idx;
                cur_pk = Peak { height: cur_pk.height + 1, start: top_pk.start };
                cur_x = hash_node(&left, &cur_x);
                proof {
                    assert(self.stack_view() =~= prev_stack.drop_last());
                    assert(prev_stack.last() == (top_pk, left));
                    assert(self.recorded_view() =~= prev_rec.push((Peak { height: top_pk.height, start: cur_pk.start }, cur_x))
                        || self.recorded_view() == prev_rec.push((Peak { height: (cur_pk.height - 1) as u8, start: self.recorded_view().last().0.start }, self.recorded_view().last().1)));
                }
            } else {
                if self.len >= 64 {
                    return Err(Error::InvalidPeak);
                }
                let idx = self.len;
                self.peaks[idx] = cur_pk;
                self.hashes[idx] = cur_x;
                self.len = idx + 1;
                proof {
                    assert(self.stack_view() =~= prev_stack.push((cur_pk, cur_x)));
                    if prev_stack.len() == 0 {
                        assert(self.stack_view() =~= seq![(cur_pk, cur_x)]);
                    }
                }
                break;
            }
        }
        Ok(())
    }

    pub fn lookup(&self, target: Peak) -> (out: Option<NodeHash>)
        ensures
            match out {
                Some(h) => self.recorded_view().contains((target, h)),
                None => forall|i: int| 0 <= i < self.recorded_view().len()
                    ==> self.recorded_view()[i].0 != target,
            },
    {
        let mut i: usize = 0;
        while i < self.recorded.len()
            invariant
                i <= self.recorded.len(),
                forall|j: int| 0 <= j < i ==> self.recorded@[j].0 != target,
            decreases self.recorded.len() - i,
        {
            let rec_pk = self.recorded[i].0;
            if rec_pk.height == target.height && rec_pk.start == target.start {
                let h = self.recorded[i].1;
                proof {
                    assert(rec_pk == target);
                    assert(self.recorded@[i as int] == (target, h));
                }
                return Some(h);
            }
            i += 1;
        }
        None
    }

    pub fn finish(&self, expected_height: u8) -> (out: Option<NodeHash>)
        requires self.valid(),
        ensures
            match out {
                Some(root) => self.stack_view().len() == 1
                    && self.stack_view()[0].0.height == expected_height
                    && self.stack_view()[0].1 == root,
                None => true,
            },
    {
        if self.len == 1 && self.peaks[0].height == expected_height {
            Some(self.hashes[0])
        } else {
            None
        }
    }
}

impl Default for MerkleStack {
    fn default() -> (out: Self)
        ensures
            out.valid(),
            out.view() == Seq::<(u8, NodeHash)>::empty(),
            strict_height_stack(out.view()),
    {
        Self::new()
    }
}

impl Default for TrackedMerkleStack {
    fn default() -> (out: Self)
        ensures
            out.valid(),
            out.stack_view() == Seq::<(Peak, NodeHash)>::empty(),
            out.recorded_view() == Seq::<(Peak, NodeHash)>::empty(),
    {
        Self::new()
    }
}

} // verus!
