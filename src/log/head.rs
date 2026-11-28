//! The MMR state of a log: its length and the roots of its peaks.
use crate::block::Peak;
#[cfg(verus_keep_ghost)]
use crate::block::{peak_valid, pow2_64_eq};
use crate::domain::{hash_bag, hash_node};
use crate::types::{Error, NodeHash};
use alloc::vec::Vec;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// The head of a log: its length and the roots of its peaks, tallest first.
///
/// This is everything a writer needs to continue a log, and what every holder
/// keeps; it contains no secrets.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct Head {
    n: u64,
    peaks: [Peak; 64],
    roots: [NodeHash; 64],
    len: usize,
}

/// Push one leaf `(Peak { height: 0, start: idx }, leaf_hash)` onto a writer peak stack,
/// merging equal-height twin peaks and optionally recording the merged left-sibling hashes
/// (tallest-first).
#[verifier::spinoff_prover]
fn push_leaf(
    peaks: &mut [Peak; 64],
    roots: &mut [NodeHash; 64],
    len: &mut usize,
    idx: u64,
    leaf_hash: NodeHash,
    record_siblings: bool,
) -> (out: Result<Vec<NodeHash>, Error>)
    requires
        *old(len) <= 64,
        idx < u64::MAX,
        forall|i: int| 0 <= i < *old(len) ==> peak_valid(old(peaks)[i]),
    ensures
        *final(len) <= 64,
        out is Ok ==> ({
            &&& *final(len) >= 1
            &&& forall|i: int| 0 <= i < *final(len) ==> peak_valid(final(peaks)[i])
        }),
{
    proof { pow2_64_eq(); }
    let mut cur_pk = Peak { height: 0, start: idx };
    let mut cur_root = leaf_hash;
    let mut sibs_rev: Vec<NodeHash> = Vec::new();
    while *len > 0 && peaks[*len - 1].height == cur_pk.height
        invariant
            *len <= 64,
            peak_valid(cur_pk),
            forall|i: int| 0 <= i < *len ==> peak_valid(peaks[i]),
        decreases *len,
    {
        if cur_pk.height >= 63 {
            return Err(Error::InvalidPeak);
        }
        let top_idx = *len - 1;
        let left_pk = peaks[top_idx];
        let left_root = roots[top_idx];
        let next_h = cur_pk.height + 1;
        let next_pk = match Peak::new(next_h, left_pk.start) {
            Some(pk) => pk,
            None => return Err(Error::InvalidPeak),
        };
        if record_siblings {
            sibs_rev.push(left_root);
        }
        *len = top_idx;
        cur_pk = next_pk;
        cur_root = hash_node(&left_root, &cur_root);
    }
    if *len >= 64 {
        return Err(Error::InvalidPeak);
    }
    let idx_slot = *len;
    peaks[idx_slot] = cur_pk;
    roots[idx_slot] = cur_root;
    *len = idx_slot + 1;

    // Reverse `sibs_rev` so sibling hashes are tallest-first (left-to-right)!
    let mut sibs: Vec<NodeHash> = Vec::with_capacity(sibs_rev.len());
    let mut k = sibs_rev.len();
    while k > 0
        invariant k <= sibs_rev.len(),
        decreases k,
    {
        k -= 1;
        sibs.push(sibs_rev[k]);
    }
    Ok(sibs)
}

impl Head {
    pub closed spec fn inv(&self) -> bool {
        &&& self.len <= 64
        &&& forall|i: int| 0 <= i < self.len ==> peak_valid(self.peaks[i])
    }

    pub closed spec fn n_spec(&self) -> u64 {
        self.n
    }

    pub closed spec fn len_spec(&self) -> usize {
        self.len
    }

    /// The head of an empty log.
    pub fn new() -> (out: Self)
        ensures
            out.inv(),
            out.n_spec() == 0,
    {
        Self {
            n: 0,
            peaks: [Peak { height: 0, start: 0 }; 64],
            roots: [NodeHash([0u8; 32]); 64],
            len: 0,
        }
    }

    /// Number of leaves in the log.
    pub fn n(&self) -> (out: u64)
        ensures out == self.n_spec(),
    {
        self.n
    }

    /// Number of peaks.
    pub fn peak_count(&self) -> (out: usize)
        ensures out == self.len_spec(),
    {
        self.len
    }

    /// The peak at `idx`, tallest first.
    pub fn peak(&self, idx: usize) -> (out: (Peak, NodeHash))
        requires
            self.inv(),
            idx < self.len_spec(),
        ensures peak_valid(out.0),
    {
        (self.peaks[idx], self.roots[idx])
    }

    /// Bag the roots of peaks `from .. to` onto `left`, oldest first.
    pub fn bag_range(&self, left: Option<NodeHash>, from: usize, to: usize) -> (out: Option<NodeHash>)
        requires
            self.inv(),
            to <= self.len_spec(),
    {
        let mut acc = left;
        let mut i = from;
        while i < to
            invariant
                self.inv(),
                to <= self.len,
            decreases to - i,
        {
            acc = match acc {
                None => Some(self.roots[i]),
                Some(a) => Some(hash_bag(&a, &self.roots[i])),
            };
            i += 1;
        }
        acc
    }

    /// The bagged root of the whole log, or `None` when it is empty.
    pub fn root(&self) -> (out: Option<NodeHash>)
        requires self.inv(),
    {
        self.bag_range(None, 0, self.len)
    }

    /// Append one leaf hash. Returns the roots of the peaks it merged with,
    /// tallest first: the hidden cover of the new peak up to the new leaf.
    pub fn push(&mut self, leaf: NodeHash) -> (out: Result<Vec<NodeHash>, Error>)
        requires old(self).inv(),
        ensures
            final(self).inv(),
            out is Ok ==> final(self).n_spec() == old(self).n_spec() + 1,
            out is Err ==> *final(self) == *old(self),
    {
        if self.n == u64::MAX {
            return Err(Error::InvalidPeak);
        }
        let mut next = *self;
        let sibs = push_leaf(&mut next.peaks, &mut next.roots, &mut next.len, self.n, leaf, true)?;
        next.n = self.n + 1;
        *self = next;
        Ok(sibs)
    }
}

} // verus!

#[cfg(not(verus_keep_ghost))]
impl Default for Head {
    fn default() -> Self {
        Self::new()
    }
}
