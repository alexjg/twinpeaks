//! Aligned dyadic intervals (`Block`), minimal interval covers (`CoverIter`), and prefix covers (`peaks`).
//!
//! Both the binary Merkle tree and the GGM blinding-salt tree in Twin Peaks address subtrees by
//! aligned dyadic intervals, called blocks (`Block { height, start }`), representing leaf indices
//! `[start, start + 2^height)` where `2^height` divides `start` and `start + 2^height < 2^64`.
//!
//! Any contiguous leaf range `[pos, pos + rem)` decomposes uniquely left-to-right into a minimal
//! sequence of aligned dyadic blocks (`cover(pos, rem)`), streamed in `O(1)` memory by
//! [`CoverIter`]:
//!
//! - For a prefix `[0, n)`, [`peaks`]`(n) = cover(0, n)` yields `popcount(n)` blocks in strictly
//!   decreasing height order (matching the `1`-bits of `n`).
//! - Appending the `n`-th leaf (at index `n - 1`) completes [`step_block`]`(n)`, the last block of
//!   `peaks(n)`, with height `ctz(n)`.
//! - Any arbitrary hidden or revealed run `[pos, pos + c)` in a [`PeakProof`](crate::PeakProof)
//!   has at most `2 * height` blocks in its minimal dyadic cover.

#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/block.rs"]
pub mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub use verus_proofs::{
    aligned_mask_iff, block_end_excl, block_size, block_subset, block_valid, peaks_extension, pow2,
    pow2_64_eq, pow2_divides, pow2_mod_add, pow2_mod_odd_multiple, pow2_mod_weaken, pow2_mono,
    pow2_pos, pow2_strict_mono, pow2_u64_shift, spec_cover, spec_cover_valid_tiling, spec_peaks,
    spec_peaks_extension, spec_peaks_len_bound, spec_step_block, spec_step_block_valid,
    spec_step_height, spec_step_height_lt_64, spec_step_height_maximal, spec_step_height_props,
    spec_tree_height, spec_tree_height_le_63, spec_tree_height_props, spec_tree_height_unique,
    valid_tiling,
};

verus! {

/// Maximum written leaf count supported in a single writer sequence (`2^63`).
///
/// Bounding sequences by `2^63` guarantees that every leaf index `k < MAX_LEAVES` and every padded
/// tree capacity `2^H <= MAX_LEAVES` fits in an unsigned 64-bit integer without overflow.
pub const MAX_LEAVES: u64 = 1u64 << 63;

/// An aligned dyadic leaf interval `[start, start + 2^height)`.
///
/// Valid blocks satisfy `height < 64`, `start % 2^height == 0`, and `start + 2^height < 2^64`
/// (checked by [`Block::is_valid`] and enforced by [`Block::new`]).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct Block {
    /// Binary subtree height (`0` for a single leaf, `height < 64` for valid blocks).
    pub height: u8,
    /// Inclusive starting leaf index, aligned to a multiple of `2^height`.
    pub start: u64,
}

impl Block {
    /// Return `true` iff `height < 64`, `2^height` divides `start`, and `start + 2^height < 2^64`.
    pub fn is_valid(&self) -> (out: bool)
        ensures out == block_valid(*self),
    {
        if self.height >= 64 {
            return false;
        }
        proof {
            pow2_u64_shift(self.height);
            pow2_64_eq();
            aligned_mask_iff(self.start, self.height);
        }
        let size = 1u64 << self.height;
        if (self.start & (size - 1)) != 0 {
            return false;
        }
        // `start + 2^height < 2^64` iff `start <= u64::MAX - size`.
        self.start <= u64::MAX - size
    }

    /// Construct a validated `Block`, returning `None` if alignment or `u64` bounds fail.
    pub fn new(height: u8, start: u64) -> (out: Option<Self>)
        ensures
            match out {
                Some(blk) => blk == Block { height, start } && block_valid(blk),
                None => !block_valid(Block { height, start }),
            },
    {
        let blk = Block { height, start };
        if blk.is_valid() {
            Some(blk)
        } else {
            None
        }
    }

    /// Exclusive upper leaf bound `start + 2^height`.
    pub fn end_excl(&self) -> (out: u64)
        requires block_valid(*self),
        ensures out as nat == block_end_excl(*self),
    {
        proof {
            pow2_u64_shift(self.height);
            pow2_64_eq();
        }
        self.start + (1u64 << self.height)
    }

    /// Return `true` iff `self` is a sub-interval of `anc`.
    pub fn is_subset_of(&self, anc: &Block) -> (out: bool)
        requires block_valid(*self), block_valid(*anc),
        ensures out == block_subset(*self, *anc),
    {
        self.start >= anc.start && self.end_excl() <= anc.end_excl()
    }
}

/// Compute the largest `h < 64` such that `2^h` divides `pos` and `2^h <= rem`.
///
/// Selects the height of the leftmost maximal aligned dyadic block starting at `pos` that fits
/// inside `[pos, pos + rem)`.
pub fn step_height(pos: u64, rem: u64) -> (out: u8)
    requires rem >= 1,
    ensures
        out < 64,
        out as nat == spec_step_height(pos as nat, rem as nat),
        pow2(out as nat) <= rem as nat,
        (pos as nat) % pow2(out as nat) == 0,
{
    proof {
        spec_step_height_props(pos as nat, rem as nat);
        spec_step_height_lt_64(pos, rem);
    }
    let mut h: u8 = 0;
    loop
        invariant
            h < 64,
            pow2(h as nat) <= rem as nat,
            (pos as nat) % pow2(h as nat) == 0,
            h as nat <= spec_step_height(pos as nat, rem as nat),
            spec_step_height(pos as nat, rem as nat) < 64,
            pow2(spec_step_height(pos as nat, rem as nat)) <= rem as nat,
            (pos as nat) % pow2(spec_step_height(pos as nat, rem as nat)) == 0,
        ensures
            h < 64,
            h as nat == spec_step_height(pos as nat, rem as nat),
            pow2(h as nat) <= rem as nat,
            (pos as nat) % pow2(h as nat) == 0,
        decreases 63 - h,
    {
        if h == 63 {
            break;
        }
        let next_h: u8 = h + 1;
        proof { pow2_u64_shift(next_h); }
        let next_size: u64 = 1u64 << next_h;
        if rem < next_size || (pos & (next_size - 1)) != 0 {
            proof {
                if (h as nat) < spec_step_height(pos as nat, rem as nat) {
                    let sh = spec_step_height(pos as nat, rem as nat);
                    pow2_mono(next_h as nat, sh);
                    pow2_divides(next_h as nat, sh);
                    let p1 = pow2(next_h as nat);
                    let p2 = pow2(sh);
                    pow2_pos(next_h as nat);
                    pow2_pos(sh);
                    let q = (pos as nat) / p2;
                    let r = p2 / p1;
                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(pos as int, p2 as int);
                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(p2 as int, p1 as int);
                    assert((pos as nat) == (q * r) * p1) by (nonlinear_arith)
                        requires (pos as int) == (p2 as int) * (q as int),
                            (p2 as int) == (p1 as int) * (r as int);
                    vstd::arithmetic::div_mod::lemma_mod_multiples_basic((q * r) as int, p1 as int);
                    aligned_mask_iff(pos, next_h);
                    assert(((next_size - 1) as u64) == sub(1u64 << next_h, 1u64));
                    assert(false);
                }
            }
            break;
        }
        proof {
            aligned_mask_iff(pos, next_h);
            assert(((next_size - 1) as u64) == sub(1u64 << next_h, 1u64));
            spec_step_height_maximal(pos as nat, rem as nat, next_h as nat);
        }
        h = next_h;
    }
    h
}

/// Zero-allocation iterator over the minimal aligned dyadic cover `cover(pos, rem)`.
///
/// Yields the unique left-to-right sequence of maximal aligned [`Block`] blocks tiling
/// `[pos, pos + rem)` in `O(1)` stack space via [`CoverIter::next_block`].
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct CoverIter {
    /// Current start leaf index of the remaining untiled suffix.
    pub pos: u64,
    /// Number of leaves remaining to cover starting at `pos`.
    pub rem: u64,
}

impl CoverIter {
    /// Create an iterator covering `[pos, pos + rem)`.
    pub fn new(pos: u64, rem: u64) -> (out: Self)
        requires (pos as nat) + (rem as nat) < pow2(64),
        ensures
            out.pos == pos,
            out.rem == rem,
    {
        Self { pos, rem }
    }

    pub open spec fn spec_remaining(&self) -> Seq<Block> {
        spec_cover(self.pos as nat, self.rem as nat)
    }

    /// Advance the cursor and yield the next aligned [`Block`] of `cover(pos, rem)`, or `None`
    /// when `self.rem == 0`.
    pub fn next_block(&mut self) -> (out: Option<Block>)
        requires (old(self).pos as nat) + (old(self).rem as nat) < pow2(64),
        ensures
            (final(self).pos as nat) + (final(self).rem as nat) < pow2(64),
            match out {
                None => old(self).rem == 0 && *final(self) == *old(self)
                    && old(self).spec_remaining().len() == 0,
                Some(blk) => {
                    &&& old(self).rem > 0
                    &&& block_valid(blk)
                    &&& blk.start == old(self).pos
                    &&& old(self).spec_remaining().len() > 0
                    &&& old(self).spec_remaining()[0] == blk
                    &&& final(self).spec_remaining() == old(self).spec_remaining().skip(1)
                    &&& final(self).rem < old(self).rem
                    &&& final(self).pos as nat == old(self).pos as nat + block_size(blk)
                    &&& final(self).rem as nat == old(self).rem as nat - block_size(blk)
                }
            },
    {
        if self.rem == 0 {
            return None;
        }
        let h = step_height(self.pos, self.rem);
        proof {
            pow2_u64_shift(h);
            pow2_64_eq();
        }
        let step = 1u64 << h;
        let blk = Block { height: h, start: self.pos };
        let ghost before = self.spec_remaining();
        self.pos += step;
        self.rem -= step;
        proof {
            assert(before[0] == blk);
            assert(before.skip(1) =~= self.spec_remaining());
        }
        Some(blk)
    }
}

/// Fixed-capacity stack buffer holding up to 64 [`Block`] blocks (such as `peaks(n)`).
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct Blocks {
    entries: [Block; 64],
    len: usize,
}

impl Blocks {
    pub closed spec fn valid(&self) -> bool {
        self.len <= 64
    }

    pub closed spec fn view(&self) -> Seq<Block> {
        self.entries@.take(self.len as int)
    }

    /// Number of active blocks stored (`0..=64`).
    pub fn len(&self) -> (out: usize)
        requires self.valid(),
        ensures out as nat == self.view().len(),
    {
        self.len
    }

    /// Return the `idx`-th [`Block`].
    pub fn get(&self, idx: usize) -> (out: Block)
        requires
            self.valid(),
            idx < self.view().len(),
        ensures out == self.view()[idx as int],
    {
        self.entries[idx]
    }

    /// Construct a 1-element `Blocks` containing `[blk]`.
    pub fn singleton(blk: Block) -> (out: Self)
        requires block_valid(blk),
        ensures
            out.valid(),
            out.view() == seq![blk],
            valid_tiling(blk.start as nat, block_size(blk), out.view()),
    {
        let mut entries = [Block { height: 0, start: 0 }; 64];
        entries[0] = blk;
        let out = Self { entries, len: 1 };
        proof {
            assert(out.view() =~= seq![blk]);
            assert(out.view()[0] == blk);
            assert(out.view().skip(1) =~= Seq::empty());
            assert(valid_tiling(blk.start as nat + block_size(blk), 0, out.view().skip(1)));
        }
        out
    }
}

/// Compute the minimal binary Merkle tree height `H = ceil_log2(n)` (`0 <= H <= 63`) such that
/// `n <= 2^H`.
pub fn tree_height(n: u64) -> (out: u8)
    requires
        n >= 1,
        n <= MAX_LEAVES,
    ensures
        out < 64,
        out as nat == spec_tree_height(n as nat),
        (n as nat) <= pow2(out as nat),
        out > 0 ==> pow2((out - 1) as nat) < (n as nat),
{
    proof {
        pow2_u64_shift(63);
        spec_tree_height_le_63(n);
    }
    let mut h: u8 = 0;
    loop
        invariant
            h < 64,
            n >= 1,
            n <= MAX_LEAVES,
            h > 0 ==> pow2((h - 1) as nat) < (n as nat),
        ensures
            h < 64,
            (n as nat) <= pow2(h as nat),
            h > 0 ==> pow2((h - 1) as nat) < (n as nat),
        decreases 63 - h,
    {
        proof { pow2_u64_shift(h); }
        let cap: u64 = 1u64 << h;
        if cap >= n {
            break;
        }
        // Since `cap < n <= MAX_LEAVES = 1 << 63`, `h < 63`.
        h += 1;
    }
    proof {
        spec_tree_height_unique(n as nat, h as nat);
    }
    h
}

/// Return the newly completed aligned dyadic block ending at `n`:
/// `Block { height: ctz(n), start: n - 2^ctz(n) }`.
///
/// This is always the last block of [`peaks`]`(n)` and contains leaf `n - 1` as its rightmost
/// leaf.
pub fn step_block(n: u64) -> (out: Block)
    requires
        n >= 1,
        n <= MAX_LEAVES,
    ensures
        out == spec_step_block(n as nat),
        block_valid(out),
        block_end_excl(out) == n as nat,
        block_subset(Block { height: 0, start: (n - 1) as u64 }, out),
{
    proof { spec_step_block_valid(n); }
    let h = step_height(n, n);
    proof { pow2_u64_shift(h); }
    let sz: u64 = 1u64 << h;
    Block { height: h, start: n - sz }
}

/// Compute `peaks(n) = cover(0, n)` into a stack-allocated [`Blocks`] buffer (`popcount(n)` blocks,
/// tallest first, zero heap allocations).
pub fn peaks(n: u64) -> (out: Blocks)
    ensures
        out.valid(),
        out.view() == spec_peaks(n as nat),
        valid_tiling(0, n as nat, out.view()),
{
    proof {
        pow2_64_eq();
        spec_peaks_len_bound(n);
        spec_cover_valid_tiling(0, n);
    }
    let mut entries = [Block { height: 0, start: 0 }; 64];
    let mut len: usize = 0;
    let mut iter = CoverIter::new(0, n);
    let ghost target = spec_peaks(n as nat);
    while iter.rem > 0
        invariant
            (iter.pos as nat) + (iter.rem as nat) < pow2(64),
            len <= 64,
            target == spec_peaks(n as nat),
            target.len() <= 64,
            len as nat + iter.spec_remaining().len() == target.len(),
            entries@.take(len as int) + iter.spec_remaining() =~= target,
        decreases iter.rem,
    {
        let ghost prev_rem = iter.spec_remaining();
        let blk = match iter.next_block() {
            Some(blk) => blk,
            None => {
                assert(false);
                Block { height: 0, start: 0 }
            }
        };
        entries[len] = blk;
        len += 1;
        proof {
            assert(entries@.take(len as int) =~= entries@.take((len - 1) as int).push(blk));
            assert(entries@.take(len as int) + iter.spec_remaining()
                =~= entries@.take((len - 1) as int) + prev_rem);
        }
    }
    let out = Blocks { entries, len };
    proof {
        assert(iter.spec_remaining().len() == 0);
        assert(out.view() =~= target);
    }
    out
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec::Vec;

    fn peaks_vec(p: &Blocks) -> Vec<Block> {
        (0..p.len()).map(|i| p.get(i)).collect()
    }

    fn cover_vec(pos: u64, rem: u64) -> Vec<Block> {
        let mut it = CoverIter::new(pos, rem);
        let mut out = Vec::new();
        while let Some(blk) = it.next_block() {
            out.push(blk);
        }
        out
    }

    fn blk(height: u8, start: u64) -> Block {
        Block { height, start }
    }

    #[test]
    fn peaks_matches_binary_decomposition() {
        assert_eq!(peaks(0).len(), 0);
        assert_eq!(peaks_vec(&peaks(1)), [blk(0, 0)]);
        assert_eq!(peaks_vec(&peaks(7)), [blk(2, 0), blk(1, 4), blk(0, 6)]);
        assert_eq!(peaks_vec(&peaks(8)), [blk(3, 0)]);
        assert_eq!(peaks(15).len(), 4);
        assert_eq!(peaks(16).len(), 1);
        assert_eq!(peaks(u64::MAX).len(), 64);
    }

    #[test]
    fn step_block_and_tree_height() {
        assert_eq!(step_block(7), blk(0, 6));
        assert_eq!(step_block(8), blk(3, 0));
        assert_eq!(tree_height(1), 0);
        assert_eq!(tree_height(2), 1);
        assert_eq!(tree_height(3), 2);
        assert_eq!(tree_height(4), 2);
        assert_eq!(tree_height(5), 3);
        assert_eq!(tree_height(7), 3);
    }

    #[test]
    fn cover_of_unaligned_runs() {
        // Arbitrary non-zero-aligned run [3, 8) (pos = 3, rem = 5).
        assert_eq!(cover_vec(3, 5), [blk(0, 3), blk(2, 4)]);
        // H = 10, n = 600, fork keeping [0, 521): the hidden suffix [521, 1024).
        assert_eq!(
            cover_vec(521, 503),
            [
                blk(0, 521),
                blk(1, 522),
                blk(2, 524),
                blk(4, 528),
                blk(5, 544),
                blk(6, 576),
                blk(7, 640),
                blk(8, 768),
            ]
        );
    }

    #[test]
    fn cover_handles_height_62_sparse_hidden_run() {
        let hidden_len = (1u64 << 62) - 2;
        let blocks = cover_vec(0, hidden_len);
        assert_eq!(blocks.len(), 61);
        assert_eq!(blocks[0], blk(61, 0));
        assert_eq!(blocks[60], blk(1, hidden_len - 2));
    }
}
