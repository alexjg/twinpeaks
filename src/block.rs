//! Aligned dyadic intervals (`Peak`), minimal interval covers (`CoverIter`), and prefix peaks.
//!
//! Both the binary Merkle tree and the GGM blinding-salt tree in Twin Peaks address subtrees by
//! aligned **dyadic intervals** (`Peak { height, start }`), representing leaf indices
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
//!
//! # Examples
//!
//! ```
//! use twinpeaks::block::{CoverIter, Peak, peaks, step_block, tree_height};
//!
//! // Prefix cover of n = 7 = 4 + 2 + 1:
//! let p7 = peaks(7);
//! assert_eq!(
//!     p7.as_slice(),
//!     &[
//!         Peak { height: 2, start: 0 }, // [0, 4)
//!         Peak { height: 1, start: 4 }, // [4, 6)
//!         Peak { height: 0, start: 6 }, // [6, 7)
//!     ]
//! );
//! assert_eq!(step_block(7), Peak { height: 0, start: 6 });
//! assert_eq!(step_block(8), Peak { height: 3, start: 0 });
//! assert_eq!(tree_height(7), 3);
//!
//! // Arbitrary non-zero-aligned run [3, 8) (pos = 3, rem = 5):
//! let blocks: Vec<Peak> = CoverIter::new(3, 5).collect();
//! assert_eq!(blocks, vec![Peak { height: 0, start: 3 }, Peak { height: 2, start: 4 }]);
//! ```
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
    aligned_mask_iff, peak_contains, peak_end_excl, peak_size, peak_subset, peak_valid, pow2,
    pow2_64_eq, pow2_divides, pow2_mono, pow2_pos, pow2_strict_mono, pow2_u64_shift, spec_cover,
    spec_cover_valid_tiling, spec_peaks, spec_peaks_len_bound, spec_step_block,
    spec_step_block_valid, spec_step_height, spec_step_height_lt_64, spec_step_height_maximal,
    spec_step_height_props, spec_tree_height, spec_tree_height_le_63, spec_tree_height_props,
    spec_tree_height_unique, valid_tiling,
};

verus! {

/// Maximum written leaf count supported in a single writer sequence (`2^63`).
///
/// Bounding sequences by `2^63` guarantees that every leaf index `k < MAX_LEAVES` and every padded
/// tree capacity `2^H <= MAX_LEAVES` fits in an unsigned 64-bit integer without overflow.
pub const MAX_LEAVES: u64 = 1u64 << 63;

/// An aligned dyadic leaf interval `[start, start + 2^height)`.
///
/// Valid peaks satisfy `height < 64`, `start % 2^height == 0`, and `start + 2^height < 2^64`
/// (checked by [`Peak::is_valid`] and enforced by [`Peak::new`]).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct Peak {
    /// Binary subtree height (`0` for a single leaf, `height < 64` for valid peaks).
    pub height: u8,
    /// Inclusive starting leaf index, aligned to a multiple of `2^height`.
    pub start: u64,
}

impl Peak {
    /// Return `true` iff `height < 64`, `2^height` divides `start`, and `start + 2^height < 2^64`.
    pub fn is_valid(&self) -> (out: bool)
        ensures out == peak_valid(*self),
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

    /// Construct a validated `Peak`, returning `None` if alignment or `u64` bounds fail.
    pub fn new(height: u8, start: u64) -> (out: Option<Self>)
        ensures
            match out {
                Some(pk) => pk == Peak { height, start } && peak_valid(pk),
                None => !peak_valid(Peak { height, start }),
            },
    {
        let pk = Peak { height, start };
        if pk.is_valid() {
            Some(pk)
        } else {
            None
        }
    }

    /// Number of leaves `2^height` spanned by this peak.
    ///
    /// # Panics / Preconditions
    ///
    /// `self.height` must be `< 64` (always true when `self.is_valid()`).
    pub fn size(&self) -> (out: u64)
        requires self.height < 64,
        ensures out as nat == peak_size(*self),
    {
        proof { pow2_u64_shift(self.height); }
        1u64 << self.height
    }

    /// Exclusive upper leaf bound `start + 2^height`.
    ///
    /// # Panics / Preconditions
    ///
    /// `self.is_valid()` must be `true` so `start + 2^height` does not overflow `u64`.
    pub fn end_excl(&self) -> (out: u64)
        requires peak_valid(*self),
        ensures out as nat == peak_end_excl(*self),
    {
        proof {
            pow2_u64_shift(self.height);
            pow2_64_eq();
        }
        self.start + (1u64 << self.height)
    }

    /// Inclusive upper leaf index `start + 2^height - 1`.
    ///
    /// # Panics / Preconditions
    ///
    /// `self.is_valid()` must be `true`.
    pub fn end_incl(&self) -> (out: u64)
        requires peak_valid(*self),
        ensures out as nat == peak_end_excl(*self) - 1,
    {
        proof { pow2_pos(self.height as nat); }
        self.end_excl() - 1
    }

    /// Return `true` iff leaf index `idx` lies in `[start, start + 2^height)`.
    ///
    /// # Panics / Preconditions
    ///
    /// `self.is_valid()` must be `true`.
    pub fn contains_index(&self, idx: u64) -> (out: bool)
        requires peak_valid(*self),
        ensures out == peak_contains(*self, idx as nat),
    {
        idx >= self.start && idx < self.end_excl()
    }

    /// Return `true` iff `self` is a sub-interval of `anc`.
    ///
    /// # Panics / Preconditions
    ///
    /// Both `self.is_valid()` and `anc.is_valid()` must be `true`.
    pub fn is_subset_of(&self, anc: &Peak) -> (out: bool)
        requires peak_valid(*self), peak_valid(*anc),
        ensures out == peak_subset(*self, *anc),
    {
        self.start >= anc.start && self.end_excl() <= anc.end_excl()
    }
}

/// Compute the largest `h < 64` such that `2^h` divides `pos` and `2^h <= rem`.
///
/// Selects the height of the leftmost maximal aligned dyadic block starting at `pos` that fits
/// inside `[pos, pos + rem)`.
///
/// # Preconditions
///
/// `rem` must be `>= 1` (for `rem == 0`, returns `0`).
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
/// Yields the unique left-to-right sequence of maximal aligned [`Peak`] blocks tiling
/// `[pos, pos + rem)` in `O(1)` stack space. Implements [`Iterator<Item = Peak>`](core::iter::Iterator)
/// in normal Rust builds and exposes [`CoverIter::next_peak`] for Verus callers.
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
    ///
    /// # Panics / Preconditions
    ///
    /// `pos + rem` must not overflow `u64` (`pos as u128 + rem as u128 <= u64::MAX as u128`).
    pub fn new(pos: u64, rem: u64) -> (out: Self)
        requires (pos as nat) + (rem as nat) < pow2(64),
        ensures
            out.pos == pos,
            out.rem == rem,
    {
        Self { pos, rem }
    }

    pub open spec fn spec_remaining(&self) -> Seq<Peak> {
        spec_cover(self.pos as nat, self.rem as nat)
    }

    /// Advance the cursor and yield the next aligned [`Peak`] of `cover(pos, rem)`, or `None`
    /// when `self.rem == 0`.
    ///
    /// # Panics / Preconditions
    ///
    /// `self.pos + self.rem` must fit in `u64` (preserved automatically when constructed via
    /// [`CoverIter::new`] with valid bounds).
    pub fn next_peak(&mut self) -> (out: Option<Peak>)
        requires (old(self).pos as nat) + (old(self).rem as nat) < pow2(64),
        ensures
            (final(self).pos as nat) + (final(self).rem as nat) < pow2(64),
            match out {
                None => old(self).rem == 0 && *final(self) == *old(self)
                    && old(self).spec_remaining().len() == 0,
                Some(pk) => {
                    &&& old(self).rem > 0
                    &&& peak_valid(pk)
                    &&& old(self).spec_remaining().len() > 0
                    &&& old(self).spec_remaining()[0] == pk
                    &&& final(self).spec_remaining() == old(self).spec_remaining().skip(1)
                    &&& final(self).rem < old(self).rem
                    &&& final(self).pos as nat == old(self).pos as nat + peak_size(pk)
                    &&& final(self).rem as nat == old(self).rem as nat - peak_size(pk)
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
        let pk = Peak { height: h, start: self.pos };
        let ghost before = self.spec_remaining();
        self.pos += step;
        self.rem -= step;
        proof {
            assert(before[0] == pk);
            assert(before.skip(1) =~= self.spec_remaining());
        }
        Some(pk)
    }
}

/// Fixed-capacity stack buffer holding up to 64 [`Peak`] blocks (such as `peaks(n)`).
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct Peaks {
    entries: [Peak; 64],
    len: usize,
}

impl Peaks {
    pub closed spec fn valid(&self) -> bool {
        self.len <= 64
    }

    pub closed spec fn view(&self) -> Seq<Peak> {
        self.entries@.take(self.len as int)
    }

    /// Number of active peaks stored (`0..=64`).
    pub fn len(&self) -> (out: usize)
        requires self.valid(),
        ensures out as nat == self.view().len(),
    {
        self.len
    }

    /// Return `true` iff this collection contains zero peaks (`n == 0`).
    pub fn is_empty(&self) -> (out: bool)
        requires self.valid(),
        ensures out == (self.view().len() == 0),
    {
        self.len == 0
    }

    /// Return the `idx`-th [`Peak`].
    ///
    /// # Panics / Preconditions
    ///
    /// Panics if `idx >= self.len()`.
    pub fn get(&self, idx: usize) -> (out: Peak)
        requires
            self.valid(),
            idx < self.view().len(),
        ensures out == self.view()[idx as int],
    {
        self.entries[idx]
    }

    /// Construct a 1-element `Peaks` containing `[pk]`.
    ///
    /// # Preconditions
    ///
    /// `pk.is_valid()` must be `true`.
    pub fn singleton(pk: Peak) -> (out: Self)
        requires peak_valid(pk),
        ensures
            out.valid(),
            out.view() == seq![pk],
            valid_tiling(pk.start as nat, peak_size(pk), out.view()),
    {
        let mut entries = [Peak { height: 0, start: 0 }; 64];
        entries[0] = pk;
        let out = Self { entries, len: 1 };
        proof {
            assert(out.view() =~= seq![pk]);
            assert(out.view()[0] == pk);
            assert(out.view().skip(1) =~= Seq::empty());
            assert(valid_tiling(pk.start as nat + peak_size(pk), 0, out.view().skip(1)));
        }
        out
    }
}

/// Compute the minimal binary Merkle tree height `H = ceil_log2(n)` (`0 <= H <= 63`) such that
/// `n <= 2^H`.
///
/// # Preconditions
///
/// `1 <= n <= MAX_LEAVES` (`2^63`). (For `n == 0`, returns `0`; for `n > MAX_LEAVES`, saturates at
/// `63`.)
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
/// `Peak { height: ctz(n), start: n - 2^ctz(n) }`.
///
/// This is always the last block of [`peaks`]`(n)` and contains leaf `n - 1` as its rightmost
/// leaf.
///
/// # Panics / Preconditions
///
/// `1 <= n <= MAX_LEAVES` (`2^63`). Passing `n == 0` underflows `n - 1`.
pub fn step_block(n: u64) -> (out: Peak)
    requires
        n >= 1,
        n <= MAX_LEAVES,
    ensures
        out == spec_step_block(n as nat),
        peak_valid(out),
        peak_end_excl(out) == n as nat,
        peak_subset(Peak { height: 0, start: (n - 1) as u64 }, out),
{
    proof { spec_step_block_valid(n); }
    let h = step_height(n, n);
    proof { pow2_u64_shift(h); }
    let sz: u64 = 1u64 << h;
    Peak { height: h, start: n - sz }
}

/// Compute `peaks(n) = cover(0, n)` into a stack-allocated [`Peaks`] buffer (`popcount(n)` blocks,
/// tallest first, zero heap allocations).
pub fn peaks(n: u64) -> (out: Peaks)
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
    let mut entries = [Peak { height: 0, start: 0 }; 64];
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
        let pk = match iter.next_peak() {
            Some(pk) => pk,
            None => {
                assert(false);
                Peak { height: 0, start: 0 }
            }
        };
        entries[len] = pk;
        len += 1;
        proof {
            assert(entries@.take(len as int) =~= entries@.take((len - 1) as int).push(pk));
            assert(entries@.take(len as int) + iter.spec_remaining()
                =~= entries@.take((len - 1) as int) + prev_rem);
        }
    }
    let out = Peaks { entries, len };
    proof {
        assert(iter.spec_remaining().len() == 0);
        assert(out.view() =~= target);
    }
    out
}

} // verus!

#[cfg(not(verus_keep_ghost))]
impl Iterator for CoverIter {
    type Item = Peak;

    fn next(&mut self) -> Option<Self::Item> {
        self.next_peak()
    }
}

#[cfg(not(verus_keep_ghost))]
impl Peaks {
    /// Borrow the active peaks as a contiguous slice `&[Peak]` (ordered tallest-first for
    /// [`peaks`]`(n)`).
    pub fn as_slice(&self) -> &[Peak] {
        &self.entries[..self.len]
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn peaks_matches_binary_decomposition() {
        assert!(peaks(0).is_empty());
        assert_eq!(
            peaks(1).as_slice(),
            &[Peak {
                height: 0,
                start: 0
            }]
        );
        assert_eq!(
            peaks(7).as_slice(),
            &[
                Peak {
                    height: 2,
                    start: 0
                },
                Peak {
                    height: 1,
                    start: 4
                },
                Peak {
                    height: 0,
                    start: 6
                },
            ]
        );
        assert_eq!(
            peaks(8).as_slice(),
            &[Peak {
                height: 3,
                start: 0
            }]
        );
        assert_eq!(peaks(u64::MAX).len(), 64);
    }

    #[test]
    fn cover_handles_height_62_sparse_hidden_run() {
        let hidden_len = (1u64 << 62) - 2;
        let blocks: alloc::vec::Vec<Peak> = CoverIter::new(0, hidden_len).collect();
        assert_eq!(blocks.len(), 61);
        assert_eq!(
            blocks[0],
            Peak {
                height: 61,
                start: 0
            }
        );
        assert_eq!(
            blocks[60],
            Peak {
                height: 1,
                start: hidden_len - 2
            }
        );
    }
}
