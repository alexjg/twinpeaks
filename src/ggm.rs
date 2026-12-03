//! GGM binary blinding-salt tree: point derivation, spine caching, and streaming cursors.
//!
//! Each writer sequence owns a parallel binary Goldreich–Goldwasser–Micali (GGM) PRF tree rooted
//! at its secret height-64 [`RootSeed`](crate::RootSeed) (`[0, 2^64)`). Every aligned dyadic block
//! `(h, p)` (`h > 0`) derives two independent 16-octet child [`Seed`] values via keyed BLAKE3:
//!
//! - left child `(h - 1, p)` via [`ggm_left`], and
//! - right child `(h - 1, p + 2^(h - 1))` via [`ggm_right`].
//!
//! Height-0 seeds `(0, i)` act as 128-bit leaf blinding salts passed to
//! [`hash_leaf`](crate::domain::hash_leaf). Revealing the seed for an aligned subtree discloses
//! all leaf salts inside that subtree while keeping sibling subtrees pseudorandom.
//!
//! This module provides three zero-heap-allocation ways to traverse the GGM tree:
//!
//! - [`derive_subseed`] — direct top-down derivation in `h_anc - h_sub` hashes.
//! - [`SpineCache`] — memoizes the active ancestor path keyed by `(height, start)` when deriving
//!   multiple revealed sub-blocks under a wider [`SeedMode::Prefix`](crate::SeedMode::Prefix) or
//!   [`SeedMode::LooseStep`](crate::SeedMode::LooseStep) seed (zeroized on [`Drop`]).
//! - [`BlockSaltCursor`] — iterative left-to-right DFS streaming all `2^h` leaf salts of one
//!   revealed block in `< 2` amortized hashes per leaf and `< 2 KiB` of stack (zeroized on
//!   [`Drop`]).
use crate::block::Peak;
#[cfg(verus_keep_ghost)]
use crate::block::{
    peak_end_excl, peak_subset, peak_valid, pow2, pow2_64_eq, pow2_pos, pow2_u64_shift,
};
use crate::domain::{ggm_left, ggm_right};
#[cfg(verus_keep_ghost)]
use crate::domain::{spec_ggm_left, spec_ggm_right};
use crate::types::Seed;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/ggm.rs"]
pub mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub use verus_proofs::{
    spec_derive_subseed, spec_derive_subseed_trans, spec_stream_block_salts,
    spec_stream_block_salts_index, spec_stream_block_salts_len, split_valid_peak_children,
    stack_salts, valid_dfs_stack, valid_dfs_stack_len_bound,
};

verus! {

/// Derive the GGM [`Seed`] of sub-block `(h_sub, p_sub)` from ancestor `(h_anc, p_anc, s_anc)` in
/// `h_anc - h_sub` keyed-BLAKE3 compressions.
///
/// Passing `h_anc = 64` and `p_anc = 0` derives directly from a writer's height-64 root seed.
///
/// # Panics / Preconditions
///
/// Callers must ensure:
/// - `h_sub <= h_anc <= 64`,
/// - `p_anc == 0` when `h_anc == 64`, and `p_anc + 2^h_anc <= 2^64` when `h_anc < 64`, and
/// - `[p_sub, p_sub + 2^h_sub)` is an aligned dyadic sub-interval of `[p_anc, p_anc + 2^h_anc)`.
pub fn derive_subseed(h_anc: u8, p_anc: u64, s_anc: Seed, h_sub: u8, p_sub: u64) -> (out: Seed)
    requires
        h_anc <= 64,
        h_sub <= h_anc,
        h_anc == 64 ==> p_anc == 0,
        h_anc < 64 ==> (p_anc as nat) + pow2(h_anc as nat) <= pow2(64),
    ensures
        out == spec_derive_subseed(h_anc as nat, p_anc as nat, s_anc, h_sub as nat, p_sub as nat),
{
    let mut cur_h = h_anc;
    let mut cur_p = p_anc;
    let mut cur_s = s_anc;
    while cur_h > h_sub
        invariant
            cur_h <= 64,
            h_sub <= cur_h,
            cur_h == 64 ==> cur_p == 0,
            cur_h < 64 ==> (cur_p as nat) + pow2(cur_h as nat) <= pow2(64),
            spec_derive_subseed(cur_h as nat, cur_p as nat, cur_s, h_sub as nat, p_sub as nat)
                == spec_derive_subseed(h_anc as nat, p_anc as nat, s_anc, h_sub as nat, p_sub as nat),
        decreases cur_h - h_sub,
    {
        let c: u8 = cur_h - 1;
        proof {
            pow2_u64_shift(c);
            pow2_64_eq();
            assert(pow2(cur_h as nat) == 2 * pow2(c as nat));
        }
        let half: u64 = 1u64 << c;
        let mid: u64 = cur_p + half;
        if p_sub < mid {
            cur_s = ggm_left(&cur_s, c, cur_p);
        } else {
            cur_p = mid;
            cur_s = ggm_right(&cur_s, c, mid);
        }
        cur_h = c;
    }
    cur_s
}

/// Bounded ancestor-spine cache accelerating repeated GGM sub-block derivations under one root
/// [`Peak`].
///
/// Reuses intermediate GGM nodes across revealed blocks covered by a wider
/// [`SeedMode::Prefix`](crate::SeedMode::Prefix) or
/// [`SeedMode::LooseStep`](crate::SeedMode::LooseStep) seed. Every cache slot verifies both
/// height and aligned block start `pos[c]` before hitting. Cached seeds are overwritten with zeros
/// on [`Drop`] (or explicitly via [`SpineCache::zeroize`]).
pub struct SpineCache {
    root_h: u8,
    root_p: u64,
    root_seed: Seed,
    pos: [u64; 64],
    seeds: [Seed; 64],
    valid: [bool; 64],
}

impl SpineCache {
    pub closed spec fn root_peak(&self) -> Peak {
        Peak { height: self.root_h, start: self.root_p }
    }

    pub closed spec fn root_seed_spec(&self) -> Seed {
        self.root_seed
    }

    pub closed spec fn inv(&self) -> bool {
        &&& peak_valid(self.root_peak())
        &&& forall|c: int| 0 <= c < 64 && self.valid[c] ==> {
            let pk = Peak { height: c as u8, start: self.pos[c] };
            &&& c <= self.root_h as int
            &&& peak_valid(pk)
            &&& peak_subset(pk, self.root_peak())
            &&& self.seeds[c] == spec_derive_subseed(
                self.root_h as nat,
                self.root_p as nat,
                self.root_seed,
                c as nat,
                self.pos[c] as nat,
            )
        }
    }

    /// Initialize a `SpineCache` rooted at `(root_peak, root_seed)`.
    ///
    /// # Panics / Preconditions
    ///
    /// `root_peak.is_valid()` must be `true` (`root_peak.height < 64`).
    pub fn new(root_peak: Peak, root_seed: Seed) -> (out: Self)
        requires peak_valid(root_peak),
        ensures
            out.inv(),
            out.root_peak() == root_peak,
            out.root_seed_spec() == root_seed,
    {
        let mut pos = [0u64; 64];
        let mut seeds = [Seed([0u8; 16]); 64];
        let mut valid = [false; 64];
        let h = root_peak.height as usize;
        pos[h] = root_peak.start;
        seeds[h] = root_seed;
        valid[h] = true;
        Self {
            root_h: root_peak.height,
            root_p: root_peak.start,
            root_seed,
            pos,
            seeds,
            valid,
        }
    }

    /// Derive the GGM [`Seed`] for aligned sub-block `sub` inside the root peak, reusing and
    /// updating cached spine nodes along the descent path.
    ///
    /// # Panics / Preconditions
    ///
    /// Both `sub.is_valid()` and `sub.is_subset_of(&root_peak)` must hold, and this cache must not
    /// have been cleared with [`SpineCache::zeroize`] since construction.
    pub fn derive(&mut self, sub: Peak) -> (out: Seed)
        requires
            old(self).inv(),
            peak_valid(sub),
            sub.height <= old(self).root_peak().height,
            peak_subset(sub, old(self).root_peak()),
        ensures
            final(self).inv(),
            final(self).root_peak() == old(self).root_peak(),
            final(self).root_seed_spec() == old(self).root_seed_spec(),
            out == spec_derive_subseed(
                old(self).root_peak().height as nat,
                old(self).root_peak().start as nat,
                old(self).root_seed_spec(),
                sub.height as nat,
                sub.start as nat,
            ),
    {
        let mut cur_h = self.root_h;
        let mut cur_p = self.root_p;
        let mut cur_s = self.root_seed;
        while cur_h > sub.height
            invariant
                self.inv(),
                self.root_peak() == old(self).root_peak(),
                self.root_seed_spec() == old(self).root_seed_spec(),
                peak_valid(sub),
                cur_h <= self.root_h,
                sub.height <= cur_h,
                peak_valid(Peak { height: cur_h, start: cur_p }),
                peak_subset(Peak { height: cur_h, start: cur_p }, self.root_peak()),
                peak_subset(sub, Peak { height: cur_h, start: cur_p }),
                cur_s == spec_derive_subseed(
                    self.root_h as nat,
                    self.root_p as nat,
                    self.root_seed,
                    cur_h as nat,
                    cur_p as nat,
                ),
                spec_derive_subseed(
                    cur_h as nat,
                    cur_p as nat,
                    cur_s,
                    sub.height as nat,
                    sub.start as nat,
                ) == spec_derive_subseed(
                    self.root_h as nat,
                    self.root_p as nat,
                    self.root_seed,
                    sub.height as nat,
                    sub.start as nat,
                ),
            decreases cur_h - sub.height,
        {
            let ghost cur_pk = Peak { height: cur_h, start: cur_p };
            let c: u8 = cur_h - 1;
            proof {
                split_valid_peak_children(cur_pk);
                pow2_u64_shift(c);
                pow2_64_eq();
            }
            let mid: u64 = cur_p + (1u64 << c);
            let go_left = sub.start < mid;
            let next_p = if go_left { cur_p } else { mid };
            let ghost next_pk = Peak { height: c, start: next_p };
            proof {
                // Prove `peak_subset(sub, next_pk)` and `spec_derive_subseed(root -> next_pk)`!
                pow2_pos(sub.height as nat);
                pow2_pos(c as nat);
                if go_left {
                    // `sub` is aligned with height `<= c` and `sub.start < mid`, and `mid` is a multiple of `2^c`!
                    crate::block::pow2_divides(sub.height as nat, c as nat);
                    let s_sz = pow2(sub.height as nat);
                    let c_sz = pow2(c as nat);
                    let q1 = (mid as nat) / c_sz;
                    let q2 = c_sz / s_sz;
                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(mid as int, c_sz as int);
                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(c_sz as int, s_sz as int);
                    assert((mid as nat) == (q1 * q2) * s_sz) by (nonlinear_arith)
                        requires mid as int == (c_sz as int) * (q1 as int),
                            c_sz as int == (s_sz as int) * (q2 as int);
                    vstd::arithmetic::div_mod::lemma_mod_multiples_basic((q1 * q2) as int, s_sz as int);
                    let qs = (sub.start as nat) / s_sz;
                    let qm = (mid as nat) / s_sz;
                    assert((sub.start as nat) % s_sz == 0);
                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(sub.start as int, s_sz as int);
                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(mid as int, s_sz as int);
                    assert(sub.start as int == (s_sz as int) * (qs as int));
                    assert(mid as int == (s_sz as int) * (qm as int));
                    assert(qs < qm) by (nonlinear_arith)
                        requires (sub.start as nat) < (mid as nat),
                            sub.start as int == (s_sz as int) * (qs as int),
                            mid as int == (s_sz as int) * (qm as int),
                            s_sz >= 1;
                    assert((sub.start as nat) + s_sz <= (mid as nat)) by (nonlinear_arith)
                        requires qs + 1 <= qm,
                            sub.start as int == (s_sz as int) * (qs as int),
                            mid as int == (s_sz as int) * (qm as int),
                            s_sz >= 1;
                    assert(peak_subset(sub, next_pk));
                } else {
                    assert(pow2(cur_h as nat) == 2 * pow2(c as nat));
                    assert(peak_subset(sub, next_pk));
                }
                assert(peak_subset(next_pk, cur_pk));
                assert(peak_subset(next_pk, self.root_peak()));
                spec_derive_subseed_trans(
                    self.root_h as nat,
                    self.root_p as nat,
                    self.root_seed,
                    cur_pk,
                    next_pk,
                );
                assert(spec_derive_subseed(cur_h as nat, cur_p as nat, cur_s, c as nat, next_p as nat) == if go_left {
                    spec_ggm_left(cur_s, c, cur_p)
                } else {
                    spec_ggm_right(cur_s, c, mid)
                }) by {
                    if go_left {
                        assert(next_p < mid);
                        assert(spec_derive_subseed(c as nat, cur_p as nat, spec_ggm_left(cur_s, c, cur_p), c as nat, next_p as nat)
                            == spec_ggm_left(cur_s, c, cur_p));
                    } else {
                        assert(!(next_p < mid));
                        assert(spec_derive_subseed(c as nat, mid as nat, spec_ggm_right(cur_s, c, mid), c as nat, next_p as nat)
                            == spec_ggm_right(cur_s, c, mid));
                    }
                };
            }
            let idx = c as usize;
            let next_s = if self.valid[idx] && self.pos[idx] == next_p {
                self.seeds[idx]
            } else {
                let derived = if go_left {
                    ggm_left(&cur_s, c, cur_p)
                } else {
                    ggm_right(&cur_s, c, mid)
                };
                self.pos[idx] = next_p;
                self.seeds[idx] = derived;
                self.valid[idx] = true;
                derived
            };
            cur_h = c;
            cur_p = next_p;
            cur_s = next_s;
        }
        cur_s
    }

    /// Zeroize the root seed and all 64 cached spine slots in place (also called automatically on
    /// [`Drop`]).
    pub fn zeroize(&mut self) {
        crate::trusted::zeroize_boundary::zeroize_seed(&mut self.root_seed.0);
        let mut i: usize = 0;
        while i < 64
            invariant i <= 64,
            decreases 64 - i,
        {
            crate::trusted::zeroize_boundary::zeroize_seed(&mut self.seeds[i].0);
            self.valid[i] = false;
            i += 1;
        }
    }
}

/// Zero-allocation left-to-right DFS cursor streaming all `2^h` height-0 leaf salts of a [`Peak`].
///
/// Uses a fixed 64-frame stack (`< 2 KiB`, zero heap allocations) and performs `2^(h + 1) - 2`
/// keyed-BLAKE3 compressions across the entire block (`< 2` per leaf). Pending subtree seeds are
/// zeroized on [`Drop`] (or explicitly via [`BlockSaltCursor::zeroize`]).
pub struct BlockSaltCursor {
    frames_h: [u8; 64],
    frames_p: [u64; 64],
    frames_s: [Seed; 64],
    len: usize,
}

impl BlockSaltCursor {
    pub closed spec fn stack_seq(&self) -> Seq<(u8, u64, Seed)> {
        Seq::new(self.len as nat, |i: int| (self.frames_h[i], self.frames_p[i], self.frames_s[i]))
    }

    pub closed spec fn inv(&self) -> bool {
        &&& self.len <= 64
        &&& valid_dfs_stack(self.stack_seq())
    }

    pub closed spec fn remaining_salts(&self) -> Seq<Seed> {
        stack_salts(self.stack_seq())
    }

    /// Construct an exhausted cursor yielding zero salts (`is_empty() == true`).
    pub fn empty() -> (out: Self)
        ensures
            out.inv(),
            out.remaining_salts() == Seq::<Seed>::empty(),
    {
        let out = Self {
            frames_h: [0u8; 64],
            frames_p: [0u64; 64],
            frames_s: [Seed([0u8; 16]); 64],
            len: 0,
        };
        proof {
            assert(out.stack_seq() =~= Seq::empty());
        }
        out
    }

    /// Construct a cursor positioned at the first leaf of `(pk, seed)`, ready to yield `2^pk.height`
    /// leaf salts left-to-right.
    ///
    /// # Panics / Preconditions
    ///
    /// `pk.is_valid()` must be `true`.
    pub fn new(pk: Peak, seed: Seed) -> (out: Self)
        requires peak_valid(pk),
        ensures
            out.inv(),
            out.remaining_salts() == spec_stream_block_salts(pk.height as nat, pk.start as nat, seed),
    {
        let mut out = Self::empty();
        out.frames_h[0] = pk.height;
        out.frames_p[0] = pk.start;
        out.frames_s[0] = seed;
        out.len = 1;
        proof {
            let st = out.stack_seq();
            assert(st.len() == 1);
            assert(st.last() == (pk.height, pk.start, seed));
            assert(st.drop_last() =~= Seq::empty());
            assert(stack_salts(st.drop_last()) =~= Seq::empty());
            assert(stack_salts(st) =~= spec_stream_block_salts(pk.height as nat, pk.start as nat, seed));
        }
        out
    }

    /// Return `true` iff all leaf salts of the block have been yielded.
    pub fn is_empty(&self) -> (out: bool)
        requires self.inv(),
        ensures out == (self.remaining_salts().len() == 0),
    {
        proof {
            if self.len > 0 {
                let st = self.stack_seq();
                let top = st.last();
                spec_stream_block_salts_len(top.0 as nat, top.1 as nat, top.2);
                pow2_pos(top.0 as nat);
            }
        }
        self.len == 0
    }

    /// Yield the next height-0 leaf salt left-to-right, or `None` once exhausted.
    #[verifier::spinoff_prover]
    pub fn next_salt(&mut self) -> (out: Option<Seed>)
        requires old(self).inv(),
        ensures
            final(self).inv(),
            match out {
                None => old(self).remaining_salts().len() == 0
                    && final(self).remaining_salts().len() == 0,
                Some(salt) => old(self).remaining_salts().len() > 0
                    && old(self).remaining_salts()[0] == salt
                    && final(self).remaining_salts() == old(self).remaining_salts().skip(1),
            },
    {
        if self.len == 0 {
            return None;
        }
        let ghost orig_salts = self.remaining_salts();
        let top_idx = self.len - 1;
        let mut cur_h = self.frames_h[top_idx];
        let cur_p = self.frames_p[top_idx];
        let mut cur_s = self.frames_s[top_idx];
        self.len = top_idx;
        let ghost tail_salts = self.remaining_salts();
        proof {
            let old_st = old(self).stack_seq();
            assert(self.stack_seq() =~= old_st.drop_last());
            assert(orig_salts =~= spec_stream_block_salts(cur_h as nat, cur_p as nat, cur_s) + tail_salts);
            valid_dfs_stack_len_bound(old_st);
        }
        while cur_h > 0
            invariant
                self.inv(),
                peak_valid(Peak { height: cur_h, start: cur_p }),
                self.len == 0 || self.frames_h[(self.len - 1) as int] >= cur_h,
                self.len <= 64 - cur_h,
                spec_stream_block_salts(cur_h as nat, cur_p as nat, cur_s) + self.remaining_salts()
                    =~= orig_salts,
            decreases cur_h,
        {
            let ghost cur_pk = Peak { height: cur_h, start: cur_p };
            let c: u8 = cur_h - 1;
            proof {
                split_valid_peak_children(cur_pk);
                pow2_u64_shift(c);
                pow2_64_eq();
                valid_dfs_stack_len_bound(self.stack_seq());
            }
            let mid: u64 = cur_p + (1u64 << c);
            let s_left = ggm_left(&cur_s, c, cur_p);
            let s_right = ggm_right(&cur_s, c, mid);
            let ghost prev_st = self.stack_seq();
            let ghost prev_rem = self.remaining_salts();
            let push_idx = self.len;
            self.frames_h[push_idx] = c;
            self.frames_p[push_idx] = mid;
            self.frames_s[push_idx] = s_right;
            self.len = push_idx + 1;
            proof {
                let new_st = self.stack_seq();
                assert(new_st.drop_last() =~= prev_st);
                assert(new_st.last() == (c, mid, s_right));
                assert forall|i: int| 0 <= i < new_st.len()
                    implies peak_valid(Peak { height: new_st[i].0, start: new_st[i].1 }) by {
                    if i < prev_st.len() {
                        assert(new_st[i] == prev_st[i]);
                    } else {
                        assert(new_st[i] == (c, mid, s_right));
                    }
                };
                assert forall|i: int| 0 <= i < new_st.len() - 1
                    implies (#[trigger] new_st[i]).0 > new_st[i + 1].0 by {
                    if i < prev_st.len() - 1 {
                        assert(new_st[i] == prev_st[i] && new_st[i + 1] == prev_st[i + 1]);
                    } else {
                        assert(i == prev_st.len() - 1);
                        assert(new_st[i].0 >= cur_h);
                    }
                };
                valid_dfs_stack_len_bound(new_st);
                assert(self.remaining_salts()
                    =~= spec_stream_block_salts(c as nat, mid as nat, s_right) + prev_rem);
                assert(spec_stream_block_salts(c as nat, cur_p as nat, s_left)
                    + self.remaining_salts() =~= orig_salts);
            }
            cur_h = c;
            cur_s = s_left;
        }
        proof {
            assert(spec_stream_block_salts(0, cur_p as nat, cur_s) =~= seq![cur_s]);
            assert(orig_salts =~= seq![cur_s] + self.remaining_salts());
            assert(orig_salts[0] == cur_s);
            assert(orig_salts.skip(1) =~= self.remaining_salts());
        }
        Some(cur_s)
    }

    /// Zeroize all 64 pending seed slots and reset the cursor to empty (also called automatically
    /// on [`Drop`]).
    pub fn zeroize(&mut self) {
        let mut i: usize = 0;
        while i < 64
            invariant i <= 64,
            decreases 64 - i,
        {
            crate::trusted::zeroize_boundary::zeroize_seed(&mut self.frames_s[i].0);
            i += 1;
        }
        self.len = 0;
    }
}

} // verus!

#[cfg(not(verus_keep_ghost))]
impl Drop for SpineCache {
    fn drop(&mut self) {
        self.zeroize();
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for BlockSaltCursor {
    fn drop(&mut self) {
        self.zeroize();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn block_salt_cursor_matches_derive_subseed() {
        let k_root = Seed([42u8; 16]);
        let pk = Peak::new(4, 16).unwrap();
        let s_pk = derive_subseed(64, 0, k_root, pk.height, pk.start);
        let mut cursor = BlockSaltCursor::new(pk, s_pk);
        for i in 0..16u64 {
            let streamed = cursor.next_salt().unwrap();
            let direct_from_pk = derive_subseed(pk.height, pk.start, s_pk, 0, pk.start + i);
            let direct_from_root = derive_subseed(64, 0, k_root, 0, pk.start + i);
            assert_eq!(streamed, direct_from_pk);
            assert_eq!(streamed, direct_from_root);
        }
        assert!(cursor.next_salt().is_none());
    }

    #[test]
    fn spine_cache_matches_direct_derivation_across_subtrees() {
        let s_root = Seed([7u8; 16]);
        let mtn = Peak::new(5, 0).unwrap();
        let mut cache = SpineCache::new(mtn, s_root);
        for sub in [
            Peak::new(1, 0).unwrap(),
            Peak::new(0, 2).unwrap(),
            Peak::new(2, 4).unwrap(),
            Peak::new(3, 16).unwrap(),
            Peak::new(1, 28).unwrap(),
            Peak::new(0, 31).unwrap(),
        ] {
            assert_eq!(
                cache.derive(sub),
                derive_subseed(mtn.height, mtn.start, s_root, sub.height, sub.start)
            );
        }
    }
}
