//! Stateless verification of loose-commit, fragment, and fork proofs ([`verify_proof`], [`ProofVerifier`]).
//!
//! A single left-to-right verification pass authenticates every [`PeakProof`] variant—canonical
//! loose commits (`SeedMode::LooseStep`), full-prefix proofs (`SeedMode::Prefix`), boundary slices,
//! and redacted fork proofs (`SeedMode::Revealed`)—using **zero heap allocations** and under 8 KiB of
//! stack space (`MerkleStack` + `BlockSaltCursor` + optional `SpineCache`):
//!
//! 1. Validate the author public key, tree bounds (`height < 64`, `unwritten < 2^height`), padding
//!    pad presence (`pad.is_some()` iff `unwritten > 0`), non-empty run partition summing to
//!    `n = 2^height - unwritten`, and seed count for `proof.seed_mode`.
//! 2. Walk `run_lengths` left-to-right across `[0, n)`:
//!    - Hidden runs consume one pre-hashed subtree [`NodeHash`] per block in `cover(pos, c)` from
//!      `proof.hashes`.
//!    - Revealed runs derive or read each cover block's [`Seed`], stream leaf salts via
//!      [`BlockSaltCursor`], resolve leaf digests via [`DigestResolver`], and push
//!      `hash_leaf(digest, salt)` into [`MerkleStack`].
//! 3. Fold trailing unwritten padding `[n, 2^height)` using one blinded padding hash
//!    `U(pad, h, p)` per block of `cover(n, unwritten)` (`<= height` compressions).
//! 4. Extract the single root at `proof.height` and enforce strict Ed25519 verification over
//!    `hash_sign(domain, root, seq_id, height)`.
//!
//! Total hashing work is strictly `O(entries.len() + hashes.len() + height)` BLAKE3 compressions
//! plus one strict Ed25519 signature check—never `O(2^height)` over hidden or unwritten leaves.
//!
//! # Choosing an Entry Point
//!
//! - [`verify_proof`] — one-shot verification parameterized over [`DigestResolver`] (use
//!   [`IdentityResolver`] for `PeakProof<Digest>`, or [`SliceResolver`] for `PeakProof<u32>`).
//! - [`verify_proof_with`] — closure-based convenience wrapper for custom entry types.
//! - [`ProofVerifier`] — resumable, zero-allocation state machine executing bounded `budget` chunks
//!   per [`ProofVerifier::step`] call for cooperative schedulers.
//!
//! # Examples
//!
//! ```
//! use ed25519_dalek::{Signer, SigningKey};
//! use twinpeaks::{
//!     Digest, Domain, IdentityResolver, ProofVerifier, PublicKey, RootSeed, Signature,
//!     SliceResolver, VerifyProgress, Writer, verify_proof,
//! };
//!
//! let sk = SigningKey::from_bytes(&[3u8; 32]);
//! let author = PublicKey(sk.verifying_key().to_bytes());
//! let domain = Domain::from_context(b"verify-demo");
//! let mut writer = Writer::new(domain, author, RootSeed::from_bytes([9u8; 16]));
//!
//! let d0 = Digest([0x11; 32]);
//! let out = writer
//!     .step(&[], d0, |msg| Signature(sk.sign(msg).to_bytes()))
//!     .unwrap();
//!
//! // 1. One-shot verification of PeakProof<Digest>:
//! let verified = verify_proof(&domain, &out.own_proof, &IdentityResolver).unwrap();
//! assert_eq!(verified.root, out.own_root);
//!
//! // 2. Indexed verification of PeakProof<u32> against a shared digest table:
//! let table = [d0];
//! let indexed = out.own_proof.clone().map_entries(|_| 0u32);
//! assert_eq!(
//!     verify_proof(&domain, &indexed, &SliceResolver::new(&table)).unwrap(),
//!     verified,
//! );
//!
//! // 3. Cooperative budgeted verification:
//! let mut verifier = ProofVerifier::new(&out.own_proof, &IdentityResolver).unwrap();
//! loop {
//!     if let VerifyProgress::Done(vp) =
//!         verifier.step(&domain, &out.own_proof, &IdentityResolver, 2).unwrap()
//!     {
//!         assert_eq!(vp, verified);
//!         break;
//!     }
//! }
//! ```
use crate::block::{CoverIter, Peak, Peaks, peaks, step_block, tree_height};
#[cfg(verus_keep_ghost)]
use crate::block::{
    MAX_LEAVES, peak_end_excl, peak_size, peak_subset, peak_valid, pow2, pow2_64_eq, pow2_pos,
    pow2_strict_mono, pow2_u64_shift, spec_cover, spec_cover_valid_tiling, spec_peaks,
    spec_step_block, spec_step_block_valid, spec_tree_height, valid_tiling,
};
use crate::domain::{Domain, hash_leaf, hash_sign, hash_unwritten};
#[cfg(verus_keep_ghost)]
use crate::domain::spec_hash_sign;
use crate::ggm::{BlockSaltCursor, SpineCache};
#[cfg(verus_keep_ghost)]
use crate::ggm::{spec_derive_subseed, spec_stream_block_salts_len};
use crate::merkle::MerkleStack;
#[cfg(verus_keep_ghost)]
use crate::merkle::{spec_feed_blocks, spec_feed_blocks_append};
use crate::proof::{PeakProof, SeedMode, VerifiedPeak, tree_written_count};
#[cfg(verus_keep_ghost)]
use crate::proof::{spec_tree_bounds, spec_written_count};
#[cfg(verus_keep_ghost)]
use crate::spec::{
    abstract_peak_proof, spec_block_salts_for_cover, spec_derive_from_cover, spec_header_valid,
    spec_hidden_blocks, spec_leaf_blocks, spec_parse_runs, spec_revealed_total, spec_sum_runs,
    spec_unwritten_blocks, spec_verify_proof, spec_wide_cover,
};
use crate::trusted::ed25519_boundary::EdKey;
use crate::types::{Digest, Error, NodeHash, Seed};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/verify.rs"]
pub mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::{
    spec_derive_from_cover_skip, spec_feed_blocks_step, spec_hidden_blocks_step,
    valid_tiling_bounds,
};

verus! {

/// Resolves [`PeakProof::entries`] elements of type `R` to 32-octet [`Digest`] values during
/// verification and slicing.
///
/// Built-in implementations include [`IdentityResolver`] (for `PeakProof<Digest>`) and
/// [`SliceResolver`] (for `PeakProof<u32>` indexing an external digest table). Callers outside
/// Verus can also pass closures directly via [`verify_proof_with`] or
/// [`slice_proof_with`](crate::slice_proof_with).
pub trait DigestResolver<R> {
    spec fn spec_resolve(&self, r: R) -> Digest;

    /// Map an entry reference `r` to its 32-octet payload [`Digest`].
    fn resolve(&self, r: &R) -> (out: Digest)
        ensures out == self.spec_resolve(*r);
}

/// Pass-through [`DigestResolver`] for standalone `PeakProof<Digest>` proofs.
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct IdentityResolver;

impl DigestResolver<Digest> for IdentityResolver {
    open spec fn spec_resolve(&self, r: Digest) -> Digest {
        r
    }

    fn resolve(&self, r: &Digest) -> (out: Digest) {
        *r
    }
}

/// All-zero 32-octet fallback constant returned by [`SliceResolver`] for out-of-bounds indices.
pub const ZERO_32: [u8; 32] = [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
];

/// Table-backed [`DigestResolver`] mapping `u32` indices into a borrowed `&[Digest]` slice.
///
/// Used when embedding `PeakProof<u32>` inside container headers that store each unique [`Digest`]
/// once in a shared table. Out-of-bounds indices resolve deterministically to `Digest(ZERO_32)`
/// (rather than panicking) and are subsequently rejected by Ed25519 root signature verification
/// unless `Digest(ZERO_32)` was the actual signed digest.
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct SliceResolver<'a> {
    /// Shared lookup table indexed by `PeakProof<u32>` entry values.
    pub digests: &'a [Digest],
}

impl<'a> SliceResolver<'a> {
    /// Wrap `digests` as a `u32`-indexed [`DigestResolver`].
    pub fn new(digests: &'a [Digest]) -> (out: Self)
        ensures out.digests@ == digests@,
    {
        Self { digests }
    }
}

impl<'a> DigestResolver<u32> for SliceResolver<'a> {
    open spec fn spec_resolve(&self, r: u32) -> Digest {
        if (r as int) < self.digests@.len() {
            self.digests@[r as int]
        } else {
            Digest(ZERO_32)
        }
    }

    fn resolve(&self, r: &u32) -> (out: Digest) {
        let idx = *r as usize;
        if idx < self.digests.len() {
            self.digests[idx]
        } else {
            Digest(ZERO_32)
        }
    }
}

pub open spec fn resolved_digests<R, Res: DigestResolver<R>>(
    entries: Seq<R>,
    resolver: &Res,
) -> Seq<Digest> {
    Seq::new(entries.len(), |i: int| resolver.spec_resolve(entries[i]))
}

/// Zero-allocation left-to-right cursor over a covering `(Peaks, &[Seed])` list with an
/// active [`SpineCache`] for the current covering block (`SeedMode::Prefix` and `LooseStep`).
pub(crate) struct WideCoverCursor {
    blocks: Peaks,
    idx: usize,
    spine: Option<SpineCache>,
}

impl WideCoverCursor {
    pub(crate) closed spec fn blocks_view(&self) -> Seq<Peak> {
        self.blocks.view()
    }

    pub(crate) closed spec fn idx_spec(&self) -> usize {
        self.idx
    }

    pub(crate) closed spec fn inv(&self, seeds: Seq<Seed>, min_pos: nat) -> bool {
        &&& self.blocks.valid()
        &&& self.blocks.view().len() == seeds.len()
        &&& self.idx <= self.blocks.view().len()
        &&& (forall|j: int| 0 <= j < self.blocks.view().len() ==> peak_valid(self.blocks.view()[j]))
        &&& (forall|j: int| 0 <= j < self.idx as int ==> peak_end_excl(self.blocks.view()[j]) <= min_pos)
        &&& match self.spine {
            Some(sc) => {
                &&& (self.idx as int) < self.blocks.view().len()
                &&& sc.inv()
                &&& sc.root_peak() == self.blocks.view()[self.idx as int]
                &&& sc.root_seed_spec() == seeds[self.idx as int]
            }
            None => true,
        }
    }

    pub(crate) proof fn weaken_pos(&self, seeds: Seq<Seed>, p1: nat, p2: nat)
        requires self.inv(seeds, p1), p1 <= p2,
        ensures self.inv(seeds, p2),
    {
    }

    pub(crate) fn new(blocks: Peaks, _seeds: &[Seed]) -> (out: Self)
        requires
            blocks.valid(),
            blocks.view().len() == _seeds@.len(),
            forall|j: int| 0 <= j < blocks.view().len() ==> peak_valid(blocks.view()[j]),
        ensures
            out.blocks_view() == blocks.view(),
            out.inv(_seeds@, 0),
    {
        Self {
            blocks,
            idx: 0,
            spine: None,
        }
    }

    /// Derive the seed for revealed block `target` (monotonically non-decreasing `target.start`).
    pub(crate) fn derive(&mut self, target: Peak, seeds: &[Seed]) -> (out: Result<Seed, Error>)
        requires
            peak_valid(target),
            old(self).inv(seeds@, target.start as nat),
        ensures
            final(self).blocks_view() == old(self).blocks_view(),
            final(self).inv(seeds@, peak_end_excl(target)),
            match out {
                Ok(s) => spec_derive_from_cover(old(self).blocks_view(), seeds@, target) == Some(s),
                Err(_) => true,
            },
    {
        let b_len = self.blocks.len();
        while self.idx < b_len && self.blocks.get(self.idx).end_excl() <= target.start
            invariant
                self.blocks.valid(),
                self.blocks.view() == old(self).blocks_view(),
                b_len as nat == self.blocks.view().len(),
                self.blocks.view().len() == seeds@.len(),
                self.idx <= b_len,
                peak_valid(target),
                forall|j: int| 0 <= j < self.blocks.view().len() ==> peak_valid(self.blocks.view()[j]),
                forall|j: int| 0 <= j < self.idx as int ==> peak_end_excl(self.blocks.view()[j]) <= target.start as nat,
                match self.spine {
                    Some(sc) => {
                        &&& (self.idx as int) < self.blocks.view().len()
                        &&& sc.inv()
                        &&& sc.root_peak() == self.blocks.view()[self.idx as int]
                        &&& sc.root_seed_spec() == seeds@[self.idx as int]
                    }
                    None => true,
                },
            decreases b_len - self.idx,
        {
            self.idx += 1;
            self.spine = None;
        }
        proof {
            pow2_pos(target.height as nat);
            assert forall|j: int| 0 <= j < self.idx as int implies
                peak_end_excl(self.blocks.view()[j]) <= peak_end_excl(target) by {};
        }
        if self.idx >= b_len {
            return Err(Error::InvalidSeeds);
        }
        let anc = self.blocks.get(self.idx);
        if target.height > anc.height || !target.is_subset_of(&anc) {
            return Err(Error::InvalidSeeds);
        }
        let s_anc = seeds[self.idx];
        let mut sc = match self.spine.take() {
            Some(existing) => existing,
            None => SpineCache::new(anc, s_anc),
        };
        let derived = sc.derive(target);
        self.spine = Some(sc);
        proof {
            spec_derive_from_cover_skip(self.blocks.view(), seeds@, target, self.idx as int);
            let rem_b = self.blocks.view().skip(self.idx as int);
            let rem_s = seeds@.skip(self.idx as int);
            assert(rem_b[0] == anc);
            assert(rem_s[0] == s_anc);
            assert(spec_derive_from_cover(rem_b, rem_s, target) == Some(derived));
        }
        Ok(derived)
    }
}

/// Validate Steps 1–4 of §5 Stateless Verification (public key, tree bounds and padding pad, run
/// lengths, seed mode).
#[verifier::spinoff_prover]
fn validate_header<R, Res: DigestResolver<R>>(
    proof: &PeakProof<R>,
    _resolver: &Res,
) -> (out: Result<(EdKey, u64, Option<Peaks>), Error>)
    ensures
        match out {
            Ok((key, n, wide_peaks)) => {
                &&& key.author_bytes() == proof.author.0
                &&& spec_tree_bounds(proof.height, proof.unwritten)
                &&& n as nat == spec_written_count(proof.height, proof.unwritten)
                &&& n >= 1 && n <= MAX_LEAVES
                &&& spec_header_valid(abstract_peak_proof(proof, resolved_digests(proof.entries@, _resolver)))
                &&& match (proof.seed_mode, wide_peaks) {
                    (SeedMode::Revealed, None) => true,
                    (SeedMode::Prefix, Some(pks)) => {
                        &&& pks.valid()
                        &&& pks.view() == spec_peaks(n as nat)
                        &&& valid_tiling(0, n as nat, pks.view())
                        &&& pks.view().len() == proof.seeds@.len()
                    }
                    (SeedMode::LooseStep, Some(pks)) => {
                        &&& pks.valid()
                        &&& pks.view() == seq![spec_step_block(n as nat)]
                        &&& pks.view().len() == proof.seeds@.len()
                        &&& peak_valid(pks.view()[0])
                    }
                    _ => false,
                }
            }
            Err(_) => !spec_header_valid(abstract_peak_proof(proof, resolved_digests(proof.entries@, _resolver))),
        },
{
    let ghost abs = abstract_peak_proof(proof, resolved_digests(proof.entries@, _resolver));
    let key = match EdKey::from_bytes(&proof.author.0) {
        Some(k) => k,
        None => return Err(Error::InvalidPublicKey),
    };
    let n = match tree_written_count(proof.height, proof.unwritten) {
        Some(n) => n,
        None => return Err(Error::InvalidPeak),
    };
    let pad_ok = match proof.pad {
        Some(_) => proof.unwritten > 0,
        None => proof.unwritten == 0,
    };
    if !pad_ok {
        return Err(Error::InvalidPad);
    }
    if proof.run_lengths.is_empty() {
        return Err(Error::InvalidRuns);
    }
    let mut sum: u64 = 0;
    let mut rev_total: u64 = 0;
    let mut is_hidden = proof.first_hidden;
    let mut i: usize = 0;
    proof {
        assert(proof.run_lengths@.skip(0) =~= proof.run_lengths@);
    }
    while i < proof.run_lengths.len()
        invariant
            i <= proof.run_lengths.len(),
            n as nat == spec_written_count(proof.height, proof.unwritten),
            sum <= n,
            rev_total <= sum,
            forall|j: int| 0 <= j < i ==> proof.run_lengths@[j] >= 1,
            (sum as nat) + spec_sum_runs(proof.run_lengths@.skip(i as int))
                == spec_sum_runs(proof.run_lengths@),
            (rev_total as nat) + spec_revealed_total(is_hidden, proof.run_lengths@.skip(i as int))
                == spec_revealed_total(proof.first_hidden, proof.run_lengths@),
        decreases proof.run_lengths.len() - i,
    {
        let c = proof.run_lengths[i];
        let ghost rem_runs = proof.run_lengths@.skip(i as int);
        proof {
            assert(rem_runs[0] == c);
            assert(rem_runs.skip(1) =~= proof.run_lengths@.skip((i + 1) as int));
        }
        if c == 0 || c > n - sum {
            proof {
                if c == 0 {
                    assert(proof.run_lengths@[i as int] == 0);
                } else {
                    assert(spec_sum_runs(proof.run_lengths@) >= (sum as nat) + (c as nat));
                    assert(spec_sum_runs(proof.run_lengths@) > n as nat);
                }
            }
            return Err(Error::InvalidRuns);
        }
        sum += c;
        if !is_hidden {
            rev_total += c;
        }
        is_hidden = !is_hidden;
        i += 1;
    }
    proof {
        assert(proof.run_lengths@.skip(proof.run_lengths.len() as int) =~= Seq::empty());
    }
    if sum != n {
        return Err(Error::InvalidRuns);
    }
    if proof.entries.is_empty() || (proof.entries.len() as u64) != rev_total {
        return Err(Error::InvalidEntries);
    }
    let wide_peaks = match proof.seed_mode {
        SeedMode::Revealed => None,
        SeedMode::Prefix => {
            let pks = peaks(n);
            if proof.seeds.len() != pks.len() {
                return Err(Error::InvalidSeeds);
            }
            Some(pks)
        }
        SeedMode::LooseStep => {
            if proof.height != tree_height(n) {
                return Err(Error::InvalidPeak);
            }
            if proof.seeds.len() != 1 {
                return Err(Error::InvalidSeeds);
            }
            if proof.entries.len() != 1 {
                return Err(Error::InvalidEntries);
            }
            if n == 1 {
                if proof.first_hidden
                    || proof.run_lengths.len() != 1
                    || proof.run_lengths[0] != 1
                    || !proof.hashes.is_empty()
                {
                    return Err(Error::InvalidRuns);
                }
            } else if !proof.first_hidden
                || proof.run_lengths.len() != 2
                || proof.run_lengths[0] != n - 1
                || proof.run_lengths[1] != 1
            {
                return Err(Error::InvalidRuns);
            }
            let sb = step_block(n);
            Some(Peaks::singleton(sb))
        }
    };
    proof {
        assert(abs.digests.len() == proof.entries@.len());
        assert(spec_header_valid(abs));
    }
    Ok((key, n, wide_peaks))
}

/// Process one hidden run `[pos, pos + c)` into `stack`, advancing `hash_idx`.
#[verifier::spinoff_prover]
fn verify_hidden_run(
    pos: u64,
    c: u64,
    hashes: &[NodeHash],
    hash_idx: &mut usize,
    stack: &mut MerkleStack,
) -> (out: Result<(), Error>)
    requires
        (pos as nat) + (c as nat) < pow2(64),
        *old(hash_idx) <= hashes@.len(),
        old(stack).valid(),
    ensures
        final(stack).valid(),
        *final(hash_idx) <= hashes@.len(),
        out is Ok ==> ({
            let bs = spec_cover(pos as nat, c as nat);
            &&& hashes@.skip(*old(hash_idx) as int).len() >= bs.len()
            &&& *final(hash_idx) as nat == *old(hash_idx) as nat + bs.len()
            &&& final(stack).view() == spec_feed_blocks(
                old(stack).view(),
                spec_hidden_blocks(bs, hashes@.skip(*old(hash_idx) as int).take(bs.len() as int)),
            )
        }),
{
    let ghost full_bs = spec_cover(pos as nat, c as nat);
    let ghost start_idx = *hash_idx;
    let mut cover = CoverIter::new(pos, c);
    let ghost mut fed: Seq<(u8, NodeHash)> = Seq::empty();
    while cover.rem > 0
        invariant
            stack.valid(),
            (cover.pos as nat) + (cover.rem as nat) == (pos as nat) + (c as nat),
            (pos as nat) + (c as nat) < pow2(64),
            start_idx <= *hash_idx,
            *hash_idx <= hashes@.len(),
            (*hash_idx - start_idx) + cover.spec_remaining().len() == full_bs.len(),
            full_bs.skip((*hash_idx - start_idx) as int) =~= cover.spec_remaining(),
            fed == spec_hidden_blocks(
                full_bs.take((*hash_idx - start_idx) as int),
                hashes@.skip(start_idx as int).take((*hash_idx - start_idx) as int),
            ),
            stack.view() == spec_feed_blocks(old(stack).view(), fed),
        decreases cover.rem,
    {
        let b = match cover.next_peak() {
            Some(b) => b,
            None => {
                assert(false);
                Peak { height: 0, start: 0 }
            }
        };
        if *hash_idx >= hashes.len() {
            return Err(Error::InvalidHashes);
        }
        let h_val = hashes[*hash_idx];
        let ghost prev_k = (*hash_idx - start_idx) as int;
        let ghost prev_stack = stack.view();
        *hash_idx += 1;
        stack.push_and_merge(b.height, h_val)?;
        proof {
            let next_fed = fed.push((b.height, h_val));
            assert(next_fed =~= fed + seq![(b.height, h_val)]);
            spec_feed_blocks_append(old(stack).view(), fed, seq![(b.height, h_val)]);
            spec_feed_blocks_step(prev_stack, (b.height, h_val), Seq::empty());
            assert(full_bs[prev_k] == b);
            assert(hashes@.skip(start_idx as int)[prev_k] == h_val);
            assert(next_fed =~= spec_hidden_blocks(
                full_bs.take(prev_k + 1),
                hashes@.skip(start_idx as int).take(prev_k + 1),
            ));
            fed = next_fed;
        }
    }
    proof {
        assert(cover.spec_remaining().len() == 0);
        assert((*hash_idx - start_idx) == full_bs.len());
        assert(full_bs.take(full_bs.len() as int) =~= full_bs);
    }
    Ok(())
}

/// Stream all leaf salts of one revealed cover block `b` into `stack`, advancing `entry_idx`.
#[verifier::spinoff_prover]
fn verify_revealed_block<R, Res: DigestResolver<R>>(
    b: Peak,
    s_b: Seed,
    entries: &[R],
    resolver: &Res,
    entry_idx: &mut usize,
    stack: &mut MerkleStack,
) -> (out: Result<(), Error>)
    requires
        peak_valid(b),
        *old(entry_idx) <= entries@.len(),
        old(stack).valid(),
    ensures
        final(stack).valid(),
        *final(entry_idx) <= entries@.len(),
        out is Ok ==> ({
            let salts = crate::ggm::spec_stream_block_salts(b.height as nat, b.start as nat, s_b);
            let digests = resolved_digests(entries@, resolver);
            &&& digests.skip(*old(entry_idx) as int).len() >= peak_size(b)
            &&& *final(entry_idx) as nat == *old(entry_idx) as nat + peak_size(b)
            &&& final(stack).view() == spec_feed_blocks(
                old(stack).view(),
                spec_leaf_blocks(
                    digests.skip(*old(entry_idx) as int).take(peak_size(b) as int),
                    salts,
                ),
            )
        }),
{
    let ghost digests = resolved_digests(entries@, resolver);
    let ghost all_salts = crate::ggm::spec_stream_block_salts(b.height as nat, b.start as nat, s_b);
    let ghost start_entry = *entry_idx;
    proof { spec_stream_block_salts_len(b.height as nat, b.start as nat, s_b); }
    let mut cursor = BlockSaltCursor::new(b, s_b);
    let ghost mut fed: Seq<(u8, NodeHash)> = Seq::empty();
    while !cursor.is_empty()
        invariant
            stack.valid(),
            cursor.inv(),
            digests == resolved_digests(entries@, resolver),
            start_entry <= *entry_idx,
            *entry_idx <= entries@.len(),
            (*entry_idx - start_entry) + cursor.remaining_salts().len() == all_salts.len(),
            all_salts.len() == peak_size(b),
            all_salts.skip((*entry_idx - start_entry) as int) =~= cursor.remaining_salts(),
            fed == spec_leaf_blocks(
                digests.skip(start_entry as int).take((*entry_idx - start_entry) as int),
                all_salts.take((*entry_idx - start_entry) as int),
            ),
            stack.view() == spec_feed_blocks(old(stack).view(), fed),
        decreases cursor.remaining_salts().len(),
    {
        let salt = match cursor.next_salt() {
            Some(s) => s,
            None => {
                assert(false);
                Seed([0u8; 16])
            }
        };
        if *entry_idx >= entries.len() {
            return Err(Error::InvalidEntries);
        }
        let d = resolver.resolve(&entries[*entry_idx]);
        let leaf_h = hash_leaf(&d, &salt);
        let ghost prev_k = (*entry_idx - start_entry) as int;
        let ghost prev_stack = stack.view();
        *entry_idx += 1;
        stack.push_and_merge(0, leaf_h)?;
        proof {
            let next_fed = fed.push((0u8, leaf_h));
            assert(next_fed =~= fed + seq![(0u8, leaf_h)]);
            spec_feed_blocks_append(old(stack).view(), fed, seq![(0u8, leaf_h)]);
            spec_feed_blocks_step(prev_stack, (0u8, leaf_h), Seq::empty());
            assert(digests.skip(start_entry as int)[prev_k] == d);
            assert(all_salts[prev_k] == salt);
            assert(next_fed =~= spec_leaf_blocks(
                digests.skip(start_entry as int).take(prev_k + 1),
                all_salts.take(prev_k + 1),
            ));
            fed = next_fed;
        }
    }
    proof {
        assert(cursor.remaining_salts().len() == 0);
        assert((*entry_idx - start_entry) == all_salts.len());
        assert(all_salts.take(all_salts.len() as int) =~= all_salts);
    }
    Ok(())
}

/// Process one revealed run `[pos, pos + c)` into `stack`, advancing `wide_cursor` / `seed_idx`
/// and `entry_idx`.
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments)]
fn verify_revealed_run<R, Res: DigestResolver<R>>(
    pos: u64,
    c: u64,
    seeds: &[Seed],
    entries: &[R],
    resolver: &Res,
    wide_cursor: &mut Option<WideCoverCursor>,
    seed_idx: &mut usize,
    entry_idx: &mut usize,
    stack: &mut MerkleStack,
) -> (out: Result<(), Error>)
    requires
        (pos as nat) + (c as nat) < pow2(64),
        match *old(wide_cursor) {
            Some(wc) => wc.inv(seeds@, pos as nat) && *old(seed_idx) == 0,
            None => *old(seed_idx) <= seeds@.len(),
        },
        *old(entry_idx) <= entries@.len(),
        old(stack).valid(),
    ensures
        final(stack).valid(),
        match (*old(wide_cursor), *final(wide_cursor)) {
            (Some(wc_old), Some(wc_new)) => {
                &&& wc_new.blocks_view() == wc_old.blocks_view()
                &&& (out is Ok ==> wc_new.inv(seeds@, (pos as nat) + (c as nat)))
                &&& *final(seed_idx) == 0
            }
            (None, None) => *final(seed_idx) <= seeds@.len(),
            _ => false,
        },
        *final(entry_idx) <= entries@.len(),
        out is Ok ==> ({
            let wide_cover: Option<(Seq<Peak>, Seq<Seed>)> = match *old(wide_cursor) {
                Some(wc) => Some((wc.blocks_view(), seeds@)),
                None => None,
            };
            let init_s: Seq<Seed> = match *old(wide_cursor) {
                Some(_) => Seq::empty(),
                None => seeds@,
            };
            let bs = spec_cover(pos as nat, c as nat);
            let digests = resolved_digests(entries@, resolver);
            match spec_block_salts_for_cover(wide_cover, bs, init_s.skip(*old(seed_idx) as int)) {
                Some((salts, rem_seeds)) => {
                    &&& salts.len() == c as nat
                    &&& rem_seeds == init_s.skip(*final(seed_idx) as int)
                    &&& digests.skip(*old(entry_idx) as int).len() >= c as nat
                    &&& *final(entry_idx) as nat == *old(entry_idx) as nat + c as nat
                    &&& final(stack).view() == spec_feed_blocks(
                        old(stack).view(),
                        spec_leaf_blocks(
                            digests.skip(*old(entry_idx) as int).take(c as int),
                            salts,
                        ),
                    )
                }
                None => false,
            }
        }),
{
    let ghost digests = resolved_digests(entries@, resolver);
    let ghost wide_cover: Option<(Seq<Peak>, Seq<Seed>)> = match wide_cursor {
        Some(wc) => Some((wc.blocks_view(), seeds@)),
        None => None,
    };
    let ghost init_s: Seq<Seed> = match wide_cursor {
        Some(_) => Seq::empty(),
        None => seeds@,
    };
    let ghost start_seed_idx = *seed_idx;
    let ghost start_entry_idx = *entry_idx;
    proof {
        pow2_64_eq();
        spec_cover_valid_tiling(pos, c);
    }
    let mut cover = CoverIter::new(pos, c);
    let ghost mut fed_salts: Seq<Seed> = Seq::empty();

    while cover.rem > 0
        invariant
            stack.valid(),
            digests == resolved_digests(entries@, resolver),
            pos <= cover.pos,
            (cover.pos as nat) + (cover.rem as nat) == (pos as nat) + (c as nat),
            (pos as nat) + (c as nat) < pow2(64),
            wide_cover == match *old(wide_cursor) {
                Some(wc) => Some((wc.blocks_view(), seeds@)),
                None => None,
            },
            init_s == match *old(wide_cursor) {
                Some(_) => Seq::empty(),
                None => seeds@,
            },
            match (*old(wide_cursor), *wide_cursor) {
                (Some(wc_old), Some(wc_cur)) => {
                    &&& wc_cur.blocks_view() == wc_old.blocks_view()
                    &&& wc_cur.inv(seeds@, cover.pos as nat)
                    &&& *seed_idx == 0
                }
                (None, None) => *seed_idx <= seeds@.len(),
                _ => false,
            },
            start_seed_idx <= *seed_idx,
            start_entry_idx <= *entry_idx,
            *entry_idx <= entries@.len(),
            (*entry_idx - start_entry_idx) == (cover.pos - pos),
            fed_salts.len() == (cover.pos - pos) as nat,
            valid_tiling(cover.pos as nat, cover.rem as nat, cover.spec_remaining()),
            stack.view() == spec_feed_blocks(
                old(stack).view(),
                spec_leaf_blocks(
                    digests.skip(start_entry_idx as int).take((*entry_idx - start_entry_idx) as int),
                    fed_salts,
                ),
            ),
            match spec_block_salts_for_cover(
                wide_cover,
                cover.spec_remaining(),
                init_s.skip(*seed_idx as int),
            ) {
                Some((rem_salts, rem_s)) =>
                    spec_block_salts_for_cover(
                        wide_cover,
                        spec_cover(pos as nat, c as nat),
                        init_s.skip(start_seed_idx as int),
                    ) == Some((fed_salts + rem_salts, rem_s)),
                None =>
                    spec_block_salts_for_cover(
                        wide_cover,
                        spec_cover(pos as nat, c as nat),
                        init_s.skip(start_seed_idx as int),
                    ) is None,
            },
        decreases cover.rem,
    {
        let ghost prev_bs = cover.spec_remaining();
        let ghost prev_pos = cover.pos;
        let ghost prev_rem = cover.rem;
        let ghost prev_seed_idx = *seed_idx;
        let b = match cover.next_peak() {
            Some(b) => b,
            None => {
                assert(false);
                Peak { height: 0, start: 0 }
            }
        };
        proof {
            valid_tiling_bounds(prev_pos as nat, prev_rem as nat, prev_bs, 0);
            spec_cover_valid_tiling(cover.pos, cover.rem);
            assert(b.start == prev_pos);
            assert(peak_end_excl(b) == cover.pos as nat);
        }
        let s_b = match wide_cursor {
            Some(wc) => wc.derive(b, seeds)?,
            None => {
                if *seed_idx >= seeds.len() {
                    return Err(Error::InvalidSeeds);
                }
                let s = seeds[*seed_idx];
                *seed_idx += 1;
                s
            }
        };
        let ghost prev_entry = *entry_idx;
        verify_revealed_block(b, s_b, entries, resolver, entry_idx, stack)?;
        proof {
            let b_salts = crate::ggm::spec_stream_block_salts(b.height as nat, b.start as nat, s_b);
            spec_stream_block_salts_len(b.height as nat, b.start as nat, s_b);
            let old_k = (prev_entry - start_entry_idx) as int;
            let b_sz = peak_size(b) as int;
            let next_fed_salts = fed_salts + b_salts;
            assert(digests.skip(start_entry_idx as int).take(old_k + b_sz)
                =~= digests.skip(start_entry_idx as int).take(old_k)
                    + digests.skip(prev_entry as int).take(b_sz));
            assert(spec_leaf_blocks(
                digests.skip(start_entry_idx as int).take(old_k + b_sz),
                next_fed_salts,
            ) =~= spec_leaf_blocks(
                digests.skip(start_entry_idx as int).take(old_k),
                fed_salts,
            ) + spec_leaf_blocks(
                digests.skip(prev_entry as int).take(b_sz),
                b_salts,
            ));
            spec_feed_blocks_append(
                old(stack).view(),
                spec_leaf_blocks(digests.skip(start_entry_idx as int).take(old_k), fed_salts),
                spec_leaf_blocks(digests.skip(prev_entry as int).take(b_sz), b_salts),
            );
            assert(init_s.skip(prev_seed_idx as int).skip(1) =~= init_s.skip(*seed_idx as int)
                || wide_cover is Some);
            match spec_block_salts_for_cover(
                wide_cover,
                cover.spec_remaining(),
                init_s.skip(*seed_idx as int),
            ) {
                Some((rem_salts, rem_s)) => {
                    assert(fed_salts + (b_salts + rem_salts) =~= next_fed_salts + rem_salts);
                }
                None => {}
            }
            fed_salts = next_fed_salts;
        }
    }
    proof {
        assert(cover.spec_remaining().len() == 0);
        assert(fed_salts + Seq::<Seed>::empty() =~= fed_salts);
    }
    Ok(())
}

/// Fold the implicit unwritten tail `[n, n + unwritten)` using one blinded padding hash
/// `U(pad, h, p)` per block of `cover(n, unwritten)` (`<= H` BLAKE3 compressions total).
///
/// Fails with [`Error::InvalidPad`] unless `pad.is_some()` iff `unwritten > 0`.
#[verifier::spinoff_prover]
pub(crate) fn fold_unwritten_tail(
    n: u64,
    unwritten: u64,
    pad: Option<Seed>,
    stack: &mut MerkleStack,
) -> (out: Result<(), Error>)
    requires
        (n as nat) + (unwritten as nat) < pow2(64),
        old(stack).valid(),
    ensures
        final(stack).valid(),
        out is Ok ==> (pad is Some <==> unwritten > 0),
        out is Ok ==> final(stack).view() == spec_feed_blocks(
            old(stack).view(),
            spec_unwritten_blocks(pad, spec_cover(n as nat, unwritten as nat)),
        ),
{
    let pad_seed = match pad {
        Some(p) => {
            if unwritten == 0 {
                return Err(Error::InvalidPad);
            }
            p
        }
        None => {
            if unwritten != 0 {
                return Err(Error::InvalidPad);
            }
            proof {
                assert(spec_unwritten_blocks(pad, spec_cover(n as nat, 0)).len() == 0);
                assert(spec_feed_blocks(old(stack).view(), Seq::empty()) == old(stack).view());
            }
            return Ok(());
        }
    };
    let ghost full_bs = spec_cover(n as nat, unwritten as nat);
    let mut cover = CoverIter::new(n, unwritten);
    let ghost mut done: int = 0;
    let ghost mut fed: Seq<(u8, NodeHash)> = Seq::empty();
    while cover.rem > 0
        invariant
            stack.valid(),
            pad == Some(pad_seed),
            (cover.pos as nat) + (cover.rem as nat) == (n as nat) + (unwritten as nat),
            (n as nat) + (unwritten as nat) < pow2(64),
            0 <= done <= full_bs.len(),
            done + cover.spec_remaining().len() == full_bs.len(),
            full_bs.skip(done) =~= cover.spec_remaining(),
            fed == spec_unwritten_blocks(pad, full_bs.take(done)),
            stack.view() == spec_feed_blocks(old(stack).view(), fed),
        decreases cover.rem,
    {
        let b = match cover.next_peak() {
            Some(b) => b,
            None => {
                assert(false);
                Peak { height: 0, start: 0 }
            }
        };
        let h_val = hash_unwritten(&pad_seed, b.height, b.start);
        let ghost prev_stack = stack.view();
        stack.push_and_merge(b.height, h_val)?;
        proof {
            let next_fed = fed.push((b.height, h_val));
            assert(next_fed =~= fed + seq![(b.height, h_val)]);
            spec_feed_blocks_append(old(stack).view(), fed, seq![(b.height, h_val)]);
            spec_feed_blocks_step(prev_stack, (b.height, h_val), Seq::empty());
            assert(full_bs[done] == b);
            assert(next_fed =~= spec_unwritten_blocks(pad, full_bs.take(done + 1)));
            fed = next_fed;
            done = done + 1;
        }
    }
    proof {
        assert(cover.spec_remaining().len() == 0);
        assert(done == full_bs.len());
        assert(full_bs.take(full_bs.len() as int) =~= full_bs);
    }
    Ok(())
}

/// Statelessly verify `proof` in a single left-to-right pass under `domain`.
///
/// Allocates zero heap memory (under 8 KiB of fixed working state, excluding the Ed25519 check) and executes
/// `O(proof.entries.len() + proof.hashes.len() + proof.height)` keyed-BLAKE3 compressions plus one
/// strict Ed25519 signature check.
///
/// # Errors
///
/// - [`Error::InvalidPublicKey`] if `proof.author` is not a valid canonical Ed25519 public key.
/// - [`Error::InvalidPeak`] if `proof.height >= 64`, `proof.unwritten >= 2^proof.height`, or a
///   `SeedMode::LooseStep` proof has non-minimal `height != ceil_log2(n)`.
/// - [`Error::InvalidPad`] if `proof.pad` is absent while `proof.unwritten > 0`, or present while
///   `proof.unwritten == 0`.
/// - [`Error::InvalidRuns`] if `proof.run_lengths` is empty, contains `0`, overflows `u64`, or
///   does not sum to `n = 2^proof.height - proof.unwritten`.
/// - [`Error::InvalidEntries`] if the proof reveals zero leaves or `proof.entries.len()` does not
///   match the sum of revealed run lengths.
/// - [`Error::InvalidSeeds`] if `proof.seeds.len()` disagrees with `proof.seed_mode` (`1` for
///   `LooseStep`, `popcount(n)` for `Prefix`, or the revealed dyadic block count for `Revealed`),
///   or if a `LooseStep` proof reveals leaves outside `step_block(n)`.
/// - [`Error::InvalidHashes`] if `proof.hashes.len()` does not equal the total number of dyadic
///   cover blocks across hidden runs.
/// - [`Error::InvalidSignature`] if strict Ed25519 verification fails under `domain`.
#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
pub fn verify_proof<R, Res: DigestResolver<R>>(
    domain: &Domain,
    proof: &PeakProof<R>,
    resolver: &Res,
) -> (out: Result<VerifiedPeak, Error>)
    ensures
        out is Ok ==> ({
            let vp = out->Ok_0;
            &&& vp.author == proof.author
            &&& vp.seq_id == proof.seq_id
            &&& vp.height == proof.height
            &&& vp.unwritten == proof.unwritten
            &&& vp.seed_mode == proof.seed_mode
            &&& spec_verify_proof(*domain, abstract_peak_proof(proof, resolved_digests(proof.entries@, resolver)))
                == Some(vp.root)
        }),
{
    let ghost digests = resolved_digests(proof.entries@, resolver);
    let ghost abs = abstract_peak_proof(proof, digests);
    let (key, n, wide_peaks) = validate_header(proof, resolver)?;
    let ghost wide_cover = spec_wide_cover(abs);
    let ghost init_seeds: Seq<Seed> = match proof.seed_mode {
        SeedMode::Revealed => proof.seeds@,
        SeedMode::Prefix | SeedMode::LooseStep => Seq::empty(),
    };
    let mut wide_cursor: Option<WideCoverCursor> = match wide_peaks {
        Some(pks) => {
            proof {
                match proof.seed_mode {
                    SeedMode::Prefix => {
                        assert forall|j: int| 0 <= j < pks.view().len() implies peak_valid(pks.view()[j]) by {
                            valid_tiling_bounds(0, n as nat, pks.view(), j);
                        };
                    }
                    SeedMode::LooseStep => {
                        assert(pks.view().len() == 1);
                    }
                    SeedMode::Revealed => { assert(false); }
                }
            }
            Some(WideCoverCursor::new(pks, &proof.seeds))
        }
        None => None,
    };
    let mut stack = MerkleStack::new();
    let mut pos: u64 = 0;
    let mut is_hidden = proof.first_hidden;
    let mut run_idx: usize = 0;
    let mut seed_idx: usize = 0;
    let mut hash_idx: usize = 0;
    let mut entry_idx: usize = 0;
    let ghost mut fed_blocks: Seq<(u8, NodeHash)> = Seq::empty();

    proof {
        pow2_64_eq();
        pow2_u64_shift(proof.height);
        assert(proof.run_lengths@.skip(0) =~= proof.run_lengths@);
        assert(init_seeds.skip(0) =~= init_seeds);
        assert(proof.hashes@.skip(0) =~= proof.hashes@);
        assert(digests.skip(0) =~= digests);
    }

    while run_idx < proof.run_lengths.len()
        invariant
            stack.valid(),
            run_idx <= proof.run_lengths.len(),
            spec_header_valid(abs),
            spec_tree_bounds(proof.height, proof.unwritten),
            n as nat == spec_written_count(proof.height, proof.unwritten),
            (n as nat) + (proof.unwritten as nat) == pow2(proof.height as nat),
            pow2(proof.height as nat) < pow2(64),
            (pos as nat) + spec_sum_runs(proof.run_lengths@.skip(run_idx as int)) == n as nat,
            wide_cover == spec_wide_cover(abs),
            init_seeds == match proof.seed_mode {
                SeedMode::Revealed => proof.seeds@,
                SeedMode::Prefix | SeedMode::LooseStep => Seq::empty(),
            },
            match wide_cursor {
                Some(wc) => {
                    &&& !matches!(proof.seed_mode, SeedMode::Revealed)
                    &&& wide_cover == Some((wc.blocks_view(), proof.seeds@))
                    &&& wc.inv(proof.seeds@, pos as nat)
                    &&& seed_idx == 0
                }
                None => matches!(proof.seed_mode, SeedMode::Revealed)
                    && wide_cover is None
                    && seed_idx <= proof.seeds.len(),
            },
            hash_idx <= proof.hashes.len(),
            entry_idx <= proof.entries.len(),
            digests == resolved_digests(proof.entries@, resolver),
            stack.view() == spec_feed_blocks(Seq::empty(), fed_blocks),
            match spec_parse_runs(
                wide_cover,
                pos as nat, is_hidden, proof.run_lengths@.skip(run_idx as int),
                init_seeds.skip(seed_idx as int), proof.hashes@.skip(hash_idx as int),
                digests.skip(entry_idx as int),
            ) {
                Some((rem_b, rs, rh, rd)) =>
                    spec_parse_runs(
                        wide_cover,
                        0, proof.first_hidden, proof.run_lengths@,
                        init_seeds, proof.hashes@, digests,
                    ) == Some((fed_blocks + rem_b, rs, rh, rd)),
                None =>
                    spec_parse_runs(
                        wide_cover,
                        0, proof.first_hidden, proof.run_lengths@,
                        init_seeds, proof.hashes@, digests,
                    ) is None,
            },
        decreases proof.run_lengths.len() - run_idx,
    {
        let c = proof.run_lengths[run_idx];
        let ghost rem_runs = proof.run_lengths@.skip(run_idx as int);
        let ghost next_runs = proof.run_lengths@.skip((run_idx + 1) as int);
        let ghost prev_seed_idx = seed_idx;
        let ghost prev_hash_idx = hash_idx;
        let ghost prev_entry_idx = entry_idx;
        proof {
            assert(rem_runs[0] == c);
            assert(rem_runs.skip(1) =~= next_runs);
            assert((pos as nat) + (c as nat) <= n as nat);
        }
        if is_hidden {
            verify_hidden_run(pos, c, &proof.hashes, &mut hash_idx, &mut stack)?;
            proof {
                let bs = spec_cover(pos as nat, c as nat);
                let cur_b = spec_hidden_blocks(
                    bs,
                    proof.hashes@.skip(prev_hash_idx as int).take(bs.len() as int),
                );
                spec_feed_blocks_append(Seq::empty(), fed_blocks, cur_b);
                assert(proof.hashes@.skip(prev_hash_idx as int).skip(bs.len() as int)
                    =~= proof.hashes@.skip(hash_idx as int));
                let next_fed = fed_blocks + cur_b;
                match spec_parse_runs(
                    wide_cover,
                    (pos as nat) + (c as nat), !is_hidden, next_runs,
                    init_seeds.skip(seed_idx as int), proof.hashes@.skip(hash_idx as int),
                    digests.skip(entry_idx as int),
                ) {
                    Some((tail_b, rs, rh, rd)) => {
                        assert(fed_blocks + (cur_b + tail_b) =~= next_fed + tail_b);
                    }
                    None => {}
                }
                fed_blocks = next_fed;
            }
        } else {
            verify_revealed_run(
                pos, c, &proof.seeds, &proof.entries, resolver,
                &mut wide_cursor, &mut seed_idx, &mut entry_idx, &mut stack,
            )?;
            proof {
                let bs = spec_cover(pos as nat, c as nat);
                let (salts, _) = spec_block_salts_for_cover(
                    wide_cover,
                    bs, init_seeds.skip(prev_seed_idx as int),
                )->Some_0;
                let cur_b = spec_leaf_blocks(
                    digests.skip(prev_entry_idx as int).take(c as int),
                    salts,
                );
                spec_feed_blocks_append(Seq::empty(), fed_blocks, cur_b);
                assert(digests.skip(prev_entry_idx as int).skip(c as int)
                    =~= digests.skip(entry_idx as int));
                let next_fed = fed_blocks + cur_b;
                match spec_parse_runs(
                    wide_cover,
                    (pos as nat) + (c as nat), !is_hidden, next_runs,
                    init_seeds.skip(seed_idx as int), proof.hashes@.skip(hash_idx as int),
                    digests.skip(entry_idx as int),
                ) {
                    Some((tail_b, rs, rh, rd)) => {
                        assert(fed_blocks + (cur_b + tail_b) =~= next_fed + tail_b);
                    }
                    None => {}
                }
                fed_blocks = next_fed;
            }
        }
        pos += c;
        is_hidden = !is_hidden;
        run_idx += 1;
    }

    proof {
        assert(proof.run_lengths@.skip(proof.run_lengths.len() as int) =~= Seq::empty());
    }
    if hash_idx != proof.hashes.len() {
        return Err(Error::InvalidHashes);
    }
    if matches!(proof.seed_mode, SeedMode::Revealed) && seed_idx != proof.seeds.len() {
        return Err(Error::InvalidSeeds);
    }
    if entry_idx != proof.entries.len() {
        return Err(Error::InvalidEntries);
    }

    fold_unwritten_tail(n, proof.unwritten, proof.pad, &mut stack)?;
    proof {
        let uw_blocks = spec_unwritten_blocks(proof.pad, spec_cover(n as nat, proof.unwritten as nat));
        spec_feed_blocks_append(Seq::empty(), fed_blocks, uw_blocks);
    }

    let root = match stack.finish(proof.height) {
        Some(r) => r,
        None => return Err(Error::InvalidPeak),
    };
    let msg = hash_sign(domain, &root, &proof.seq_id, proof.height);
    if !key.verify_strict(&msg, &proof.signature.0) {
        return Err(Error::InvalidSignature);
    }
    proof {
        assert(init_seeds.skip(seed_idx as int).len() == 0);
        assert(proof.hashes@.skip(hash_idx as int).len() == 0);
        assert(digests.skip(entry_idx as int).len() == 0);
        assert(fed_blocks + Seq::<(u8, NodeHash)>::empty() =~= fed_blocks);
        assert(spec_verify_proof(*domain, abs) == Some(root));
    }
    Ok(VerifiedPeak {
        author: proof.author,
        seq_id: proof.seq_id,
        height: proof.height,
        unwritten: proof.unwritten,
        root,
        seed_mode: proof.seed_mode,
    })
}

} // verus!

/// Progress returned by [`ProofVerifier::step`].
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifyProgress {
    /// Work budget for this step was exhausted; call [`ProofVerifier::step`] again with the same
    /// `domain`, `proof`, and `resolver`.
    Continue,
    /// Proof passed full structural and cryptographic verification.
    Done(VerifiedPeak),
}

/// Resumable, zero-heap-allocation state machine for budgeted proof verification.
///
/// Produces the exact same result and errors as [`verify_proof`], while letting cooperative
/// schedulers bound the number of Merkle leaf/hidden-block steps performed per slice of CPU time.
#[cfg(not(verus_keep_ghost))]
pub struct ProofVerifier {
    key: EdKey,
    n: u64,
    stack: MerkleStack,
    wide_cursor: Option<WideCoverCursor>,
    cursor: BlockSaltCursor,
    cover: CoverIter,
    pos: u64,
    is_hidden: bool,
    run_idx: usize,
    seed_idx: usize,
    hash_idx: usize,
    entry_idx: usize,
    in_run: bool,
    unwritten_done: bool,
}

#[cfg(not(verus_keep_ghost))]
impl ProofVerifier {
    /// Validate header invariants (`PublicKey`, tree bounds, padding pad presence, run partition,
    /// and `SeedMode` count) and construct a resumable verifier for `proof`.
    ///
    /// # Errors
    ///
    /// Returns the same header validation errors as [`verify_proof`] (`InvalidPublicKey`,
    /// `InvalidPeak`, `InvalidPad`, `InvalidRuns`, `InvalidEntries`, `InvalidSeeds`).
    pub fn new<R, Res: DigestResolver<R>>(
        proof: &PeakProof<R>,
        resolver: &Res,
    ) -> Result<Self, Error> {
        let (key, n, wide_peaks) = validate_header(proof, resolver)?;
        let wide_cursor = wide_peaks.map(|pks| WideCoverCursor::new(pks, &proof.seeds));
        Ok(Self {
            key,
            n,
            stack: MerkleStack::new(),
            wide_cursor,
            cursor: BlockSaltCursor::empty(),
            cover: CoverIter { pos: 0, rem: 0 },
            pos: 0,
            is_hidden: proof.first_hidden,
            run_idx: 0,
            seed_idx: 0,
            hash_idx: 0,
            entry_idx: 0,
            in_run: false,
            unwritten_done: false,
        })
    }

    /// Advance verification by up to `budget` revealed-leaf or hidden-block pushes (`budget == 0`
    /// is treated as `1` so every call makes forward progress).
    ///
    /// Callers must pass the same `proof` and equivalent `resolver` that were supplied to
    /// [`ProofVerifier::new`]. Once all runs and unwritten padding have been folded, performs the
    /// final strict Ed25519 signature check and returns [`VerifyProgress::Done`].
    ///
    /// # Errors
    ///
    /// Returns the same structural or signature [`Error`] variants as [`verify_proof`].
    pub fn step<R, Res: DigestResolver<R>>(
        &mut self,
        domain: &Domain,
        proof: &PeakProof<R>,
        resolver: &Res,
        mut budget: usize,
    ) -> Result<VerifyProgress, Error> {
        if budget == 0 {
            budget = 1;
        }
        while budget > 0 {
            if !self.cursor.is_empty() {
                let salt = self.cursor.next_salt().ok_or(Error::InvalidSeeds)?;
                if self.entry_idx >= proof.entries.len() {
                    return Err(Error::InvalidEntries);
                }
                let d = resolver.resolve(&proof.entries[self.entry_idx]);
                self.entry_idx += 1;
                let leaf_h = hash_leaf(&d, &salt);
                self.stack.push_and_merge(0, leaf_h)?;
                budget -= 1;
                continue;
            }
            if self.in_run {
                if let Some(b) = self.cover.next_peak() {
                    if self.is_hidden {
                        if self.hash_idx >= proof.hashes.len() {
                            return Err(Error::InvalidHashes);
                        }
                        let h_val = proof.hashes[self.hash_idx];
                        self.hash_idx += 1;
                        self.stack.push_and_merge(b.height, h_val)?;
                        budget -= 1;
                    } else {
                        let s_b = match &mut self.wide_cursor {
                            Some(wc) => wc.derive(b, &proof.seeds)?,
                            None => {
                                if self.seed_idx >= proof.seeds.len() {
                                    return Err(Error::InvalidSeeds);
                                }
                                let s = proof.seeds[self.seed_idx];
                                self.seed_idx += 1;
                                s
                            }
                        };
                        self.cursor = BlockSaltCursor::new(b, s_b);
                    }
                    continue;
                } else {
                    self.pos += proof.run_lengths[self.run_idx];
                    self.is_hidden = !self.is_hidden;
                    self.run_idx += 1;
                    self.in_run = false;
                }
            }
            if self.run_idx < proof.run_lengths.len() {
                let c = proof.run_lengths[self.run_idx];
                self.cover = CoverIter::new(self.pos, c);
                self.in_run = true;
                continue;
            }
            if !self.unwritten_done {
                if self.hash_idx != proof.hashes.len() {
                    return Err(Error::InvalidHashes);
                }
                if matches!(proof.seed_mode, SeedMode::Revealed)
                    && self.seed_idx != proof.seeds.len()
                {
                    return Err(Error::InvalidSeeds);
                }
                if self.entry_idx != proof.entries.len() {
                    return Err(Error::InvalidEntries);
                }
                fold_unwritten_tail(self.n, proof.unwritten, proof.pad, &mut self.stack)?;
                self.unwritten_done = true;
            }
            let root = self.stack.finish(proof.height).ok_or(Error::InvalidPeak)?;
            let msg = hash_sign(domain, &root, &proof.seq_id, proof.height);
            if !self.key.verify_strict(&msg, &proof.signature.0) {
                return Err(Error::InvalidSignature);
            }
            return Ok(VerifyProgress::Done(VerifiedPeak {
                author: proof.author,
                seq_id: proof.seq_id,
                height: proof.height,
                unwritten: proof.unwritten,
                root,
                seed_mode: proof.seed_mode,
            }));
        }
        Ok(VerifyProgress::Continue)
    }
}

/// Convenience wrapper around [`verify_proof`] accepting any closure `Fn(&R) -> Digest`.
///
/// # Errors
///
/// Returns the same [`Error`] variants as [`verify_proof`].
#[cfg(not(verus_keep_ghost))]
pub fn verify_proof_with<R, F: Fn(&R) -> Digest>(
    domain: &Domain,
    proof: &PeakProof<R>,
    f: F,
) -> Result<VerifiedPeak, Error> {
    struct FnResolver<F>(F);
    impl<R, F: Fn(&R) -> Digest> DigestResolver<R> for FnResolver<F> {
        fn resolve(&self, r: &R) -> Digest {
            (self.0)(r)
        }
    }
    verify_proof(domain, proof, &FnResolver(f))
}
