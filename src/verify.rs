//! Stateless verification of every kind of proof ([`verify_proof`]), following §5 of the
//! specification.
//!
//! One left-to-right pass checks any [`PeakProof`]: loose proofs (`SeedMode::LooseStep`),
//! full-tree proofs and boundary slices (`SeedMode::Prefix`), and redacted proofs and fallback
//! forms (`SeedMode::Revealed`). It allocates nothing on the heap and uses under 8 KiB of working
//! state, excluding the Ed25519 check (a 64-entry Merkle stack, a 64-frame leaf-salt cursor, and
//! a cache of GGM ancestor seeds):
//!
//! 1. Validate the author public key, tree bounds (`height < 64`, `unwritten < 2^height`), the
//!    minimal height `height == ceil_log2(s)` for the span `s = 2^height - unwritten`, pad
//!    presence (`pad.is_some()` iff `unwritten > 0`), a non-empty run partition summing to `s`,
//!    and the seed count for `proof.seed_mode`.
//! 2. Walk `run_lengths` left to right across `[0, s)`:
//!    - Hidden runs consume one pre-hashed subtree [`NodeHash`] per block in `cover(pos, c)` from
//!      `proof.hashes`.
//!    - Revealed runs derive or read each cover block's [`Seed`], stream the block's leaf salts
//!      down the GGM tree, resolve leaf digests via [`DigestResolver`] (failing with
//!      [`Error::UnresolvedEntry`] if one does not resolve), and fold each blinded
//!      leaf hash `BLAKE3_KEYED(K_LEAF, digest || salt || seq_id)` into the Merkle stack.
//! 3. Fold the unwritten padding `[s, 2^height)` using one blinded padding hash
//!    `U(pad, h, p)` per block of `cover(s, unwritten)` (`<= height` compressions).
//! 4. Take the single root at `proof.height` and check the Ed25519 signature strictly over
//!    `BLAKE3_KEYED(K_SIGN(domain), root || seq_id || BE1(height))`.
//!
//! The hashing work is `O(entries.len() + hashes.len() + height)` BLAKE3 compressions plus one
//! Ed25519 signature check, never `O(2^height)`.
//!
//! On success the verifier returns a [`Verified`] token: it borrows the proof, records the
//! [`Domain`] it was checked under, and carries the [`ProofSummary`] (including the
//! authenticated root). Only [`verify_proof`] can construct one, so APIs that take a `Verified`
//! (such as [`Tracker::admit_step`](crate::Tracker::admit_step)) cannot be handed
//! an unverified proof or a root that does not belong to it.
//!
//! # Choosing an entry point
//!
//! - [`verify_proof`]: verification parameterized over a [`DigestResolver`] (use
//!   [`IdentityResolver`] for `PeakProof<Digest>`, or [`TableResolver`] for `PeakProof<u32>`).
//! - [`verify_proof_with`]: the closure form, for other entry types; the closure returns `None`
//!   for an entry it cannot resolve.
//!
//! # Examples
//!
//! ```
//! use ed25519_dalek::{Signer, SigningKey};
//! use twinpeaks::{
//!     Digest, Domain, Error, IdentityResolver, PublicKey, RootSeed, Signature, TableResolver,
//!     Writer, verify_proof,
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
//! // 1. Verification of a PeakProof<Digest>.
//! let verified = verify_proof(&domain, &out.own_proof, &IdentityResolver).unwrap();
//! assert_eq!(verified.root(), out.own_root);
//! assert_eq!(verified.domain(), domain);
//! assert!(core::ptr::eq(verified.proof(), &out.own_proof));
//!
//! // 2. Verification of a PeakProof<u32> against a shared digest table.
//! let table = [d0];
//! let indexed = out.own_proof.clone().map_entries(|_| 0u32);
//! assert_eq!(
//!     verify_proof(&domain, &indexed, &TableResolver::new(&table)).unwrap().summary(),
//!     verified.summary(),
//! );
//!
//! // 3. An index outside the table does not resolve, so the proof is rejected.
//! let out_of_range = out.own_proof.clone().map_entries(|_| 1u32);
//! assert_eq!(
//!     verify_proof(&domain, &out_of_range, &TableResolver::new(&table)).unwrap_err(),
//!     Error::UnresolvedEntry,
//! );
//! ```
use crate::block::{Block, Blocks, CoverIter, peaks, step_block, tree_height};
#[cfg(verus_keep_ghost)]
use crate::block::{
    MAX_LEAVES, block_end_excl, block_size, block_subset, block_valid, pow2, pow2_64_eq, pow2_pos,
    pow2_strict_mono, pow2_u64_shift, spec_cover, spec_cover_valid_tiling, spec_peaks,
    spec_step_block, spec_step_block_valid, spec_tree_height, valid_tiling,
};
#[cfg(verus_keep_ghost)]
use crate::domain::spec_hash_sign;
use crate::domain::{Domain, hash_leaf, hash_sign, hash_unwritten};
use crate::ggm::{BlockSaltCursor, SpineCache};
#[cfg(verus_keep_ghost)]
use crate::ggm::{spec_derive_subseed, spec_stream_block_salts_len};
use crate::merkle::MerkleStack;
#[cfg(verus_keep_ghost)]
use crate::merkle::{
    lemma_push_aligned, spec_feed_blocks, spec_feed_blocks_append, spec_push_and_merge_ok,
    stack_span, strict_height_stack,
};
use crate::proof::{PeakProof, ProofSummary, SeedMode, tree_leaf_span};
#[cfg(verus_keep_ghost)]
use crate::proof::{spec_leaf_span, spec_tree_bounds};
#[cfg(verus_keep_ghost)]
use crate::spec::{
    abstract_peak_proof, spec_block_salts_for_cover, spec_covering_seeds, spec_derive_from_cover,
    spec_header_valid, spec_hidden_blocks, spec_leaf_blocks, spec_parse_runs, spec_revealed_total,
    spec_sum_runs, spec_unwritten_blocks, spec_verify_proof,
};
use crate::trusted::ed25519_boundary::EdKey;
use crate::types::{Digest, Error, NodeHash, Seed, SequenceId};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/verify.rs"]
pub mod verus_proofs;
#[cfg(verus_keep_ghost)]
use crate::slice::verus_proofs::{lemma_derive_some_subset, spec_blocks_sorted};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::{
    lemma_accept_from_parts, lemma_accepted_parts, lemma_parse_step, spec_accepted_parse,
    spec_accepts, spec_derive_from_cover_skip, spec_feed_blocks_step, spec_hidden_blocks_step,
    spec_run_step, valid_tiling_bounds,
};

verus! {

/// Resolves [`PeakProof::entries`] elements of type `R` to 32-octet [`Digest`] values during
/// verification and slicing.
///
/// [`resolve`](DigestResolver::resolve) returns `None` when it has no digest for an entry (an
/// out-of-range table index, or a store that does not hold the entry). Every operation that
/// resolves entries ([`verify_proof`], [`slice_proof`](crate::slice_proof),
/// [`redact_proof`](crate::redact_proof), [`reunite_proof`](crate::reunite_proof) and their `_with`
/// closure forms) then fails with [`Error::UnresolvedEntry`]; a proof with an unresolved revealed
/// entry is never accepted.
///
/// Built-in implementations include [`IdentityResolver`] (for `PeakProof<Digest>`) and
/// [`TableResolver`] (for `PeakProof<u32>` indexing an external digest table). Callers outside
/// Verus can also pass closures `Fn(&R) -> Option<Digest>` directly via [`verify_proof_with`] or
/// [`slice_proof_with`](crate::slice_proof_with) / [`redact_proof_with`](crate::redact_proof_with).
pub trait DigestResolver<R> {
    spec fn spec_resolve(&self, r: R) -> Option<Digest>;

    /// Map an entry reference `r` to its 32-octet payload [`Digest`], or `None` if it has no
    /// digest for `r`.
    fn resolve(&self, r: &R) -> (out: Option<Digest>)
        ensures out == self.spec_resolve(*r);
}

/// Pass-through [`DigestResolver`] for standalone `PeakProof<Digest>` proofs. It always resolves.
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct IdentityResolver;

impl DigestResolver<Digest> for IdentityResolver {
    open spec fn spec_resolve(&self, r: Digest) -> Option<Digest> {
        Some(r)
    }

    fn resolve(&self, r: &Digest) -> (out: Option<Digest>) {
        Some(*r)
    }
}

/// Table-backed [`DigestResolver`] mapping `u32` indices into a borrowed `&[Digest]` slice.
///
/// Used when embedding `PeakProof<u32>` inside container headers that store each unique [`Digest`]
/// once in a shared table. An out-of-range index resolves to `None`, so the operation resolving it
/// fails with [`Error::UnresolvedEntry`].
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct TableResolver<'a> {
    /// Shared lookup table indexed by `PeakProof<u32>` entry values.
    pub digests: &'a [Digest],
}

impl<'a> TableResolver<'a> {
    /// Wrap `digests` as a `u32`-indexed [`DigestResolver`].
    pub fn new(digests: &'a [Digest]) -> (out: Self)
        ensures out.digests@ == digests@,
    {
        Self { digests }
    }
}

impl<'a> DigestResolver<u32> for TableResolver<'a> {
    open spec fn spec_resolve(&self, r: u32) -> Option<Digest> {
        if (r as int) < self.digests@.len() {
            Some(self.digests@[r as int])
        } else {
            None
        }
    }

    fn resolve(&self, r: &u32) -> (out: Option<Digest>) {
        let idx = *r as usize;
        if idx < self.digests.len() {
            Some(self.digests[idx])
        } else {
            None
        }
    }
}

/// Every element of `entries` resolves to a digest under `resolver`.
pub open spec fn entries_resolve<R, Res: DigestResolver<R>>(entries: Seq<R>, resolver: &Res) -> bool {
    forall|i: int| 0 <= i < entries.len() ==> (#[trigger] resolver.spec_resolve(entries[i])) is Some
}

/// The digest of each element of `entries` under `resolver`, position by position. The digest at
/// the position of an unresolved entry is unspecified; [`resolved_digests`] guards this.
pub open spec fn resolved_digest_seq<R, Res: DigestResolver<R>>(
    entries: Seq<R>,
    resolver: &Res,
) -> Seq<Digest> {
    Seq::new(entries.len(), |i: int| resolver.spec_resolve(entries[i])->Some_0)
}

/// The digests of `entries` under `resolver`, or `None` if any entry does not resolve.
///
/// A proof is accepted only with `Some` digests: see [`verify_proof`]'s postcondition and
/// `spec::spec_verify_resolved`.
pub open spec fn resolved_digests<R, Res: DigestResolver<R>>(
    entries: Seq<R>,
    resolver: &Res,
) -> Option<Seq<Digest>> {
    if entries_resolve(entries, resolver) {
        Some(resolved_digest_seq(entries, resolver))
    } else {
        None
    }
}

/// Zero-allocation left-to-right cursor over a covering `(Blocks, &[Seed])` list with an
/// active [`SpineCache`] for the current covering block (`SeedMode::Prefix` and `LooseStep`).
pub(crate) struct CoveringSeedCursor {
    seq_id: SequenceId,
    blocks: Blocks,
    idx: usize,
    spine: Option<SpineCache>,
}

impl CoveringSeedCursor {
    pub(crate) closed spec fn blocks_view(&self) -> Seq<Block> {
        self.blocks.view()
    }

    pub(crate) closed spec fn idx_spec(&self) -> usize {
        self.idx
    }

    pub(crate) closed spec fn seq_id_spec(&self) -> SequenceId {
        self.seq_id
    }

    pub(crate) closed spec fn inv(&self, seeds: Seq<Seed>, min_pos: nat) -> bool {
        &&& self.blocks.valid()
        &&& self.blocks.view().len() == seeds.len()
        &&& self.idx <= self.blocks.view().len()
        &&& (forall|j: int| 0 <= j < self.blocks.view().len() ==> block_valid(self.blocks.view()[j]))
        &&& (forall|j: int| 0 <= j < self.idx as int ==> block_end_excl(self.blocks.view()[j]) <= min_pos)
        &&& match self.spine {
            Some(sc) => {
                &&& (self.idx as int) < self.blocks.view().len()
                &&& sc.inv()
                &&& sc.root_block() == self.blocks.view()[self.idx as int]
                &&& sc.root_seed_spec() == seeds[self.idx as int]
                &&& sc.seq_id_spec() == self.seq_id
            }
            None => true,
        }
    }

    pub(crate) proof fn weaken_pos(&self, seeds: Seq<Seed>, p1: nat, p2: nat)
        requires self.inv(seeds, p1), p1 <= p2,
        ensures self.inv(seeds, p2),
    {
    }

    pub(crate) fn new(seq_id: SequenceId, blocks: Blocks, _seeds: &[Seed]) -> (out: Self)
        requires
            blocks.valid(),
            blocks.view().len() == _seeds@.len(),
            forall|j: int| 0 <= j < blocks.view().len() ==> block_valid(blocks.view()[j]),
        ensures
            out.blocks_view() == blocks.view(),
            out.seq_id_spec() == seq_id,
            out.inv(_seeds@, 0),
    {
        Self {
            seq_id,
            blocks,
            idx: 0,
            spine: None,
        }
    }

    /// Derive the seed for revealed block `target` (monotonically non-decreasing `target.start`).
    pub(crate) fn derive(&mut self, target: Block, seeds: &[Seed]) -> (out: Result<Seed, Error>)
        requires
            block_valid(target),
            old(self).inv(seeds@, target.start as nat),
        ensures
            final(self).blocks_view() == old(self).blocks_view(),
            final(self).seq_id_spec() == old(self).seq_id_spec(),
            final(self).inv(seeds@, block_end_excl(target)),
            match out {
                Ok(s) => spec_derive_from_cover(old(self).seq_id_spec(), old(self).blocks_view(), seeds@, target) == Some(s),
                Err(_) => true,
            },
            (spec_blocks_sorted(old(self).blocks_view())
                && spec_derive_from_cover(old(self).seq_id_spec(), old(self).blocks_view(), seeds@, target) is Some)
                ==> out is Ok,
    {
        let ghost bv = self.blocks.view();
        let ghost complete = spec_blocks_sorted(bv)
            && spec_derive_from_cover(self.seq_id, bv, seeds@, target) is Some;
        let ghost mut cj: int = 0;
        proof {
            if complete {
                // The block of the cover that contains `target`.
                lemma_derive_some_subset(self.seq_id, bv, seeds@, target);
                cj = choose|j: int| 0 <= j < bv.len() && block_subset(target, #[trigger] bv[j]);
                pow2_pos(target.height as nat);
            }
        }
        let b_len = self.blocks.len();
        while self.idx < b_len && self.blocks.get(self.idx).end_excl() <= target.start
            invariant
                self.blocks.valid(),
                self.blocks.view() == old(self).blocks_view(),
                self.seq_id == old(self).seq_id_spec(),
                b_len as nat == self.blocks.view().len(),
                self.blocks.view().len() == seeds@.len(),
                self.idx <= b_len,
                block_valid(target),
                forall|j: int| 0 <= j < self.blocks.view().len() ==> block_valid(self.blocks.view()[j]),
                forall|j: int| 0 <= j < self.idx as int ==> block_end_excl(self.blocks.view()[j]) <= target.start as nat,
                match self.spine {
                    Some(sc) => {
                        &&& (self.idx as int) < self.blocks.view().len()
                        &&& sc.inv()
                        &&& sc.root_block() == self.blocks.view()[self.idx as int]
                        &&& sc.root_seed_spec() == seeds@[self.idx as int]
                        &&& sc.seq_id_spec() == self.seq_id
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
                block_end_excl(self.blocks.view()[j]) <= block_end_excl(target) by {};
        }
        proof {
            if complete {
                // Blocks before `idx` end by `target.start`, so the containing block is at or after
                // `idx`; a block strictly between would end after `target.start` and before it.
                assert(cj >= self.idx);
                if (self.idx as int) < cj {
                    assert(block_end_excl(bv[self.idx as int]) <= bv[cj].start as nat);
                    assert(false);
                }
                pow2_pos(bv[cj].height as nat);
                if target.height > bv[cj].height {
                    crate::block::pow2_strict_mono(bv[cj].height as nat, target.height as nat);
                }
            }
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
            None => SpineCache::new(self.seq_id, anc, s_anc),
        };
        let derived = sc.derive(target);
        self.spine = Some(sc);
        proof {
            spec_derive_from_cover_skip(self.seq_id, self.blocks.view(), seeds@, target, self.idx as int);
            let rem_b = self.blocks.view().skip(self.idx as int);
            let rem_s = seeds@.skip(self.idx as int);
            assert(rem_b[0] == anc);
            assert(rem_s[0] == s_anc);
            assert(spec_derive_from_cover(self.seq_id, rem_b, rem_s, target) == Some(derived));
        }
        Ok(derived)
    }
}

/// The Merkle stack `view` is strictly decreasing and spans `[0, n)`.
#[verifier::opaque]
pub(crate) open spec fn stack_ok(view: Seq<(u8, NodeHash)>, n: nat) -> bool {
    strict_height_stack(view) && stack_span(view) == n
}

/// The covering blocks of a cursor (if any) are sorted and disjoint.
#[verifier::opaque]
spec fn cursor_sorted(c: Option<CoveringSeedCursor>) -> bool {
    match c {
        Some(wc) => spec_blocks_sorted(wc.blocks_view()),
        None => true,
    }
}

/// Validate Steps 1–4 of §5 Stateless Verification (public key, tree bounds, minimal height and
/// padding pad, run lengths, seed mode).
#[verifier::spinoff_prover]
fn validate_header<R, Res: DigestResolver<R>>(
    proof: &PeakProof<R>,
    _resolver: &Res,
) -> (out: Result<(EdKey, u64, Option<Blocks>), Error>)
    ensures
        match out {
            Ok((key, n, covering_blocks)) => {
                &&& key.author_bytes() == proof.author.0
                &&& spec_tree_bounds(proof.height, proof.unwritten)
                &&& n as nat == spec_leaf_span(proof.height, proof.unwritten)
                &&& n >= 1 && n <= MAX_LEAVES
                &&& spec_header_valid(abstract_peak_proof(proof, resolved_digest_seq(proof.entries@, _resolver)))
                &&& match (proof.seed_mode, covering_blocks) {
                    (SeedMode::Revealed, None) => true,
                    (SeedMode::Prefix, Some(blks)) => {
                        &&& blks.valid()
                        &&& blks.view() == spec_peaks(n as nat)
                        &&& valid_tiling(0, n as nat, blks.view())
                        &&& blks.view().len() == proof.seeds@.len()
                    }
                    (SeedMode::LooseStep, Some(blks)) => {
                        &&& blks.valid()
                        &&& blks.view() == seq![spec_step_block(n as nat)]
                        &&& blks.view().len() == proof.seeds@.len()
                        &&& block_valid(blks.view()[0])
                    }
                    _ => false,
                }
            }
            Err(_) => !spec_header_valid(abstract_peak_proof(proof, resolved_digest_seq(proof.entries@, _resolver))),
        },
{
    let ghost abs = abstract_peak_proof(proof, resolved_digest_seq(proof.entries@, _resolver));
    let key = match EdKey::from_bytes(&proof.author.0) {
        Some(k) => k,
        None => return Err(Error::InvalidPublicKey),
    };
    let n = match tree_leaf_span(proof.height, proof.unwritten) {
        Some(n) => n,
        None => return Err(Error::InvalidGeometry),
    };
    if proof.height != tree_height(n) {
        return Err(Error::InvalidGeometry);
    }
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
            n as nat == spec_leaf_span(proof.height, proof.unwritten),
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
    let covering_blocks = match proof.seed_mode {
        SeedMode::Revealed => None,
        SeedMode::Prefix => {
            let blks = peaks(n);
            if proof.seeds.len() != blks.len() {
                return Err(Error::InvalidSeeds);
            }
            Some(blks)
        }
        SeedMode::LooseStep => {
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
            Some(Blocks::singleton(sb))
        }
    };
    proof {
        assert(abs.digests.len() == proof.entries@.len());
        assert(spec_header_valid(abs));
    }
    Ok((key, n, covering_blocks))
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
        strict_height_stack(old(stack).view()),
        stack_span(old(stack).view()) == pos as nat,
        (pos as nat) + (c as nat) <= pow2(63),
    ensures
        final(stack).valid(),
        *final(hash_idx) <= hashes@.len(),
        out is Ok ==> strict_height_stack(final(stack).view())
            && stack_span(final(stack).view()) == (pos as nat) + (c as nat),
        hashes@.skip(*old(hash_idx) as int).len() >= spec_cover(pos as nat, c as nat).len() ==> out is Ok,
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
            strict_height_stack(stack.view()),
            stack_span(stack.view()) == cover.pos as nat,
            (pos as nat) + (c as nat) <= pow2(63),
            start_idx == *old(hash_idx),
            full_bs == spec_cover(pos as nat, c as nat),
        decreases cover.rem,
    {
        let ghost prev_len = cover.spec_remaining().len();
        let b = match cover.next_block() {
            Some(b) => b,
            None => {
                assert(false);
                Block { height: 0, start: 0 }
            }
        };
        proof {
            assert(cover.spec_remaining().len() + 1 == prev_len);
            assert(hashes@.skip(start_idx as int).len() == hashes@.len() - start_idx);
        }
        if *hash_idx >= hashes.len() {
            proof { assert(hashes@.skip(start_idx as int).len() < full_bs.len()); }
            return Err(Error::InvalidHashes);
        }
        let h_val = hashes[*hash_idx];
        let ghost prev_k = (*hash_idx - start_idx) as int;
        let ghost prev_stack = stack.view();
        *hash_idx += 1;
        // `b` is aligned and starts at the stack's span, so the push cannot fail.
        proof {
            lemma_push_aligned(prev_stack, b.height, h_val);
            assert(spec_push_and_merge_ok(prev_stack, b.height));
        }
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
    seq_id: &SequenceId,
    b: Block,
    s_b: Seed,
    entries: &[R],
    resolver: &Res,
    entry_idx: &mut usize,
    stack: &mut MerkleStack,
) -> (out: Result<(), Error>)
    requires
        block_valid(b),
        *old(entry_idx) <= entries@.len(),
        forall|j: int| 0 <= j < *old(entry_idx) ==> (#[trigger] resolver.spec_resolve(entries@[j])) is Some,
        old(stack).valid(),
        strict_height_stack(old(stack).view()),
        stack_span(old(stack).view()) == b.start as nat,
        block_end_excl(b) <= pow2(63),
    ensures
        final(stack).valid(),
        *final(entry_idx) <= entries@.len(),
        out is Ok ==> strict_height_stack(final(stack).view())
            && stack_span(final(stack).view()) == block_end_excl(b),
        (*old(entry_idx) + block_size(b) <= entries@.len()
            && forall|j: int| *old(entry_idx) <= j < *old(entry_idx) + block_size(b)
                ==> (#[trigger] resolver.spec_resolve(entries@[j])) is Some)
            ==> out is Ok,
        out is Ok ==> ({
            let salts = crate::ggm::spec_stream_block_salts(*seq_id, b.height as nat, b.start as nat, s_b);
            let digests = resolved_digest_seq(entries@, resolver);
            &&& forall|j: int| 0 <= j < *final(entry_idx) ==> (#[trigger] resolver.spec_resolve(entries@[j])) is Some
            &&& digests.skip(*old(entry_idx) as int).len() >= block_size(b)
            &&& *final(entry_idx) as nat == *old(entry_idx) as nat + block_size(b)
            &&& final(stack).view() == spec_feed_blocks(
                old(stack).view(),
                spec_leaf_blocks(
                    *seq_id,
                    digests.skip(*old(entry_idx) as int).take(block_size(b) as int),
                    salts,
                ),
            )
        }),
{
    let ghost digests = resolved_digest_seq(entries@, resolver);
    let ghost all_salts = crate::ggm::spec_stream_block_salts(*seq_id, b.height as nat, b.start as nat, s_b);
    let ghost start_entry = *entry_idx;
    proof { spec_stream_block_salts_len(*seq_id, b.height as nat, b.start as nat, s_b); }
    let mut cursor = BlockSaltCursor::new(*seq_id, b, s_b);
    let ghost mut fed: Seq<(u8, NodeHash)> = Seq::empty();
    while !cursor.is_empty()
        invariant
            stack.valid(),
            cursor.inv(),
            digests == resolved_digest_seq(entries@, resolver),
            start_entry <= *entry_idx,
            *entry_idx <= entries@.len(),
            forall|j: int| 0 <= j < *entry_idx ==> (#[trigger] resolver.spec_resolve(entries@[j])) is Some,
            (*entry_idx - start_entry) + cursor.remaining_salts().len() == all_salts.len(),
            all_salts.len() == block_size(b),
            all_salts.skip((*entry_idx - start_entry) as int) =~= cursor.remaining_salts(),
            fed == spec_leaf_blocks(
                *seq_id,
                digests.skip(start_entry as int).take((*entry_idx - start_entry) as int),
                all_salts.take((*entry_idx - start_entry) as int),
            ),
            stack.view() == spec_feed_blocks(old(stack).view(), fed),
            strict_height_stack(stack.view()),
            stack_span(stack.view()) == b.start as nat + (*entry_idx - start_entry),
            block_end_excl(b) <= pow2(63),
            start_entry == *old(entry_idx),
            all_salts == crate::ggm::spec_stream_block_salts(*seq_id, b.height as nat, b.start as nat, s_b),
        decreases cursor.remaining_salts().len(),
    {
        let ghost prev_len = cursor.remaining_salts().len();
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
        let d = match resolver.resolve(&entries[*entry_idx]) {
            Some(d) => d,
            None => return Err(Error::UnresolvedEntry),
        };
        let leaf_h = hash_leaf(&d, &salt, seq_id);
        let ghost prev_k = (*entry_idx - start_entry) as int;
        let ghost prev_stack = stack.view();
        *entry_idx += 1;
        // A leaf at the stack's span is always aligned, so the push cannot fail.
        proof {
            assert(pow2(0) == 1);
            assert(stack_span(prev_stack) % pow2(0) == 0);
            lemma_push_aligned(prev_stack, 0, leaf_h);
        }
        stack.push_and_merge(0, leaf_h)?;
        proof {
            let next_fed = fed.push((0u8, leaf_h));
            assert(next_fed =~= fed + seq![(0u8, leaf_h)]);
            spec_feed_blocks_append(old(stack).view(), fed, seq![(0u8, leaf_h)]);
            spec_feed_blocks_step(prev_stack, (0u8, leaf_h), Seq::empty());
            assert(digests.skip(start_entry as int)[prev_k] == d);
            assert(all_salts[prev_k] == salt);
            assert(next_fed =~= spec_leaf_blocks(
                *seq_id,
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

/// Process one revealed run `[pos, pos + c)` into `stack`, advancing `covering_cursor` / `seed_idx`
/// and `entry_idx`.
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments)]
fn verify_revealed_run<R, Res: DigestResolver<R>>(
    seq_id: &SequenceId,
    pos: u64,
    c: u64,
    seeds: &[Seed],
    entries: &[R],
    resolver: &Res,
    covering_cursor: &mut Option<CoveringSeedCursor>,
    seed_idx: &mut usize,
    entry_idx: &mut usize,
    stack: &mut MerkleStack,
) -> (out: Result<(), Error>)
    requires
        (pos as nat) + (c as nat) < pow2(64),
        match *old(covering_cursor) {
            Some(wc) => wc.inv(seeds@, pos as nat) && *old(seed_idx) == 0 && wc.seq_id_spec() == *seq_id,
            None => *old(seed_idx) <= seeds@.len(),
        },
        *old(entry_idx) <= entries@.len(),
        forall|j: int| 0 <= j < *old(entry_idx) ==> (#[trigger] resolver.spec_resolve(entries@[j])) is Some,
        old(stack).valid(),
        strict_height_stack(old(stack).view()),
        stack_span(old(stack).view()) == pos as nat,
        (pos as nat) + (c as nat) <= pow2(63),
        cursor_sorted(*old(covering_cursor)),
    ensures
        final(stack).valid(),
        out is Ok ==> strict_height_stack(final(stack).view())
            && stack_span(final(stack).view()) == (pos as nat) + (c as nat),
        ({
            let covering_seeds: Option<(Seq<Block>, Seq<Seed>)> = match *old(covering_cursor) {
                Some(wc) => Some((wc.blocks_view(), seeds@)),
                None => None,
            };
            let init_s: Seq<Seed> = match *old(covering_cursor) {
                Some(_) => Seq::empty(),
                None => seeds@,
            };
            (spec_block_salts_for_cover(*seq_id, covering_seeds, spec_cover(pos as nat, c as nat),
                init_s.skip(*old(seed_idx) as int)) is Some
                && *old(entry_idx) + c <= entries@.len()
                && forall|j: int| *old(entry_idx) <= j < *old(entry_idx) + c
                    ==> (#[trigger] resolver.spec_resolve(entries@[j])) is Some)
                ==> out is Ok
        }),
        match (*old(covering_cursor), *final(covering_cursor)) {
            (Some(wc_old), Some(wc_new)) => {
                &&& wc_new.blocks_view() == wc_old.blocks_view()
                &&& wc_new.seq_id_spec() == wc_old.seq_id_spec()
                &&& (out is Ok ==> wc_new.inv(seeds@, (pos as nat) + (c as nat)))
                &&& *final(seed_idx) == 0
            }
            (None, None) => *final(seed_idx) <= seeds@.len(),
            _ => false,
        },
        *final(entry_idx) <= entries@.len(),
        out is Ok ==> ({
            let covering_seeds: Option<(Seq<Block>, Seq<Seed>)> = match *old(covering_cursor) {
                Some(wc) => Some((wc.blocks_view(), seeds@)),
                None => None,
            };
            let init_s: Seq<Seed> = match *old(covering_cursor) {
                Some(_) => Seq::empty(),
                None => seeds@,
            };
            let bs = spec_cover(pos as nat, c as nat);
            let digests = resolved_digest_seq(entries@, resolver);
            &&& forall|j: int| 0 <= j < *final(entry_idx) ==> (#[trigger] resolver.spec_resolve(entries@[j])) is Some
            &&& match spec_block_salts_for_cover(*seq_id, covering_seeds, bs, init_s.skip(*old(seed_idx) as int)) {
                Some((salts, rem_seeds)) => {
                    &&& salts.len() == c as nat
                    &&& rem_seeds == init_s.skip(*final(seed_idx) as int)
                    &&& digests.skip(*old(entry_idx) as int).len() >= c as nat
                    &&& *final(entry_idx) as nat == *old(entry_idx) as nat + c as nat
                    &&& final(stack).view() == spec_feed_blocks(
                        old(stack).view(),
                        spec_leaf_blocks(
                            *seq_id,
                            digests.skip(*old(entry_idx) as int).take(c as int),
                            salts,
                        ),
                    )
                }
                None => false,
            }
        }),
{
    let ghost digests = resolved_digest_seq(entries@, resolver);
    let ghost covering_seeds: Option<(Seq<Block>, Seq<Seed>)> = match covering_cursor {
        Some(wc) => Some((wc.blocks_view(), seeds@)),
        None => None,
    };
    let ghost init_s: Seq<Seed> = match covering_cursor {
        Some(_) => Seq::empty(),
        None => seeds@,
    };
    let ghost start_seed_idx = *seed_idx;
    let ghost start_entry_idx = *entry_idx;
    let ghost complete = spec_block_salts_for_cover(*seq_id, covering_seeds, spec_cover(pos as nat, c as nat),
            init_s.skip(start_seed_idx as int)) is Some
        && start_entry_idx + c <= entries@.len()
        && forall|j: int| start_entry_idx <= j < start_entry_idx + c
            ==> (#[trigger] resolver.spec_resolve(entries@[j])) is Some;
    proof {
        pow2_64_eq();
        spec_cover_valid_tiling(pos, c);
    }
    let mut cover = CoverIter::new(pos, c);
    let ghost mut fed_salts: Seq<Seed> = Seq::empty();

    while cover.rem > 0
        invariant
            stack.valid(),
            digests == resolved_digest_seq(entries@, resolver),
            pos <= cover.pos,
            (cover.pos as nat) + (cover.rem as nat) == (pos as nat) + (c as nat),
            (pos as nat) + (c as nat) < pow2(64),
            covering_seeds == match *old(covering_cursor) {
                Some(wc) => Some((wc.blocks_view(), seeds@)),
                None => None,
            },
            init_s == match *old(covering_cursor) {
                Some(_) => Seq::empty(),
                None => seeds@,
            },
            match (*old(covering_cursor), *covering_cursor) {
                (Some(wc_old), Some(wc_cur)) => {
                    &&& wc_cur.blocks_view() == wc_old.blocks_view()
                    &&& wc_old.seq_id_spec() == *seq_id
                    &&& wc_cur.seq_id_spec() == *seq_id
                    &&& wc_cur.inv(seeds@, cover.pos as nat)
                    &&& *seed_idx == 0
                }
                (None, None) => *seed_idx <= seeds@.len(),
                _ => false,
            },
            start_seed_idx <= *seed_idx,
            start_entry_idx <= *entry_idx,
            *entry_idx <= entries@.len(),
            forall|j: int| 0 <= j < *entry_idx ==> (#[trigger] resolver.spec_resolve(entries@[j])) is Some,
            (*entry_idx - start_entry_idx) == (cover.pos - pos),
            fed_salts.len() == (cover.pos - pos) as nat,
            valid_tiling(cover.pos as nat, cover.rem as nat, cover.spec_remaining()),
            stack.view() == spec_feed_blocks(
                old(stack).view(),
                spec_leaf_blocks(
                    *seq_id,
                    digests.skip(start_entry_idx as int).take((*entry_idx - start_entry_idx) as int),
                    fed_salts,
                ),
            ),
            match spec_block_salts_for_cover(
                *seq_id,
                covering_seeds,
                cover.spec_remaining(),
                init_s.skip(*seed_idx as int),
            ) {
                Some((rem_salts, rem_s)) =>
                    spec_block_salts_for_cover(
                        *seq_id,
                        covering_seeds,
                        spec_cover(pos as nat, c as nat),
                        init_s.skip(start_seed_idx as int),
                    ) == Some((fed_salts + rem_salts, rem_s)),
                None =>
                    spec_block_salts_for_cover(
                        *seq_id,
                        covering_seeds,
                        spec_cover(pos as nat, c as nat),
                        init_s.skip(start_seed_idx as int),
                    ) is None,
            },
            strict_height_stack(stack.view()),
            stack_span(stack.view()) == cover.pos as nat,
            (pos as nat) + (c as nat) <= pow2(63),
            start_seed_idx == *old(seed_idx),
            start_entry_idx == *old(entry_idx),
            cursor_sorted(*old(covering_cursor)),
            complete == (spec_block_salts_for_cover(*seq_id, covering_seeds, spec_cover(pos as nat, c as nat),
                    init_s.skip(start_seed_idx as int)) is Some
                && start_entry_idx + c <= entries@.len()
                && forall|j: int| start_entry_idx <= j < start_entry_idx + c
                    ==> (#[trigger] resolver.spec_resolve(entries@[j])) is Some),
        decreases cover.rem,
    {
        let ghost prev_bs = cover.spec_remaining();
        let ghost prev_pos = cover.pos;
        let ghost prev_rem = cover.rem;
        let ghost prev_seed_idx = *seed_idx;
        let b = match cover.next_block() {
            Some(b) => b,
            None => {
                assert(false);
                Block { height: 0, start: 0 }
            }
        };
        proof {
            valid_tiling_bounds(prev_pos as nat, prev_rem as nat, prev_bs, 0);
            spec_cover_valid_tiling(cover.pos, cover.rem);
            assert(b.start == prev_pos);
            assert(block_end_excl(b) == cover.pos as nat);
            if complete {
                // The specification derives a seed for `b` (from the covering blocks, or as the
                // next listed seed), and the run's entries cover `b`.
                assert(prev_bs[0] == b);
                assert(prev_bs.skip(1) =~= cover.spec_remaining());
                assert(spec_block_salts_for_cover(*seq_id, covering_seeds, prev_bs, init_s.skip(prev_seed_idx as int)) is Some);
                match covering_seeds {
                    Some((cb, cs)) => {
                        assert(spec_derive_from_cover(*seq_id, cb, cs, b) is Some);
                        assert(spec_blocks_sorted(cb)) by { reveal(cursor_sorted); }
                    }
                    None => {
                        assert(init_s.skip(prev_seed_idx as int).len() > 0);
                    }
                }
            }
        }
        let s_b = match covering_cursor {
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
        verify_revealed_block(seq_id, b, s_b, entries, resolver, entry_idx, stack)?;
        proof {
            let b_salts = crate::ggm::spec_stream_block_salts(*seq_id, b.height as nat, b.start as nat, s_b);
            spec_stream_block_salts_len(*seq_id, b.height as nat, b.start as nat, s_b);
            let old_k = (prev_entry - start_entry_idx) as int;
            let b_sz = block_size(b) as int;
            let next_fed_salts = fed_salts + b_salts;
            assert(digests.skip(start_entry_idx as int).take(old_k + b_sz)
                =~= digests.skip(start_entry_idx as int).take(old_k)
                    + digests.skip(prev_entry as int).take(b_sz));
            assert(spec_leaf_blocks(
                *seq_id,
                digests.skip(start_entry_idx as int).take(old_k + b_sz),
                next_fed_salts,
            ) =~= spec_leaf_blocks(
                *seq_id,
                digests.skip(start_entry_idx as int).take(old_k),
                fed_salts,
            ) + spec_leaf_blocks(
                *seq_id,
                digests.skip(prev_entry as int).take(b_sz),
                b_salts,
            ));
            spec_feed_blocks_append(
                old(stack).view(),
                spec_leaf_blocks(*seq_id, digests.skip(start_entry_idx as int).take(old_k), fed_salts),
                spec_leaf_blocks(*seq_id, digests.skip(prev_entry as int).take(b_sz), b_salts),
            );
            assert(init_s.skip(prev_seed_idx as int).skip(1) =~= init_s.skip(*seed_idx as int)
                || covering_seeds is Some);
            match spec_block_salts_for_cover(
                *seq_id,
                covering_seeds,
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
/// Fails with [`Error::InvalidPad`] unless `pad.is_some()` iff `unwritten > 0`. Never fails when
/// the stack holds a strictly decreasing fold of `[0, n)`, the pad matches and the tree fits in
/// `2^63` leaves.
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
        (strict_height_stack(old(stack).view()) && stack_span(old(stack).view()) == n as nat
            && (pad is Some <==> unwritten > 0) && (n as nat) + (unwritten as nat) <= pow2(63))
            ==> (out is Ok && strict_height_stack(final(stack).view())
                && stack_span(final(stack).view()) == (n as nat) + (unwritten as nat)),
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
    let ghost good = strict_height_stack(stack.view()) && stack_span(stack.view()) == n as nat
        && (n as nat) + (unwritten as nat) <= pow2(63);
    let mut cover = CoverIter::new(n, unwritten);
    let ghost mut done: int = 0;
    let ghost mut fed: Seq<(u8, NodeHash)> = Seq::empty();
    while cover.rem > 0
        invariant
            stack.valid(),
            good == (strict_height_stack(old(stack).view())
                && stack_span(old(stack).view()) == n as nat
                && (n as nat) + (unwritten as nat) <= pow2(63)),
            good ==> strict_height_stack(stack.view()) && stack_span(stack.view()) == cover.pos as nat
                && (n as nat) + (unwritten as nat) <= pow2(63),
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
        let ghost prev_pos = cover.pos;
        let b = match cover.next_block() {
            Some(b) => b,
            None => {
                assert(false);
                Block { height: 0, start: 0 }
            }
        };
        let h_val = hash_unwritten(&pad_seed, b.height, b.start);
        let ghost prev_stack = stack.view();
        proof {
            if good {
                assert(b.start == prev_pos);
                lemma_push_aligned(prev_stack, b.height, h_val);
            }
        }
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

/// Evidence that a [`PeakProof`] passed [`verify_proof`] under a particular [`Domain`].
///
/// A `Verified` borrows the proof it vouches for and records the domain it was verified under,
/// together with the [`ProofSummary`] (author, sequence, geometry, seed mode and the
/// authenticated Merkle root). Its fields are private and only [`verify_proof`] (and
/// [`verify_proof_with`]) construct it, so a function that takes a `&Verified` can rely on the
/// proof, domain and root it reads from the token belonging together. It is `Copy` and cheap to
/// pass around; it cannot outlive the proof it borrows.
///
/// For Verus callers the token carries a type invariant: its summary echoes the proof's header
/// fields, the proof's tree bounds hold, its height is the minimal `ceil_log2(s)` for its span
/// `s`, and for some resolution of the proof's entries the
/// specification `spec_verify_proof` accepts the proof under the token's domain with the token's
/// root.
#[derive(PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct Verified<'a, R> {
    proof: &'a PeakProof<R>,
    domain: Domain,
    summary: ProofSummary,
}

impl<'a, R> Clone for Verified<'a, R> {
    fn clone(&self) -> (out: Self)
        ensures out == *self,
    {
        *self
    }
}

impl<'a, R> Copy for Verified<'a, R> {}

impl<'a, R> Verified<'a, R> {
    /// The proof this token vouches for.
    pub closed spec fn proof_view(&self) -> PeakProof<R> {
        *self.proof
    }

    /// The domain the proof was verified under.
    pub closed spec fn domain_view(&self) -> Domain {
        self.domain
    }

    /// The verified summary, including the authenticated root.
    pub closed spec fn summary_view(&self) -> ProofSummary {
        self.summary
    }

    /// Invariant established by [`verify_proof`] and preserved because the fields are private.
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        &&& self.summary.author == self.proof.author
        &&& self.summary.seq_id == self.proof.seq_id
        &&& self.summary.height == self.proof.height
        &&& self.summary.unwritten == self.proof.unwritten
        &&& self.summary.seed_mode == self.proof.seed_mode
        &&& spec_tree_bounds(self.proof.height, self.proof.unwritten)
        &&& self.proof.height as nat == spec_tree_height(
            spec_leaf_span(self.proof.height, self.proof.unwritten),
        )
        &&& exists|digests: Seq<Digest>|
            spec_verify_proof(self.domain, #[trigger] abstract_peak_proof(self.proof, digests))
                == Some(self.summary.root)
    }

    /// Expose the type invariant to callers outside this module.
    pub proof fn lemma_verified(tracked &self)
        ensures
            self.summary_view().author == self.proof_view().author,
            self.summary_view().seq_id == self.proof_view().seq_id,
            self.summary_view().height == self.proof_view().height,
            self.summary_view().unwritten == self.proof_view().unwritten,
            self.summary_view().seed_mode == self.proof_view().seed_mode,
            spec_tree_bounds(self.proof_view().height, self.proof_view().unwritten),
            self.proof_view().height as nat == spec_tree_height(
                spec_leaf_span(self.proof_view().height, self.proof_view().unwritten),
            ),
            exists|digests: Seq<Digest>|
                spec_verify_proof(self.domain_view(), #[trigger] abstract_peak_proof(&self.proof_view(), digests))
                    == Some(self.summary_view().root),
    {
        use_type_invariant(self);
    }

    /// The proof that was verified.
    pub fn proof(&self) -> (out: &'a PeakProof<R>)
        ensures *out == self.proof_view(),
    {
        self.proof
    }

    /// The domain the proof was verified under.
    pub fn domain(&self) -> (out: Domain)
        ensures out == self.domain_view(),
    {
        self.domain
    }

    /// The Merkle root authenticated by the proof's signature.
    pub fn root(&self) -> (out: NodeHash)
        ensures out == self.summary_view().root,
    {
        self.summary.root
    }

    /// The [`ProofSummary`] (author, sequence, geometry, root and seed mode).
    pub fn summary(&self) -> (out: ProofSummary)
        ensures out == self.summary_view(),
    {
        self.summary
    }
}

/// Statelessly verify `proof` in a single left-to-right pass under `domain`.
///
/// On success, returns a [`Verified`] token that borrows `proof`, records `domain`, and carries
/// the [`ProofSummary`] with the authenticated root.
///
/// Allocates nothing on the heap, uses under 8 KiB of working state (excluding the Ed25519
/// check), and performs `O(proof.entries.len() + proof.hashes.len() + proof.height)` keyed-BLAKE3
/// compressions plus one strict Ed25519 signature check.
///
/// Every proof must have the minimal height `ceil_log2(s)` for its span
/// `s = 2^proof.height - proof.unwritten`, whatever its seed mode.
///
/// Verus proves that `verify_proof` returns `Ok` exactly when every entry resolves under
/// `resolver` and the specification of §5 (`spec::spec_verify_proof`) accepts the proof with the
/// resolved digests, and that the token's root is then the specification's root (see
/// `VERIFICATION.md`).
///
/// # Errors
///
/// - [`Error::InvalidPublicKey`] if `proof.author` does not decode as an Ed25519 point.
/// - [`Error::InvalidGeometry`] if `proof.height >= 64`, `proof.unwritten >= 2^proof.height`,
///   `proof.height` is not `ceil_log2(s)`, or the proof's blocks do not fold into a single root
///   at `proof.height`.
/// - [`Error::InvalidPad`] if `proof.pad` is absent while `proof.unwritten > 0`, or present while
///   `proof.unwritten == 0`.
/// - [`Error::InvalidRuns`] if `proof.run_lengths` is empty, contains `0`, overflows `u64`, or
///   does not sum to the span `s = 2^proof.height - proof.unwritten`, or a `LooseStep` proof's
///   runs and hashes do not have the loose-proof shape.
/// - [`Error::InvalidEntries`] if the proof reveals zero leaves or `proof.entries.len()` does not
///   match the sum of revealed run lengths (for `LooseStep`, is not `1`).
/// - [`Error::InvalidSeeds`] if `proof.seeds.len()` disagrees with `proof.seed_mode` (`1` for
///   `LooseStep`, `popcount(s)` for `Prefix`, or the number of cover blocks of the revealed runs
///   for `Revealed`), or if a `LooseStep` proof reveals leaves outside `step_block(s)`.
/// - [`Error::InvalidHashes`] if `proof.hashes.len()` does not equal the total number of dyadic
///   cover blocks across hidden runs.
/// - [`Error::UnresolvedEntry`] if `resolver` returns `None` for a revealed entry.
/// - [`Error::InvalidSignature`] if strict Ed25519 verification fails under `domain`.
pub fn verify_proof<'a, R, Res: DigestResolver<R>>(
    domain: &Domain,
    proof: &'a PeakProof<R>,
    resolver: &Res,
) -> (out: Result<Verified<'a, R>, Error>)
    ensures
        out is Ok ==> ({
            let tok = out->Ok_0;
            let summary = tok.summary_view();
            &&& tok.proof_view() == *proof
            &&& tok.domain_view() == *domain
            &&& summary.author == proof.author
            &&& summary.seq_id == proof.seq_id
            &&& summary.height == proof.height
            &&& summary.unwritten == proof.unwritten
            &&& summary.seed_mode == proof.seed_mode
            &&& spec_tree_bounds(proof.height, proof.unwritten)
            &&& proof.height as nat == spec_tree_height(spec_leaf_span(proof.height, proof.unwritten))
            &&& match resolved_digests(proof.entries@, resolver) {
                Some(digests) => spec_verify_proof(*domain, abstract_peak_proof(proof, digests))
                    == Some(summary.root),
                None => false,
            }
        }),
        match resolved_digests(proof.entries@, resolver) {
            Some(digests) => spec_verify_proof(*domain, abstract_peak_proof(proof, digests)) is Some ==> out is Ok,
            None => true,
        },
{
    proof { reveal(spec_accepts); }
    let root = verify_root(domain, proof, resolver)?;
    proof {
        let digests = resolved_digest_seq(proof.entries@, resolver);
        assert(resolved_digests(proof.entries@, resolver) == Some(digests));
        assert(spec_verify_proof(*domain, abstract_peak_proof(proof, digests)) == Some(root));
    }
    Ok(Verified {
        proof,
        domain: *domain,
        summary: ProofSummary {
            author: proof.author,
            seq_id: proof.seq_id,
            height: proof.height,
            unwritten: proof.unwritten,
            root,
            seed_mode: proof.seed_mode,
        },
    })
}

/// The verification pass behind [`verify_proof`]: returns the authenticated root.
#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
fn verify_root<R, Res: DigestResolver<R>>(
    domain: &Domain,
    proof: &PeakProof<R>,
    resolver: &Res,
) -> (out: Result<NodeHash, Error>)
    ensures
        out is Ok ==> {
            &&& spec_tree_bounds(proof.height, proof.unwritten)
            &&& proof.height as nat == spec_tree_height(spec_leaf_span(proof.height, proof.unwritten))
            &&& entries_resolve(proof.entries@, resolver)
            &&& spec_verify_proof(*domain, abstract_peak_proof(proof, resolved_digest_seq(proof.entries@, resolver)))
                == Some(out->Ok_0)
        },
        (entries_resolve(proof.entries@, resolver)
            && spec_accepts(*domain, abstract_peak_proof(proof, resolved_digest_seq(proof.entries@, resolver))))
            ==> out is Ok,
{
    let ghost digests = resolved_digest_seq(proof.entries@, resolver);
    let ghost abs = abstract_peak_proof(proof, digests);
    // `acc`: the entries resolve and the specification accepts; then no check below fails.
    let ghost acc = entries_resolve(proof.entries@, resolver) && spec_accepts(*domain, abs);
    proof {
        if acc {
            reveal(spec_accepts);
            lemma_accepted_parts(*domain, abs);
        }
    }
    let (key, n, covering_blocks) = validate_header(proof, resolver)?;
    let ghost covering_seeds = spec_covering_seeds(abs);
    let ghost init_seeds: Seq<Seed> = match proof.seed_mode {
        SeedMode::Revealed => proof.seeds@,
        SeedMode::Prefix | SeedMode::LooseStep => Seq::empty(),
    };
    let mut covering_cursor: Option<CoveringSeedCursor> = match covering_blocks {
        Some(blks) => {
            proof {
                match proof.seed_mode {
                    SeedMode::Prefix => {
                        assert forall|j: int| 0 <= j < blks.view().len() implies block_valid(blks.view()[j]) by {
                            valid_tiling_bounds(0, n as nat, blks.view(), j);
                        };
                    }
                    SeedMode::LooseStep => {
                        assert(blks.view().len() == 1);
                    }
                    SeedMode::Revealed => { assert(false); }
                }
            }
            Some(CoveringSeedCursor::new(proof.seq_id, blks, &proof.seeds))
        }
        None => None,
    };
    proof {
        reveal(cursor_sorted);
        if covering_cursor is Some && proof.seed_mode == SeedMode::Prefix {
            crate::block::verus_proofs::valid_tiling_sorted(0, n as nat, covering_cursor->Some_0.blocks_view());
        }
    }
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
        crate::block::pow2_mono(proof.height as nat, 63);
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
            n as nat == spec_leaf_span(proof.height, proof.unwritten),
            (n as nat) + (proof.unwritten as nat) == pow2(proof.height as nat),
            pow2(proof.height as nat) < pow2(64),
            (pos as nat) + spec_sum_runs(proof.run_lengths@.skip(run_idx as int)) == n as nat,
            covering_seeds == spec_covering_seeds(abs),
            init_seeds == match proof.seed_mode {
                SeedMode::Revealed => proof.seeds@,
                SeedMode::Prefix | SeedMode::LooseStep => Seq::empty(),
            },
            match covering_cursor {
                Some(wc) => {
                    &&& !matches!(proof.seed_mode, SeedMode::Revealed)
                    &&& covering_seeds == Some((wc.blocks_view(), proof.seeds@))
                    &&& wc.seq_id_spec() == proof.seq_id
                    &&& wc.inv(proof.seeds@, pos as nat)
                    &&& seed_idx == 0
                }
                None => matches!(proof.seed_mode, SeedMode::Revealed)
                    && covering_seeds is None
                    && seed_idx <= proof.seeds.len(),
            },
            strict_height_stack(stack.view()),
            stack_span(stack.view()) == pos as nat,
            pow2(proof.height as nat) <= pow2(63),
            cursor_sorted(covering_cursor),
            acc == (entries_resolve(proof.entries@, resolver) && spec_accepts(*domain, abs)),
            abs == abstract_peak_proof(proof, digests),
            acc ==> spec_parse_runs(
                proof.seq_id, covering_seeds, 0, proof.first_hidden, proof.run_lengths@,
                init_seeds, proof.hashes@, digests,
            ) is Some,
            hash_idx <= proof.hashes.len(),
            entry_idx <= proof.entries.len(),
            forall|j: int| 0 <= j < entry_idx ==> (#[trigger] resolver.spec_resolve(proof.entries@[j])) is Some,
            digests == resolved_digest_seq(proof.entries@, resolver),
            stack.view() == spec_feed_blocks(Seq::empty(), fed_blocks),
            match spec_parse_runs(
                proof.seq_id,
                covering_seeds,
                pos as nat, is_hidden, proof.run_lengths@.skip(run_idx as int),
                init_seeds.skip(seed_idx as int), proof.hashes@.skip(hash_idx as int),
                digests.skip(entry_idx as int),
            ) {
                Some((rem_b, rs, rh, rd)) =>
                    spec_parse_runs(
                        proof.seq_id,
                        covering_seeds,
                        0, proof.first_hidden, proof.run_lengths@,
                        init_seeds, proof.hashes@, digests,
                    ) == Some((fed_blocks + rem_b, rs, rh, rd)),
                None =>
                    spec_parse_runs(
                        proof.seq_id,
                        covering_seeds,
                        0, proof.first_hidden, proof.run_lengths@,
                        init_seeds, proof.hashes@, digests,
                    ) is None,
            },
        decreases proof.run_lengths.len() - run_idx,
    {
        let c = proof.run_lengths[run_idx];
        let ghost rem_runs = proof.run_lengths@.skip(run_idx as int);
        let ghost next_runs = proof.run_lengths@.skip((run_idx + 1) as int);
        let ghost s0 = init_seeds.skip(seed_idx as int);
        let ghost h0 = proof.hashes@.skip(hash_idx as int);
        let ghost d0 = digests.skip(entry_idx as int);
        proof {
            assert(rem_runs[0] == c);
            assert(rem_runs.skip(1) =~= next_runs);
            assert((pos as nat) + (c as nat) <= n as nat);
            lemma_parse_step(proof.seq_id, covering_seeds, pos as nat, is_hidden, rem_runs, s0, h0, d0);
        }
        fold_run(
            proof, resolver, pos, c, is_hidden, &mut covering_cursor, &mut seed_idx, &mut hash_idx,
            &mut entry_idx, &mut stack,
        )?;
        proof {
            let cur_b = spec_run_step(proof.seq_id, covering_seeds, pos as nat, c as nat, is_hidden, s0, h0, d0)->Some_0.0;
            spec_feed_blocks_append(Seq::empty(), fed_blocks, cur_b);
            let next_fed = fed_blocks + cur_b;
            match spec_parse_runs(
                proof.seq_id,
                covering_seeds,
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
        pos += c;
        is_hidden = !is_hidden;
        run_idx += 1;
    }

    proof {
        assert(proof.run_lengths@.skip(proof.run_lengths.len() as int) =~= Seq::empty());
        assert(fed_blocks + Seq::<(u8, NodeHash)>::empty() =~= fed_blocks);
        assert(stack_ok(stack.view(), n as nat)) by { reveal(stack_ok); }
    }
    finish_root(domain, proof, resolver, &key, n, &mut stack, seed_idx, hash_idx, entry_idx)
}

/// One run of [`verify_root`]: a hidden run ([`verify_hidden_run`]) or a revealed run
/// ([`verify_revealed_run`]) at `pos`, of length `c`.
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments)]
fn fold_run<R, Res: DigestResolver<R>>(
    proof: &PeakProof<R>,
    resolver: &Res,
    pos: u64,
    c: u64,
    is_hidden: bool,
    covering_cursor: &mut Option<CoveringSeedCursor>,
    seed_idx: &mut usize,
    hash_idx: &mut usize,
    entry_idx: &mut usize,
    stack: &mut MerkleStack,
) -> (out: Result<(), Error>)
    requires
        (pos as nat) + (c as nat) <= pow2(63),
        match *old(covering_cursor) {
            Some(wc) => wc.inv(proof.seeds@, pos as nat) && *old(seed_idx) == 0 && wc.seq_id_spec() == proof.seq_id,
            None => *old(seed_idx) <= proof.seeds@.len(),
        },
        cursor_sorted(*old(covering_cursor)),
        *old(hash_idx) <= proof.hashes@.len(),
        *old(entry_idx) <= proof.entries@.len(),
        forall|j: int| 0 <= j < *old(entry_idx) ==> (#[trigger] resolver.spec_resolve(proof.entries@[j])) is Some,
        old(stack).valid(),
        strict_height_stack(old(stack).view()),
        stack_span(old(stack).view()) == pos as nat,
    ensures
        final(stack).valid(),
        cursor_sorted(*final(covering_cursor)),
        match (*old(covering_cursor), *final(covering_cursor)) {
            (Some(wc_old), Some(wc_new)) => {
                &&& wc_new.blocks_view() == wc_old.blocks_view()
                &&& wc_new.seq_id_spec() == wc_old.seq_id_spec()
                &&& (out is Ok ==> wc_new.inv(proof.seeds@, (pos as nat) + (c as nat)))
                &&& *final(seed_idx) == 0
            }
            (None, None) => *final(seed_idx) <= proof.seeds@.len(),
            _ => false,
        },
        *final(hash_idx) <= proof.hashes@.len(),
        *final(entry_idx) <= proof.entries@.len(),
        ({
            let cov: Option<(Seq<Block>, Seq<Seed>)> = match *old(covering_cursor) {
                Some(wc) => Some((wc.blocks_view(), proof.seeds@)),
                None => None,
            };
            let init_s: Seq<Seed> = match *old(covering_cursor) {
                Some(_) => Seq::empty(),
                None => proof.seeds@,
            };
            let digests = resolved_digest_seq(proof.entries@, resolver);
            let step = spec_run_step(proof.seq_id, cov, pos as nat, c as nat, is_hidden,
                init_s.skip(*old(seed_idx) as int), proof.hashes@.skip(*old(hash_idx) as int),
                digests.skip(*old(entry_idx) as int));
            &&& out is Ok ==> {
                &&& forall|j: int| 0 <= j < *final(entry_idx) ==> (#[trigger] resolver.spec_resolve(proof.entries@[j])) is Some
                &&& strict_height_stack(final(stack).view())
                &&& stack_span(final(stack).view()) == (pos as nat) + (c as nat)
                &&& step == Some((step->Some_0.0, init_s.skip(*final(seed_idx) as int),
                    proof.hashes@.skip(*final(hash_idx) as int), digests.skip(*final(entry_idx) as int)))
                &&& final(stack).view() == spec_feed_blocks(old(stack).view(), step->Some_0.0)
            }
            &&& (step is Some && entries_resolve(proof.entries@, resolver)) ==> out is Ok
        }),
{
    let ghost digests = resolved_digest_seq(proof.entries@, resolver);
    let ghost old_hash = *hash_idx;
    let ghost old_entry = *entry_idx;
    let ghost old_seed = *seed_idx;
    proof {
        pow2_64_eq();
        crate::block::pow2_strict_mono(63, 64);
    }
    if is_hidden {
        proof {
            reveal(cursor_sorted);
            if (*covering_cursor) is Some {
                (*covering_cursor)->Some_0.weaken_pos(proof.seeds@, pos as nat, (pos as nat) + (c as nat));
            }
        }
        verify_hidden_run(pos, c, &proof.hashes, hash_idx, stack)?;
        proof {
            let bs = spec_cover(pos as nat, c as nat);
            assert(proof.hashes@.skip(old_hash as int).skip(bs.len() as int) =~= proof.hashes@.skip(*hash_idx as int));
        }
    } else {
        let r = verify_revealed_run(
            &proof.seq_id, pos, c, &proof.seeds, &proof.entries, resolver,
            covering_cursor, seed_idx, entry_idx, stack,
        );
        proof { reveal(cursor_sorted); }
        r?;
        proof {
            assert(digests.skip(old_entry as int).skip(c as int) =~= digests.skip(*entry_idx as int));
        }
    }
    Ok(())
}

/// Fold the unwritten tail onto `stack` ([`fold_unwritten_tail`]) and take the root at `height`.
#[verifier::spinoff_prover]
fn fold_tail_root(
    n: u64,
    unwritten: u64,
    pad: Option<Seed>,
    height: u8,
    stack: &mut MerkleStack,
) -> (out: Result<NodeHash, Error>)
    requires
        (n as nat) + (unwritten as nat) < pow2(64),
        old(stack).valid(),
    ensures
        final(stack).valid(),
        out matches Ok(r) ==> spec_feed_blocks(
            old(stack).view(),
            spec_unwritten_blocks(pad, spec_cover(n as nat, unwritten as nat)),
        ) == seq![(height, r)],
        ({
            let fs = spec_feed_blocks(old(stack).view(), spec_unwritten_blocks(pad, spec_cover(n as nat, unwritten as nat)));
            (stack_ok(old(stack).view(), n as nat) && (pad is Some <==> unwritten > 0)
                && (n as nat) + (unwritten as nat) <= pow2(63) && fs.len() == 1 && fs[0].0 == height)
                ==> out is Ok
        }),
{
    proof {
        reveal(stack_ok);
    }
    fold_unwritten_tail(n, unwritten, pad, stack)?;
    match stack.finish(height) {
        Some(r) => Ok(r),
        None => Err(Error::InvalidGeometry),
    }
}

/// The end of [`verify_root`] after the runs: check that every hash, seed (under `Revealed`) and
/// entry was consumed, fold the unwritten tail, take the root and check the signature.
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments)]
fn finish_root<R, Res: DigestResolver<R>>(
    domain: &Domain,
    proof: &PeakProof<R>,
    _resolver: &Res,
    key: &EdKey,
    n: u64,
    stack: &mut MerkleStack,
    seed_idx: usize,
    hash_idx: usize,
    entry_idx: usize,
) -> (out: Result<NodeHash, Error>)
    requires
        ({
            let digests = resolved_digest_seq(proof.entries@, _resolver);
            let abs = abstract_peak_proof(proof, digests);
            let init_seeds: Seq<Seed> = match proof.seed_mode {
                SeedMode::Revealed => proof.seeds@,
                SeedMode::Prefix | SeedMode::LooseStep => Seq::empty(),
            };
            let parse = spec_accepted_parse(abs);
            &&& spec_header_valid(abs)
            &&& spec_tree_bounds(proof.height, proof.unwritten)
            &&& n as nat == spec_leaf_span(proof.height, proof.unwritten)
            &&& (n as nat) + (proof.unwritten as nat) == pow2(proof.height as nat)
            &&& pow2(proof.height as nat) <= pow2(63)
            &&& key.author_bytes() == proof.author.0
            &&& old(stack).valid()
            &&& stack_ok(old(stack).view(), n as nat)
            &&& hash_idx <= proof.hashes.len()
            &&& entry_idx <= proof.entries.len()
            &&& seed_idx <= init_seeds.len()
            &&& forall|j: int| 0 <= j < entry_idx ==> (#[trigger] _resolver.spec_resolve(proof.entries@[j])) is Some
            &&& parse is Some
            &&& old(stack).view() == spec_feed_blocks(Seq::empty(), parse->Some_0.0)
            &&& parse->Some_0.1 == init_seeds.skip(seed_idx as int)
            &&& parse->Some_0.2 == proof.hashes@.skip(hash_idx as int)
            &&& parse->Some_0.3 == digests.skip(entry_idx as int)
        }),
    ensures
        out is Ok ==> {
            &&& entries_resolve(proof.entries@, _resolver)
            &&& spec_verify_proof(*domain, abstract_peak_proof(proof, resolved_digest_seq(proof.entries@, _resolver)))
                == Some(out->Ok_0)
        },
        (entries_resolve(proof.entries@, _resolver)
            && spec_accepts(*domain, abstract_peak_proof(proof, resolved_digest_seq(proof.entries@, _resolver))))
            ==> out is Ok,
{
    let ghost digests = resolved_digest_seq(proof.entries@, _resolver);
    let ghost abs = abstract_peak_proof(proof, digests);
    let ghost acc = entries_resolve(proof.entries@, _resolver) && spec_accepts(*domain, abs);
    let ghost blocks = spec_accepted_parse(abs)->Some_0.0;
    proof {
        if acc {
            reveal(spec_accepts);
            lemma_accepted_parts(*domain, abs);
        }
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

    proof {
        let uw_blocks = spec_unwritten_blocks(proof.pad, spec_cover(n as nat, proof.unwritten as nat));
        spec_feed_blocks_append(Seq::empty(), blocks, uw_blocks);
    }
    let root = fold_tail_root(n, proof.unwritten, proof.pad, proof.height, stack)?;
    let msg = hash_sign(domain, &root, &proof.seq_id, proof.height);
    if !key.verify_strict(&msg, &proof.signature.0) {
        return Err(Error::InvalidSignature);
    }
    proof {
        assert(proof.hashes@.skip(hash_idx as int) =~= Seq::<NodeHash>::empty());
        assert(digests.skip(entry_idx as int) =~= Seq::<Digest>::empty());
        if matches!(proof.seed_mode, SeedMode::Revealed) {
            assert(proof.seeds@.skip(seed_idx as int) =~= Seq::<Seed>::empty());
        } else {
            assert(Seq::<Seed>::empty().skip(seed_idx as int) =~= Seq::<Seed>::empty());
        }
        lemma_accept_from_parts(*domain, abs, blocks, root);
        assert(entries_resolve(proof.entries@, _resolver));
    }
    Ok(root)
}

} // verus!

/// Closure form of [`verify_proof`]: `f` is any closure `Fn(&R) -> Option<Digest>`.
///
/// The closure returns `None` for an entry it has no digest for, which fails verification with
/// [`Error::UnresolvedEntry`]. Returns the same [`Verified`] token as [`verify_proof`].
///
/// # Errors
///
/// Returns the same [`Error`] variants as [`verify_proof`].
#[cfg(not(verus_keep_ghost))]
pub fn verify_proof_with<'a, R, F: Fn(&R) -> Option<Digest>>(
    domain: &Domain,
    proof: &'a PeakProof<R>,
    f: F,
) -> Result<Verified<'a, R>, Error> {
    struct FnResolver<F>(F);
    impl<R, F: Fn(&R) -> Option<Digest>> DigestResolver<R> for FnResolver<F> {
        fn resolve(&self, r: &R) -> Option<Digest> {
            (self.0)(r)
        }
    }
    verify_proof(domain, proof, &FnResolver(f))
}
