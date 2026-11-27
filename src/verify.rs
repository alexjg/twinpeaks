//! Stateless single-pass §5 verification (`verify_proof`) and budgeted `ProofVerifier`.
use crate::block::{CoverIter, Peak};
#[cfg(verus_keep_ghost)]
use crate::block::{
    peak_end_excl, peak_size, peak_subset, peak_valid, pow2, pow2_64_eq, pow2_pos,
    pow2_strict_mono, spec_cover, spec_cover_valid_tiling, valid_tiling,
};
#[cfg(verus_keep_ghost)]
use crate::domain::spec_hash_sign;
use crate::domain::{Domain, hash_leaf, hash_sign};
#[cfg(verus_keep_ghost)]
use crate::ggm::spec_stream_block_salts_len;
use crate::ggm::{BlockSaltCursor, SpineCache};
use crate::merkle::MerkleStack;
#[cfg(verus_keep_ghost)]
use crate::merkle::{spec_feed_blocks, spec_feed_blocks_append};
use crate::proof::{PeakProof, VerifiedPeak};
#[cfg(verus_keep_ghost)]
use crate::spec::{
    abstract_peak_proof, spec_block_salts_for_cover, spec_header_valid, spec_hidden_blocks,
    spec_leaf_blocks, spec_parse_runs, spec_revealed_total, spec_sum_runs, spec_verify_proof,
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
    spec_block_salts_for_cover_len, spec_feed_blocks_step, spec_hidden_blocks_step,
    valid_tiling_bounds,
};

verus! {

/// Verified trait resolving a `PeakProof`'s `DigestRef` entries to 32-octet `Digest`s.
pub trait DigestResolver<R> {
    spec fn spec_resolve(&self, r: R) -> Digest;

    fn resolve(&self, r: &R) -> (out: Digest)
        ensures out == self.spec_resolve(*r);
}

/// Identity resolver for standalone `PeakProof<Digest>`.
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

pub const ZERO_32: [u8; 32] = [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
];

/// Indexed slice resolver for `PeakProof<u32>` (used by Stockfoil headers).
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct SliceResolver<'a> {
    pub digests: &'a [Digest],
}

impl<'a> SliceResolver<'a> {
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

/// Validate Steps 1–4 of §5 Stateless Verification (public key, peak bounds, run lengths, wide_seeds).
#[verifier::spinoff_prover]
fn validate_header<R, Res: DigestResolver<R>>(
    proof: &PeakProof<R>,
    _resolver: &Res,
) -> (out: Result<(EdKey, Peak), Error>)
    ensures
        match out {
            Ok((key, pk)) => {
                &&& key.author_bytes() == proof.author.0
                &&& pk == (Peak { height: proof.height, start: proof.start })
                &&& spec_header_valid(abstract_peak_proof(proof, resolved_digests(proof.entries@, _resolver)))
            }
            Err(_) => !spec_header_valid(abstract_peak_proof(proof, resolved_digests(proof.entries@, _resolver))),
        },
{
    let ghost abs = abstract_peak_proof(proof, resolved_digests(proof.entries@, _resolver));
    let key = match EdKey::from_bytes(&proof.author.0) {
        Some(k) => k,
        None => return Err(Error::InvalidPublicKey),
    };
    let pk = match Peak::new(proof.height, proof.start) {
        Some(pk) => pk,
        None => return Err(Error::InvalidPeak),
    };
    if proof.run_lengths.is_empty() {
        return Err(Error::InvalidRuns);
    }
    let pk_size = pk.size();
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
            pk_size as nat == pow2(proof.height as nat),
            sum <= pk_size,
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
        if c == 0 || c > pk_size - sum {
            proof {
                if c == 0 {
                    assert(proof.run_lengths@[i as int] == 0);
                } else {
                    assert(spec_sum_runs(proof.run_lengths@) >= (sum as nat) + (c as nat));
                    assert(spec_sum_runs(proof.run_lengths@) > pow2(proof.height as nat));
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
    if sum != pk_size {
        return Err(Error::InvalidRuns);
    }
    if proof.entries.is_empty() || (proof.entries.len() as u64) != rev_total {
        return Err(Error::InvalidEntries);
    }
    if proof.wide_seeds && proof.seeds.len() != 1 {
        return Err(Error::InvalidSeeds);
    }
    proof {
        assert(abs.digests.len() == proof.entries@.len());
        assert(spec_header_valid(abs));
    }
    Ok((key, pk))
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

/// Process one revealed run `[pos, pos + c)` into `stack`, advancing `seed_idx` and `entry_idx`.
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments)]
fn verify_revealed_run<R, Res: DigestResolver<R>>(
    _pk: Peak,
    pos: u64,
    c: u64,
    _wide_seeds: bool,
    seeds: &[Seed],
    entries: &[R],
    resolver: &Res,
    spine: &mut Option<SpineCache>,
    seed_idx: &mut usize,
    entry_idx: &mut usize,
    stack: &mut MerkleStack,
) -> (out: Result<(), Error>)
    requires
        peak_valid(_pk),
        _pk.start <= pos,
        (pos as nat) + (c as nat) <= peak_end_excl(_pk),
        match *old(spine) {
            Some(sc) => _wide_seeds && sc.inv() && sc.root_peak() == _pk,
            None => !_wide_seeds,
        },
        !_wide_seeds ==> *old(seed_idx) <= seeds@.len(),
        _wide_seeds ==> *old(seed_idx) == 0,
        *old(entry_idx) <= entries@.len(),
        old(stack).valid(),
    ensures
        final(stack).valid(),
        match *final(spine) {
            Some(sc) => _wide_seeds && sc.inv() && sc.root_peak() == _pk
                && *old(spine) is Some
                && sc.root_seed_spec() == (*old(spine))->Some_0.root_seed_spec(),
            None => !_wide_seeds,
        },
        !_wide_seeds ==> *final(seed_idx) <= seeds@.len(),
        _wide_seeds ==> *final(seed_idx) == 0,
        *final(entry_idx) <= entries@.len(),
        out is Ok ==> ({
            let wide_root: Option<Seed> = match *old(spine) {
                Some(sc) => Some(sc.root_seed_spec()),
                None => None,
            };
            let init_s: Seq<Seed> = if _wide_seeds { Seq::empty() } else { seeds@ };
            let bs = spec_cover(pos as nat, c as nat);
            let digests = resolved_digests(entries@, resolver);
            match spec_block_salts_for_cover(
                _pk.height as nat, _pk.start as nat, wide_root, bs, init_s.skip(*old(seed_idx) as int),
            ) {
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
    let ghost pk = _pk;
    let ghost wide_seeds = _wide_seeds;
    let ghost digests = resolved_digests(entries@, resolver);
    let ghost wide_root: Option<Seed> = match spine {
        Some(sc) => Some(sc.root_seed_spec()),
        None => None,
    };
    let ghost init_s: Seq<Seed> = if wide_seeds { Seq::empty() } else { seeds@ };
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
            pk == _pk,
            peak_valid(pk),
            wide_seeds == _wide_seeds,
            digests == resolved_digests(entries@, resolver),
            pk.start <= pos,
            pos <= cover.pos,
            (cover.pos as nat) + (cover.rem as nat) == (pos as nat) + (c as nat),
            (pos as nat) + (c as nat) <= peak_end_excl(pk),
            peak_end_excl(pk) < pow2(64),
            wide_root == match *old(spine) {
                Some(sc) => Some(sc.root_seed_spec()),
                None => None,
            },
            match *spine {
                Some(sc) => wide_seeds && sc.inv() && sc.root_peak() == pk
                    && *old(spine) is Some
                    && sc.root_seed_spec() == (*old(spine))->Some_0.root_seed_spec()
                    && wide_root == Some(sc.root_seed_spec()),
                None => !wide_seeds && wide_root is None,
            },
            init_s == if wide_seeds { Seq::empty() } else { seeds@ },
            !wide_seeds ==> *seed_idx <= seeds@.len(),
            wide_seeds ==> *seed_idx == 0,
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
                pk.height as nat, pk.start as nat, wide_root,
                cover.spec_remaining(), init_s.skip(*seed_idx as int),
            ) {
                Some((rem_salts, rem_s)) =>
                    spec_block_salts_for_cover(
                        pk.height as nat, pk.start as nat, wide_root,
                        spec_cover(pos as nat, c as nat), init_s.skip(start_seed_idx as int),
                    ) == Some((fed_salts + rem_salts, rem_s)),
                None =>
                    spec_block_salts_for_cover(
                        pk.height as nat, pk.start as nat, wide_root,
                        spec_cover(pos as nat, c as nat), init_s.skip(start_seed_idx as int),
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
            assert(peak_subset(b, pk));
            if b.height > pk.height {
                pow2_strict_mono(pk.height as nat, b.height as nat);
                assert(false);
            }
            spec_cover_valid_tiling(cover.pos, cover.rem);
        }
        let s_b = match spine {
            Some(sc) => sc.derive(b),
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
        let ghost prev_stack = stack.view();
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
            assert(init_s.skip(prev_seed_idx as int).skip(1) =~= init_s.skip(*seed_idx as int) || wide_seeds);
            match spec_block_salts_for_cover(
                pk.height as nat, pk.start as nat, wide_root,
                cover.spec_remaining(), init_s.skip(*seed_idx as int),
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

/// Exact single-pass stateless §5 verification of a `PeakProof` under `domain` (§5).
///
/// Uses fixed stack working memory (`< 4 KiB`, zero heap allocation) and performs strictly
/// `O(entries.len() + hashes.len() + height)` BLAKE3 compressions + 1 strict Ed25519 verification.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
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
            &&& vp.peak == (Peak { height: proof.height, start: proof.start })
            &&& vp.wide_seed == if proof.wide_seeds { Some(proof.seeds@[0]) } else { None }
            &&& spec_verify_proof(*domain, abstract_peak_proof(proof, resolved_digests(proof.entries@, resolver)))
                == Some(vp.root)
        }),
{
    let ghost digests = resolved_digests(proof.entries@, resolver);
    let ghost abs = abstract_peak_proof(proof, digests);
    let (key, pk) = validate_header(proof, resolver)?;
    let ghost wide_root: Option<Seed> = if proof.wide_seeds { Some(proof.seeds@[0]) } else { None };
    let ghost init_seeds: Seq<Seed> = if proof.wide_seeds { Seq::empty() } else { proof.seeds@ };
    let mut spine = if proof.wide_seeds {
        Some(SpineCache::new(pk, proof.seeds[0]))
    } else {
        None
    };
    let mut stack = MerkleStack::new();
    let mut pos: u64 = proof.start;
    let mut is_hidden = proof.first_hidden;
    let mut run_idx: usize = 0;
    let mut seed_idx: usize = 0;
    let mut hash_idx: usize = 0;
    let mut entry_idx: usize = 0;
    let ghost pk_end = peak_end_excl(pk);
    let ghost mut fed_blocks: Seq<(u8, NodeHash)> = Seq::empty();

    proof {
        pow2_64_eq();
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
            pk == (Peak { height: proof.height, start: proof.start }),
            peak_valid(pk),
            pk_end == peak_end_excl(pk),
            pk_end <= u64::MAX as nat,
            pk_end < pow2(64),
            proof.start <= pos,
            (pos as nat) + spec_sum_runs(proof.run_lengths@.skip(run_idx as int)) == pk_end,
            wide_root == if proof.wide_seeds { Some(proof.seeds@[0]) } else { None },
            init_seeds == if proof.wide_seeds { Seq::empty() } else { proof.seeds@ },
            proof.wide_seeds ==> proof.seeds@.len() == 1,
            match spine {
                Some(sc) => proof.wide_seeds && sc.inv() && sc.root_peak() == pk
                    && sc.root_seed_spec() == proof.seeds@[0],
                None => !proof.wide_seeds,
            },
            !proof.wide_seeds ==> seed_idx <= proof.seeds.len(),
            proof.wide_seeds ==> seed_idx == 0,
            hash_idx <= proof.hashes.len(),
            entry_idx <= proof.entries.len(),
            digests == resolved_digests(proof.entries@, resolver),
            stack.view() == spec_feed_blocks(Seq::empty(), fed_blocks),
            match spec_parse_runs(
                proof.height as nat, proof.start as nat, wide_root,
                pos as nat, is_hidden, proof.run_lengths@.skip(run_idx as int),
                init_seeds.skip(seed_idx as int), proof.hashes@.skip(hash_idx as int),
                digests.skip(entry_idx as int),
            ) {
                Some((rem_b, rs, rh, rd)) =>
                    spec_parse_runs(
                        proof.height as nat, proof.start as nat, wide_root,
                        proof.start as nat, proof.first_hidden, proof.run_lengths@,
                        init_seeds, proof.hashes@, digests,
                    ) == Some((fed_blocks + rem_b, rs, rh, rd)),
                None =>
                    spec_parse_runs(
                        proof.height as nat, proof.start as nat, wide_root,
                        proof.start as nat, proof.first_hidden, proof.run_lengths@,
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
            assert((pos as nat) + (c as nat) <= pk_end);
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
                    proof.height as nat, proof.start as nat, wide_root,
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
                pk, pos, c, proof.wide_seeds, &proof.seeds, &proof.entries, resolver,
                &mut spine, &mut seed_idx, &mut entry_idx, &mut stack,
            )?;
            proof {
                let bs = spec_cover(pos as nat, c as nat);
                let (salts, _) = spec_block_salts_for_cover(
                    pk.height as nat, pk.start as nat, wide_root,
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
                    proof.height as nat, proof.start as nat, wide_root,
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
    if !proof.wide_seeds && seed_idx != proof.seeds.len() {
        return Err(Error::InvalidSeeds);
    }
    if entry_idx != proof.entries.len() {
        return Err(Error::InvalidEntries);
    }
    let root = match stack.finish(proof.height) {
        Some(r) => r,
        None => return Err(Error::InvalidPeak),
    };
    let msg = hash_sign(domain, &root, &proof.seq_id, proof.height, proof.start);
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
    let wide_seed = if proof.wide_seeds { Some(proof.seeds[0]) } else { None };
    Ok(VerifiedPeak {
        author: proof.author,
        seq_id: proof.seq_id,
        peak: pk,
        root,
        wide_seed,
    })
}

} // verus!

/// Progress state of a budgeted incremental [`ProofVerifier`] step.
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifyProgress {
    /// Work quantum exhausted; call [`ProofVerifier::step`] again.
    Continue,
    /// Stateless §5 verification succeeded.
    Done(VerifiedPeak),
}

/// Budgeted single-pass §5 verifier for caller work-quantum schedulers (such as Stockfoil's
/// `Admission::next`). Zero heap allocation.
#[cfg(not(verus_keep_ghost))]
pub struct ProofVerifier {
    key: EdKey,
    peak: Peak,
    stack: MerkleStack,
    spine: Option<SpineCache>,
    cursor: BlockSaltCursor,
    cover: CoverIter,
    pos: u64,
    is_hidden: bool,
    run_idx: usize,
    seed_idx: usize,
    hash_idx: usize,
    entry_idx: usize,
    in_run: bool,
}

#[cfg(not(verus_keep_ghost))]
impl ProofVerifier {
    /// Initialize a budgeted verifier after checking §5 Steps 1–4.
    pub fn new<R, Res: DigestResolver<R>>(
        proof: &PeakProof<R>,
        resolver: &Res,
    ) -> Result<Self, Error> {
        let (key, peak) = validate_header(proof, resolver)?;
        let spine = if proof.wide_seeds {
            Some(SpineCache::new(peak, proof.seeds[0]))
        } else {
            None
        };
        Ok(Self {
            key,
            peak,
            stack: MerkleStack::new(),
            spine,
            cursor: BlockSaltCursor::empty(),
            cover: CoverIter {
                pos: proof.start,
                rem: 0,
            },
            pos: proof.start,
            is_hidden: proof.first_hidden,
            run_idx: 0,
            seed_idx: 0,
            hash_idx: 0,
            entry_idx: 0,
            in_run: false,
        })
    }

    /// Advance verification by up to `budget` hashing units (`budget >= 1`).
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
                        let s_b = match &mut self.spine {
                            Some(sc) => sc.derive(b),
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
            if self.hash_idx != proof.hashes.len() {
                return Err(Error::InvalidHashes);
            }
            if !proof.wide_seeds && self.seed_idx != proof.seeds.len() {
                return Err(Error::InvalidSeeds);
            }
            if self.entry_idx != proof.entries.len() {
                return Err(Error::InvalidEntries);
            }
            let root = self.stack.finish(proof.height).ok_or(Error::InvalidPeak)?;
            let msg = hash_sign(domain, &root, &proof.seq_id, proof.height, proof.start);
            if !self.key.verify_strict(&msg, &proof.signature.0) {
                return Err(Error::InvalidSignature);
            }
            let wide_seed = if proof.wide_seeds {
                Some(proof.seeds[0])
            } else {
                None
            };
            return Ok(VerifyProgress::Done(VerifiedPeak {
                author: proof.author,
                seq_id: proof.seq_id,
                peak: self.peak,
                root,
                wide_seed,
            }));
        }
        Ok(VerifyProgress::Continue)
    }
}

/// Convenience helper verifying a `PeakProof<R>` with any closure `Fn(&R) -> Digest`.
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
