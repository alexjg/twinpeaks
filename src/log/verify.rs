//! Stateless verification of single-root log proofs, proven to compute
//! `spec_verify_log` in `log/spec.rs` (a Verus-only module).
use crate::block::{CoverIter, Peak, peaks};
#[cfg(verus_keep_ghost)]
use crate::block::{peak_size, peak_valid, pow2, pow2_64_eq, spec_cover, spec_peaks};
use crate::domain::{Domain, hash_bag, hash_leaf, hash_sign};
use crate::ggm::BlockSaltCursor;
#[cfg(verus_keep_ghost)]
use crate::ggm::{spec_stream_block_salts, spec_stream_block_salts_len};
#[cfg(verus_keep_ghost)]
use crate::log::spec::{
    abstract_log_proof, abstract_opening, spec_bag, spec_cover_salts, spec_fold_bag,
    spec_hidden_blocks, spec_leaf_blocks, spec_log_root, spec_opening_roots, spec_openings_verify,
    spec_parse_runs, spec_runs_len, spec_runs_nonempty, spec_verify_log, spec_verify_opening,
};
use crate::log::{LogProof, PeakOpening, VerifiedLog};
use crate::merkle::MerkleStack;
#[cfg(verus_keep_ghost)]
use crate::merkle::{spec_feed_blocks, spec_feed_blocks_append, spec_push_and_merge};
use crate::resolve::DigestResolver;
#[cfg(verus_keep_ghost)]
use crate::resolve::resolved_digests;
use crate::trusted::ed25519_boundary::EdKey;
use crate::types::{Error, NodeHash, Seed};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// Unfold `spec_feed_blocks` by one leading block.
proof fn feed_blocks_step(
    stack: Seq<(u8, NodeHash)>,
    b: (u8, NodeHash),
    rest: Seq<(u8, NodeHash)>,
)
    ensures
        spec_feed_blocks(stack, seq![b] + rest)
            == spec_feed_blocks(spec_push_and_merge(stack, b.0, b.1), rest),
{
    let all = seq![b] + rest;
    assert(all[0] == b);
    assert(all.skip(1) =~= rest);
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
            feed_blocks_step(prev_stack, (b.height, h_val), Seq::empty());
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
            let salts = spec_stream_block_salts(b.height as nat, b.start as nat, s_b);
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
    let ghost all_salts = spec_stream_block_salts(b.height as nat, b.start as nat, s_b);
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
            feed_blocks_step(prev_stack, (0u8, leaf_h), Seq::empty());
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

/// Process one revealed run `[pos, pos + c)` into `stack`, consuming one seed
/// per cover block and one entry per leaf.
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments)]
fn verify_revealed_run<R, Res: DigestResolver<R>>(
    pos: u64,
    c: u64,
    seeds: &[Seed],
    entries: &[R],
    resolver: &Res,
    seed_idx: &mut usize,
    entry_idx: &mut usize,
    stack: &mut MerkleStack,
) -> (out: Result<(), Error>)
    requires
        (pos as nat) + (c as nat) < pow2(64),
        *old(seed_idx) <= seeds@.len(),
        *old(entry_idx) <= entries@.len(),
        old(stack).valid(),
    ensures
        final(stack).valid(),
        *final(seed_idx) <= seeds@.len(),
        *final(entry_idx) <= entries@.len(),
        out is Ok ==> ({
            let bs = spec_cover(pos as nat, c as nat);
            let digests = resolved_digests(entries@, resolver);
            match spec_cover_salts(bs, seeds@.skip(*old(seed_idx) as int)) {
                Some((salts, rem_seeds)) => {
                    &&& salts.len() == c as nat
                    &&& rem_seeds == seeds@.skip(*final(seed_idx) as int)
                    &&& digests.skip(*old(entry_idx) as int).len() >= c as nat
                    &&& *final(entry_idx) as nat == *old(entry_idx) as nat + c as nat
                    &&& final(stack).view() == spec_feed_blocks(
                        old(stack).view(),
                        spec_leaf_blocks(digests.skip(*old(entry_idx) as int).take(c as int), salts),
                    )
                }
                None => false,
            }
        }),
{
    let ghost digests = resolved_digests(entries@, resolver);
    let ghost start_seed = *seed_idx;
    let ghost start_entry = *entry_idx;
    let mut cover = CoverIter::new(pos, c);
    let ghost mut fed_salts: Seq<Seed> = Seq::empty();
    while cover.rem > 0
        invariant
            stack.valid(),
            digests == resolved_digests(entries@, resolver),
            pos <= cover.pos,
            (cover.pos as nat) + (cover.rem as nat) == (pos as nat) + (c as nat),
            (pos as nat) + (c as nat) < pow2(64),
            start_seed <= *seed_idx,
            *seed_idx <= seeds@.len(),
            start_entry <= *entry_idx,
            *entry_idx <= entries@.len(),
            (*entry_idx - start_entry) == (cover.pos - pos),
            fed_salts.len() == (cover.pos - pos) as nat,
            stack.view() == spec_feed_blocks(
                old(stack).view(),
                spec_leaf_blocks(
                    digests.skip(start_entry as int).take((*entry_idx - start_entry) as int),
                    fed_salts,
                ),
            ),
            match spec_cover_salts(cover.spec_remaining(), seeds@.skip(*seed_idx as int)) {
                Some((rem_salts, rem_s)) =>
                    spec_cover_salts(spec_cover(pos as nat, c as nat), seeds@.skip(start_seed as int))
                        == Some((fed_salts + rem_salts, rem_s)),
                None =>
                    spec_cover_salts(spec_cover(pos as nat, c as nat), seeds@.skip(start_seed as int))
                        is None,
            },
        decreases cover.rem,
    {
        let ghost prev_bs = cover.spec_remaining();
        let ghost prev_seed_idx = *seed_idx;
        let b = match cover.next_peak() {
            Some(b) => b,
            None => {
                assert(false);
                Peak { height: 0, start: 0 }
            }
        };
        if *seed_idx >= seeds.len() {
            proof {
                assert(seeds@.skip(prev_seed_idx as int).len() == 0);
                assert(spec_cover_salts(prev_bs, seeds@.skip(prev_seed_idx as int)) is None);
            }
            return Err(Error::InvalidSeeds);
        }
        let s_b = seeds[*seed_idx];
        *seed_idx += 1;
        let ghost prev_entry = *entry_idx;
        verify_revealed_block(b, s_b, entries, resolver, entry_idx, stack)?;
        proof {
            let b_salts = spec_stream_block_salts(b.height as nat, b.start as nat, s_b);
            spec_stream_block_salts_len(b.height as nat, b.start as nat, s_b);
            let old_k = (prev_entry - start_entry) as int;
            let b_sz = peak_size(b) as int;
            let next_fed_salts = fed_salts + b_salts;
            assert(prev_bs.skip(1) =~= cover.spec_remaining());
            assert(seeds@.skip(prev_seed_idx as int)[0] == s_b);
            assert(seeds@.skip(prev_seed_idx as int).skip(1) =~= seeds@.skip(*seed_idx as int));
            assert(digests.skip(start_entry as int).take(old_k + b_sz)
                =~= digests.skip(start_entry as int).take(old_k)
                    + digests.skip(prev_entry as int).take(b_sz));
            assert(spec_leaf_blocks(
                digests.skip(start_entry as int).take(old_k + b_sz),
                next_fed_salts,
            ) =~= spec_leaf_blocks(
                digests.skip(start_entry as int).take(old_k),
                fed_salts,
            ) + spec_leaf_blocks(
                digests.skip(prev_entry as int).take(b_sz),
                b_salts,
            ));
            spec_feed_blocks_append(
                old(stack).view(),
                spec_leaf_blocks(digests.skip(start_entry as int).take(old_k), fed_salts),
                spec_leaf_blocks(digests.skip(prev_entry as int).take(b_sz), b_salts),
            );
            match spec_cover_salts(cover.spec_remaining(), seeds@.skip(*seed_idx as int)) {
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

/// Verify one opening against peak `pk`, returning the peak root.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub fn verify_opening<R, Res: DigestResolver<R>>(
    pk: Peak,
    opening: &PeakOpening<R>,
    resolver: &Res,
) -> (out: Result<NodeHash, Error>)
    requires peak_valid(pk),
    ensures
        out is Ok ==> spec_verify_opening(pk, abstract_opening(*opening, resolver))
            == Some(out->Ok_0),
{
    let ghost abs = abstract_opening(*opening, resolver);
    let ghost digests = abs.digests;
    let size = pk.size();
    let mut stack = MerkleStack::new();
    let mut pos: u64 = pk.start;
    let mut run_idx: usize = 0;
    let mut seed_idx: usize = 0;
    let mut hash_idx: usize = 0;
    let mut entry_idx: usize = 0;
    let mut covered: u64 = 0;
    let ghost mut fed: Seq<(u8, NodeHash)> = Seq::empty();
    if opening.runs.is_empty() {
        return Err(Error::InvalidRuns);
    }
    proof {
        pow2_64_eq();
        assert(opening.runs@.skip(0) =~= opening.runs@);
        assert(opening.seeds@.skip(0) =~= opening.seeds@);
        assert(opening.hashes@.skip(0) =~= opening.hashes@);
        assert(digests.skip(0) =~= digests);
    }
    while run_idx < opening.runs.len()
        invariant
            stack.valid(),
            peak_valid(pk),
            size as nat == pow2(pk.height as nat),
            (pk.start as nat) + (size as nat) < pow2(64),
            abs == abstract_opening(*opening, resolver),
            digests == abs.digests,
            run_idx <= opening.runs.len(),
            covered <= size,
            pos as nat == pk.start as nat + covered as nat,
            forall|t: int| 0 <= t < run_idx ==> opening.runs@[t].len >= 1,
            (covered as nat) + spec_runs_len(opening.runs@.skip(run_idx as int))
                == spec_runs_len(opening.runs@),
            seed_idx <= opening.seeds.len(),
            hash_idx <= opening.hashes.len(),
            entry_idx <= opening.entries.len(),
            stack.view() == spec_feed_blocks(Seq::empty(), fed),
            match spec_parse_runs(
                pos as nat, opening.runs@.skip(run_idx as int), opening.seeds@.skip(seed_idx as int),
                opening.hashes@.skip(hash_idx as int), digests.skip(entry_idx as int),
            ) {
                Some((rem_b, rs, rh, rd)) =>
                    spec_parse_runs(pk.start as nat, opening.runs@, opening.seeds@,
                        opening.hashes@, digests) == Some((fed + rem_b, rs, rh, rd)),
                None =>
                    spec_parse_runs(pk.start as nat, opening.runs@, opening.seeds@,
                        opening.hashes@, digests) is None,
            },
        decreases opening.runs.len() - run_idx,
    {
        let run = opening.runs[run_idx];
        let c = run.len;
        let ghost rem_runs = opening.runs@.skip(run_idx as int);
        let ghost next_runs = opening.runs@.skip((run_idx + 1) as int);
        let ghost prev_seed = seed_idx;
        let ghost prev_hash = hash_idx;
        let ghost prev_entry = entry_idx;
        proof {
            assert(rem_runs[0] == run);
            assert(rem_runs.skip(1) =~= next_runs);
        }
        if c == 0 || c > size - covered {
            return Err(Error::InvalidRuns);
        }
        if run.hidden {
            verify_hidden_run(pos, c, &opening.hashes, &mut hash_idx, &mut stack)?;
            proof {
                let bs = spec_cover(pos as nat, c as nat);
                let cur = spec_hidden_blocks(bs, opening.hashes@.skip(prev_hash as int).take(bs.len() as int));
                spec_feed_blocks_append(Seq::empty(), fed, cur);
                assert(opening.hashes@.skip(prev_hash as int).skip(bs.len() as int)
                    =~= opening.hashes@.skip(hash_idx as int));
                let next_fed = fed + cur;
                match spec_parse_runs(
                    (pos as nat) + (c as nat), next_runs, opening.seeds@.skip(seed_idx as int),
                    opening.hashes@.skip(hash_idx as int), digests.skip(entry_idx as int),
                ) {
                    Some((tail, rs, rh, rd)) => {
                        assert(fed + (cur + tail) =~= next_fed + tail);
                    }
                    None => {}
                }
                fed = next_fed;
            }
        } else {
            verify_revealed_run(
                pos, c, &opening.seeds, &opening.entries, resolver, &mut seed_idx, &mut entry_idx,
                &mut stack,
            )?;
            proof {
                let bs = spec_cover(pos as nat, c as nat);
                let (salts, _) = spec_cover_salts(bs, opening.seeds@.skip(prev_seed as int))->Some_0;
                let cur = spec_leaf_blocks(digests.skip(prev_entry as int).take(c as int), salts);
                spec_feed_blocks_append(Seq::empty(), fed, cur);
                assert(digests.skip(prev_entry as int).skip(c as int) =~= digests.skip(entry_idx as int));
                let next_fed = fed + cur;
                match spec_parse_runs(
                    (pos as nat) + (c as nat), next_runs, opening.seeds@.skip(seed_idx as int),
                    opening.hashes@.skip(hash_idx as int), digests.skip(entry_idx as int),
                ) {
                    Some((tail, rs, rh, rd)) => {
                        assert(fed + (cur + tail) =~= next_fed + tail);
                    }
                    None => {}
                }
                fed = next_fed;
            }
        }
        proof { pow2_64_eq(); }
        pos += c;
        covered += c;
        run_idx += 1;
    }
    proof {
        assert(opening.runs@.skip(opening.runs.len() as int) =~= Seq::empty());
    }
    if covered != size {
        return Err(Error::InvalidRuns);
    }
    if seed_idx != opening.seeds.len() {
        return Err(Error::InvalidSeeds);
    }
    if hash_idx != opening.hashes.len() {
        return Err(Error::InvalidHashes);
    }
    if entry_idx != opening.entries.len() {
        return Err(Error::InvalidEntries);
    }
    let root = match stack.finish(pk.height) {
        Some(r) => r,
        None => return Err(Error::InvalidPeak),
    };
    proof {
        assert(opening.seeds@.skip(seed_idx as int).len() == 0);
        assert(opening.hashes@.skip(hash_idx as int).len() == 0);
        assert(digests.skip(entry_idx as int).len() == 0);
        assert(fed + Seq::<(u8, NodeHash)>::empty() =~= fed);
        assert(spec_runs_nonempty(opening.runs@));
    }
    Ok(root)
}

/// Everything verification checks except the signature: the proof's shape,
/// every opening against its peak, and the bag of their roots after the left
/// fold. Returns the bagged root, which needs no key to compute.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub fn log_root<R, Res: DigestResolver<R>>(
    proof: &LogProof<R>,
    resolver: &Res,
) -> (out: Result<NodeHash, Error>)
    ensures
        out is Ok ==> spec_log_root(abstract_log_proof(proof, resolver)) == Some(out->Ok_0),
{
    let ghost abs = abstract_log_proof(proof, resolver);
    if EdKey::from_bytes(&proof.author.0).is_none() {
        return Err(Error::InvalidPublicKey);
    }
    let pks = peaks(proof.n);
    let total = pks.len();
    let k = proof.openings.len();
    if k > total {
        return Err(Error::InvalidPeak);
    }
    let j = total - k;
    if proof.left.is_some() != (j > 0) {
        return Err(Error::InvalidPeak);
    }
    let ghost opened = spec_peaks(proof.n as nat).skip(j as int);
    let mut acc: Option<NodeHash> = proof.left;
    let mut any_entries = false;
    let mut i: usize = 0;
    let ghost mut roots: Seq<NodeHash> = Seq::empty();
    while i < k
        invariant
            pks.valid(),
            pks.view() == spec_peaks(proof.n as nat),
            crate::block::valid_tiling(0, proof.n as nat, pks.view()),
            k == proof.openings.len(),
            total as nat == pks.view().len(),
            k <= total,
            j + k == total,
            opened == pks.view().skip(j as int),
            abs == abstract_log_proof(proof, resolver),
            i <= k,
            roots.len() == i,
            forall|t: int| 0 <= t < i ==> spec_verify_opening(opened[t], abs.openings[t])
                == Some(#[trigger] roots[t]),
            acc == spec_bag(proof.left, roots),
            any_entries == (exists|t: int| 0 <= t < i && abs.openings[t].digests.len() > 0),
        decreases k - i,
    {
        let pk = pks.get(j + i);
        proof {
            crate::block::valid_tiling_bounds(
                0, proof.n as nat, pks.view(), (j + i) as int,
            );
            assert(opened[i as int] == pk);
            assert(abs.openings[i as int] == abstract_opening(proof.openings@[i as int], resolver));
        }
        let root = verify_opening(pk, &proof.openings[i], resolver)?;
        if !proof.openings[i].entries.is_empty() {
            any_entries = true;
        }
        let ghost prev_roots = roots;
        acc = match acc {
            None => Some(root),
            Some(a) => Some(hash_bag(&a, &root)),
        };
        proof {
            roots = roots.push(root);
            assert(roots.drop_last() =~= prev_roots);
            assert(roots.last() == root);
            if proof.left is None && prev_roots.len() > 0 {
                assert(roots.skip(1).drop_last() =~= prev_roots.skip(1));
            }
            if proof.left is None && prev_roots.len() == 0 {
                assert(roots.skip(1) =~= Seq::<NodeHash>::empty());
            }
        }
        i += 1;
    }
    if !any_entries {
        return Err(Error::InvalidEntries);
    }
    let root = match acc {
        Some(r) => r,
        None => return Err(Error::InvalidPeak),
    };
    proof {
        assert(opened.len() == k);
        assert(abs.openings.len() == k);
        assert forall|t: int| 0 <= t < abs.openings.len() implies
            (#[trigger] spec_verify_opening(opened[t], abs.openings[t])) is Some by {
            assert(spec_verify_opening(opened[t], abs.openings[t]) == Some(roots[t]));
        }
        assert(spec_openings_verify(opened, abs.openings));
        assert(spec_opening_roots(opened, abs.openings) =~= roots);
    }
    Ok(root)
}

/// Stateless verification of a [`LogProof`] under `domain`: [`log_root`], then
/// one strict Ed25519 verification of `(domain, root, n)`.
pub fn verify_log<R, Res: DigestResolver<R>>(
    domain: &Domain,
    proof: &LogProof<R>,
    resolver: &Res,
) -> (out: Result<VerifiedLog, Error>)
    ensures
        out is Ok ==> ({
            let v = out->Ok_0;
            &&& v.author == proof.author
            &&& v.n == proof.n
            &&& spec_verify_log(*domain, abstract_log_proof(proof, resolver)) == Some(v.root)
        }),
{
    let root = log_root(proof, resolver)?;
    let key = match EdKey::from_bytes(&proof.author.0) {
        Some(k) => k,
        None => return Err(Error::InvalidPublicKey),
    };
    let msg = hash_sign(domain, &root, proof.n);
    if !key.verify_strict(&msg, &proof.signature.0) {
        return Err(Error::InvalidSignature);
    }
    Ok(VerifiedLog { author: proof.author, n: proof.n, root })
}

} // verus!
