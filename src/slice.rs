//! Run-interval §8.1 third-party slicing & redaction (`slice_proof`) in `O(|entries| + |hashes| + height)`.
use crate::block::{CoverIter, Peak, Peaks, peaks, step_block};
#[cfg(verus_keep_ghost)]
use crate::block::{
    peak_end_excl, peak_subset, peak_valid, pow2, pow2_64_eq, pow2_u64_shift,
    spec_cover_valid_tiling, valid_tiling,
};
#[cfg(verus_keep_ghost)]
use crate::domain::spec_unwritten_hash;
use crate::domain::{advance_unwritten_hash, hash_leaf, hash_unwritten_leaf, unwritten_hash};
use crate::ggm::{BlockSaltCursor, derive_subseed};
use crate::merkle::TrackedMerkleStack;
use crate::proof::{PeakProof, SeedMode, tree_written_count};
#[cfg(verus_keep_ghost)]
use crate::proof::{spec_tree_bounds, spec_written_count};
#[cfg(verus_keep_ghost)]
use crate::spec::spec_sum_runs;
use crate::types::{Error, NodeHash, Seed};
use crate::verify::{DigestResolver, WideCoverCursor};
use alloc::vec::Vec;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// Verified predicate selecting which revealed leaf indices to retain during slicing.
pub trait KeepPredicate {
    spec fn spec_keep(&self, leaf_index: u64) -> bool;

    fn keep(&self, leaf_index: u64) -> (out: bool)
        ensures out == self.spec_keep(leaf_index);
}

/// Push a positive-length `(is_hidden, len)` segment into `(first_hidden, run_lengths)`,
/// coalescing adjacent same-kind segments by summing `u64` lengths.
fn push_segment(
    first_hidden: &mut bool,
    last_hidden: &mut bool,
    run_lengths: &mut Vec<u64>,
    is_hidden: bool,
    len: u64,
    total: &mut u64,
    max_total: u64,
) -> (out: Result<(), Error>)
    requires
        len >= 1,
        *old(total) <= max_total,
        *old(total) as nat == spec_sum_runs(old(run_lengths)@),
        forall|i: int| 0 <= i < old(run_lengths)@.len() ==> old(run_lengths)@[i] >= 1,
    ensures
        out is Ok ==> ({
            &&& *final(total) <= max_total
            &&& *final(total) as nat == *old(total) as nat + len as nat
            &&& *final(total) as nat == spec_sum_runs(final(run_lengths)@)
            &&& final(run_lengths)@.len() >= 1
            &&& forall|i: int| 0 <= i < final(run_lengths)@.len() ==> final(run_lengths)@[i] >= 1
        }),
{
    if len > max_total - *total {
        return Err(Error::InvalidRuns);
    }
    let ghost prev_runs = run_lengths@;
    if run_lengths.is_empty() {
        *first_hidden = is_hidden;
        *last_hidden = is_hidden;
        run_lengths.push(len);
        proof {
            assert(run_lengths@[0] == len);
            assert(run_lengths@.skip(1) =~= Seq::empty());
            assert(spec_sum_runs(Seq::empty()) == 0);
            assert(spec_sum_runs(run_lengths@) == len as nat);
        }
    } else if *last_hidden == is_hidden {
        let prev_val = match run_lengths.pop() {
            Some(v) => v,
            None => {
                assert(false);
                0u64
            }
        };
        proof {
            lemma_sum_runs_last_le(prev_runs);
        }
        let next_val = prev_val + len;
        run_lengths.push(next_val);
        proof {
            assert(run_lengths@ =~= prev_runs.update((prev_runs.len() - 1) as int, next_val));
            lemma_sum_runs_set_last(prev_runs, next_val);
        }
    } else {
        *last_hidden = is_hidden;
        run_lengths.push(len);
        proof {
            lemma_sum_runs_push(prev_runs, len);
        }
    }
    *total += len;
    Ok(())
}

#[cfg(verus_keep_ghost)]
proof fn lemma_sum_runs_last_le(s: Seq<u64>)
    requires s.len() >= 1,
    ensures s.last() as nat <= spec_sum_runs(s),
    decreases s.len(),
{
    if s.len() == 1 {
        assert(s.skip(1) =~= Seq::empty());
    } else {
        assert(s.skip(1).last() == s.last());
        lemma_sum_runs_last_le(s.skip(1));
    }
}

#[cfg(verus_keep_ghost)]
proof fn lemma_sum_runs_push(s: Seq<u64>, x: u64)
    ensures spec_sum_runs(s.push(x)) == spec_sum_runs(s) + x as nat,
    decreases s.len(),
{
    if s.len() == 0 {
        assert(s.push(x)[0] == x);
        assert(s.push(x).skip(1) =~= Seq::empty());
        assert(spec_sum_runs(Seq::empty()) == 0);
    } else {
        assert(s.push(x)[0] == s[0]);
        assert(s.push(x).skip(1) =~= s.skip(1).push(x));
        lemma_sum_runs_push(s.skip(1), x);
    }
}

#[cfg(verus_keep_ghost)]
proof fn lemma_sum_runs_set_last(s: Seq<u64>, new_val: u64)
    requires s.len() >= 1,
    ensures
        spec_sum_runs(s.update((s.len() - 1) as int, new_val))
            == (spec_sum_runs(s) - s.last() as nat) + new_val as nat,
    decreases s.len(),
{
    let upd = s.update((s.len() - 1) as int, new_val);
    if s.len() == 1 {
        assert(upd.skip(1) =~= Seq::empty());
        assert(s.skip(1) =~= Seq::empty());
    } else {
        assert(upd[0] == s[0]);
        assert(upd.skip(1) =~= s.skip(1).update((s.skip(1).len() - 1) as int, new_val));
        assert(s.skip(1).last() == s.last());
        lemma_sum_runs_last_le(s.skip(1));
        lemma_sum_runs_set_last(s.skip(1), new_val);
    }
}

/// Look up a covering `(anc, s_anc)` in `cover_seeds` containing `target` and derive `seed(target)`.
fn derive_seed_from_cover(cover_seeds: &[(Peak, Seed)], target: Peak) -> (out: Option<Seed>)
    requires
        peak_valid(target),
        forall|i: int| 0 <= i < cover_seeds@.len() ==> peak_valid(cover_seeds@[i].0),
{
    let mut i: usize = 0;
    while i < cover_seeds.len()
        invariant
            i <= cover_seeds@.len(),
            peak_valid(target),
            forall|j: int| 0 <= j < cover_seeds@.len() ==> peak_valid(cover_seeds@[j].0),
        decreases cover_seeds@.len() - i,
    {
        let anc = cover_seeds[i].0;
        let s_anc = cover_seeds[i].1;
        if target.height <= anc.height && target.is_subset_of(&anc) {
            proof { pow2_64_eq(); }
            return Some(derive_subseed(anc.height, anc.start, s_anc, target.height, target.start));
        }
        i += 1;
    }
    None
}

/// Zeroize and drain a temporary `Vec<(Peak, Seed)>` before dropping it (§8.1 Step 4).
fn zeroize_cover_seeds(cover_seeds: &mut Vec<(Peak, Seed)>)
    ensures final(cover_seeds)@.len() == 0,
{
    while !cover_seeds.is_empty()
        decreases cover_seeds.len(),
    {
        if let Some((_, mut s)) = cover_seeds.pop() {
            crate::trusted::zeroize_boundary::zeroize_seed(&mut s.0);
        }
    }
}

/// Run-interval §8.1 slicing of a `PeakProof` to the non-empty subset of its revealed leaves
/// matching `keep`, with redaction mode `redact`.
///
/// - Complexity is strictly `O(entries.len() + hashes.len() + height)` — hidden runs and
///   unwritten padding are forwarded without ever iterating `2^height` leaves.
/// - When `redact == true`:
///   - Output ALWAYS has `seed_mode == SeedMode::Revealed` and `unwritten == 0` (coalescing
///     excised commits and unwritten padding into one hidden suffix so exact `n` is hidden).
///   - All input and intermediate seeds not present in the output `seeds` are zeroized before
///     returning.
/// - When `redact == false`:
///   - Preserves `SeedMode::Prefix` and `unwritten` (permitted only on `SeedMode::Prefix`, or
///     `SeedMode::LooseStep` at `n == 1` where the two are identical).
#[verifier::spinoff_prover]
#[verifier::rlimit(90)]
pub fn slice_proof<R: Copy, Res: DigestResolver<R>, K: KeepPredicate>(
    proof: &PeakProof<R>,
    resolver: &Res,
    keep: &K,
    redact: bool,
) -> (out: Result<PeakProof<R>, Error>)
    ensures
        out is Ok ==> ({
            let p = out->Ok_0;
            &&& p.author == proof.author
            &&& p.seq_id == proof.seq_id
            &&& p.height == proof.height
            &&& p.signature == proof.signature
            &&& (redact ==> (p.seed_mode == SeedMode::Revealed && p.unwritten == 0))
            &&& (!redact ==> (p.seed_mode == SeedMode::Prefix && p.unwritten == proof.unwritten))
            &&& p.entries@.len() >= 1
            &&& p.run_lengths@.len() >= 1
            &&& spec_tree_bounds(p.height, p.unwritten)
            &&& spec_sum_runs(p.run_lengths@) == spec_written_count(p.height, p.unwritten)
            &&& forall|i: int| 0 <= i < p.run_lengths@.len() ==> p.run_lengths@[i] >= 1
        }),
{
    let n = match tree_written_count(proof.height, proof.unwritten) {
        Some(n) => n,
        None => return Err(Error::InvalidPeak),
    };
    if !redact {
        let can_preserve = match proof.seed_mode {
            SeedMode::Prefix => true,
            SeedMode::LooseStep => n == 1,
            SeedMode::Revealed => false,
        };
        if !can_preserve {
            return Err(Error::CannotPreserveWideSeeds);
        }
    }
    if proof.run_lengths.is_empty() {
        return Err(Error::InvalidRuns);
    }

    proof {
        pow2_u64_shift(proof.height);
        pow2_64_eq();
    }
    let tree_cap: u64 = 1u64 << proof.height;
    let out_cap: u64 = if redact { tree_cap } else { n };

    let mut cover_seeds: Vec<(Peak, Seed)> = Vec::new();
    let mut wide_cursor: Option<WideCoverCursor> = match proof.seed_mode {
        SeedMode::Revealed => None,
        SeedMode::Prefix => {
            let pks = peaks(n);
            if proof.seeds.len() != pks.len() {
                return Err(Error::InvalidSeeds);
            }
            let p_len = pks.len();
            let mut pi: usize = 0;
            while pi < p_len
                invariant
                    pi <= p_len,
                    pks.valid(),
                    p_len as nat == pks.view().len(),
                    pks.view().len() == proof.seeds@.len(),
                    valid_tiling(0, n as nat, pks.view()),
                    forall|j: int| 0 <= j < cover_seeds@.len() ==> peak_valid(cover_seeds@[j].0),
                decreases p_len - pi,
            {
                let b = pks.get(pi);
                proof {
                    crate::verify::verus_proofs::valid_tiling_bounds(0, n as nat, pks.view(), pi as int);
                }
                cover_seeds.push((b, proof.seeds[pi]));
                pi += 1;
            }
            proof {
                assert forall|j: int| 0 <= j < pks.view().len() implies peak_valid(pks.view()[j]) by {
                    crate::verify::verus_proofs::valid_tiling_bounds(0, n as nat, pks.view(), j);
                };
            }
            Some(WideCoverCursor::new(pks, &proof.seeds))
        }
        SeedMode::LooseStep => {
            if proof.seeds.len() != 1 {
                return Err(Error::InvalidSeeds);
            }
            let sb = step_block(n);
            cover_seeds.push((sb, proof.seeds[0]));
            let pks = Peaks::singleton(sb);
            Some(WideCoverCursor::new(pks, &proof.seeds))
        }
    };

    let mut tracked = TrackedMerkleStack::new();
    let mut out_first_hidden = false;
    let mut out_last_hidden = false;
    let mut out_run_lengths: Vec<u64> = Vec::new();
    let mut out_total: u64 = 0;
    let mut out_entries: Vec<R> = Vec::new();

    let mut pos: u64 = 0;
    let mut in_sum: u64 = 0;
    let mut is_hidden = proof.first_hidden;
    let mut run_idx: usize = 0;
    let mut seed_idx: usize = 0;
    let mut hash_idx: usize = 0;
    let mut entry_idx: usize = 0;

    while run_idx < proof.run_lengths.len()
        invariant
            tracked.valid(),
            run_idx <= proof.run_lengths.len(),
            spec_tree_bounds(proof.height, proof.unwritten),
            n as nat == spec_written_count(proof.height, proof.unwritten),
            tree_cap as nat == pow2(proof.height as nat),
            (tree_cap as nat) < pow2(64),
            (n as nat) < pow2(64),
            out_cap == if redact { tree_cap } else { n },
            n <= out_cap,
            in_sum <= n,
            pos == in_sum,
            out_total == in_sum,
            out_total <= out_cap,
            out_total as nat == spec_sum_runs(out_run_lengths@),
            forall|j: int| 0 <= j < out_run_lengths@.len() ==> out_run_lengths@[j] >= 1,
            forall|j: int| 0 <= j < cover_seeds@.len() ==> peak_valid(cover_seeds@[j].0),
            match wide_cursor {
                Some(wc) => wc.inv(proof.seeds@, pos as nat),
                None => matches!(proof.seed_mode, SeedMode::Revealed) && seed_idx <= proof.seeds.len(),
            },
            hash_idx <= proof.hashes.len(),
            entry_idx <= proof.entries.len(),
        decreases proof.run_lengths.len() - run_idx,
    {
        let c = proof.run_lengths[run_idx];
        if c == 0 || c > n - in_sum {
            zeroize_cover_seeds(&mut cover_seeds);
            return Err(Error::InvalidRuns);
        }
        proof { spec_cover_valid_tiling(pos, c); }
        let mut cover = CoverIter::new(pos, c);
        if is_hidden {
            while cover.rem > 0
                invariant
                    tracked.valid(),
                    (cover.pos as nat) + (cover.rem as nat) == (pos as nat) + (c as nat),
                    (pos as nat) + (c as nat) <= n as nat,
                    (n as nat) < pow2(64),
                    hash_idx <= proof.hashes.len(),
                    forall|j: int| 0 <= j < cover_seeds@.len() ==> peak_valid(cover_seeds@[j].0),
                decreases cover.rem,
            {
                let b = match cover.next_peak() {
                    Some(b) => b,
                    None => {
                        assert(false);
                        Peak { height: 0, start: 0 }
                    }
                };
                if hash_idx >= proof.hashes.len() {
                    zeroize_cover_seeds(&mut cover_seeds);
                    return Err(Error::InvalidHashes);
                }
                let h_val = proof.hashes[hash_idx];
                hash_idx += 1;
                if tracked.push_and_merge(b, h_val).is_err() {
                    zeroize_cover_seeds(&mut cover_seeds);
                    return Err(Error::InvalidPeak);
                }
            }
            if push_segment(
                &mut out_first_hidden,
                &mut out_last_hidden,
                &mut out_run_lengths,
                true,
                c,
                &mut out_total,
                out_cap,
            ).is_err() {
                zeroize_cover_seeds(&mut cover_seeds);
                return Err(Error::InvalidRuns);
            }
        } else {
            let mut leaf_pos: u64 = pos;
            while cover.rem > 0
                invariant
                    tracked.valid(),
                    spec_tree_bounds(proof.height, proof.unwritten),
                    n as nat == spec_written_count(proof.height, proof.unwritten),
                    tree_cap as nat == pow2(proof.height as nat),
                    out_cap == if redact { tree_cap } else { n },
                    n <= out_cap,
                    pos <= cover.pos,
                    leaf_pos == cover.pos,
                    (cover.pos as nat) + (cover.rem as nat) == (pos as nat) + (c as nat),
                    (pos as nat) + (c as nat) <= n as nat,
                    (n as nat) < pow2(64),
                    out_total as nat == (in_sum as nat) + (leaf_pos - pos) as nat,
                    out_total <= out_cap,
                    out_total as nat == spec_sum_runs(out_run_lengths@),
                    forall|j: int| 0 <= j < out_run_lengths@.len() ==> out_run_lengths@[j] >= 1,
                    forall|j: int| 0 <= j < cover_seeds@.len() ==> peak_valid(cover_seeds@[j].0),
                    valid_tiling(cover.pos as nat, cover.rem as nat, cover.spec_remaining()),
                    match wide_cursor {
                        Some(wc) => wc.inv(proof.seeds@, cover.pos as nat),
                        None => matches!(proof.seed_mode, SeedMode::Revealed) && seed_idx <= proof.seeds.len(),
                    },
                    entry_idx <= proof.entries.len(),
                decreases cover.rem,
            {
                let ghost prev_bs = cover.spec_remaining();
                let ghost prev_pos = cover.pos;
                let ghost prev_rem = cover.rem;
                let b = match cover.next_peak() {
                    Some(b) => b,
                    None => {
                        assert(false);
                        Peak { height: 0, start: 0 }
                    }
                };
                proof {
                    crate::verify::verus_proofs::valid_tiling_bounds(
                        prev_pos as nat, prev_rem as nat, prev_bs, 0,
                    );
                    spec_cover_valid_tiling(cover.pos, cover.rem);
                    assert(b.start == prev_pos);
                    assert(peak_end_excl(b) == cover.pos as nat);
                }
                let s_b = match &mut wide_cursor {
                    Some(wc) => match wc.derive(b, &proof.seeds) {
                        Ok(s) => s,
                        Err(e) => {
                            zeroize_cover_seeds(&mut cover_seeds);
                            return Err(e);
                        }
                    },
                    None => {
                        if seed_idx >= proof.seeds.len() {
                            zeroize_cover_seeds(&mut cover_seeds);
                            return Err(Error::InvalidSeeds);
                        }
                        let s = proof.seeds[seed_idx];
                        seed_idx += 1;
                        cover_seeds.push((b, s));
                        s
                    }
                };
                let mut cursor = BlockSaltCursor::new(b, s_b);
                proof {
                    crate::ggm::spec_stream_block_salts_len(b.height as nat, b.start as nat, s_b);
                }
                while !cursor.is_empty()
                    invariant
                        tracked.valid(),
                        cursor.inv(),
                        n as nat == spec_written_count(proof.height, proof.unwritten),
                        out_cap == if redact { tree_cap } else { n },
                        n <= out_cap,
                        pos <= leaf_pos,
                        (leaf_pos as nat) + cursor.remaining_salts().len() == cover.pos as nat,
                        (cover.pos as nat) + (cover.rem as nat) == (pos as nat) + (c as nat),
                        (pos as nat) + (c as nat) <= n as nat,
                        (n as nat) < pow2(64),
                        out_total as nat == (in_sum as nat) + (leaf_pos - pos) as nat,
                        out_total <= out_cap,
                        out_total as nat == spec_sum_runs(out_run_lengths@),
                        forall|j: int| 0 <= j < out_run_lengths@.len() ==> out_run_lengths@[j] >= 1,
                        forall|j: int| 0 <= j < cover_seeds@.len() ==> peak_valid(cover_seeds@[j].0),
                        entry_idx <= proof.entries.len(),
                    decreases cursor.remaining_salts().len(),
                {
                    let salt = match cursor.next_salt() {
                        Some(s) => s,
                        None => {
                            assert(false);
                            Seed([0u8; 16])
                        }
                    };
                    if entry_idx >= proof.entries.len() {
                        zeroize_cover_seeds(&mut cover_seeds);
                        return Err(Error::InvalidEntries);
                    }
                    let entry_ref = proof.entries[entry_idx];
                    entry_idx += 1;
                    let d = resolver.resolve(&entry_ref);
                    let leaf_h = hash_leaf(&d, &salt);
                    if tracked.push_and_merge(Peak { height: 0, start: leaf_pos }, leaf_h).is_err() {
                        zeroize_cover_seeds(&mut cover_seeds);
                        return Err(Error::InvalidPeak);
                    }
                    let kept = keep.keep(leaf_pos);
                    if kept {
                        out_entries.push(entry_ref);
                    }
                    if push_segment(
                        &mut out_first_hidden,
                        &mut out_last_hidden,
                        &mut out_run_lengths,
                        !kept,
                        1,
                        &mut out_total,
                        out_cap,
                    ).is_err() {
                        zeroize_cover_seeds(&mut cover_seeds);
                        return Err(Error::InvalidRuns);
                    }
                    leaf_pos += 1;
                }
            }
        }
        proof {
            if is_hidden {
                if let Some(ref wc) = wide_cursor {
                    wc.weaken_pos(proof.seeds@, pos as nat, (pos as nat) + (c as nat));
                }
            }
        }
        in_sum += c;
        pos += c;
        is_hidden = !is_hidden;
        run_idx += 1;
    }

    if in_sum != n || out_run_lengths.is_empty() {
        zeroize_cover_seeds(&mut cover_seeds);
        return Err(Error::InvalidRuns);
    }
    if hash_idx != proof.hashes.len() {
        zeroize_cover_seeds(&mut cover_seeds);
        return Err(Error::InvalidHashes);
    }
    if matches!(proof.seed_mode, SeedMode::Revealed) && seed_idx != proof.seeds.len() {
        zeroize_cover_seeds(&mut cover_seeds);
        return Err(Error::InvalidSeeds);
    }
    if entry_idx != proof.entries.len() {
        zeroize_cover_seeds(&mut cover_seeds);
        return Err(Error::InvalidEntries);
    }

    // Replay the unwritten tail `[n, 2^height)` into `TrackedMerkleStack` so any merged
    // hidden block spanning excised commits + unwritten leaves is recorded!
    if proof.unwritten > 0 {
        let mut uw_cover = CoverIter::new(n, proof.unwritten);
        let mut uw_h: u8 = 0;
        let mut uw_val = hash_unwritten_leaf();
        while uw_cover.rem > 0
            invariant
                tracked.valid(),
                (uw_cover.pos as nat) + (uw_cover.rem as nat) == (n as nat) + (proof.unwritten as nat),
                (n as nat) + (proof.unwritten as nat) == tree_cap as nat,
                (tree_cap as nat) < pow2(64),
                uw_h < 64,
                uw_val == spec_unwritten_hash(uw_h as nat),
                forall|j: int| 0 <= j < cover_seeds@.len() ==> peak_valid(cover_seeds@[j].0),
            decreases uw_cover.rem,
        {
            let b = match uw_cover.next_peak() {
                Some(b) => b,
                None => {
                    assert(false);
                    Peak { height: 0, start: 0 }
                }
            };
            let h_val = if b.height >= uw_h {
                let next_val = advance_unwritten_hash(uw_h, uw_val, b.height);
                uw_h = b.height;
                uw_val = next_val;
                next_val
            } else {
                unwritten_hash(b.height)
            };
            if tracked.push_and_merge(b, h_val).is_err() {
                zeroize_cover_seeds(&mut cover_seeds);
                return Err(Error::InvalidPeak);
            }
        }
        if redact
            && push_segment(
                &mut out_first_hidden,
                &mut out_last_hidden,
                &mut out_run_lengths,
                true,
                proof.unwritten,
                &mut out_total,
                out_cap,
            ).is_err()
        {
            zeroize_cover_seeds(&mut cover_seeds);
            return Err(Error::InvalidRuns);
        }
    }

    if tracked.finish(proof.height).is_none() {
        zeroize_cover_seeds(&mut cover_seeds);
        return Err(Error::InvalidPeak);
    }
    if out_entries.is_empty() {
        zeroize_cover_seeds(&mut cover_seeds);
        return Err(Error::EmptySlice);
    }

    // Steps 3 & 4: Emit hidden hashes from Step 1 table and output seeds.
    let out_seed_mode = if !redact { SeedMode::Prefix } else { SeedMode::Revealed };
    let out_unwritten = if !redact { proof.unwritten } else { 0u64 };
    let mut out_hashes: Vec<NodeHash> = Vec::new();
    let mut out_seeds: Vec<Seed> = Vec::new();
    if !redact {
        let mut si: usize = 0;
        while si < proof.seeds.len()
            invariant
                si <= proof.seeds.len(),
                forall|j: int| 0 <= j < cover_seeds@.len() ==> peak_valid(cover_seeds@[j].0),
            decreases proof.seeds.len() - si,
        {
            out_seeds.push(proof.seeds[si]);
            si += 1;
        }
    }

    let mut out_pos: u64 = 0;
    let mut out_is_hidden = out_first_hidden;
    let mut oi: usize = 0;
    let ghost mut out_done: nat = 0;
    proof { assert(out_run_lengths@.skip(0) =~= out_run_lengths@); }
    while oi < out_run_lengths.len()
        invariant
            oi <= out_run_lengths.len(),
            out_cap as nat == spec_written_count(proof.height, out_unwritten),
            spec_tree_bounds(proof.height, out_unwritten),
            (out_cap as nat) < pow2(64),
            out_done <= out_cap as nat,
            out_pos as nat == out_done,
            out_done + spec_sum_runs(out_run_lengths@.skip(oi as int)) == out_cap as nat,
            forall|j: int| 0 <= j < out_run_lengths@.len() ==> out_run_lengths@[j] >= 1,
            forall|j: int| 0 <= j < cover_seeds@.len() ==> peak_valid(cover_seeds@[j].0),
        decreases out_run_lengths.len() - oi,
    {
        let c = out_run_lengths[oi];
        let ghost rem_out = out_run_lengths@.skip(oi as int);
        proof {
            assert(rem_out[0] == c);
            assert(rem_out.skip(1) =~= out_run_lengths@.skip((oi + 1) as int));
            assert(out_done + (c as nat) <= out_cap as nat);
            assert((out_pos as nat) + (c as nat) <= out_cap as nat);
        }
        let mut cover = CoverIter::new(out_pos, c);
        if out_is_hidden {
            while cover.rem > 0
                invariant
                    (cover.pos as nat) + (cover.rem as nat) == (out_pos as nat) + (c as nat),
                    (out_pos as nat) + (c as nat) <= out_cap as nat,
                    (out_cap as nat) < pow2(64),
                    forall|j: int| 0 <= j < cover_seeds@.len() ==> peak_valid(cover_seeds@[j].0),
                decreases cover.rem,
            {
                let b = match cover.next_peak() {
                    Some(b) => b,
                    None => {
                        assert(false);
                        Peak { height: 0, start: 0 }
                    }
                };
                match tracked.lookup(b) {
                    Some(h_val) => out_hashes.push(h_val),
                    None => {
                        zeroize_cover_seeds(&mut cover_seeds);
                        return Err(Error::InvalidHashes);
                    }
                }
            }
        } else if redact {
            while cover.rem > 0
                invariant
                    (cover.pos as nat) + (cover.rem as nat) == (out_pos as nat) + (c as nat),
                    (out_pos as nat) + (c as nat) <= out_cap as nat,
                    (out_cap as nat) < pow2(64),
                    forall|j: int| 0 <= j < cover_seeds@.len() ==> peak_valid(cover_seeds@[j].0),
                decreases cover.rem,
            {
                let b = match cover.next_peak() {
                    Some(b) => b,
                    None => {
                        assert(false);
                        Peak { height: 0, start: 0 }
                    }
                };
                match derive_seed_from_cover(&cover_seeds, b) {
                    Some(s_b) => out_seeds.push(s_b),
                    None => {
                        zeroize_cover_seeds(&mut cover_seeds);
                        return Err(Error::InvalidSeeds);
                    }
                }
            }
        }
        proof { out_done = out_done + c as nat; }
        out_pos += c;
        out_is_hidden = !out_is_hidden;
        oi += 1;
    }

    // Explicitly zeroize all temporary/input covering seeds before returning (§8.1 Step 4).
    zeroize_cover_seeds(&mut cover_seeds);

    Ok(PeakProof {
        author: proof.author,
        seq_id: proof.seq_id,
        height: proof.height,
        unwritten: out_unwritten,
        first_hidden: out_first_hidden,
        run_lengths: out_run_lengths,
        seed_mode: out_seed_mode,
        seeds: out_seeds,
        hashes: out_hashes,
        entries: out_entries,
        signature: proof.signature,
    })
}

} // verus!

/// Convenience wrapper slicing a `PeakProof<R>` using ordinary closures.
#[cfg(not(verus_keep_ghost))]
pub fn slice_proof_with<R: Copy, F: Fn(&R) -> crate::types::Digest, P: Fn(u64) -> bool>(
    proof: &PeakProof<R>,
    resolve: F,
    keep: P,
    redact: bool,
) -> Result<PeakProof<R>, Error> {
    struct FnRes<F>(F);
    impl<R, F: Fn(&R) -> crate::types::Digest> DigestResolver<R> for FnRes<F> {
        fn resolve(&self, r: &R) -> crate::types::Digest {
            (self.0)(r)
        }
    }
    struct FnKeep<P>(P);
    impl<P: Fn(u64) -> bool> KeepPredicate for FnKeep<P> {
        fn keep(&self, leaf_index: u64) -> bool {
            (self.0)(leaf_index)
        }
    }
    slice_proof(proof, &FnRes(resolve), &FnKeep(keep), redact)
}
