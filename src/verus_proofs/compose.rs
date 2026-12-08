//! Verified composition of a [`Writer`] and a [`Tracker`] that follows it, and of a writer's
//! full proof with the slicers (verification only; absent from the Cargo build).
//!
//! The contracts of [`Writer::complete_step`], [`verify_proof`] and [`Tracker::admit_step`]
//! (and of [`Writer::full_proof`], [`Tracker::advance_from_proof`], [`slice_proof`] and
//! [`redact_proof`]) are stated separately. The functions here chain them, so that Verus checks
//! that the postconditions of each discharge the preconditions and completeness hypotheses of the
//! next: a tracker that follows its writer ([`spec_follows`]) admits every step the writer
//! completes, and still follows it afterwards; a tracker whose log is a strict prefix of the
//! writer's catches up from the writer's compacted proof and the missing digests, and then follows
//! it; and the writer's full proof, sliced or redacted to any selection of its leaves that keeps
//! one, passes [`verify_proof`] with the writer's tree root; a boundary slice of it reunites with
//! the writer's leaves ([`reunite_proof`]) into the full proof again; and when
//! [`Tracker::admit_step`] falls back, the fallback form passes [`verify_proof`] with the step's
//! root. It also states the fallback reasons of [`FrontierTracker::admit_step`] as equivalences,
//! derived from that function's contract.
use crate::compact::{reunite_proof, spec_reunited};
use crate::domain::Domain;
use crate::frontier_tracker::verus_proofs::{
    lemma_root_seeds_step, spec_extension_accepted, spec_hist_roots, spec_step_seeds,
    spec_step_seeds_ok,
};
use crate::frontier_tracker::{FallbackReason, FrontierTracker, StepOutcome};
use crate::frontier_writer::verus_proofs::{spec_ext_split, spec_root_seeds};
use crate::frontier_writer::{PreparedStep, spec_step_accepted};
use crate::block::{pow2, pow2_64_eq};
use crate::proof::{PeakProof, SeedMode, spec_is_loose_form, spec_leaf_span};
use crate::slice::{KeepPredicate, redact_proof, slice_proof, spec_keep_pair};
use crate::spec::{
    abstract_peak_proof, spec_proof_revealed_pairs, spec_revealed_pairs, spec_revealed_total,
    spec_sum_runs, spec_verify_proof, spec_verify_resolved,
};
use crate::tracker::Tracker;
use crate::trusted::ed25519_boundary::{valid_public_key, valid_signature};
use crate::types::{Digest, Error, NodeHash, Seed, Signature};
use crate::verify::{DigestResolver, IdentityResolver, Verified, resolved_digests, verify_proof};
use crate::writer::{Writer, copy_leaves};
use vstd::prelude::*;

verus! {

/// The tracker `t` follows the writer `w`: both keep their invariants, `t` is for `w`'s domain,
/// author and sequence ID, it has taken in exactly `w`'s leaves, and its stored seeds derive from
/// `w`'s root seed.
pub open spec fn spec_follows(t: Tracker, w: Writer) -> bool {
    &&& w.wf()
    &&& t.wf()
    &&& t.frontier_spec().accepts_spec(
        w.frontier_spec().domain_spec(),
        w.frontier_spec().author_spec(),
        w.frontier_spec().seq_id_spec(),
    )
    &&& t.frontier_spec().len_spec() == w.frontier_spec().len_spec()
    &&& t.leaves_spec() == w.leaves_spec()
    &&& t.frontier_spec().seeds_from(w.frontier_spec().root_seed_spec())
}

/// One step, writer to tracker: the writer completes a step prepared on it with a valid
/// signature, the loose proof it emits passes [`verify_proof`], and a tracker that follows the
/// writer admits it: the result is `Ok(StepOutcome::Advanced { .. })`, and the tracker follows the
/// writer again.
pub fn step_then_admit(
    writer: &mut Writer,
    tracker: &mut Tracker,
    prepared: PreparedStep,
    signature: Signature,
) -> (out: Result<StepOutcome<Digest>, Error>)
    requires
        spec_follows(*old(tracker), *old(writer)),
        prepared.same_origin(old(writer).frontier_spec()),
        prepared.expected_len_spec() == old(writer).frontier_spec().len_spec(),
        prepared.seq_id_spec() == old(writer).frontier_spec().seq_id_spec(),
        prepared.domain_spec() == old(writer).frontier_spec().domain_spec(),
        valid_public_key(old(writer).frontier_spec().author_spec().0),
        valid_signature(old(writer).frontier_spec().author_spec().0, prepared.message_spec()@, signature.0),
    ensures
        out is Ok && out->Ok_0 is Advanced,
        spec_follows(*final(tracker), *final(writer)),
        final(writer).leaves_spec() == old(writer).leaves_spec() + prepared.adopted_spec().push(prepared.own_spec()),
{
    let ghost w0 = writer.frontier_spec();
    let ghost t0 = tracker.frontier_spec();
    let ghost kr = w0.root_seed_spec();
    proof {
        t0.lemma_accepts(w0.domain_spec(), w0.author_spec(), w0.seq_id_spec());
        old(writer).lemma_wf();
        old(tracker).lemma_wf();
    }
    let wf0 = writer.frontier();
    proof {
        wf0.lemma_roots_hist();
    }
    let domain = writer.domain();
    let o = match writer.complete_step(prepared, signature) {
        Ok(o) => o,
        Err(e) => return Err(e),
    };
    proof {
        reveal(spec_step_accepted);
        assert(resolved_digests(o.own_proof.entries@, &IdentityResolver) =~~= Some(o.own_proof.entries@));
    }
    let verified = match verify_proof(&domain, &o.own_proof, &IdentityResolver) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let ghost w1 = writer.frontier_spec();
    proof {
        let p = o.own_proof;
        let n = t0.len_spec() as nat;
        let m = n + o.adopted@.len() + 1;
        assert(n == w0.len_spec() as nat);
        assert(m == w1.len_spec() as nat);
        assert(w1.root_seed_spec() == kr);
        assert(w1.seq_id_spec() == w0.seq_id_spec());
        assert(t0.seq_id_spec() == w0.seq_id_spec());
        assert(o.extra_seeds@.push(p.seeds@[0]) == spec_root_seeds(w0.seq_id_spec(), kr, m).skip(spec_ext_split(n, m)));
        w1.lemma_prefix_seeds();
        crate::block::pow2_64_eq();
        crate::block::pow2_mono(p.height as nat, 63);
        crate::block::pow2_strict_mono(63, 64);
        assert(m < crate::block::pow2(64));
        lemma_root_seeds_step(t0.seq_id_spec(), kr, n, m, o.extra_seeds@, p.seeds@[0]);
        assert(o.adopted@.push(p.entries@[0]) == o.adopted@.push(prepared.own_spec()));
        assert(verified.summary_view().root == o.own_root);
        assert(w0.roots_spec() == spec_hist_roots(t0.seq_id_spec(), kr, old(tracker).leaves_spec()));
        assert(spec_step_seeds(n, m, t0.seeds_spec(), o.extra_seeds@, p.seeds@[0]) == w1.prefix_seeds_spec());
    }
    let out = tracker.admit_step(&verified, &o.adopted, &o.extra_seeds);
    proof {
        writer.lemma_wf();
        tracker.lemma_wf();
        tracker.frontier_spec().lemma_accepts(w1.domain_spec(), w1.author_spec(), w1.seq_id_spec());
    }
    out
}

/// Catching up, writer to tracker: the writer's compacted proof passes [`verify_proof`], and a
/// tracker for the writer's sequence whose log is a strict prefix of the writer's, and whose
/// stored seeds derive from the writer's root seed, advances from it with the digests it is
/// missing: the result is `Ok`, and the tracker then follows the writer.
pub fn catch_up(writer: &Writer, tracker: &mut Tracker, tail: &[Digest]) -> (out: Result<u64, Error>)
    requires
        writer.wf(),
        old(tracker).wf(),
        old(tracker).frontier_spec().accepts_spec(
            writer.frontier_spec().domain_spec(),
            writer.frontier_spec().author_spec(),
            writer.frontier_spec().seq_id_spec(),
        ),
        old(tracker).leaves_spec() + tail@ == writer.leaves_spec(),
        tail@.len() > 0,
        old(tracker).frontier_spec().seeds_from(writer.frontier_spec().root_seed_spec()),
    ensures
        out is Ok,
        spec_follows(*final(tracker), *writer),
{
    let wf0 = writer.frontier();
    proof {
        wf0.lemma_history_len();
        writer.lemma_wf();
        old(tracker).lemma_wf();
        tracker.frontier_spec().lemma_accepts(writer.frontier_spec().domain_spec(),
            writer.frontier_spec().author_spec(), writer.frontier_spec().seq_id_spec());
    }
    let p = match writer.full_proof() {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let domain = writer.domain();
    let verified = match verify_proof(&domain, &p, &IdentityResolver) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let out = tracker.advance_from_proof(&verified, tail);
    let tf1 = tracker.frontier();
    proof {
        tf1.lemma_history_len();
        tracker.lemma_wf();
        tracker.frontier_spec().lemma_accepts(writer.frontier_spec().domain_spec(),
            writer.frontier_spec().author_spec(), writer.frontier_spec().seq_id_spec());
    }
    out
}

/// The fallback reasons of [`FrontierTracker::admit_step`], exactly: this calls it and states,
/// as equivalences, when each [`FallbackReason`] is returned. With `n` the tracker's length,
/// `needs` the length at which the step is contiguous and "shaped" meaning the token is for the
/// tracker's domain, author and sequence ID and the proof is in loose form, the result is `Gap`
/// exactly when shaped and `needs > n`, `Stale` exactly when shaped and `0 <= needs < n`, and
/// `Mismatch` exactly when shaped and either `needs < 0`, or `needs == n` and the seed check or
/// the acceptance of the extension witness fails. Verus derives these from `admit_step`'s
/// contract alone.
pub fn frontier_admit_step_reasons<R: Copy>(
    tracker: &mut FrontierTracker,
    step: &Verified<'_, R>,
    own_digest: Digest,
    adopted: &[Digest],
    extra_seeds: &[Seed],
) -> (out: Result<StepOutcome<R>, Error>)
    ensures
        ({
            let t = *old(tracker);
            let p = step.proof_view();
            let n = t.len_spec() as nat;
            let m = n + adopted@.len() + 1;
            let needs = spec_leaf_span(p.height, p.unwritten) - adopted@.len() - 1;
            let fs = spec_step_seeds(n, m, t.seeds_spec(), extra_seeds@, p.seeds@[0]);
            let shaped = t.accepts_spec(step.domain_view(), p.author, p.seq_id) && spec_is_loose_form(&p);
            &&& (out matches Ok(StepOutcome::Fallback { reason: FallbackReason::Gap { .. }, .. }))
                <==> (shaped && needs > n)
            &&& (out matches Ok(StepOutcome::Fallback { reason: FallbackReason::Stale, .. }))
                <==> (shaped && 0 <= needs < n)
            &&& (out matches Ok(StepOutcome::Fallback { reason: FallbackReason::Mismatch, .. }))
                <==> (shaped && (needs < 0 || (needs == n && !(
                    spec_step_seeds_ok(t.seq_id_spec(), n, t.seeds_spec(), m, extra_seeds@, p.seeds@[0])
                    && spec_extension_accepted(step.domain_view(), &p, step.summary_view().root, n,
                        t.roots_spec(), adopted@.push(own_digest), fs)))))
        }),
{
    tracker.admit_step(step, own_digest, adopted, extra_seeds)
}

/// The revealed total of positive runs is at most their sum.
proof fn lemma_revealed_total_le_sum(h: bool, runs: Seq<u64>)
    ensures spec_revealed_total(h, runs) <= spec_sum_runs(runs),
    decreases runs.len(),
{
    if runs.len() > 0 {
        lemma_revealed_total_le_sum(!h, runs.skip(1));
    }
}

/// Positive runs that reveal all their leaves are a single revealed run.
proof fn lemma_all_revealed(h: bool, runs: Seq<u64>)
    requires
        runs.len() >= 1,
        forall|i: int| 0 <= i < runs.len() ==> runs[i] >= 1,
        spec_revealed_total(h, runs) == spec_sum_runs(runs),
    ensures
        !h,
        runs.len() == 1,
{
    let tail = runs.skip(1);
    lemma_revealed_total_le_sum(!h, tail);
    if !h && tail.len() > 0 {
        assert(tail[0] == runs[1]);
        lemma_revealed_total_le_sum(false, tail.skip(1));
    }
}

/// A filter keeps some element when some element satisfies the predicate.
proof fn lemma_filter_nonempty<A>(s: Seq<A>, pred: spec_fn(A) -> bool, i: int)
    requires
        0 <= i < s.len(),
        pred(s[i]),
    ensures s.filter(pred).len() > 0,
    decreases s.len(),
{
    reveal_with_fuel(Seq::filter, 1);
    if i < s.len() - 1 {
        assert(s.drop_last()[i] == s[i]);
        lemma_filter_nonempty(s.drop_last(), pred, i);
    }
}

/// The writer's full proof `p` is accepted under the writer's domain with the writer's root over
/// its entries, the writer's leaves; it reveals them all in one run and has no hashes; and `keep`
/// accepts one of its revealed leaves.
proof fn lemma_full_proof_parts<K: KeepPredicate<Digest>>(writer: &Writer, p: &PeakProof<Digest>, keep: &K)
    requires
        writer.wf(),
        exists|i: int| 0 <= i < writer.leaves_spec().len() && keep.spec_keep(i as u64, #[trigger] writer.leaves_spec()[i]),
        p.entries@ == writer.leaves_spec(),
        spec_leaf_span(p.height, p.unwritten) == p.entries@.len(),
        resolved_digests(p.entries@, &IdentityResolver) == Some(p.entries@),
        spec_verify_proof(writer.frontier_spec().domain_spec(), abstract_peak_proof(p, p.entries@))
            == Some(writer.frontier_spec().tree_root_spec()),
    ensures
        spec_verify_resolved(writer.frontier_spec().domain_spec(), p, resolved_digests(p.entries@, &IdentityResolver))
            == Some(writer.frontier_spec().tree_root_spec()),
        !p.first_hidden,
        p.run_lengths@ == seq![p.entries@.len() as u64],
        p.hashes@ =~= Seq::<NodeHash>::empty(),
        spec_proof_revealed_pairs(p).filter(spec_keep_pair(keep)).len() > 0,
{
    let domain = writer.frontier_spec().domain_spec();
    let abs = abstract_peak_proof(p, p.entries@);
    crate::verify::verus_proofs::lemma_accepted_parts(domain, abs);
    crate::slice::verus_proofs::lemma_accepted_well_formed(domain, p, &IdentityResolver);
    lemma_all_revealed(p.first_hidden, p.run_lengths@);
    let n = p.run_lengths@[0] as nat;
    let pairs = spec_proof_revealed_pairs(p);
    let head = Seq::new(n, |j: int| ((0 + j) as u64, p.entries@[j]));
    let rest = crate::spec::spec_revealed_pairs(n, true, p.run_lengths@.skip(1), p.entries@.skip(n as int));
    assert(p.run_lengths@.skip(1).len() == 0);
    assert(spec_sum_runs(p.run_lengths@.skip(1)) == 0);
    assert(spec_revealed_total(true, p.run_lengths@.skip(1)) == 0);
    assert(p.run_lengths@ =~= seq![p.entries@.len() as u64]);
    assert(crate::spec::spec_revealed_blocks(n, false, p.run_lengths@.skip(1)) =~= Seq::empty());
    assert(rest =~= Seq::empty());
    assert(pairs == head + rest);
    assert(pairs =~= head);
    let i = choose|i: int| 0 <= i < writer.leaves_spec().len() && keep.spec_keep(i as u64, #[trigger] writer.leaves_spec()[i]);
    assert(pairs[i] == (i as u64, writer.leaves_spec()[i]));
    lemma_filter_nonempty(pairs, spec_keep_pair(keep), i);
}

/// Slicing, writer to verifier: the writer's full proof, sliced with [`slice_proof`]
/// (`redact == false`) or redacted with [`redact_proof`] (`redact == true`) to the leaves `keep`
/// accepts, when it accepts at least one, gives `Ok`, and the result passes [`verify_proof`] with
/// the writer's domain and `IdentityResolver`; the root it yields is the writer's tree root.
pub fn full_proof_then_slice<K: KeepPredicate<Digest>>(writer: &Writer, keep: &K, redact: bool) -> (out: Result<NodeHash, Error>)
    requires
        writer.wf(),
        exists|i: int| 0 <= i < writer.leaves_spec().len() && keep.spec_keep(i as u64, #[trigger] writer.leaves_spec()[i]),
    ensures
        out is Ok,
        out->Ok_0 == writer.frontier_spec().tree_root_spec(),
{
    let wf0 = writer.frontier();
    proof {
        wf0.lemma_history_len();
        writer.lemma_wf();
    }
    let p = match writer.full_proof() {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let domain = writer.domain();
    proof { lemma_full_proof_parts(writer, &p, keep); }
    let s = if redact {
        redact_proof(&p, &IdentityResolver, keep)
    } else {
        slice_proof(&p, &IdentityResolver, keep)
    };
    let s = match s {
        Ok(s) => s,
        Err(e) => return Err(e),
    };
    let verified = match verify_proof(&domain, &s, &IdentityResolver) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    Ok(verified.root())
}

/// The layout of a proof: its height, unwritten count, pad presence, first-run kind, run lengths,
/// seed mode, and the lengths of `seeds` and `hashes`. It leaves out the author, the sequence ID,
/// the signature, and the contents of `pad`, `seeds`, `hashes` and `entries`. Mirrors
/// `ProofShape` of the Lean model.
pub struct ProofShape {
    pub height: u8,
    pub unwritten: u64,
    pub has_pad: bool,
    pub first_hidden: bool,
    pub run_lengths: Seq<u64>,
    pub seed_mode: SeedMode,
    pub num_seeds: nat,
    pub num_hashes: nat,
}

/// The layout of `proof`.
pub open spec fn spec_proof_shape<R>(proof: &PeakProof<R>) -> ProofShape {
    ProofShape {
        height: proof.height,
        unwritten: proof.unwritten,
        has_pad: proof.pad is Some,
        first_hidden: proof.first_hidden,
        run_lengths: proof.run_lengths@,
        seed_mode: proof.seed_mode,
        num_seeds: proof.seeds@.len(),
        num_hashes: proof.hashes@.len(),
    }
}

/// The leaf indices of a list of revealed `(leaf_index, entry)` pairs, in order.
pub open spec fn spec_pair_indices<R>(pairs: Seq<(u64, R)>) -> Seq<u64> {
    Seq::new(pairs.len(), |j: int| pairs[j].0)
}

/// The first revealed pairs of positive runs laid out from `pos`: a leading revealed run reveals
/// its leaves `pos, pos + 1, ..`; after a leading hidden run, the next run (if any) reveals the
/// leaf just past it. No revealed leaf lies before `pos`, nor in a leading hidden run.
proof fn lemma_pairs_head<R>(pos: nat, h: bool, runs: Seq<u64>, entries: Seq<R>)
    requires
        runs.len() >= 1,
        pos + spec_sum_runs(runs) < pow2(64),
        forall|i: int| 0 <= i < runs.len() ==> runs[i] >= 1,
    ensures
        !h ==> spec_revealed_pairs(pos, h, runs, entries).len() >= runs[0] as nat
            && forall|j: int| 0 <= j < runs[0] as nat
                ==> (#[trigger] spec_revealed_pairs(pos, h, runs, entries)[j]).0 as nat == pos + j,
        h && runs.len() == 1 ==> spec_revealed_pairs(pos, h, runs, entries).len() == 0,
        h && runs.len() >= 2 ==> spec_revealed_pairs(pos, h, runs, entries).len() >= 1
            && spec_revealed_pairs(pos, h, runs, entries)[0].0 as nat == pos + runs[0] as nat,
        forall|j: int| 0 <= j < spec_revealed_pairs(pos, h, runs, entries).len()
            ==> (#[trigger] spec_revealed_pairs(pos, h, runs, entries)[j]).0 as nat
                >= pos + (if h { runs[0] as nat } else { 0 }),
    decreases runs.len(),
{
    let c = runs[0] as nat;
    let tail = runs.skip(1);
    let pairs = spec_revealed_pairs(pos, h, runs, entries);
    pow2_64_eq();
    assert(spec_sum_runs(runs) == c + spec_sum_runs(tail));
    assert forall|i: int| 0 <= i < tail.len() implies tail[i] >= 1 by {
        assert(tail[i] == runs[i + 1]);
    }
    if h {
        assert(pairs == spec_revealed_pairs(pos + c, false, tail, entries));
        if runs.len() == 1 {
            assert(tail.len() == 0);
        } else {
            assert(tail[0] == runs[1]);
            lemma_pairs_head(pos + c, false, tail, entries);
            assert(pairs[0].0 as nat == pos + c + 0);
        }
    } else {
        let hp = Seq::new(c, |i: int| ((pos + i) as u64, entries[i]));
        let tp = spec_revealed_pairs(pos + c, true, tail, entries.skip(c as int));
        assert(pairs == hp + tp);
        if tail.len() == 0 {
            assert(tp.len() == 0);
        } else {
            lemma_pairs_head(pos + c, true, tail, entries.skip(c as int));
        }
        assert forall|j: int| 0 <= j < pairs.len() implies (#[trigger] pairs[j]).0 as nat >= pos by {
            if j < c {
                assert(pairs[j] == hp[j]);
            } else {
                assert(pairs[j] == tp[j - c]);
            }
        }
    }
}

/// Positive alternating runs with a fixed total are determined by the leaf indices they reveal:
/// two run lists laid out from the same position with the same sum, whose revealed pairs have the
/// same leaf indices (whatever their entries), are equal, and so is the kind of their first run.
pub proof fn lemma_runs_determined<R1, R2>(
    pos: nat,
    h1: bool,
    runs1: Seq<u64>,
    entries1: Seq<R1>,
    h2: bool,
    runs2: Seq<u64>,
    entries2: Seq<R2>,
)
    requires
        pos + spec_sum_runs(runs1) < pow2(64),
        spec_sum_runs(runs1) == spec_sum_runs(runs2),
        forall|i: int| 0 <= i < runs1.len() ==> runs1[i] >= 1,
        forall|i: int| 0 <= i < runs2.len() ==> runs2[i] >= 1,
        spec_pair_indices(spec_revealed_pairs(pos, h1, runs1, entries1))
            == spec_pair_indices(spec_revealed_pairs(pos, h2, runs2, entries2)),
    ensures
        runs1 == runs2,
        runs1.len() >= 1 ==> h1 == h2,
    decreases runs1.len(),
{
    let p1 = spec_revealed_pairs(pos, h1, runs1, entries1);
    let p2 = spec_revealed_pairs(pos, h2, runs2, entries2);
    let i1 = spec_pair_indices(p1);
    let i2 = spec_pair_indices(p2);
    assert(p1.len() == i1.len() && p2.len() == i2.len());
    assert forall|j: int| 0 <= j < p1.len() implies (#[trigger] p1[j]).0 == p2[j].0 by {
        assert(i1[j] == p1[j].0 && i2[j] == p2[j].0);
    }
    if runs1.len() == 0 {
        if runs2.len() > 0 {
            assert(runs2[0] >= 1);
            assert(false);
        }
        assert(runs1 =~= runs2);
    } else {
        assert(runs1[0] >= 1);
        if runs2.len() == 0 {
            assert(false);
        }
        let c1 = runs1[0] as nat;
        let c2 = runs2[0] as nat;
        let t1 = runs1.skip(1);
        let t2 = runs2.skip(1);
        assert(runs2[0] >= 1);
        assert(spec_sum_runs(runs1) == c1 + spec_sum_runs(t1));
        assert(spec_sum_runs(runs2) == c2 + spec_sum_runs(t2));
        assert forall|i: int| 0 <= i < t1.len() implies t1[i] >= 1 by {
            assert(t1[i] == runs1[i + 1]);
        }
        assert forall|i: int| 0 <= i < t2.len() implies t2[i] >= 1 by {
            assert(t2[i] == runs2[i + 1]);
        }
        pow2_64_eq();
        lemma_pairs_head(pos, h1, runs1, entries1);
        lemma_pairs_head(pos, h2, runs2, entries2);
        if h1 != h2 {
            // The revealed side reveals leaf `pos`; the hidden side reveals nothing below
            // `pos + c`.
            assert(p1.len() >= 1);
            assert(p1[0].0 == p2[0].0);
            assert(false);
        }
        if h1 {
            assert(p1 == spec_revealed_pairs(pos + c1, false, t1, entries1));
            assert(p2 == spec_revealed_pairs(pos + c2, false, t2, entries2));
            if t1.len() == 0 {
                if t2.len() > 0 {
                    assert(false);
                }
                assert(spec_sum_runs(t1) == 0 && spec_sum_runs(t2) == 0);
            } else {
                if t2.len() == 0 {
                    assert(false);
                }
                assert(p1[0].0 == p2[0].0);
            }
            assert(c1 == c2);
            lemma_runs_determined(pos + c1, false, t1, entries1, false, t2, entries2);
        } else {
            let e1 = entries1.skip(c1 as int);
            let e2 = entries2.skip(c2 as int);
            let hp1 = Seq::new(c1, |i: int| ((pos + i) as u64, entries1[i]));
            let hp2 = Seq::new(c2, |i: int| ((pos + i) as u64, entries2[i]));
            let tp1 = spec_revealed_pairs(pos + c1, true, t1, e1);
            let tp2 = spec_revealed_pairs(pos + c2, true, t2, e2);
            assert(p1 == hp1 + tp1);
            assert(p2 == hp2 + tp2);
            if c1 < c2 {
                // Leaf `pos + c1` is revealed by the second list; the first reveals nothing in
                // its hidden run starting there.
                assert(p2[c1 as int].0 as nat == pos + c1);
                assert(p1.len() > c1);
                assert(p1[c1 as int] == tp1[0]);
                assert(t1.len() > 0);
                assert(t1[0] >= 1);
                lemma_pairs_head(pos + c1, true, t1, e1);
                assert(false);
            }
            if c2 < c1 {
                assert(p1[c2 as int].0 as nat == pos + c2);
                assert(p2.len() > c2);
                assert(p2[c2 as int] == tp2[0]);
                assert(t2.len() > 0);
                assert(t2[0] >= 1);
                lemma_pairs_head(pos + c2, true, t2, e2);
                assert(false);
            }
            assert(tp1.len() == tp2.len());
            assert forall|j: int| 0 <= j < tp1.len() implies (#[trigger] tp1[j]).0 == tp2[j].0 by {
                assert(p1[c1 + j] == tp1[j]);
                assert(p2[c1 + j] == tp2[j]);
            }
            assert(spec_pair_indices(tp1) =~= spec_pair_indices(tp2));
            lemma_runs_determined(pos + c1, true, t1, e1, true, t2, e2);
        }
        assert(runs1.len() == t1.len() + 1 && runs2.len() == t2.len() + 1);
        assert forall|i: int| 0 <= i < runs1.len() implies runs1[i] == runs2[i] by {
            if i > 0 {
                assert(t1[i - 1] == runs1[i] && t2[i - 1] == runs2[i]);
            }
        }
        assert(runs1 =~= runs2);
    }
}

/// Count hiding, shape half: the layout of a well-formed proof is determined by its height, its
/// unwritten count, its seed mode and the leaf positions it reveals. Two well-formed proofs that
/// agree on those four (whatever their authors, sequence IDs, entries, entry types, seeds, hashes
/// and signatures) have the same [`ProofShape`]: the same pad presence, first-run kind, run
/// lengths, seed count and hash count.
///
/// Two outputs of `redact_proof` have `seed_mode == Revealed` and `unwritten == 0`, so their
/// layout is a function of the input's height and the kept leaf positions only; see
/// [`redact_two_same_shape`].
pub proof fn lemma_redact_shape_determined<R1, R2>(r1: &PeakProof<R1>, r2: &PeakProof<R2>)
    requires
        crate::slice::spec_slice_well_formed(r1),
        crate::slice::spec_slice_well_formed(r2),
        r1.height == r2.height,
        r1.unwritten == r2.unwritten,
        r1.seed_mode == r2.seed_mode,
        spec_pair_indices(spec_proof_revealed_pairs(r1))
            == spec_pair_indices(spec_proof_revealed_pairs(r2)),
    ensures
        spec_proof_shape(r1) == spec_proof_shape(r2),
        r1.first_hidden == r2.first_hidden,
        r1.run_lengths@ == r2.run_lengths@,
        r1.seeds@.len() == r2.seeds@.len(),
        r1.hashes@.len() == r2.hashes@.len(),
        (r1.pad is Some) == (r2.pad is Some),
{
    crate::block::verus_proofs::pow2_strict_mono(r1.height as nat, 64);
    lemma_runs_determined(
        0, r1.first_hidden, r1.run_lengths@, r1.entries@, r2.first_hidden, r2.run_lengths@, r2.entries@,
    );
}

/// Count hiding, shape half, for [`redact_proof`]: two proofs of the same height, each accepted
/// by the specification under some domain (with its own resolver), redacted with keep predicates
/// that keep the same non-empty set of leaf positions, both give `Ok`, and the two results have
/// the same layout ([`spec_proof_shape`]): the same height, `unwritten == 0`, no pad, seed mode
/// `Revealed`, the same first-run kind, run lengths, seed count and hash count. Nothing is assumed
/// about the inputs' leaf counts, unwritten counts, seed modes, authors, sequence IDs, entries or
/// entry types, so the layout of a redacted proof depends on its input only through the height
/// and the kept positions. Each result is the one `redact_proof` returns: it reveals the kept
/// pairs of its input.
pub fn redact_two_same_shape<
    R1: Copy,
    R2: Copy,
    Res1: DigestResolver<R1>,
    Res2: DigestResolver<R2>,
    K1: KeepPredicate<R1>,
    K2: KeepPredicate<R2>,
>(
    p1: &PeakProof<R1>,
    resolver1: &Res1,
    keep1: &K1,
    p2: &PeakProof<R2>,
    resolver2: &Res2,
    keep2: &K2,
) -> (out: Result<(PeakProof<R1>, PeakProof<R2>), Error>)
    requires
        exists|domain: Domain| spec_verify_resolved(domain, p1, resolved_digests(p1.entries@, resolver1)) is Some,
        exists|domain: Domain| spec_verify_resolved(domain, p2, resolved_digests(p2.entries@, resolver2)) is Some,
        p1.height == p2.height,
        spec_pair_indices(spec_proof_revealed_pairs(p1).filter(spec_keep_pair(keep1)))
            == spec_pair_indices(spec_proof_revealed_pairs(p2).filter(spec_keep_pair(keep2))),
        spec_proof_revealed_pairs(p1).filter(spec_keep_pair(keep1)).len() > 0,
    ensures
        out is Ok,
        ({
            let (r1, r2) = out->Ok_0;
            &&& spec_proof_revealed_pairs(&r1) == spec_proof_revealed_pairs(p1).filter(spec_keep_pair(keep1))
            &&& spec_proof_revealed_pairs(&r2) == spec_proof_revealed_pairs(p2).filter(spec_keep_pair(keep2))
            &&& spec_proof_shape(&r1) == spec_proof_shape(&r2)
            &&& r1.height == p1.height
            &&& r1.unwritten == 0
            &&& r1.pad is None
            &&& r1.seed_mode == SeedMode::Revealed
            &&& r1.first_hidden == r2.first_hidden
            &&& r1.run_lengths@ == r2.run_lengths@
            &&& r1.seeds@.len() == r2.seeds@.len()
            &&& r1.hashes@.len() == r2.hashes@.len()
        }),
{
    proof {
        let f1 = spec_proof_revealed_pairs(p1).filter(spec_keep_pair(keep1));
        let f2 = spec_proof_revealed_pairs(p2).filter(spec_keep_pair(keep2));
        assert(spec_pair_indices(f1).len() == f1.len() && spec_pair_indices(f2).len() == f2.len());
    }
    let r1 = match redact_proof(p1, resolver1, keep1) {
        Ok(r) => r,
        Err(e) => return Err(e),
    };
    let r2 = match redact_proof(p2, resolver2, keep2) {
        Ok(r) => r,
        Err(e) => return Err(e),
    };
    proof {
        let d1 = choose|domain: Domain| spec_verify_resolved(domain, p1, resolved_digests(p1.entries@, resolver1)) is Some;
        let d2 = choose|domain: Domain| spec_verify_resolved(domain, p2, resolved_digests(p2.entries@, resolver2)) is Some;
        crate::slice::verus_proofs::lemma_accepted_well_formed(d1, &r1, resolver1);
        crate::slice::verus_proofs::lemma_accepted_well_formed(d2, &r2, resolver2);
        lemma_redact_shape_determined(&r1, &r2);
    }
    Ok((r1, r2))
}

/// Reuniting, writer to verifier: the writer's full proof, sliced with [`slice_proof`] to the
/// leaves `keep` accepts (when it accepts at least one), and the slice reunited with
/// [`reunite_proof`] and the writer's leaves, gives `Ok` at each step; the reunited proof is the
/// full proof again, field for field, and it passes [`verify_proof`] with the writer's domain and
/// `IdentityResolver`, yielding the writer's tree root. Returns the full and the reunited proof
/// and that root.
pub fn full_proof_slice_reunite<K: KeepPredicate<Digest>>(writer: &Writer, keep: &K)
    -> (out: Result<(PeakProof<Digest>, PeakProof<Digest>, NodeHash), Error>)
    requires
        writer.wf(),
        exists|i: int| 0 <= i < writer.leaves_spec().len() && keep.spec_keep(i as u64, #[trigger] writer.leaves_spec()[i]),
    ensures
        out is Ok,
        ({
            let (full, p, root) = out->Ok_0;
            &&& root == writer.frontier_spec().tree_root_spec()
            &&& full.entries@ == writer.leaves_spec()
            &&& p.author == full.author
            &&& p.seq_id == full.seq_id
            &&& p.height == full.height
            &&& p.unwritten == full.unwritten
            &&& p.pad == full.pad
            &&& p.first_hidden == full.first_hidden
            &&& p.run_lengths@ == full.run_lengths@
            &&& p.seed_mode == full.seed_mode
            &&& p.seeds@ == full.seeds@
            &&& p.hashes@ == full.hashes@
            &&& p.entries@ == full.entries@
            &&& p.signature == full.signature
        }),
{
    let wf0 = writer.frontier();
    proof {
        wf0.lemma_history_len();
        writer.lemma_wf();
    }
    let full = match writer.full_proof() {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let domain = writer.domain();
    proof { lemma_full_proof_parts(writer, &full, keep); }
    let s = match slice_proof(&full, &IdentityResolver, keep) {
        Ok(s) => s,
        Err(e) => return Err(e),
    };
    let leaves = copy_leaves(writer.leaves());
    proof {
        assert(resolved_digests(leaves@, &IdentityResolver) =~~= Some(leaves@));
        assert(spec_reunited(&s, leaves@) =~= abstract_peak_proof(&full, leaves@));
    }
    let (p, _summary) = match reunite_proof(&domain, &s, leaves, &IdentityResolver) {
        Ok(r) => r,
        Err(e) => return Err(e),
    };
    proof {
        assert(p.run_lengths@ =~= full.run_lengths@);
        assert(p.hashes@ =~= full.hashes@);
        assert(resolved_digests(p.entries@, &IdentityResolver) =~~= Some(p.entries@));
    }
    let root = match verify_proof(&domain, &p, &IdentityResolver) {
        Ok(v) => v.root(),
        Err(e) => return Err(e),
    };
    Ok((full, p, root))
}

/// Fallback, tracker to verifier: verify a loose proof with `resolver`, admit it to a
/// [`Tracker`], and, if [`Tracker::admit_step`] falls back, verify the fallback form with the same
/// domain and resolver. Returns the outcome and, for a fallback, the root [`verify_proof`] yields
/// for it. When the specification accepts the loose proof, the only errors are `admit_step`'s
/// (`WrongSequence`, `NotLooseStep`): the fallback form always passes [`verify_proof`], and it
/// yields the loose proof's root.
pub fn verify_admit_fallback<Res: DigestResolver<Digest>>(
    tracker: &mut Tracker,
    domain: &Domain,
    loose: &PeakProof<Digest>,
    resolver: &Res,
    adopted: &[Digest],
    extra_seeds: &[Seed],
) -> (out: Result<(StepOutcome<Digest>, Option<NodeHash>), Error>)
    ensures
        out is Ok ==> (out->Ok_0.0 is Fallback <==> out->Ok_0.1 is Some),
        out matches Ok((_, Some(r)))
            ==> spec_verify_resolved(*domain, loose, resolved_digests(loose.entries@, resolver)) == Some(r),
        spec_verify_resolved(*domain, loose, resolved_digests(loose.entries@, resolver)) is Some && out is Err
            ==> (out->Err_0 == Error::WrongSequence || out->Err_0 == Error::NotLooseStep),
{
    let step = match verify_proof(domain, loose, resolver) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let outcome = match tracker.admit_step(&step, adopted, extra_seeds) {
        Ok(o) => o,
        Err(e) => return Err(e),
    };
    let root = match &outcome {
        StepOutcome::Advanced { .. } => None,
        StepOutcome::Fallback { proof: fb, .. } => {
            proof {
                let ds = resolved_digests(loose.entries@, resolver)->Some_0;
                assert(spec_verify_proof(*domain, abstract_peak_proof(&step.proof_view(), ds)) == Some(step.summary_view().root));
                assert(resolved_digests(fb.entries@, resolver) == resolved_digests(loose.entries@, resolver));
            }
            match verify_proof(domain, fb, resolver) {
                Ok(v) => Some(v.root()),
                Err(e) => return Err(e),
            }
        },
    };
    Ok((outcome, root))
}

} // verus!
