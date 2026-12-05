use ed25519_dalek::{Signer, SigningKey};
use twinpeaks::block::{CoverIter, peaks, tree_height};
use twinpeaks::compact::{CoverCandidate, select_greedy_cover};
use twinpeaks::domain::{K_UNWRITTEN, hash_leaf, hash_node, hash_sign, hash_unwritten};
use twinpeaks::ggm::derive_subseed;
use twinpeaks::merkle::MerkleStack;
use twinpeaks::{
    Digest, Domain, Error, IdentityResolver, NodeHash, PeakProof, ProofVerifier, PublicKey,
    RootSeed, Seed, SeedMode, SequenceId, SequenceTracker, Signature, SliceResolver, StepOutcome,
    VerifyProgress, Writer, reunite_peak, slice_proof_with, verify_proof,
};

fn digest(label: &str) -> Digest {
    Digest(*blake3::hash(label.as_bytes()).as_bytes())
}

fn sign_with(sk: &SigningKey) -> impl FnMut(&[u8; 32]) -> Signature + '_ {
    move |msg| Signature(sk.sign(msg).to_bytes())
}

fn verify_budgeted<R>(
    domain: &Domain,
    proof: &PeakProof<R>,
    resolver: &impl twinpeaks::DigestResolver<R>,
    budget: usize,
) -> Result<twinpeaks::VerifiedPeak, Error> {
    let mut verifier = ProofVerifier::new(proof, resolver)?;
    loop {
        match verifier.step(domain, proof, resolver, budget)? {
            VerifyProgress::Continue => {}
            VerifyProgress::Done(vp) => return Ok(vp),
        }
    }
}

#[test]
fn worked_example_two_tab_adoption_collapse_forks_and_reunification() {
    let sk = SigningKey::from_bytes(&[7u8; 32]);
    let author = PublicKey(sk.verifying_key().to_bytes());
    let domain = Domain::from_context(b"stockfoil-v1");
    let other_domain = Domain::from_context(b"other-app-v1");

    let mut writer = Writer::new(domain, author, RootSeed::from_bytes([1u8; 16]));
    let mut tracker = SequenceTracker::new(domain, author, writer.sequence_id());

    let leaves: Vec<Digest> = [
        "a0", "a1", "a2", "a3", "b0", "b1", "a4", "a5", "a6", "a7", "a8",
    ]
    .into_iter()
    .map(digest)
    .collect();

    // Steps 0..3: Tab A commits a0..a3 (m = 0)
    for (idx, &d) in leaves[0..4].iter().enumerate() {
        let out = writer.step(&[], d, sign_with(&sk)).unwrap();
        assert!(out.adoption.is_none());
        assert!(out.own_proof.is_loose_form());
        assert_eq!(out.own_proof.loose_leaf_index(), Some(idx as u64));
        assert_eq!(
            out.own_proof.hashes.len(),
            (idx as u64).count_ones() as usize
        );

        // Stateless verification (one-shot + budgeted with budget=1)
        let vp = verify_proof(&domain, &out.own_proof, &IdentityResolver).unwrap();
        assert_eq!(vp.root, out.own_root);
        let vp_b = verify_budgeted(&domain, &out.own_proof, &IdentityResolver, 1).unwrap();
        assert_eq!(vp_b, vp);

        // Cross-domain verification MUST fail
        assert_eq!(
            verify_proof(&other_domain, &out.own_proof, &IdentityResolver),
            Err(Error::InvalidSignature)
        );

        match tracker.admit_step(d, &[], &out.extra_seeds, &out.own_proof, out.own_root, true) {
            StepOutcome::Advanced { new_count } => assert_eq!(new_count, (idx + 1) as u64),
            StepOutcome::Fallback(_) => panic!("expected contiguous advance at step {idx}"),
        }
    }
    assert_eq!(tracker.count(), 4);
    assert_eq!(tracker.frontier_len(), 1);

    // Step 4: Tab A adopts [b0, b1] while committing a4 (n: 4 -> 7, k = 6) with ONLY ONE signature!
    let mut sign_calls = 0usize;
    let out_a4 = writer
        .step(&leaves[4..6], leaves[6], |msg| {
            sign_calls += 1;
            Signature(sk.sign(msg).to_bytes())
        })
        .unwrap();
    assert_eq!(sign_calls, 1, "adoption requires only 1 signature");
    assert!(out_a4.adoption.is_some());
    assert_eq!(out_a4.extra_seeds.len(), 1);
    let vp_a4 = verify_proof(&domain, &out_a4.own_proof, &IdentityResolver).unwrap();
    assert_eq!(vp_a4.root, out_a4.own_root);
    assert_eq!(
        verify_budgeted(&domain, &out_a4.own_proof, &IdentityResolver, 1).unwrap(),
        vp_a4
    );

    match tracker.admit_step(
        leaves[6],
        &leaves[4..6],
        &out_a4.extra_seeds,
        &out_a4.own_proof,
        out_a4.own_root,
        true,
    ) {
        StepOutcome::Advanced { new_count } => assert_eq!(new_count, 7),
        StepOutcome::Fallback(_) => panic!("expected advance on adoption step"),
    }
    assert_eq!(tracker.frontier_len(), 3); // cover(0, 7) = [4, 2, 1]

    // Non-power-of-two (n = 7) single-signature 0-hash proof!
    let snap7 = tracker.snapshot().unwrap();
    assert_eq!(snap7.count, 7);
    assert_eq!(snap7.height, 3);
    assert_eq!(snap7.unwritten, 1);
    assert_eq!(snap7.seeds.len(), 3);
    let full7 = PeakProof::full_peak(
        author,
        writer.sequence_id(),
        7,
        snap7.seeds.clone(),
        snap7.pad,
        leaves[0..7].to_vec(),
        snap7.signature,
    );
    assert!(full7.hashes.is_empty());
    let vp_full7 = verify_proof(&domain, &full7, &IdentityResolver).unwrap();
    assert_eq!(vp_full7.root, snap7.root);
    assert_eq!(
        verify_budgeted(&domain, &full7, &IdentityResolver, 2).unwrap(),
        vp_full7
    );

    // Forking non-power-of-two tree (n = 7, H = 3) keeping prefix {0..=4}:
    // excised {5, 6} + unwritten {7} coalesce into ONE hidden run [5, 8) with unwritten == 0!
    let fork7_prefix = slice_proof_with(&full7, |d| *d, |i| i <= 4, true).unwrap();
    assert_eq!(fork7_prefix.seed_mode, SeedMode::Revealed);
    assert_eq!(fork7_prefix.unwritten, 0);
    assert_eq!(fork7_prefix.run_lengths, vec![5, 3]);
    assert_eq!(fork7_prefix.seeds.len(), 2); // cover(0, 5) = [(2,0), (0,4)]
    assert_eq!(fork7_prefix.hashes.len(), 2); // cover(5, 3) = [(0,5), (1,6)]
    assert_eq!(
        verify_proof(&domain, &fork7_prefix, &IdentityResolver)
            .unwrap()
            .root,
        snap7.root
    );

    // Step 5: Tab A commits a5 at leaf 7 (n = 8, exact power of two)
    let out_a5 = writer.step(&[], leaves[7], sign_with(&sk)).unwrap();
    assert_eq!(out_a5.own_proof.hashes.len(), 3); // popcount(7) = 3
    let vp_a5 = verify_proof(&domain, &out_a5.own_proof, &IdentityResolver).unwrap();
    match tracker.admit_step(
        leaves[7],
        &[],
        &out_a5.extra_seeds,
        &out_a5.own_proof,
        vp_a5.root,
        true,
    ) {
        StepOutcome::Advanced { new_count } => assert_eq!(new_count, 8),
        StepOutcome::Fallback(_) => panic!("expected advance at n = 8"),
    }
    assert_eq!(tracker.frontier_len(), 1);
    let snap8 = tracker.snapshot().unwrap();
    assert_eq!(snap8.seeds.len(), 1);

    let full8 = PeakProof::full_peak(
        author,
        writer.sequence_id(),
        8,
        snap8.seeds.clone(),
        snap8.pad,
        leaves[0..8].to_vec(),
        snap8.signature,
    );
    let vp_full8 = verify_proof(&domain, &full8, &IdentityResolver).unwrap();
    assert_eq!(vp_full8.root, snap8.root);

    // Fork keeping Branch B {0, 1, 2, 4, 5}: Revealed, runs=[3,1,2,2], 3 seeds, 2 hashes
    let fork_b =
        slice_proof_with(&full8, |d| *d, |i| matches!(i, 0 | 1 | 2 | 4 | 5), true).unwrap();
    assert_eq!(fork_b.seed_mode, SeedMode::Revealed);
    assert_eq!(fork_b.unwritten, 0);
    assert!(!fork_b.first_hidden);
    assert_eq!(fork_b.run_lengths, vec![3, 1, 2, 2]);
    assert_eq!(fork_b.seeds.len(), 3);
    assert_eq!(fork_b.hashes.len(), 2);
    assert_eq!(fork_b.entries.len(), 5);
    let vp_fork_b = verify_proof(&domain, &fork_b, &IdentityResolver).unwrap();
    assert_eq!(vp_fork_b.root, snap8.root);

    // Attempting redact=false on already-redacted proof is rejected
    assert_eq!(
        slice_proof_with(&fork_b, |d| *d, |i| i == 0, false),
        Err(Error::CannotPreserveWideSeeds)
    );

    // Nested fork: slicing already-sliced fork_b down to {0, 5}
    let nested = slice_proof_with(&fork_b, |d| *d, |i| i == 0 || i == 5, true).unwrap();
    assert_eq!(nested.seed_mode, SeedMode::Revealed);
    assert_eq!(nested.entries, vec![leaves[0], leaves[5]]);
    assert_eq!(
        verify_proof(&domain, &nested, &IdentityResolver)
            .unwrap()
            .root,
        snap8.root
    );

    // Non-redacting boundary slice [5..=10] of n = 11 (non-power-of-two!) preserves SeedMode::Prefix
    for &d in &leaves[8..11] {
        let out = writer.step(&[], d, sign_with(&sk)).unwrap();
        let vp = verify_proof(&domain, &out.own_proof, &IdentityResolver).unwrap();
        match tracker.admit_step(d, &[], &out.extra_seeds, &out.own_proof, vp.root, true) {
            StepOutcome::Advanced { .. } => {}
            StepOutcome::Fallback(_) => panic!("expected advance"),
        }
    }
    assert_eq!(tracker.count(), 11);
    let snap11 = tracker.snapshot().unwrap();
    assert_eq!(snap11.height, 4);
    assert_eq!(snap11.unwritten, 5);
    let full11 = PeakProof::full_peak(
        author,
        writer.sequence_id(),
        11,
        snap11.seeds.clone(),
        snap11.pad,
        leaves[0..11].to_vec(),
        snap11.signature,
    );
    let bnd11 = slice_proof_with(&full11, |d| *d, |i| i >= 5, false).unwrap();
    assert_eq!(bnd11.seed_mode, SeedMode::Prefix);
    assert_eq!(bnd11.unwritten, 5);
    assert_eq!(bnd11.seeds.len(), 3); // cover(0, 11) = [8, 2, 1]
    assert_eq!(
        verify_proof(&domain, &bnd11, &IdentityResolver)
            .unwrap()
            .root,
        snap11.root
    );

    // Keyless §8.2 reunification of non-power-of-two boundary slice back into single 0-hash proof!
    let idx_entries: Vec<u32> = (0..11u32).collect();
    let bnd_u32 = bnd11
        .clone()
        .map_entries(|d| leaves.iter().position(|x| *x == d).unwrap() as u32);
    let resolver = SliceResolver::new(&leaves);
    let (reunited, vp_reunited) = reunite_peak(&domain, &bnd_u32, idx_entries, &resolver).unwrap();
    assert_eq!(reunited.seed_mode, SeedMode::Prefix);
    assert!(reunited.hashes.is_empty());
    assert_eq!(reunited.unwritten, 5);
    assert_eq!(vp_reunited.root, snap11.root);

    // §7.2 Gap fallback: tracker at n=0 receiving loose commit k=7 never blocks, keeps n=0,
    // and yields valid SeedMode::Revealed 1-leaf proof!
    let mut gapped = SequenceTracker::new(domain, author, writer.sequence_id());
    match gapped.admit_step(leaves[7], &[], &[], &out_a5.own_proof, vp_a5.root, true) {
        StepOutcome::Fallback(fb) => {
            assert_eq!(gapped.count(), 0);
            assert_eq!(fb.seed_mode, SeedMode::Revealed);
            assert_eq!(fb.seeds.len(), 1);
            assert_eq!(
                verify_proof(&domain, &fb, &IdentityResolver).unwrap().root,
                vp_a5.root
            );
        }
        StepOutcome::Advanced { .. } => panic!("expected fallback on sequence gap"),
    }

    // §7.3 Fragment advancement across arbitrary non-power-of-two counts:
    // sync peer advances 0 -> 7 (from full7), then 7 -> 11 (from full11), then loose commit #11!
    let mut synced = SequenceTracker::new(domain, author, writer.sequence_id());
    assert!(synced.advance_from_verified_peak(
        &vp_full7,
        &full7.seeds,
        full7.pad,
        full7.signature,
        &leaves[0..7]
    ));
    assert_eq!(synced.count(), 7);
    let vp_full11 = verify_proof(&domain, &full11, &IdentityResolver).unwrap();
    assert!(synced.advance_from_verified_peak(
        &vp_full11,
        &full11.seeds,
        full11.pad,
        full11.signature,
        &leaves[7..11]
    ));
    assert_eq!(synced.count(), 11);

    let d11 = digest("a9");
    let out_a9 = writer.step(&[], d11, sign_with(&sk)).unwrap();
    let vp_a9 = verify_proof(&domain, &out_a9.own_proof, &IdentityResolver).unwrap();
    match synced.admit_step(
        d11,
        &[],
        &out_a9.extra_seeds,
        &out_a9.own_proof,
        vp_a9.root,
        true,
    ) {
        StepOutcome::Advanced { new_count } => assert_eq!(new_count, 12),
        StepOutcome::Fallback(_) => panic!("expected seamless advance after §7.3 fragment sync"),
    }
    assert_eq!(synced.frontier_len(), 2); // cover(0, 12) = [8, 4]
}

#[test]
fn height_62_sparse_proof_verifies_and_slices_in_microseconds() {
    let sk = SigningKey::from_bytes(&[99u8; 32]);
    let author = PublicKey(sk.verifying_key().to_bytes());
    let domain = Domain::DEFAULT;
    let seq_id = SequenceId([0xABu8; 16]);
    let k_root = Seed([0xCDu8; 16]);

    let h: u8 = 62;
    let hidden_len: u64 = (1u64 << h) - 2;
    let s_peak = derive_subseed(64, 0, k_root, h, 0);

    let mut stack = MerkleStack::new();
    let mut hidden_hashes = Vec::new();
    for b in CoverIter::new(0, hidden_len) {
        let fake = NodeHash(*blake3::hash(&b.start.to_be_bytes()).as_bytes());
        hidden_hashes.push(fake);
        stack.push_and_merge(b.height, fake).unwrap();
    }
    assert_eq!(hidden_hashes.len(), 61);

    let d0 = digest("penultimate");
    let d1 = digest("last");
    let s0 = derive_subseed(h, 0, s_peak, 0, hidden_len);
    let s1 = derive_subseed(h, 0, s_peak, 0, hidden_len + 1);
    stack.push_and_merge(0, hash_leaf(&d0, &s0)).unwrap();
    stack.push_and_merge(0, hash_leaf(&d1, &s1)).unwrap();

    let root = stack.finish(h).unwrap();
    let msg = hash_sign(&domain, &root, &seq_id, h);
    let sig = Signature(sk.sign(&msg).to_bytes());

    let sparse = PeakProof {
        author,
        seq_id,
        height: h,
        unwritten: 0,
        pad: None,
        first_hidden: true,
        run_lengths: vec![hidden_len, 2],
        seed_mode: SeedMode::Prefix,
        seeds: vec![s_peak],
        hashes: hidden_hashes,
        entries: vec![d0, d1],
        signature: sig,
    };

    let vp = verify_proof(&domain, &sparse, &IdentityResolver).unwrap();
    assert_eq!(vp.root, root);

    // Slice down to the single last leaf (index 2^62 - 1) in O(|entries| + |hashes| + h)!
    let target_idx = (1u64 << h) - 1;
    let sliced = slice_proof_with(&sparse, |d| *d, |idx| idx == target_idx, true).unwrap();
    assert_eq!(sliced.seed_mode, SeedMode::Revealed);
    assert_eq!(sliced.unwritten, 0);
    assert_eq!(sliced.run_lengths, vec![(1u64 << h) - 1, 1]);
    assert_eq!(sliced.hashes.len(), 62);
    assert_eq!(sliced.seeds.len(), 1);
    assert_eq!(sliced.entries, vec![d1]);
    assert_eq!(
        verify_proof(&domain, &sliced, &IdentityResolver)
            .unwrap()
            .root,
        root
    );
}

#[test]
fn tamper_and_greedy_cover_checks() {
    let sk = SigningKey::from_bytes(&[12u8; 32]);
    let author = PublicKey(sk.verifying_key().to_bytes());
    let domain = Domain::DEFAULT;
    let mut writer = Writer::new(domain, author, RootSeed::from_bytes([5u8; 16]));

    let d0 = digest("m0");
    let d1 = digest("m1");
    let d2 = digest("m2");
    let _ = writer.step(&[], d0, sign_with(&sk)).unwrap();
    let out1 = writer.step(&[], d1, sign_with(&sk)).unwrap();
    let out2 = writer.step(&[], d2, sign_with(&sk)).unwrap();

    // Tampered entry digest fails signature check
    let mut bad_digest = out1.own_proof.clone();
    bad_digest.entries[0] = digest("forged");
    assert_eq!(
        verify_proof(&domain, &bad_digest, &IdentityResolver),
        Err(Error::InvalidSignature)
    );

    // Tampered unwritten count on n = 3 (H = 2, unwritten = 1 -> 0, pad dropped) fails run sum check
    let mut bad_uw = out2.own_proof.clone();
    bad_uw.unwritten = 0;
    bad_uw.pad = None;
    assert_eq!(
        verify_proof(&domain, &bad_uw, &IdentityResolver),
        Err(Error::InvalidRuns)
    );

    // Pad presence rule: `pad.is_some()` iff `unwritten > 0`.
    assert_eq!(out2.own_proof.unwritten, 1);
    assert!(out2.own_proof.pad.is_some());
    let mut missing_pad = out2.own_proof.clone();
    missing_pad.pad = None;
    assert_eq!(
        verify_proof(&domain, &missing_pad, &IdentityResolver),
        Err(Error::InvalidPad)
    );
    assert!(matches!(
        ProofVerifier::new(&missing_pad, &IdentityResolver),
        Err(Error::InvalidPad)
    ));
    assert_eq!(
        slice_proof_with(&missing_pad, |d| *d, |_| true, true),
        Err(Error::InvalidPad)
    );
    assert_eq!(out1.own_proof.unwritten, 0);
    assert_eq!(out1.own_proof.pad, None);
    let mut extra_pad = out1.own_proof.clone();
    extra_pad.pad = Some(Seed([0u8; 16]));
    assert_eq!(
        verify_proof(&domain, &extra_pad, &IdentityResolver),
        Err(Error::InvalidPad)
    );
    assert!(matches!(
        ProofVerifier::new(&extra_pad, &IdentityResolver),
        Err(Error::InvalidPad)
    ));
    assert_eq!(
        slice_proof_with(&extra_pad, |d| *d, |_| true, true),
        Err(Error::InvalidPad)
    );
    // A present but wrong pad changes the root and fails the signature check.
    let mut wrong_pad = out2.own_proof.clone();
    wrong_pad.pad = Some(Seed([0u8; 16]));
    assert_eq!(
        verify_proof(&domain, &wrong_pad, &IdentityResolver),
        Err(Error::InvalidSignature)
    );
    assert_eq!(
        verify_budgeted(&domain, &wrong_pad, &IdentityResolver, 1),
        Err(Error::InvalidSignature)
    );

    // Empty slice rejected
    assert_eq!(
        slice_proof_with(&out1.own_proof, |d| *d, |_| false, true),
        Err(Error::EmptySlice)
    );

    // tree_height & peaks helpers
    assert_eq!(tree_height(1), 0);
    assert_eq!(tree_height(2), 1);
    assert_eq!(tree_height(3), 2);
    assert_eq!(tree_height(4), 2);
    assert_eq!(tree_height(5), 3);
    assert_eq!(peaks(15).len(), 4);
    assert_eq!(peaks(16).len(), 1);

    // Greedy cover prefers full tree over two partial slices
    let candidates = vec![
        CoverCandidate {
            is_full_peak: false,
            covered_targets: vec![0, 1],
        },
        CoverCandidate {
            is_full_peak: false,
            covered_targets: vec![2, 3],
        },
        CoverCandidate {
            is_full_peak: true,
            covered_targets: vec![0, 1, 2, 3],
        },
    ];
    assert_eq!(select_greedy_cover(4, &candidates), Some(vec![2]));
    assert_eq!(select_greedy_cover(5, &candidates), None);
}

#[test]
fn redacted_fork_hides_padding_and_leaf_count() {
    // H = 10, n = 600: cover(600, 424) = [(3, 600), (5, 608), (7, 640), (8, 768)], so the blocks
    // (7, 640) and (8, 768) lie wholly in the unwritten region.
    let sk = SigningKey::from_bytes(&[42u8; 32]);
    let author = PublicKey(sk.verifying_key().to_bytes());
    let domain = Domain::from_context(b"pad-hiding-test");
    let mut writer = Writer::new(domain, author, RootSeed::from_bytes([77u8; 16]));
    let mut tracker = SequenceTracker::new(domain, author, writer.sequence_id());

    let n: u64 = 600;
    let leaves: Vec<Digest> = (0..n).map(|i| digest(&format!("pad-{i}"))).collect();
    for &d in &leaves {
        let out = writer.step(&[], d, sign_with(&sk)).unwrap();
        let vp = verify_proof(&domain, &out.own_proof, &IdentityResolver).unwrap();
        match tracker.admit_step(d, &[], &out.extra_seeds, &out.own_proof, vp.root, true) {
            StepOutcome::Advanced { .. } => {}
            StepOutcome::Fallback(_) => panic!("expected contiguous advance"),
        }
    }
    let snap = tracker.snapshot().unwrap();
    assert_eq!((snap.count, snap.height, snap.unwritten), (600, 10, 424));
    let pad = snap.pad.expect("n = 600 is not a power of two");
    let full = PeakProof::full_peak(
        author,
        writer.sequence_id(),
        snap.count,
        snap.seeds.clone(),
        snap.pad,
        leaves.clone(),
        snap.signature,
    );
    assert_eq!(
        verify_proof(&domain, &full, &IdentityResolver).unwrap().root,
        snap.root
    );

    // Fork keeping leaves 0..=520: the hidden suffix [521, 1024) absorbs the padding.
    let forked = slice_proof_with(&full, |d| *d, |i| i <= 520, true).unwrap();
    assert_eq!(forked.seed_mode, SeedMode::Revealed);
    assert_eq!(forked.unwritten, 0);
    assert_eq!(forked.pad, None);
    assert_eq!(forked.run_lengths, vec![521, 503]);
    assert_eq!(
        verify_proof(&domain, &forked, &IdentityResolver)
            .unwrap()
            .root,
        snap.root
    );
    assert_eq!(
        verify_budgeted(&domain, &forked, &IdentityResolver, 3).unwrap().root,
        snap.root
    );

    let hidden: Vec<(u8, u64, NodeHash)> = CoverIter::new(521, 503)
        .zip(forked.hashes.iter())
        .map(|(b, h)| (b.height, b.start, *h))
        .collect();
    assert_eq!(hidden.len(), forked.hashes.len());
    assert_eq!(
        hidden.iter().map(|&(h, p, _)| (h, p)).collect::<Vec<_>>(),
        vec![(0, 521), (1, 522), (2, 524), (4, 528), (5, 544), (6, 576), (7, 640), (8, 768)]
    );

    // No hidden hash equals a publicly computable padding value: neither the old recursive
    // UNWRITTEN[h] constants nor a padding hash under any pad the verifier could guess.
    let mut public_padding = Vec::new();
    let mut u = NodeHash(*blake3::keyed_hash(&K_UNWRITTEN, b"").as_bytes());
    for _ in 0..=10 {
        public_padding.push(u);
        u = hash_node(&u, &u);
    }
    for &(h, p, x) in &hidden {
        assert!(!public_padding.contains(&x), "hidden block ({h}, {p}) is a public constant");
        assert_ne!(x, hash_unwritten(&Seed([0u8; 16]), h, p));
    }

    // The wholly-unwritten blocks are recognisable only with the dropped per-signature pad.
    assert_eq!(hidden[6].2, hash_unwritten(&pad, 7, 640));
    assert_eq!(hidden[7].2, hash_unwritten(&pad, 8, 768));

    // The pad is per-n: the loose proof at a different n carries an unrelated pad.
    let out_next = writer.step(&[], digest("pad-next"), sign_with(&sk)).unwrap();
    assert_eq!(out_next.own_proof.unwritten, 423);
    assert_ne!(out_next.own_proof.pad, Some(pad));
}
