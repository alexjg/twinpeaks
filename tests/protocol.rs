use ed25519_dalek::{Signer, SigningKey};
use twinpeaks::{
    CoverCandidate, CoverIter, Digest, Domain, Error, IdentityResolver, MerkleStack, NodeHash,
    Peak, PeakProof, ProofVerifier, PublicKey, RootSeed, Seed, SequenceId, SequenceTracker,
    Signature, SliceResolver, StepOutcome, VerifyProgress, Writer, derive_subseed, hash_leaf,
    hash_sign, peaks, reunite_peak, select_greedy_cover, slice_proof_with, verify_proof,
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

    let leaves: Vec<Digest> = ["a0", "a1", "a2", "a3", "b0", "b1", "a4", "a5"]
        .into_iter()
        .map(digest)
        .collect();

    // Steps 0..3: Tab A commits a0..a3 (m = 0)
    for (idx, &d) in leaves[0..4].iter().enumerate() {
        let out = writer.step(&[], d, sign_with(&sk)).unwrap();
        assert!(out.adoption.is_none());
        assert!(out.own_proof.is_loose_form());
        assert_eq!(out.own_proof.loose_leaf_index(), Some(idx as u64));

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

        match tracker.admit_step(d, &[], &out.extra, &out.own_proof, out.own_root, true) {
            StepOutcome::Advanced { new_count, .. } => assert_eq!(new_count, (idx + 1) as u64),
            StepOutcome::Fallback(_) => panic!("expected contiguous advance at step {idx}"),
        }
    }
    assert_eq!(tracker.count(), 4);
    assert_eq!(tracker.active_peak_count(), 1);
    assert_eq!(
        tracker.active_peak(0).peak,
        Peak {
            height: 2,
            start: 0
        }
    );

    // Step 4: Tab A adopts [b0, b1] while committing a4 (n: 4 -> 7, k = 6)
    let out_a4 = writer
        .step(&leaves[4..6], leaves[6], sign_with(&sk))
        .unwrap();
    assert!(out_a4.adoption.is_some());
    assert_eq!(out_a4.extra.len(), 1);
    let vp_a4 = verify_proof(&domain, &out_a4.own_proof, &IdentityResolver).unwrap();
    assert_eq!(vp_a4.root, out_a4.own_root);
    match tracker.admit_step(
        leaves[6],
        &leaves[4..6],
        &out_a4.extra,
        &out_a4.own_proof,
        out_a4.own_root,
        true,
    ) {
        StepOutcome::Advanced {
            new_count,
            new_peaks,
        } => {
            assert_eq!(new_count, 7);
            assert_eq!(new_peaks.len(), 2);
            assert_eq!(
                new_peaks[0].peak,
                Peak {
                    height: 1,
                    start: 4
                }
            );
            assert_eq!(
                new_peaks[1].peak,
                Peak {
                    height: 0,
                    start: 6
                }
            );
        }
        StepOutcome::Fallback(_) => panic!("expected advance on adoption step"),
    }
    assert_eq!(tracker.active_peak_count(), 3);

    // Step 5: Tab A commits a5 at leaf 7 (m = 0), collapsing all 3 peaks into (3, 0)!
    let out_a5 = writer.step(&[], leaves[7], sign_with(&sk)).unwrap();
    assert_eq!(out_a5.own_proof.hashes.len(), 3);
    let vp_a5 = verify_proof(&domain, &out_a5.own_proof, &IdentityResolver).unwrap();
    match tracker.admit_step(
        leaves[7],
        &[],
        &out_a5.extra,
        &out_a5.own_proof,
        vp_a5.root,
        true,
    ) {
        StepOutcome::Advanced {
            new_count,
            new_peaks,
        } => {
            assert_eq!(new_count, 8);
            assert_eq!(new_peaks.len(), 1);
            assert_eq!(
                new_peaks[0].peak,
                Peak {
                    height: 3,
                    start: 0
                }
            );
        }
        StepOutcome::Fallback(_) => panic!("expected collapse advance"),
    }
    assert_eq!(tracker.active_peak_count(), 1);
    let peak3 = tracker.active_peak(0);

    // Construct full 8-leaf peak proof (80 octets + header, 0 hashes)
    let full = PeakProof::full_peak(
        author,
        writer.sequence_id(),
        peak3.peak,
        peak3.seed,
        leaves.clone(),
        peak3.signature,
    );
    assert!(full.hashes.is_empty());
    let vp_full = verify_proof(&domain, &full, &IdentityResolver).unwrap();
    assert_eq!(vp_full.root, peak3.root);
    assert_eq!(
        verify_budgeted(&domain, &full, &IdentityResolver, 2).unwrap(),
        vp_full
    );

    // Fork keeping Branch B {0, 1, 2, 4, 5}: wide_seeds=false, runs=[3,1,2,2], 3 seeds, 2 hashes
    let fork_b = slice_proof_with(&full, |d| *d, |i| matches!(i, 0 | 1 | 2 | 4 | 5), true).unwrap();
    assert!(!fork_b.wide_seeds);
    assert!(!fork_b.first_hidden);
    assert_eq!(fork_b.run_lengths, vec![3, 1, 2, 2]);
    assert_eq!(fork_b.seeds.len(), 3);
    assert_eq!(fork_b.hashes.len(), 2);
    assert_eq!(fork_b.entries.len(), 5);
    let vp_fork_b = verify_proof(&domain, &fork_b, &IdentityResolver).unwrap();
    assert_eq!(vp_fork_b.root, peak3.root);

    // Attempting redact=false on already-redacted proof is rejected
    assert_eq!(
        slice_proof_with(&fork_b, |d| *d, |i| i == 0, false),
        Err(Error::CannotPreserveWideSeeds)
    );

    // Nested fork: slicing already-sliced fork_b down to {0, 5}
    let nested = slice_proof_with(&fork_b, |d| *d, |i| i == 0 || i == 5, true).unwrap();
    assert!(!nested.wide_seeds);
    assert_eq!(nested.entries, vec![leaves[0], leaves[5]]);
    assert_eq!(
        verify_proof(&domain, &nested, &IdentityResolver)
            .unwrap()
            .root,
        peak3.root
    );

    // Prefix fork {0..=4}: 2 seeds, 2 hashes
    let prefix = slice_proof_with(&full, |d| *d, |i| i <= 4, true).unwrap();
    assert!(!prefix.wide_seeds);
    assert_eq!(prefix.run_lengths, vec![5, 3]);
    assert_eq!(prefix.seeds.len(), 2);
    assert_eq!(prefix.hashes.len(), 2);
    assert_eq!(
        verify_proof(&domain, &prefix, &IdentityResolver)
            .unwrap()
            .root,
        peak3.root
    );

    // Non-redacting boundary slice [5..=7] preserves wide_seeds=true (1 seed)
    let bnd = slice_proof_with(&full, |d| *d, |i| i >= 5, false).unwrap();
    assert!(bnd.wide_seeds);
    assert_eq!(bnd.seeds.len(), 1);
    assert_eq!(
        verify_proof(&domain, &bnd, &IdentityResolver).unwrap().root,
        peak3.root
    );

    // Keyless §8.2 reunification of boundary slice back into 80-octet full peak using SliceResolver!
    let idx_entries: Vec<u32> = (0..8u32).collect();
    let bnd_u32 = bnd
        .clone()
        .map_entries(|d| leaves.iter().position(|x| *x == d).unwrap() as u32);
    let resolver = SliceResolver::new(&leaves);
    let (reunited, vp_reunited) = reunite_peak(&domain, &bnd_u32, idx_entries, &resolver).unwrap();
    assert!(reunited.wide_seeds);
    assert!(reunited.hashes.is_empty());
    assert_eq!(vp_reunited.root, peak3.root);

    // §7.2 Gap fallback: tracker at n=0 receiving loose commit k=7 never blocks, keeps n=0,
    // and yields valid wide_seeds=false 1-leaf proof!
    let mut gapped = SequenceTracker::new(domain, author, writer.sequence_id());
    match gapped.admit_step(leaves[7], &[], &[], &out_a5.own_proof, vp_a5.root, true) {
        StepOutcome::Fallback(fb) => {
            assert_eq!(gapped.count(), 0);
            assert!(!fb.wide_seeds);
            assert_eq!(fb.seeds.len(), 1);
            assert_eq!(
                verify_proof(&domain, &fb, &IdentityResolver).unwrap().root,
                vp_a5.root
            );
        }
        StepOutcome::Advanced { .. } => panic!("expected fallback on sequence gap"),
    }

    // §7.3 Fragment advancement: sync peer at n=0 advances to n=8 directly from full peak,
    // then seamlessly admits commit #8 (leaf index 8) without hitting fallback!
    let mut synced = SequenceTracker::new(domain, author, writer.sequence_id());
    assert!(synced.advance_from_verified_peak(&vp_full, full.signature, &leaves));
    assert_eq!(synced.count(), 8);
    assert_eq!(synced.active_peak_count(), 1);

    let d8 = digest("a6");
    let out_a6 = writer.step(&[], d8, sign_with(&sk)).unwrap();
    let vp_a6 = verify_proof(&domain, &out_a6.own_proof, &IdentityResolver).unwrap();
    match synced.admit_step(d8, &[], &out_a6.extra, &out_a6.own_proof, vp_a6.root, true) {
        StepOutcome::Advanced { new_count, .. } => assert_eq!(new_count, 9),
        StepOutcome::Fallback(_) => panic!("expected seamless advance after §7.3 fragment sync"),
    }
    assert_eq!(synced.active_peak_count(), 2);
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
    let msg = hash_sign(&domain, &root, &seq_id, h, 0);
    let sig = Signature(sk.sign(&msg).to_bytes());

    let sparse = PeakProof {
        author,
        seq_id,
        height: h,
        start: 0,
        first_hidden: true,
        run_lengths: vec![hidden_len, 2],
        wide_seeds: true,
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
    assert!(!sliced.wide_seeds);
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
    let _ = writer.step(&[], d0, sign_with(&sk)).unwrap();
    let out1 = writer.step(&[], d1, sign_with(&sk)).unwrap();

    // Tampered entry digest fails signature check
    let mut bad_digest = out1.own_proof.clone();
    bad_digest.entries[0] = digest("forged");
    assert_eq!(
        verify_proof(&domain, &bad_digest, &IdentityResolver),
        Err(Error::InvalidSignature)
    );

    // Empty slice rejected
    assert_eq!(
        slice_proof_with(&out1.own_proof, |d| *d, |_| false, true),
        Err(Error::EmptySlice)
    );

    // Peaks helper matches popcount across powers
    assert_eq!(peaks(15).len(), 4);
    assert_eq!(peaks(16).len(), 1);

    // Greedy cover prefers full peak over two partial slices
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
